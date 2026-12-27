"""screen_trials.py <jjnet.exe> --mouse --language tr|en: the finished file on other screens than the 1024x768 of a hosted runner, and on one that changes while the program runs.

What it proves, with the mouse and the program's own node:
- started at 1366x768 with 100 and 125 per cent, and at 1920x1080 with 100, 125 and 150: the menu, the window of the icon, the one of the network, the four rooms with each tab, the desk for swaps,
  the windows for a new wallet, for the last check and for closing are on the screen with every part that can be used, nothing lies over one, the main button and the way out can be read, and
  a payment goes through;
- the size falls (1920x1080 to 1366x768) or rises again while a room, the desk or the last check is open, or while only the picture is there: what is open can still be used and left, and what is
  opened after that is as above;
- the scale rises from 100 to 150 per cent while a room is open: the same. For which scale the next window is made is written into the log.
KNOWN is a fault of the program that these trials found on 27.12.2026: when the size falls from 1920x1080 to 1366x768, Windows makes the window of an open room smaller, and its parts stay where they
were:
  room Amber           the way out stands at x 1586-1766: not on the screen, no mouse reaches it, and none reaches the field for the account (1616-1766). Recipient and amount (872-1766) and the
                       password (872-1580) run past the edge, and in Turkish the last tab by 2 pixels. The main button, the tabs and those three fields can be used, and Esc leaves the room
  desk for swaps       its window ends at y 800, and its two buttons below (720-772) lose their last 4 pixels. The mouse reaches everything
  below the desk and the last check: the room, as above. The last check itself is moved by Windows and fits
A room that is opened afterwards fits. This list of windows and parts is a warning beside each run and not red; any other part, any part that is covered, and any other window is. What is on the
list and does not occur is said to be mended, and has to be taken out of it.
A limit, logged and not red: a program that runs does not notice another scale. From 100 to 150 per cent the window of the icon stays 380 wide, and started at 150 it has about 550. All of it can be
used, and a new start mends it.
What it does not prove:
- two screens, and a window that goes from one to the other;
- 175 per cent and more, screens above 1920x1080, and 150 per cent at 1366x768, which Windows does not offer there;
- a real screen with its driver, a lid that is closed, a remote session;
- a scale that its user changes in the settings of Windows: here it is changed by a call that Microsoft does not document;
- that it looks right: sizes, places and two texts for each room are looked at, not the drawing;
- that the Turkish wording can be read on other screens. The reader of the runners knows English only, and of "Dışarı çık" it makes "Dipri Gik": the way out is read in the English run alone. In
  Turkish the main buttons and the yes are held against what it makes of them, and nobody reads the rest.
Like picture_trials.py, whose hands and eyes it uses, it runs only on a computer that GitHub lends for one job. Exit code 0: all of it went well.
"""
import ctypes
import ctypes.wintypes as w
import json
import os
import struct
import subprocess
import sys
import threading
import time

u = ctypes.WinDLL('user32')
u.SetProcessDpiAwarenessContext.argtypes = [ctypes.c_void_p]
AWARE = u.SetProcessDpiAwarenessContext(-4)  # before clicks.py says less: otherwise Windows gives this program the places of a screen that is not there once the scale has changed

import picture_trials as t  # noqa: E402  (it stops here on any other computer)

c, user = t.c, t.user
STEPS = [100, 125, 150, 175, 200, 225, 250, 300, 350, 400, 450, 500]
START, LARGE, SMALL = (1024, 768), (1920, 1080), (1366, 768)
# the same for the program that makes the photos
SEES = "Add-Type -Namespace Jj -Name Screen -MemberDefinition '[DllImport(\"user32.dll\")] public static extern IntPtr SetThreadDpiAwarenessContext(IntPtr x);'; $null = [Jj.Screen]::SetThreadDpiAwarenessContext([IntPtr](-4))\n"
t.READER = t.READER.replace("$ErrorActionPreference = 'Stop'\n", "$ErrorActionPreference = 'Stop'\n" + SEES)
assert SEES in t.READER


def shot(n=[0]):
    """t.shot(), at any scale"""
    n[0] += 1
    width, height = size()
    subprocess.run(['powershell', '-NoProfile', '-Command', SEES + f"Add-Type -A System.Drawing;$b=New-Object Drawing.Bitmap {width},{height};[Drawing.Graphics]::FromImage($b).CopyFromScreen(0,0,0,0,$b.Size);"
                    f"$b.Save('{t.shots() / f'screen-{n[0]}.png'}')"], capture_output=True, timeout=60)


t.shot = shot


# ---- the screen
class MODE(ctypes.Structure):  # DEVMODEW
    _fields_ = [('name', w.WCHAR * 32), ('v', w.WORD), ('dv', w.WORD), ('size', w.WORD), ('extra', w.WORD), ('fields', w.DWORD), ('x', w.LONG), ('y', w.LONG), ('turn', w.DWORD), ('fixed', w.DWORD),
                ('a', ctypes.c_short * 5), ('form', w.WCHAR * 32), ('px', w.WORD), ('bits', w.DWORD), ('width', w.DWORD), ('height', w.DWORD), ('flags', w.DWORD), ('hz', w.DWORD), ('rest', w.DWORD * 8)]


def size():
    return user.GetSystemMetrics(0), user.GetSystemMetrics(1)


def scale(to=None):
    """in per cent. As the settings of Windows do it: -3 asks, -4 sets, both counted from what Windows advises for this screen"""
    n, m = w.UINT(), w.UINT()
    assert not u.GetDisplayConfigBufferSizes(2, ctypes.byref(n), ctypes.byref(m))
    paths, modes = ctypes.create_string_buffer(72 * n.value), ctypes.create_string_buffer(64 * m.value)
    assert not u.QueryDisplayConfig(2, ctypes.byref(n), paths, ctypes.byref(m), modes, None) and n.value
    b = ctypes.create_string_buffer(struct.pack('<iI', -3, 32) + paths.raw[:12] + bytes(12), 32)
    assert not u.DisplayConfigGetDeviceInfo(b)
    low, now, _ = struct.unpack('<iii', b.raw[20:])
    if to:
        s = ctypes.create_string_buffer(struct.pack('<iI', -4, 24) + paths.raw[:12] + struct.pack('<i', STEPS.index(to) + low), 24)
        assert not u.DisplayConfigSetDeviceInfo(s)
    return STEPS[now - low]


def screen(wanted, percent=100):
    if size() != wanted:
        m = MODE()
        m.size = ctypes.sizeof(m)
        assert u.EnumDisplaySettingsW(None, w.DWORD(0xFFFFFFFF), ctypes.byref(m))
        m.width, m.height, m.fields = *wanted, 0x180000
        answer = u.ChangeDisplaySettingsExW(None, ctypes.byref(m), None, 0, None)
        assert answer == 0, f'Windows does not change the screen to {wanted}: {answer}'
    if scale() != percent:
        scale(percent)
    if not c.said(bool(t.wait(lambda: size() == wanted and scale() == percent, 15)), f'the screen has {wanted[0]}x{wanted[1]} at {percent} %', f'{size()} {scale()} %'):
        raise t.Red
    time.sleep(3)  # the programs hear of it, and the taskbar finds its place


# ---- looking
def rect(h):
    r = w.RECT()
    user.GetWindowRect(h, ctypes.byref(r))
    return r.left, r.top, r.right, r.bottom


def parts(h):
    """what can be seen of a window's parts, and is no more than text or a frame: {part: its place}"""
    out = {}

    def one(d, _):
        if user.IsWindowVisible(d) and (r := rect(d))[2] > r[0] and r[3] > r[1]:
            out[d] = r
        return True
    user.EnumChildWindows(h, t.EACH(one), 0)
    return out


def wrong(h):
    """{part: what is wrong with it}: outside of the screen, or under something else. Of a part five points are looked at; at a grey one Windows names the window that it is in"""
    width, height = size()
    out = {}
    for d, (left, top, right, bottom) in {h: rect(h), **parts(h)}.items():
        name = f'{user.GetDlgCtrlID(d) if d != h else "the window"} "{t.text(d)[:30] if not user.GetWindowLongPtrW(d, -16) & 0x20 else ""}" at {left},{top},{right},{bottom}'
        if left < 0 or top < 0 or right > width or bottom > height:
            out[user.GetDlgCtrlID(d) if d != h else 0, OUTSIDE] = f'{name} is not all on the screen of {width}x{height}'
        elif d != h:
            for x, y in ((0.5, 0.5), (0.2, 0.25), (0.8, 0.25), (0.2, 0.75), (0.8, 0.75)):
                at = user.WindowFromPoint(w.POINT(int(left + (right - left) * x), int(top + (bottom - top) * y)))
                if at != d and not (at == h and not user.IsWindowEnabled(d)):
                    out[user.GetDlgCtrlID(d), 'covered'] = f'{name} lies under {t.whose(at)}'
                    break
    return out


OUTSIDE = 'outside'
AMBER = {t.FIELD, t.FIELD + 1, t.PASS, t.PASS + 1, t.LEAVE}  # PASS + 1: the account
LAST_TAB = {t.TAB + 4} if t.language == 'tr' else set()  # its Turkish word is longer
KNOWN = {  # (the trial, the window): the parts outside of the screen; 0 is the window itself. To be taken out with the mend
    ('room: the size falls while it is open', 'room, after'): AMBER | LAST_TAB,
    ('desk: the size falls while it is open', 'desk, after'): {0, t.SWAP['main'], t.SWAP['hide']},
    ('desk: the size falls while it is open', 'the room below it'): {t.LEAVE} | LAST_TAB,
    ('last check: the size falls while it is open', 'the room below it'): AMBER | LAST_TAB,
}
looked = {}  # what was found at the places of KNOWN


def is_known(trial, what, bad):
    """nothing is wrong but what is on the list. Fewer parts than there are known too: the rest is mended"""
    return bool(bad) and set(bad) <= {(x, OUTSIDE) for x in KNOWN.get((trial, what), ())}


def warn(title, what):
    print(f'::warning title={title}::{what}', flush=True)


def fits(p, h, what):
    """a red one does not end the trial: the rest of the window, and leaving it, are looked at too"""
    c.until(p, lambda: not wrong(h) and (before := parts(h)) and not time.sleep(0.4) and parts(h) == before, 8)
    bad, there, place = wrong(h), len(parts(h)), (t.trial.now, what)
    if place in KNOWN:
        looked[place] = set(bad)
    if p.ended() is None and there and is_known(*place, bad):
        print(f'KNOWN {what}: ' + '; '.join(bad.values()), flush=True)
        warn('KNOWN fault of the program', f'{place[0]}; {what}: outside of the screen are ' + '; '.join(bad.values()))
        in_reach(h)
        return False
    good = c.said(p.ended() is None and there and not bad, f'{what}: all of it is on the screen, with nothing over it', f'NEW: {p.ended()} {there} parts; ' + '; '.join(bad.values()))
    if not good:
        in_reach(h)
        shot()
    return good


def mended():
    """what is on the list and was not seen, though it was looked at"""
    for place, known in KNOWN.items():
        if place not in looked:
            print(f'    not looked at: {place}', flush=True)  # its trial was red before that, and says so itself
        elif gone := known - {x for x, _ in looked[place]}:
            warn('mended', f'{place[0]}; {place[1]}: {sorted(gone)} are on the screen now. Take them out of KNOWN in tests/screen_trials.py')


def in_reach(h):
    """for the report: which of its parts the mouse can still press, by the middle of each as a user aims, and which not"""
    can, cannot = [], []
    for d, (left, top, right, bottom) in parts(h).items():
        words = t.text(d)[:24] if not user.GetWindowLongPtrW(d, -16) & 0x20 else 'password'
        (can if user.WindowFromPoint(w.POINT(*t.middle(d))) == d else cannot).append(f'{user.GetDlgCtrlID(d)} "{words}" {left}-{right}, {top}-{bottom}')
    print(f'    the mouse reaches: {"; ".join(can)}\n    and does not reach: {"; ".join(cannot) or "none"}', flush=True)


def reads(h, no, what):
    d = user.GetDlgItem(h, no)
    left, top, right, bottom = rect(d)
    words, best = t.text(d), (0, '')
    for turned in (False, True, False, True):
        best = max(best, *((t.alike(words, x), x) for x in t.on_screen(left, top, right - left, bottom - top, turned)))
        if best[0] >= 0.85:
            break
    if not c.said(best[0] >= 0.85, f'  {what} can be read', f'"{words}", and there stands "{best[1]}" ({best[0]:.2f})'):
        shot()


# ---- hands
class Own(t.Node):
    """the node that the picture starts itself, in a folder as the setup makes it. So closing asks about it"""
    def __init__(self, rules):
        self.folder, self.port = t.as_setup_makes_it('own', rules)
        t.setting('kapi', str(self.port))
        t.setting('baslattigim', str(self.folder))


def opens(node, fresh=True):
    """fresh: the picture finds its place by itself, as at the first start. Otherwise it goes where it was"""
    if fresh:
        for x in ('x', 'y', 'olcek'):
            assert ctypes.windll.kernel32.WritePrivateProfileStringW('pencere', x, None, str(t.ini))
    p = t.picture()
    t.step(p, 'its own node runs', node.status, 90)
    return p


def by_the_icon(p, n):
    """a room by its line in the window of the icon: it does not matter where the picture is"""
    i = t.icon(p)
    fits(p, i, 'the window of the icon')
    print(f'    the window of the icon is {rect(i)[2] - rect(i)[0]} wide', flush=True)
    t.press(p, i, t.ICON + 20 + n, f'the line of the room {t.TITLES[n]}')
    return t.arrived(p, t.window(p, t.ROOM), n)


def out_of(p, h, name, no, what, where):
    """with the mouse. If that cannot be it is red, unless it is the known fault, and Esc is tried: whoever sits there has to come out of it"""
    ready = t.pressable(h, no)
    if d := c.until(p, ready, 6):
        t.press_at(*t.middle(d))
    else:
        if (no, OUTSIDE) in looked.get((t.trial.now, where), ()):
            print(f'    {what} cannot be pressed, which is known: Esc instead', flush=True)
        else:
            c.said(False, f'{what} can be pressed', f'NEW: at {rect(user.GetDlgItem(h, no))} lies {t.whose(user.WindowFromPoint(w.POINT(*t.middle(user.GetDlgItem(h, no)))))}')
            shot()
        t.key(0x1B)
    t.gone(p, name)
    t.answers(p, f'  {"the mouse" if d else "Esc"} leads out of it, and the program goes on')


def desk(p):
    o = by_the_icon(p, 0)
    t.tab(p, o, 4, 'swaps')
    t.press_until(p, o, t.MAIN, 'the desk', lambda: t.DESK in c.windows(p.pid))
    return o, t.window(p, t.DESK)


def last_check(p, o, other, amount):
    t.tab(p, o, 0, 'send')
    t.fill(p, o, t.FIELD, other, 'recipient')
    t.fill(p, o, t.FIELD + 1, amount, 'amount')
    t.fill(p, o, t.PASS, t.PASSWORD, 'password')
    t.press(p, o, t.MAIN, 'send')
    return t.window(p, t.YES, 60)


# ---- the trials
def without_a_wallet(node, keystore, aside):
    keystore.unlink(missing_ok=True)
    p = opens(node)
    try:
        o = t.room(p, 0)
        t.press(p, o, t.MAIN, 'make a wallet')
        k = t.window(p, t.WALLET_WINDOW)
        fits(p, k, 'the window for a new wallet')
        t.press(p, k, t.WALLET['choose'], 'I have 24 words')
        time.sleep(0.8)
        fits(p, k, 'and its part for 24 words')
        t.press(p, k, t.WALLET['cancel'], 'back')
        time.sleep(0.8)
        if t.WALLET_WINDOW in c.windows(p.pid):
            t.press(p, k, t.WALLET['cancel'], 'give up')
        t.gone(p, t.WALLET_WINDOW)
    finally:
        p.stop()
        keystore.write_bytes(aside.read_bytes())


def everything(node, other):
    p = opens(node)
    try:
        t.step(p, 'it hears the node', lambda: t.NET in '\n'.join(t.menu_once(p)), 60)
        m, lines = t.menu(p)
        width, height, r, out = *size(), w.RECT(), []
        for i in range(len(lines)):
            if user.GetMenuItemRect(None, m, i, ctypes.byref(r)) and (r.left < 0 or r.top < 0 or r.right > width or r.bottom > height):
                out.append(f'"{lines[i]}" at {r.left},{r.top},{r.right},{r.bottom}')
        c.said(len(lines) > 3 and not out, 'each line of the menu is on the screen', f'{len(lines)} lines; {out}')
        t.key(0x1B)
        t.gone(p, c.MENU)
        s = t.clicked(p, lambda: c.click(t.body(p), False, True), c.NETWORK)
        fits(p, s, 'the window of the network')
        t.key(0x1B)
        t.gone(p, c.NETWORK)
        i = t.icon(p)
        fits(p, i, 'the window of the icon')
        print(f'    the window of the icon is {rect(i)[2] - rect(i)[0]} wide', flush=True)
        t.key(0x1B)
        t.gone(p, 'JJTepsi')
        for n, name in enumerate(t.TITLES):
            o = t.room(p, n)
            tabs = [k for k in range(5) if user.GetDlgItem(o, t.TAB + k)]
            for k in tabs[::-1]:  # the first one last: it is the one to go on with
                t.press(p, o, t.TAB + k, f'tab {k + 1} of {name}')
                time.sleep(1)
                fits(p, o, f'{name}, tab {k + 1} of {len(tabs)}')
            t.tab.at = 0
            reads(o, t.MAIN, 'the main button')
            if t.language == 'en':
                reads(o, t.LEAVE, 'the way out')
            if n == 0:
                before, amount = node.has(other), {'tr': '1,5', 'en': '1.5'}[t.language]
                y = last_check(p, o, other, amount)
                fits(p, y, 'the last check')
                reads(y, t.YES_DO, 'its yes')
                t.agree(p, o, amount)
                t.by_block(p, node, 'the payment arrives', lambda: node.has(other) == before + 150000000)
                t.tab(p, o, 4, 'swaps')
                t.press_until(p, o, t.MAIN, 'the desk', lambda: t.DESK in c.windows(p.pid))
                d = t.window(p, t.DESK)
                for x in ('swaps', 'offers', 'new', 'back'):  # beside the form for a new offer the lists have no button: the way back comes first
                    t.press(p, d, t.SWAP[x], f'{x} of the desk')
                    time.sleep(0.8)
                    fits(p, d, f'the desk, {x}')
                t.press(p, d, t.SWAP['hide'], 'close the desk')
                t.gone(p, t.DESK)
            t.leave(p, o)
        t.press(p, t.icon(p), t.ICON + 9, 'close')
        k = t.window(p, t.CLOSING)
        fits(p, k, 'the window for closing')
        t.press(p, k, t.KEEP_NODE, 'the node stays')
        t.ended(p, 'it closes')
    finally:
        p.stop()


def while_open(node, other, what, first, then):
    """what: room, desk or last check. The screen changes from the first to the then while it is open"""
    screen(*first)
    p = opens(node)
    try:
        if what == 'desk':
            o, h = desk(p)
            name, no, back = t.DESK, t.SWAP['hide'], 'the way out of the desk'
        else:
            o = h = by_the_icon(p, 0)
            name, no, back = t.ROOM, t.LEAVE, 'the way out'
            if what == 'last check':
                h = last_check(p, o, other, '1')
                name, no, back = t.YES, t.YES_NO, 'the no'
        before = node.has(other)
        fits(p, h, f'{what}, before')
        screen(*then)
        t.answers(p, 'the program heard of it and goes on')
        print(f'    {what}: {rect(h)} on a screen of {size()}', flush=True)
        fits(p, h, f'{what}, after')
        out_of(p, h, name, no, back, f'{what}, after')
        if h != o:
            fits(p, o, 'the room below it')
            out_of(p, o, t.ROOM, t.LEAVE, 'the way out', 'the room below it')
        for n in (0, 1):
            o = by_the_icon(p, n)
            fits(p, o, f'{t.TITLES[n]}, opened after it')
            c.said(rect(o) == (0, 0, *size()), '  and it has the whole screen', f'{rect(o)} of {size()}')
            reads(o, t.MAIN, 'the main button')
            t.leave(p, o)
        c.said(node.has(other) == before, 'nothing was sent')
    finally:
        p.stop()


def picture_alone(node):
    """the size falls and rises again. Then the line of the icon that puts the picture back on the wallpaper, and a room by the mouse on the picture"""
    screen(LARGE)
    p = opens(node)
    try:
        for wanted in (SMALL, LARGE, SMALL):
            screen(wanted)
            t.answers(p, 'the picture goes on')
            left, top, right, bottom = rect(t.main_window(p))
            c.said(left < wanted[0] and top < wanted[1] and right > 0 and bottom > 0, 'some of it is on the screen', f'{left},{top},{right},{bottom}')
            t.press(p, t.icon(p), t.ICON + 3, 'back on the wallpaper')
            t.key(0x1B)  # that window stays open: it is a setting
            t.gone(p, 'JJTepsi')
            time.sleep(3)
            o = t.room(p, 1)
            fits(p, o, f'{t.TITLES[1]}, by the mouse on the picture')
            t.leave(p, o)
        screen(LARGE)
        t.press(p, t.icon(p), t.ICON + 3, 'back on the wallpaper')
        t.key(0x1B)
        t.gone(p, 'JJTepsi')
        time.sleep(3)
        p.stop()
        screen(SMALL)  # between two starts: the place that it has kept is one of the larger screen
        p = opens(node, fresh=False)
        o = by_the_icon(p, 0)
        fits(p, o, f'{t.TITLES[0]}, after a start with the place of the larger screen')
        t.leave(p, o)
    finally:
        p.stop()


def all_trials():
    threading.Thread(target=t.watch, daemon=True).start()

    def wallet(who):
        words, aside = t.work / f'{who}.txt', t.work / f'{who}.json'
        words.write_text(t.jjnet(record={'parola': '', 'kalan': ['words'], 'sec': {}}))
        t.jjnet(record={'parola': t.PASSWORD, 'kalan': ['restore'], 'sec': {'file': str(words), 'keystore': str(aside), 'network': t.NET}})
        address = t.jjnet(record={'parola': '', 'kalan': ['address', '0'], 'sec': {'keystore': str(aside)}}).strip()
        t.raw[address] = json.loads(aside.read_text())['adresler'][0]
        return address, aside
    (mine, aside), (other, _) = wallet('mine'), wallet('other')
    keystore = t.home / 'cuzdanlar' / f'{t.NET}.json'
    keystore.parent.mkdir(parents=True, exist_ok=True)
    keystore.write_bytes(aside.read_bytes())
    t.language_of_the_program()
    t.close_all()
    node = Own(json.dumps(dict(network=t.NET, timedHeight=1, blockTime=1000, window=20, initialWork=256, scoreHeight=1, feeHeight=1, networkSigHeight=1, strictBlockHeight=1, transferHeight=1,
                               nameCommitHeight=1, swapHeight=1, blockLimitHeight=1, p2pEncryption='require')))
    p = opens(node)
    node.mines(True, mine)
    t.step(p, 'the wallet has JJ', lambda: node.has(mine) >= 20 * 10 ** 8, 90)
    p.stop()

    def on(wanted, percent):
        screen(wanted, percent)
        t.trial(f'  no wallet, {wanted[0]}x{wanted[1]} at {percent} %', without_a_wallet, node, keystore, aside)
        t.close_all()
        everything(node, other)
    for wanted, percent in ((SMALL, 100), (SMALL, 125), (LARGE, 100), (LARGE, 125), (LARGE, 150)):
        t.trial(f'started at {wanted[0]}x{wanted[1]}, {percent} %', on, wanted, percent)
        t.close_all()
    for what in ('room', 'desk', 'last check'):
        for name, first, then in (('falls', (LARGE, 100), (SMALL, 100)), ('rises', (SMALL, 100), (LARGE, 100))):
            t.trial(f'{what}: the size {name} while it is open', while_open, node, other, what, first, then)
            t.close_all()
    t.trial('the size changes while only the picture is there', picture_alone, node)
    t.close_all()
    t.trial('room: the scale rises while it is open', while_open, node, other, 'room', (LARGE, 100), (LARGE, 150))
    t.close_all()


if __name__ == '__main__':
    begun = time.time()
    print('This shows: the windows of the program are on the screen and can be used at 1366x768 and 1920x1080 with 100 to 150 %, and when size or scale change while one is open. It does not show:\n'
          '- two screens; 175 % and more; more than 1920x1080; a real screen with its driver;\n'
          '- a change of the scale by the settings of Windows themselves: it is made by a call that is not documented;\n'
          '- that it looks right, and that the Turkish wording can be read there.', flush=True)
    try:
        c.said(bool(AWARE), 'this trial sees the screen as it is', f'{ctypes.get_last_error()}')
        t.trial('all', all_trials)
        mended()
        t.trial('the screen of before', screen, START)
        t.trial('what was logged', t.nothing_swallowed)
    finally:
        t.tidy()
    print(f'all went well in {time.time() - begun:.0f} s' if not c.bad else f'{c.bad} did not')
    sys.exit(bool(c.bad))
