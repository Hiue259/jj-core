"""icon_trials.py <jjnet.exe> --mouse --language tr|en: the lines of the icon's window that picture_trials.py does not press: size, place, "always on top", the two logs, and the state of the network.

What it proves, with the finished file and the mouse:
- "Smaller" and "Larger" change the picture by the same step, down to the smallest size and up to more than its own, and its middle stays where it is; the size is kept;
- the picture is dragged with the mouse, its place is kept, and a new start finds it there with its size. "Fit to the wallpaper" puts both back;
- "Always on top" does so, is kept, and is taken back;
- "Open the log" and "Open the node's log" open the file in Notepad, and what stands there is what the program wrote;
- "Network status" says the block of the node, and the version of the program as `jjnet --version` does; without a node it says that none can be reached.
What it does not prove:
- the largest size (5.0): it is made larger until it is above 1, no further;
- that the picture is drawn well at another size, or lies exactly on a shape in a wallpaper: the runners have none of ours;
- the wheel of the mouse on the picture, which changes its size too;
- the line for notices of messages, and the one that ends the watching of another computer;
- notes and warnings of a node in the window about its state; a log that is too large or that cannot be opened.
Like picture_trials.py, whose hands and eyes it uses, it runs only on a computer that GitHub lends for one job. Exit code 0: all of it went well.
"""
import ctypes
import ctypes.wintypes as w
import json
import re
import subprocess
import sys
import threading
import time

import picture_trials as t  # it stops here on any other computer

c, user = t.c, t.user
STEP, LEAST = 1.3, 180  # window.h: menuYap, OL_EN_AZ
ON_TOP, FIT, LARGER, SMALLER, STATE, LOG, NODE_LOG = (t.ICON + n for n in (2, 3, 4, 5, 8, 11, 12))
user.PostMessageW.argtypes = [w.HWND, w.UINT, w.WPARAM, w.LPARAM]


def kept():
    """what stands in the settings: the middle of the picture, and its size in thousandths"""
    return tuple(ctypes.windll.kernel32.GetPrivateProfileIntW('pencere', x, -1, str(t.ini)) for x in ('x', 'y', 'olcek'))


def by_itself():
    """the middle of the screen, and as large as the screen is high (window.h, varsayilanYer)"""
    width, height = user.GetSystemMetrics(0), user.GetSystemMetrics(1)
    return width // 2, height // 2, round(1000 * height / c.units())


def near(a, b):
    return a[:2] == b[:2] and abs(a[2] - b[2]) <= max(2, b[2] // 100)


def is_there(p, wanted, what):
    """the settings are written once the picture has come to rest"""
    t.step(p, what, lambda: near(kept(), wanted), 60)
    print(f'    {kept()}', flush=True)


def rect(p):
    r = w.RECT()
    user.GetWindowRect(t.main_window(p), ctypes.byref(r))
    return r.left, r.top, r.right, r.bottom


def line(p, no, what):
    t.press(p, t.icon(p), no, what)


def closes(p):
    line(p, t.ICON + 9, 'close')
    t.ended(p, 'it closes')


def tidy(before=t.tidy):
    """t.tidy(), on every way out of a trial that began (t.watch has one of its own): first the Notepads that are left"""
    try:
        no_notepad(at_first)
    finally:
        before()


# ---- the trials
def sizes():
    p = t.picture('--ag', t.free_port())
    line(p, FIT, 'fit to the wallpaper')
    x, y, first = by_itself()
    is_there(p, (x, y, first), 'it has the place and the size of a first start')
    now, wide = first, [rect(p)[2] - rect(p)[0]]
    for n in range(2):
        line(p, SMALLER, 'smaller')
        now = max(LEAST, now / STEP)
        is_there(p, (x, y, round(now)), 'it is smaller by one step, and its middle has stayed')
        wide.append(rect(p)[2] - rect(p)[0])
    c.said(wide[0] > wide[-1], 'on the screen too', f'{wide}')
    while now > LEAST:
        line(p, SMALLER, 'smaller')
        now = max(LEAST, now / STEP)
        is_there(p, (x, y, round(now)), 'smaller again')
    line(p, SMALLER, 'smaller than the smallest')
    time.sleep(3)
    c.said(near(kept(), (x, y, LEAST)), 'it stays at the smallest size', f'{kept()}')
    t.answers(p, 'and goes on')
    wide.append(rect(p)[2] - rect(p)[0])
    while now <= 1000:
        line(p, LARGER, 'larger')
        now *= STEP
        is_there(p, (x, y, round(now)), 'it is larger by one step, and its middle has stayed')
        wide.append(rect(p)[2] - rect(p)[0])
    c.said(wide[-1] > min(wide), 'on the screen too', f'{wide}')
    print(f'    so wide was its window: {wide}', flush=True)
    t.answers(p, 'above its own size it goes on')
    line(p, FIT, 'fit to the wallpaper')
    is_there(p, (x, y, first), 'it is as at a first start again')
    closes(p)


def drags(p, dx, dy):
    """with the button held. A pixel of the picture can be gone when the mouse is there: then it is looked for again"""
    h = t.body(p)
    for _ in range(10):
        at = c.place(h, True)
        user.SetCursorPos(*at)
        time.sleep(0.15)
        if user.WindowFromPoint(w.POINT(*at)) == h:
            break
    user.mouse_event(2, 0, 0, 0, None)
    for k in range(1, 11):
        time.sleep(0.05)
        user.SetCursorPos(at[0] + dx * k // 10, at[1] + dy * k // 10)
    time.sleep(0.3)
    user.mouse_event(4, 0, 0, 0, None)


def place():
    p = t.picture('--ag', t.free_port())
    line(p, FIT, 'fit to the wallpaper')
    x, y, first = by_itself()
    is_there(p, (x, y, first), 'it has the place of a first start')
    t.key(0x1B)
    t.gone(p, 'JJTepsi')
    dx, dy = -150, 60
    drags(p, dx, dy)
    is_there(p, (x + dx, y + dy, first), 'it has gone with the mouse, and its place is kept')
    c.said(c.NETWORK not in c.windows(p.pid) and t.ROOM not in c.windows(p.pid), 'and that was no click: nothing has opened')
    line(p, SMALLER, 'smaller')
    size = round(first / STEP)
    is_there(p, (x + dx, y + dy, size), 'it is smaller, at its new place')
    time.sleep(1)
    before = rect(p)
    closes(p)
    p = t.picture('--ag', t.free_port())
    time.sleep(2)
    after = rect(p)
    c.said(near(kept(), (x + dx, y + dy, size)) and max(abs(a - b) for a, b in zip(before, after)) <= 4, 'a new start finds it there', f'{kept()}; {before}, now {after}')
    line(p, FIT, 'fit to the wallpaper')
    is_there(p, (x, y, first), 'it is back in the middle, with the size of a first start')
    closes(p)


def on_top():
    above = lambda p: bool(user.GetWindowLongPtrW(t.main_window(p), -20) & 8)  # noqa: E731  WS_EX_TOPMOST
    p = t.picture('--ag', t.free_port())
    c.said(not above(p), 'at first it lies below other windows')
    line(p, ON_TOP, 'always on top')
    t.step(p, 'it is above them', lambda: above(p) and user.GetWindowLongPtrW(user.GetDlgItem(t.icon(p), ON_TOP), -21) == 6)  # tray.h: 6 on, 5 off
    closes(p)
    p = t.picture('--ag', t.free_port())
    c.said(above(p), 'after a new start too')
    line(p, ON_TOP, 'always on top')
    t.step(p, 'and below them again', lambda: not above(p) and user.GetWindowLongPtrW(user.GetDlgItem(t.icon(p), ON_TOP), -21) == 5)
    closes(p)


def notepads():
    """{window: its title} of Notepad"""
    out, title = {}, ctypes.create_unicode_buffer(300)

    def one(h, _):
        pid = w.DWORD()
        user.GetWindowThreadProcessId(h, ctypes.byref(pid))
        if user.IsWindowVisible(h) and t.file_of(pid.value).lower() == 'notepad.exe':
            user.GetWindowTextW(h, title, 300)
            if title.value:
                out[h] = title.value
        return True
    user.EnumWindows(t.EACH(one), 0)
    return out


def shown_in(h):
    """what stands in the parts of a window, each up to 300 letters"""
    out = []
    user.EnumChildWindows(h, t.EACH(lambda d, _: out.append(t.text(d)) or True), 0)
    return out


def no_notepad(but=()):
    """closes each that was not there before: as a user does, and if it does not go, its program is ended. One that comes late is waited for. True: they went by themselves"""
    time.sleep(1)
    new = lambda: [h for h in notepads() if h not in but]  # noqa: E731
    for h in new():
        user.PostMessageW(h, 0x10, 0, 0)  # WM_CLOSE
    if t.wait(lambda: not new(), 15):
        return True
    for h in new():
        pid = w.DWORD()
        user.GetWindowThreadProcessId(h, ctypes.byref(pid))
        subprocess.run(['taskkill', '/f', '/pid', str(pid.value)], capture_output=True, timeout=30)
    t.wait(lambda: not new(), 10)
    return False


def opens_the_log(p, no, file, what):
    before = notepads()
    first = next(x for x in file.read_text(encoding='utf-8', errors='replace').splitlines() if x.strip())[:200]
    try:
        line(p, no, what)
        new = lambda: next((h for h, title in notepads().items() if h not in before and file.stem in title), None)  # noqa: E731
        h = t.step(p, f'Notepad opens {file.name}', new, 40)
        t.step(p, 'and shows what the program wrote', lambda: any(first in x for x in shown_in(h)), 20)
    finally:  # what comes after this in the same job has to find no foreign window in front
        c.said(no_notepad(before), 'Notepad closes without a question')
    t.answers(p, 'the picture goes on')


def state(p, what, parts):
    """the window by its line. The line about the block and the versions, as the program has put it together: with each of the parts, and it can be read"""
    line(p, STATE, 'the state of the network')
    s = t.window(p, c.NETWORK)
    found = []

    def looks():
        for _, b in t.memory(p, t.HEAP):
            for x in re.finditer(re.escape(parts[0].encode('utf-16-le')) + rb'(?:[^\0]\0|[^\0][\x01-\x20]){0,160}', b):
                words = x[0].decode('utf-16-le', 'replace')
                if all(y in words for y in parts):
                    found.append(words)
                    return True
        return time.sleep(0.5)
    t.step(p, what, looks, 40)
    print(f'    "{found[0]}"', flush=True)
    seen = []
    t.step(p, '  and it can be read on the screen', lambda: t.readable(found[0], seen) or time.sleep(0.5), 20)
    t.press(p, s, t.STATE_OK, 'ok')
    t.gone(p, c.NETWORK)


def with_a_node(rules, mine):
    folder, port = t.as_setup_makes_it('own', rules)
    t.setting('kapi', str(port))
    t.setting('baslattigim', str(folder))
    p = t.picture()
    node = t.Node.__new__(t.Node)  # the one that the picture starts
    node.folder, node.port = folder, port
    t.step(p, 'its own node runs', node.status, 90)
    t.step(p, 'the picture hears it', lambda: t.NET in '\n'.join(t.menu_once(p)), 60)
    t.trial('the log of the picture', opens_the_log, p, LOG, t.log, 'open the log')
    t.trial('the log of the node', opens_the_log, p, NODE_LOG, folder / 'dugum.txt', "open the node's log")
    node.mines(True, mine)
    assert t.wait(lambda: node.height() >= 12, 90), 'the node finds no blocks'
    node.mines(False)
    time.sleep(8)  # the picture asks it every few seconds
    height, version = node.height(), t.jjnet('--version')
    number, commit = re.match(r'jjnet (\S+)', version)[1], re.search(r'commit ([0-9a-f]{10})', version)
    print(f'    {version.strip()}; block {height}', flush=True)
    words = {'tr': ('Blok ', ', kayıt '), 'en': ('Block ', ', commit ')}[t.language]
    c.said(bool(commit), 'the program says its commit', version)
    state(p, 'it says the block of the node, and the version', [f'{words[0]}{height} ', f'jjnet {number}{words[1]}{commit[1] if commit else ""}'])
    line(p, t.ICON + 9, 'close')
    t.press(p, t.window(p, t.CLOSING), t.STOP_NODE, 'the node stops too')
    t.ended(p, 'it closes', 60)
    t.setting('baslattigim', None)
    t.setting('kapi', None)


def without_a_node():
    p = t.picture('--ag', t.free_port())
    time.sleep(3)
    line(p, STATE, 'the state of the network')
    s = t.window(p, c.NETWORK)
    t.says(p, 'it says that there is no node', {'tr': 'Düğüme ulaşılamıyor.', 'en': 'The node cannot be reached.'}[t.language])
    t.press(p, s, t.STATE_OK, 'ok')
    t.gone(p, c.NETWORK)
    closes(p)


def all_trials():
    threading.Thread(target=t.watch, daemon=True).start()
    t.language_of_the_program()
    t.close_all()
    words, aside = t.work / 'mine.txt', t.work / 'mine.json'
    words.write_text(t.jjnet(record={'parola': '', 'kalan': ['words'], 'sec': {}}))
    t.jjnet(record={'parola': t.PASSWORD, 'kalan': ['restore'], 'sec': {'file': str(words), 'keystore': str(aside), 'network': t.NET}})
    mine = t.jjnet(record={'parola': '', 'kalan': ['address', '0'], 'sec': {'keystore': str(aside)}}).strip()
    t.raw[mine] = json.loads(aside.read_text())['adresler'][0]
    rules = json.dumps(dict(network=t.NET, timedHeight=1, blockTime=1000, window=20, initialWork=256, scoreHeight=1, feeHeight=1, networkSigHeight=1, strictBlockHeight=1, transferHeight=1,
                            nameCommitHeight=1, swapHeight=1, blockLimitHeight=1, p2pEncryption='require'))
    for what, f, *more in (('smaller and larger', sizes), ('dragged, kept and put back', place), ('always on top', on_top), ('without a node', without_a_node), ('beside a node', with_a_node, rules, mine)):
        t.trial(what, f, *more)
        t.close_all()


if __name__ == '__main__':
    begun, at_first, t.tidy = time.time(), notepads(), tidy
    print("This shows: the icon's lines for size, place, always on top, the two logs and the state of the network do what they say. It does not show: the largest size, how the picture is drawn at\n"
          'another size, the wheel, the line for notices, the warnings of a node, a log that cannot be opened.', flush=True)
    try:
        t.trial('all', all_trials)
        t.trial('what was logged', t.nothing_swallowed)
    finally:
        t.tidy()
    print(f'all went well in {time.time() - begun:.0f} s' if not c.bad else f'{c.bad} did not')
    sys.exit(bool(c.bad))
