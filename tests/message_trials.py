"""message_trials.py <jjnet.exe> --mouse --language tr|en: the room of messages as its user has it, with a real wallet, a real node and somebody else who writes.

picture_trials.py reads a message, opens a person, keeps a draft and sends one. Here is the rest. What it proves, with the finished file and the mouse:
- a conversation longer than its place opens at the newest text; the wheel goes to the oldest one and back, and nothing is missing or twice on the way;
- "Reply" puts the keyboard into the text, and what is typed goes to that person;
- the box for the account: a text that was begun with one account waits there and is not sent from another; the other account reads its own box, writes, and is a person of its own;
- a message that cannot go out (the recipient has no mailbox; the node does not answer) says so, stays where it was written, and is sent once when it is sent again;
- the messages stay open without the password: a room that is entered again shows them, a new one comes by itself, and whoever reads an older part stays there and is told;
- they end when their process ends, when the user leaves the computer, and with the picture: nothing that was read stands there any more, a text that was not sent does;
- what was not sent goes with the room; closed with "Close now", no text is in the memory of the program or in a file beside the wallet, and nothing stands in the form of the next one;
- mail: "Back to the list", "Reply" to whoever wrote, and the answer arrives.
What it does not prove: a message whose signature does not hold, a text that is too long, more messages than are read at once (picture/self_test.h has these with made-up readings); messages that are
older than a day; that the messages end by themselves after 15 minutes without use and after an hour (it would take that long). That the user leaves the computer is only said to the program, as Windows
says it: a locked computer has no mouse for the rest of the trial.
Like picture_trials.py, whose hands and eyes it uses, it runs only on a computer that GitHub lends for one job. Exit code 0: all of it went well.
"""
import json
import sys
import threading
import time

import picture_trials as t  # it stops here on any other computer

c, ACCOUNT, MANY = t.c, 211, 14  # jobs.h: O_HESAP
KEYSTORE = t.home / 'cuzdanlar' / f'{t.NET}.json'
SAYS = {'tr': {'oldest': 'En eskisi bu', 'waits': 'Göndermediğin bir yazı bekliyor: ana hesap.', 'below': 'Aşağıda yeni mesaj var',
               'ended': 'Cüzdan programı beklenmedik biçimde kapandı.', 'left': 'Bilgisayardan ayrıldın.', 'no mailbox': 'Alıcının henüz posta kutusu yok.'},
        'en': {'oldest': 'This is the oldest', 'waits': 'A text you have not sent waits: main account.', 'below': 'New message below',
               'ended': 'The wallet program ended unexpectedly.', 'left': 'You left the computer.', 'no mailbox': 'The recipient has no mailbox yet.'}}[t.language]


def field(o, n):
    return t.text(t.user.GetDlgItem(o, t.FIELD + n))


def stands(p, what):
    """a sentence of the program: only the screen shows that it is there, since the program holds all of its sentences in its memory"""
    seen = []
    t.step(p, f'it can be read: {what}', lambda: t.readable(what, seen) or time.sleep(0.5), 40)


def wheel(o, notches):
    """over the texts. Up is away from oneself"""
    t.line_of_the_list(o, 200, 400)  # the mouse stands there; a click on a text only copies it
    for _ in range(abs(notches)):
        t.user.mouse_event(0x800, 0, 0, 120 if notches > 0 else -120, 0)
        time.sleep(0.05)
    time.sleep(0.5)


def newest(o, right=40):
    """the lowest text of one side of the open conversation, or nothing: found from below, so without going over all of them"""
    for down in range(t.talk_end(o) - 10, 88, -20):
        t.empty_clipboard()
        t.line_of_the_list(o, down, right)
        if t.wait(t.clipboard, 0.2):
            return t.clipboard()
    return ''


def main_window(p):
    """also while a room is open: then it is hidden"""
    h, pid = None, t.w.DWORD()
    while h := t.user.FindWindowExW(None, h, c.main, None):
        t.user.GetWindowThreadProcessId(h, t.ctypes.byref(pid))
        if pid.value == p.pid:
            return h


def reply(o):
    t.line_of_the_list(o, t.talk_end(o) + 26, 250)


def command(keystore, node, *words, **options):
    return t.jjnet(record={'parola': t.PASSWORD, 'kalan': list(words), 'sec': {'keystore': str(keystore), 'node': f'http://127.0.0.1:{node.port}', **options}})


def account(p, o, n):
    t.fill(p, o, ACCOUNT, str(n), 'account')


def send(p, o):
    t.password(p, o)
    t.press(p, o, t.MAIN, 'send')


def times(node, sender, what):
    """how often the other one has it"""
    return command(sender, node, 'msg-read').count(what)


def read(p, o):
    """with the password, if it is asked for. After that the messages open behind the room, and its field goes: nothing is typed before"""
    t.read_box(p, o)
    t.stays_open(p, o)


def closed(p, o):
    t.step(p, 'the messages are closed: the password is asked for', lambda: t.user.IsWindowVisible(t.user.GetDlgItem(o, t.PASS)), 60)
    t.step(p, 'and their process is gone', lambda: not t.room_processes(), 30)


def opened(p):
    """the room, its box read"""
    o = t.room(p, 1)
    read(p, o)
    t.list_has_lines(p, o, 'something stands in the inbox')
    return o


# ---- the parts
def long_one(p, node, mine, sender, who):
    texts = [f'number {n:02} of {MANY}' for n in range(1, MANY + 1)]
    for x in texts:
        t.from_outside(sender, node, mine, x)
    o = opened(p)
    t.opened_talk(p, o, who, texts[-1])
    at_first = t.texts_of(p, o, 40)
    c.said(at_first == texts[-len(at_first):] and 2 < len(at_first) < MANY, 'it opens at the newest one, and not all of them have a place', f'{at_first}')
    seen, before = list(at_first), None
    while seen[0] != texts[0] and seen != before:
        before = list(seen)
        wheel(o, 5)
        now = t.texts_of(p, o, 40)
        if not c.said(now and now[-1] in seen and now == texts[texts.index(now[0]):][:len(now)], 'a little further up, in their order and without a gap', f'{now} after {seen}'):
            raise t.Red
        seen = now + seen[seen.index(now[-1]) + 1:]
    c.said(seen == texts, 'the wheel has gone past all of them, up to the oldest', f'{seen}')
    wheel(o, 10)
    stands(p, SAYS['oldest'])
    wheel(o, -3 * MANY)
    c.said(t.texts_of(p, o, 40) == at_first, 'and back at the newest one', f'{at_first}')
    t.leave(p, o)


def answered(p, node, mine, sender, who):
    t.from_outside(sender, node, mine, 'a question')
    o = opened(p)
    t.opened_talk(p, o, who, 'a question')
    t.press(p, o, ACCOUNT, 'the field of the account')  # the keyboard is there now
    reply(o)
    time.sleep(0.5)
    t.write('an answer')
    t.step(p, '"Reply": what is typed stands in the text', lambda: field(o, 1) == 'an answer')
    c.said(field(o, 0) == who, 'and it is for whoever has asked', field(o, 0))
    command(sender, node, 'msg-read')  # the network knows the mailbox of the other one
    send(p, o)
    t.step(p, 'it has gone', lambda: not field(o, 1), 90)
    c.said(times(node, sender, 'an answer') == 1, 'the other one has it, once')
    c.said((x := newest(o, 560)) == 'an answer', 'and it stands in the conversation, as the newest one on the own side', x)
    t.leave(p, o)


def accounts(p, node, mine, sender, who):
    second = t.jjnet(record={'parola': '', 'kalan': ['address', '1'], 'sec': {'keystore': str(KEYSTORE)}}).strip()
    c.said(second.startswith('jj1') and second != mine, 'the wallet has a second address', second)
    o = opened(p)
    t.line_of_the_list(o, 22)
    t.step(p, 'the conversation is open', lambda: field(o, 0) == who)
    t.fill(p, o, t.FIELD + 1, 'begun with the first', 'a text of the first account')
    account(p, o, 1)
    t.step(p, 'with the other account the form is empty: the text is not sent from there', lambda: not field(o, 0) and not field(o, 1))
    stands(p, SAYS['waits'])
    closed(p, o)  # they were open for the first account
    read(p, o)
    t.tab(p, o, 0, 'write')
    t.fill(p, o, t.FIELD, mine, 'recipient')
    t.fill(p, o, t.FIELD + 1, 'from the second', 'a text of the second account')
    send(p, o)
    t.step(p, 'the second account has written: its conversation is open, with an empty form', lambda: field(o, 0) == mine and not field(o, 1), 90)
    c.said('begun with the first' not in command(sender, node, 'msg-read'), 'what waits has not gone out')
    account(p, o, 0)
    closed(p, o)
    t.step(p, 'with the first account again nothing of the second stands in the form', lambda: field(o, 0) in ('', who) and field(o, 1) in ('', 'begun with the first'))
    if not field(o, 0):
        t.line_of_the_list(o, 22)  # nothing is read of this account now: the only row is the one with the text that waits
    t.step(p, 'and the text of the first is where it was written', lambda: field(o, 0) == who and field(o, 1) == 'begun with the first')
    read(p, o)
    c.said(field(o, 0) == who and field(o, 1) == 'begun with the first', 'reading leaves it there', f'{field(o, 0)} {field(o, 1)}')
    t.back_to_list(p, o)
    t.opened_talk(p, o, second, 'from the second')
    t.leave(p, o)


def refused(p, node, mine, sender, nobody):
    o = opened(p)
    t.own_form(p, o)
    t.fill(p, o, t.FIELD, nobody, 'recipient')
    t.fill(p, o, t.FIELD + 1, 'to nobody', 'text')
    send(p, o)
    stands(p, SAYS['no mailbox'])
    c.said((field(o, 0), field(o, 1)) == (nobody, 'to nobody'), 'recipient and text still stand there', f'{field(o, 0)} {field(o, 1)}')
    t.leave(p, o)


def without_an_answer(p, node, mine, sender, who):
    """the node stops, and is there again"""
    o = opened(p)
    t.line_of_the_list(o, 22)
    t.step(p, 'a conversation is open', lambda: field(o, 0).startswith('jj1'))
    whom = field(o, 0)
    if whom != who:
        t.back_to_list(p, o)
        t.line_of_the_list(o, 126)
        t.step(p, 'the one of the other person', lambda: field(o, 0) == who)
    t.fill(p, o, t.FIELD + 1, 'while it was away', 'text')
    node.stop()
    try:
        refusals = lambda: t.written().count('msg-send')  # noqa: E731  (the log has a line for each that failed)
        before = refusals()
        send(p, o)
        t.step(p, 'the node does not answer, and the sending has failed', lambda: refusals() > before, 120)
        t.control(p, o, t.MAIN, 'the button')
        c.said((field(o, 0), field(o, 1)) == (who, 'while it was away'), 'recipient and text still stand there', f'{field(o, 0)} {field(o, 1)}')
        print('    it says:', t.inside(p), flush=True)
    finally:  # the parts after this one need it
        again = t.Node(node.folder, node.port)
        node.p, node.out = again.p, again.out
    c.said(times(node, sender, 'while it was away') == 0, 'nothing has gone out')
    t.still_open(p, o, 'the node was away, and that is no reason to close them')
    send(p, o)
    t.step(p, 'sent again, it has gone', lambda: not field(o, 1), 90)
    c.said(times(node, sender, 'while it was away') == 1, 'and the other one has it once')
    t.leave(p, o)


def nothing_stays(p, node, mine, sender, who):
    """README.md: the texts are in the memory until the messages are closed, also when the room is left. On the disk is only which envelopes were read"""
    came, sent, left = 'came in 7391 blue', 'went out 7392 green', 'was left 7393 violet'
    t.from_outside(sender, node, mine, came)
    o = opened(p)
    t.opened_talk(p, o, who, came)
    t.fill(p, o, t.FIELD + 1, sent, 'text')
    send(p, o)
    t.step(p, 'it has gone', lambda: not field(o, 1), 90)
    t.fill(p, o, t.FIELD + 1, left, 'a text that is not sent')

    def held():
        return sorted({x for kind in (t.HEAP, t.VARIABLES) for _, b in t.memory(p, kind) for x in (came, sent, left) if x.encode('utf-16-le') in b or x.encode() in b})
    c.said(held() == sorted((came, sent, left)), 'as long as the room is open its texts are found in the memory: they can be found', f'{held()}')
    t.leave(p, o)
    t.wait(lambda: held() == sorted((came, sent)), 20)
    c.said((x := held()) == sorted((came, sent)), 'the room gone and the messages still open, the text that was not sent is gone, and only that', f'{x}')
    o = t.room(p, 1)
    t.list_has_lines(p, o, 'the messages stand there again')
    t.line_of_the_list(o, -24, 580)  # "Close now"
    closed(p, o)
    t.wait(lambda: not held(), 20)
    c.said(not (x := held()), 'closed, none is there any more, with the room still there', f'{x}')
    t.leave(p, o)
    files = [f for d in (t.home, t.exe.parent, t.work / 'state') if d.exists() for f in d.rglob('*') if f.is_file() and f.name != 'jjnet.exe']
    c.said(not (x := [f.name for f in files if any(y.encode(k) in f.read_bytes() for y in (came, sent, left) for k in ('utf-8', 'utf-16-le'))]), f'and none in the {len(files)} files of the program', f'{x}')
    o = t.room(p, 1)
    t.tab(p, o, 0, 'write')
    c.said(not field(o, 0) and not field(o, 1), 'the next time the form is empty', f'{field(o, 0)} {field(o, 1)}')
    t.leave(p, o)


def mail(p, node, mine, sender, who):
    o = t.room(p, 2)
    t.read_box(p, o)  # the network knows the mailbox from here on
    t.leave(p, o)
    for n in (1, 2):
        command(sender, node, 'mail-send', mine, f'subject {n}', f'letter {n}')
    o = t.room(p, 2)
    t.read_box(p, o)
    t.list_has_lines(p, o, 'something stands in the inbox')
    t.opened_letter(p, o, 'letter 2')
    t.line_of_the_list(o, t.talk_end(o) + 26)
    t.step(p, '"Back to the list": the lines stand there again', lambda: t.lines_there(o))
    t.opened_letter(p, o, 'letter 2')
    reply(o)
    t.step(p, '"Reply": the form is for whoever has written', lambda: field(o, 0) == who)
    t.tab.at = 0
    print(f'    the subject of the answer: "{field(o, 1)}"', flush=True)
    c.said('subject 2' in field(o, 1), 'with the subject of the letter', field(o, 1))
    t.fill(p, o, t.FIELD + 2, 'an answer by mail', 'text')
    command(sender, node, 'mail-read')
    send(p, o)
    c.said(bool(c.until(p, lambda: 'an answer by mail' in command(sender, node, 'mail-read') or time.sleep(1), 90)), 'the other one has the answer')
    t.leave(p, o)


def without_the_password(p, node, mine, sender, who):
    """picture/talk.h: what stays open, and how it ends"""
    by_itself, further_down, draft = 'came by itself', 'came below', 'waits through every end'
    t.leave(p, opened(p))
    o = t.room(p, 1)
    t.list_has_lines(p, o, 'entered again, the messages stand there, and nothing was pressed')
    t.still_open(p, o, 'the room was left')
    t.line_of_the_list(o, 22)
    t.step(p, 'the conversation is open', lambda: field(o, 0) == who)
    t.from_outside(sender, node, mine, by_itself)
    t.step(p, 'a new message comes into the open conversation by itself', lambda: newest(o) == by_itself, 90)
    wheel(o, 5)
    older = newest(o)
    c.said(older and older != by_itself, 'an older part is read', older)
    t.from_outside(sender, node, mine, further_down)
    stands(p, SAYS['below'])
    c.said((now := newest(o)) == older, 'and it has stayed where it was', f'{now}, before: {older}')
    wheel(o, -20)
    c.said((now := newest(o)) == further_down, 'the wheel leads to the new one', now)
    t.fill(p, o, t.FIELD + 1, draft, 'a text that is not sent')

    def nothing_but_the_draft():
        c.said((field(o, 0), field(o, 1)) == (who, draft), 'the text that was not sent still stands there, with its person', f'{field(o, 0)} {field(o, 1)}')
        c.said(not (x := newest(o)), 'and nothing that was read', x)
    for x in t.room_processes():
        t.subprocess.run(['taskkill', '/f', '/pid', str(x)], capture_output=True, creationflags=t.NO_WINDOW)
    closed(p, o)
    stands(p, SAYS['ended'])
    nothing_but_the_draft()
    read(p, o)
    c.said((now := newest(o)) == further_down, 'read again, the texts are there', now)
    c.said(t.user.PostMessageW(main_window(p), 0x2B1, 7, 0), 'the picture hears that the computer was locked')  # WM_WTSSESSION_CHANGE, WTS_SESSION_LOCK
    closed(p, o)
    stands(p, SAYS['left'])
    nothing_but_the_draft()
    read(p, o)
    c.said(t.room_processes(), 'they are open once more')
    p.stop()
    c.said(t.wait(lambda: not t.room_processes(), 20), 'the picture is ended at once, and the process that held them open ends with it')


def all_trials():
    threading.Thread(target=t.watch, args=(18,), daemon=True).start()  # its job has 23
    t.language_of_the_program()
    t.close_all()

    def somebody(who, keystore=None):
        words, aside = t.work / f'{who}.txt', keystore or t.work / f'{who}.json'
        words.write_text(t.jjnet(record={'parola': '', 'kalan': ['words'], 'sec': {}}))
        aside.parent.mkdir(parents=True, exist_ok=True)
        t.jjnet(record={'parola': t.PASSWORD, 'kalan': ['restore'], 'sec': {'file': str(words), 'keystore': str(aside), 'network': t.NET}})
        address = t.address_of(aside)
        t.raw[address] = json.loads(aside.read_text())['adresler'][0]
        return aside, address
    (_, mine), (sender, who), (_, nobody) = somebody('mine', KEYSTORE), somebody('sender'), somebody('nobody')
    folder, port = t.work / 'node', t.free_port()
    folder.mkdir()
    (folder / 'rules.json').write_text(json.dumps(dict(network=t.NET, timedHeight=1, blockTime=1000, window=20, initialWork=256, scoreHeight=1, feeHeight=1, networkSigHeight=1, strictBlockHeight=1,
                                                       transferHeight=1, nameCommitHeight=1, swapHeight=1, blockLimitHeight=1, p2pEncryption='require')))
    node = t.Node(folder, port)
    t.setting('kapi', str(port))
    parts = [('a long conversation', long_one, sender, who), ('"Reply"', answered, sender, who), ('two accounts', accounts, sender, who), ('somebody without a mailbox', refused, sender, nobody),
             ('the node does not answer', without_an_answer, sender, who), ('nothing stays', nothing_stays, sender, who), ('mail', mail, sender, who),
             ('without the password', without_the_password, sender, who)]  # the last one: it ends the picture
    p = None
    for what, f, *more in parts:
        if not p or p.ended() is not None or t.ROOM in c.windows(p.pid):
            t.close_all()
            p = t.picture('--ag', port)
            t.step(p, 'it hears the network', lambda: t.NET in '\n'.join(t.menu_once(p)), 60)
            if what == parts[0][0]:
                o = t.room(p, 1)
                read(p, o)  # the network knows the mailbox from here on
                t.leave(p, o)
        t.clear_the_screen()  # a notice about a message can lie over what is to be clicked, and this trial is not about notices
        t.trial(what, f, p, node, mine, *more)
    t.close_all()


if __name__ == '__main__':
    begun = time.time()
    print('This shows: the room of messages with a long conversation, "Reply", two accounts, messages that do not go out, messages that stay open without the password, and what is left when\n'
          'they are closed; and "Reply" in mail. It does not show: a\n'
          'signature that does not hold, a text that is too long, more messages than are read at once, messages older than a day, or the end after 15 minutes\n'
          'without use and after an hour.', flush=True)
    try:
        t.trial('all', all_trials)
        t.trial('what was logged', t.nothing_swallowed)
    finally:
        t.tidy()
    print(f'all went well in {time.time() - begun:.0f} s' if not c.bad else f'{c.bad} did not')
    sys.exit(bool(c.bad))
