"""update_trials.py <jjnet.exe> <older jjnet.exe> --mouse --language tr|en: the older file is used, the new one is put in its place, and then the older one again, all on one JJ folder.

The older file is a build of commit 90189a2 (24.12.2026): the first version on main whose window a user could work with, and there is no published release to take instead. The unsigned draft
v0.2.0 is older still, has no window, and cannot be fetched without a secret.
What it proves, with the finished files and the mouse:
- the older file makes everything itself: the wallet from 24 words, the settings, the node and its chain, a name, a message, an offer, and a swap that is asked for and still open;
- the new file, opened by a double-click in its place, asks nothing, speaks the same language, and starts the same node, which goes on from the same block. The same password opens the
  same wallet: address, balance, name, message and open swap are the same. Then it pays, sends a message, buys a name and makes an offer;
- nothing in the folder has gone, the wallet and the keys are the same to the byte, and the files that grow begin with what the older file wrote;
- the older file goes on where the new one stopped, with all of that, and pays once more. Its node has the whole chain at its first answer: nothing is built or fetched again.
What it does not prove:
- any other older version, and a real network: the chain here is a throwaway one, the node has no peers and signs no finality votes. That node upgrades hold in a network is tried by
  tests/e2e/two-versions-test.mjs;
- what cannot hold by design: once a wallet has written in a session (`msg-send` with a permitted key; no window does that yet), the older file calls such a message "signature invalid" and
  does not show the ones sent from here (docs/UPGRADING.md);
- a file that is replaced while it runs, or in the middle of a purchase or of a swap with coins in a lock;
- drafts of messages: neither version keeps any on the disk.
Messages, and the open swap, go through the commands that the window itself uses: its room of messages is not the same in both versions. The other chain is nimiq_stand_in.py.
Like picture_trials.py, whose hands and eyes it uses, it runs only on a computer that GitHub lends for one job. Exit code 0: all of it went well.
"""
import configparser
import json
import pathlib
import shutil
import socket
import sys
import threading
import time

import nimiq_stand_in
import picture_trials as t  # it stops here on any other computer

c, JJ, OLDER = t.c, 100_000_000, '90189a2'
older_file = pathlib.Path([a for a in sys.argv[1:] if not a.startswith('--')][1]).resolve()
new_file = t.work / 'new.exe'
FIRST, SECOND = 'older-name', 'newer-name'
REAL = 'rpc.testnet.nimiqwatch.com'  # whom the window asks about the open swap: it is a finished file and cannot be told another
KEYSTORE = t.home / 'cuzdanlar' / f'{t.NET}.json'


class Own(t.Node):
    """the node that the picture starts itself, in the folder that the setup made"""
    def __init__(self, folder, port):
        self.folder, self.port = folder, port

    def rests(self):
        """it mines no more, and the block it was at is in: (height, hash)"""
        self.mines(False)
        time.sleep(3)
        s = self.status()
        return s['yukseklik'], s['tepe']


def double_click():
    """a console of its own and nothing on its command line: that is how the program knows a double-click (src/own_console.rs)"""
    before = c.IDLE
    c.IDLE |= 0x10  # CREATE_NEW_CONSOLE
    try:
        return t.picture(line=[str(t.exe)])
    finally:
        c.IDLE = before


def put(file):
    """as a user updates: the file is replaced, its place and its name stay. The log of the one before is laid aside: what the older file logs is not asked about"""
    if t.log.exists():
        t.log.replace(t.work / f'picture-{put.n}.txt')
        put.n += 1
    shutil.copy(file, t.exe)


put.n = 1


def files():
    """everything that the program keeps for its user: the JJ folder, and its list of folders"""
    return {f'{d.name}/{f.relative_to(d).as_posix()}': f.read_bytes() for d in (t.home, t.work / 'state') for f in d.rglob('*') if f.is_file()}


def settings():
    x = configparser.ConfigParser(interpolation=None)
    raw = t.ini.read_bytes()
    x.read_string(raw.decode('utf-16' if raw[:2] == b'\xff\xfe' else 'utf-8-sig'))
    return {(s, k): v for s in x.sections() for k, v in x[s].items()}


class Update:
    def __init__(self, node, coin, words, mine, other, miner):
        self.node, self.coin, self.words, self.mine, self.other, self.miner = node, coin, words, mine, other, miner

    def wallet(self, *command):
        """one of the commands that the window uses, by the file that is in place now"""
        takes = {'swaps': ('nimiq',), 'swap-ask': ('nimiq',)}.get(command[0], ())
        o = {'keystore': str(KEYSTORE), 'node': f'http://127.0.0.1:{self.node.port}', 'nimiq': self.coin.url}
        return t.jjnet(record={'parola': t.PASSWORD, 'kalan': list(command), 'sec': {k: v for k, v in o.items() if k != 'nimiq' or k in takes}})

    def seen(self):
        """what the wallet says, for a chain that rests"""
        return {'address': self.wallet('address', '0').strip(), 'JJ': self.node.has(self.mine), 'names': sorted(x.split()[0] for x in self.wallet('names').splitlines() if '.jj ' in x),
                'balance': self.wallet('balance').splitlines()[0], 'swap': [x.partition('  ')[2] for x in self.wallet('swaps').splitlines() if 'NIM-test' in x]}

    def messages(self):
        text = self.wallet('msg-read')
        c.said('invalid' not in text.lower(), 'no message is called invalid', text[-600:])
        return [x for x in ('by the older file', 'by the new file') if x in text]

    def opens(self, which, height, tip):
        """a double-click; its node goes on from this block, and nothing is asked"""
        p = double_click()
        first = t.step(p, 'its own node runs', self.node.status, 90)
        # its very first answer. It has no peer and mines nothing, so a chain that had to be built or fetched again would not be there
        c.said((first['yukseklik'], first['tepe'], first.get('mining')) == (height, tip, False), 'at the first look its node has the whole chain, to the same block', f'{height} {tip}; {first}')
        time.sleep(16)  # it reads the list of its nodes every twelve seconds: a question about the folder would have come by then
        there = [x for x in c.windows(p.pid) if x != c.main and (x.startswith('JJ') or x == t.DIALOG)]
        c.said(not there, f'the {which} file asks nothing', f'{there}: {t.inside(p)}')
        c.said(self.node.height() == height, 'and nothing has come to it since', f'{self.node.status()}')
        t.step(p, 'it hears the network', lambda: t.NET in '\n'.join(t.menu_once(p)), 60)
        return p

    def closes(self, p):
        """a notice about a message lies where the line "close" is, and this trial is not about notices"""
        c.until(p, t.notices_there, 12)
        t.clear_the_screen()
        t.press(p, t.icon(p), t.ICON + 9, 'close')
        t.press(p, t.window(p, t.CLOSING), t.STOP_NODE, 'the node stops too')
        t.ended(p, 'it closes, and its node with it', 60)
        c.said(not self.node.status(), 'and the node has stopped')

    def pays(self, p, amount, units):
        """a payment in the amber room, by the same password"""
        had = self.node.has(self.other)
        self.node.mines(True, self.miner)
        o = t.room(p, 0)
        t.fill(p, o, t.FIELD, self.other, 'recipient')
        t.fill(p, o, t.FIELD + 1, amount, 'amount')
        t.fill(p, o, t.PASS, t.PASSWORD, 'password')
        t.press(p, o, t.MAIN, 'send')
        t.agree(p, o, amount)
        t.by_block(p, self.node, f'{amount} JJ are at the recipient', lambda: self.node.has(self.other) == had + units)
        t.leave(p, o)

    def buys(self, p, name):
        self.node.mines(True, self.miner)
        o = t.room(p, 3)
        t.buy(p, o, name)
        t.by_block(p, self.node, f'{name} is ours', lambda: t.owner(self.node, name) == t.raw[self.mine], 60, 180)
        t.step(p, 'and the program that bought it ended well', lambda: t.purchases(0) == 1, 60)
        t.leave(p, o)

    def looks(self, p):
        """in the window of the icon: the language, and what is on"""
        i = t.icon(p)
        out = t.text(t.user.GetDlgItem(i, t.ICON + 13)), [t.user.GetWindowLongPtrW(t.user.GetDlgItem(i, t.ICON + n), -21) for n in (2, 7)]
        t.user.PostMessageW(i, 0x10, 0, 0)
        t.gone(p, 'JJTepsi')
        return out

    # ---- the three parts
    def older(self):
        t.language_of_the_program()
        p = double_click()
        t.step(p, 'its own node runs', self.node.status, 90)
        time.sleep(16)
        o = t.room(p, 0)
        t.press(p, o, t.MAIN, 'make a wallet')
        k = t.window(p, t.WALLET_WINDOW)
        t.press(p, k, t.WALLET['choose'], 'I have 24 words')
        time.sleep(0.5)
        t.press(p, k, t.WALLET['choose'], 'choose a file')
        t.dialog(p)
        time.sleep(1.5)
        t.write(f'{self.words}\n')
        t.gone(p, t.DIALOG)
        t.fill(p, k, t.WALLET['p1'], t.PASSWORD, 'the password')
        t.fill(p, k, t.WALLET['p2'], t.PASSWORD, 'the password again')
        t.press(p, k, t.WALLET['main'], 'make the wallet')
        t.step(p, 'the wallet is made', KEYSTORE.exists, 60)
        t.press_until(p, k, t.WALLET['main'], 'done', lambda: t.WALLET_WINDOW not in c.windows(p.pid))
        t.leave(p, o)
        self.node.mines(True, self.mine)
        t.by_block(p, self.node, 'the wallet has 20 JJ', lambda: self.node.has(self.mine) >= 20 * JJ)
        self.buys(p, FIRST)
        i = t.icon(p)
        t.press(p, i, t.ICON + 7, 'swaying')  # a setting that is not as it is at first
        self.kept = self.looks(p)
        self.wallet('mailbox-open')
        self.wallet('msg-send', self.mine, 'by the older file')
        self.wallet('offer-post', 'sell', '2', 'NIM-test', '10')
        self.wallet('swap-ask', '1', 'NIM-test', '5')
        self.rest, self.had = self.node.rests(), self.seen()
        c.said(self.had['address'] == self.mine and self.had['names'] == [f'{FIRST}.jj'] and len(self.had['swap']) == 1 and self.messages() == ['by the older file'], 'the older file has it all', f'{self.had}')
        self.closes(p)
        self.before, self.set_ = files(), settings()
        wanted = (f'JJ/cuzdanlar/{t.NET}.json', 'JJ/cuzdanlar/takas/my-offers', 'JJ/yasayan-resim.ini', 'JJ/own/zincir.jsonl', 'JJ/own/kimlik.json', 'state/JJ/folders.json')
        c.said(all(x in self.before for x in wanted), 'and has left its files', f'{sorted(self.before)}')

    def new(self):
        put(new_file)
        p = self.opens('new', *self.rest)
        c.said(self.looks(p) == self.kept, 'its language and what was switched on are as they were', f'{self.kept} {self.looks(p)}')
        now = self.seen()
        c.said(now == self.had, 'the same password: the same address, balance, name and open swap', f'{self.had} {now}')
        c.said(self.messages() == ['by the older file'], 'and the message is there')
        o = t.room(p, 0)
        t.tab(p, o, 1, 'balance')
        t.main_button(p, o, 'balance')
        t.list_has_lines(p, o, 'the balance has lines')
        t.copies(p, o, 'a click on the first account copies the address of before', [20], self.mine)
        t.leave(p, o)
        o = t.room(p, 3)
        t.list_has_lines(p, o, 'the room of names has lines')
        t.says(p, 'the name of before', f'{FIRST}.jj')
        t.leave(p, o)
        # up to here it was only opened and looked at
        self.unharmed('after a look', files())
        self.pays(p, *{'tr': ('1,5', 150_000_000), 'en': ('1.5', 150_000_000)}[t.language])
        self.buys(p, SECOND)
        self.wallet('msg-send', self.mine, 'by the new file')
        self.wallet('offer-cancel')
        self.wallet('offer-post', 'sell', '3', 'NIM-test', '10')
        self.rest, self.had = self.node.rests(), self.seen()
        c.said(self.had['names'] == sorted([f'{FIRST}.jj', f'{SECOND}.jj']) and self.messages() == ['by the older file', 'by the new file'], 'the new file has added to it', f'{self.had}')
        self.closes(p)
        self.left = files()
        self.unharmed('after it was used', self.left)
        t.trial('what the new file logged', t.nothing_swallowed)

    def unharmed(self, when, now):
        before = self.before
        c.said(not (gone := sorted(set(before) - set(now))), f'{when} no file has gone', f'{gone}')
        same = [x for x in before if x == f'JJ/cuzdanlar/{t.NET}.json' or x.startswith('JJ/cuzdanlar/takas/') and x.endswith('.json') or x in ('JJ/own/rules.json', 'JJ/own/kimlik.json', 'JJ/own/noise-key.json')]
        c.said(not (other := [x for x in same if now.get(x) != before[x]]), f'{when} the wallet, the open swap, the rules and the keys are the same to the byte', f'{other}')
        grows = [x for x in before if x.startswith('JJ/own/') and x.endswith('.jsonl')]
        c.said(not (other := [x for x in grows if not now.get(x, b'').startswith(before[x])]), f'{when} the chain and the mailboxes begin with what was there', f'{other}')
        now_set = settings()
        c.said(not (other := {k: (v, now_set.get(k)) for k, v in self.set_.items() if now_set.get(k) != v}), f'{when} every setting is as it was', f'{other}')
        print(f'    {when}: new files {sorted(set(now) - set(before))}; changed {sorted(x for x in before if now.get(x) != before[x])}', flush=True)  # names alone: keys are among them

    def back(self):
        """nobody who goes back has lost anything"""
        put(older_file)
        p = self.opens('older', *self.rest)
        c.said(self.looks(p) == self.kept, 'its language and what was switched on are as they were', f'{self.kept}')
        now = self.seen()
        c.said(now == self.had, 'the older file sees the same address, balance, names and open swap', f'{self.had} {now}')
        c.said(self.messages() == ['by the older file', 'by the new file'], 'and both messages')
        self.pays(p, *{'tr': ('2,5', 250_000_000), 'en': ('2.5', 250_000_000)}[t.language])
        self.wallet('offer-cancel')
        self.closes(p)
        chain, now = 'JJ/own/zincir.jsonl', files()
        c.said(len(now[chain]) > len(self.left[chain]) and now[chain].startswith(self.left[chain]), 'its chain file is the one the new file left, with blocks added at the end')


def all_trials():
    threading.Thread(target=t.watch, daemon=True).start()
    found = {x[4][0] for x in socket.getaddrinfo(REAL, 443)}
    if not c.said(found <= {'127.0.0.1', '::1'}, 'the real node of the other chain cannot be reached from here', f'{REAL} is {found}'):
        raise t.Red
    shutil.copy(t.exe, new_file)
    said = t.jjnet('--version').strip()
    put(older_file)
    was = t.jjnet('--version').strip()
    print(f'    the older file: {was}\n    the new file: {said}', flush=True)
    if not c.said(OLDER in was and was != said, f'the older file is the build of {OLDER}, and the other one is not', f'{was} | {said}'):
        raise t.Red
    nimiq_stand_in.check()

    def somebody(who):
        words, aside = t.work / f'{who}.txt', t.work / f'{who}.json'
        words.write_text(t.jjnet(record={'parola': '', 'kalan': ['words'], 'sec': {}}))
        t.jjnet(record={'parola': t.PASSWORD, 'kalan': ['restore'], 'sec': {'file': str(words), 'keystore': str(aside), 'network': t.NET}})
        address = t.jjnet(record={'parola': '', 'kalan': ['address', '0'], 'sec': {'keystore': str(aside)}}).strip()
        t.raw[address] = json.loads(aside.read_text())['adresler'][0]
        return words, address
    (words, mine), (_, other), (_, miner) = somebody('mine'), somebody('other'), somebody('miner')
    t.home.mkdir(exist_ok=True)
    rules = dict(network=t.NET, timedHeight=1, blockTime=1000, window=20, initialWork=256, scoreHeight=1, feeHeight=1, networkSigHeight=1, strictBlockHeight=1, transferHeight=1, nameCommitHeight=1,
                 swapHeight=1, blockLimitHeight=1, p2pEncryption='require')
    node = Own(*t.as_setup_makes_it('own', json.dumps(rules)))
    coin = nimiq_stand_in.Chain({})
    update = Update(node, coin, words, mine, other, miner)
    try:
        for what, f in (('the older file makes it all', update.older), ('the new file in its place', update.new), ('the older file again', update.back)):
            went = t.trial(what, f)
            t.close_all()
            if not went:  # each part goes on from what the one before left
                break
        c.said(not coin.odd, 'the stand-in understood everything it was asked', f'{coin.odd[:5]}')
    finally:
        coin.stop()
        if c.bad:
            for x in t.work.glob('picture-*.txt'):
                shutil.copy(x, t.shots())


if __name__ == '__main__':
    begun = time.time()
    print(f'This shows: a folder made by the older file (a build of {OLDER}; there is no published release) goes on under the new one, and under the older one again. It does not show:\n'
          '- any other older version, or a node with peers or with finality votes;\n'
          '- messages written in a session: the older file calls them invalid, by design (docs/UPGRADING.md);\n'
          '- an update in the middle of a purchase or of a swap with coins in a lock;\n'
          '- drafts of messages: neither version keeps any on the disk.', flush=True)
    try:
        t.trial('all', all_trials)
    finally:
        t.tidy()
    print(f'all went well in {time.time() - begun:.0f} s' if not c.bad else f'{c.bad} did not')
    sys.exit(bool(c.bad))
