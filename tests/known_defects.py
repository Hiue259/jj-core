"""known_defects.py: runs the tests that are marked #[ignore], but for the sweeps, and compares those that fail with the list below. A test that fails and is not in the list
is red, and so is one of the list that does not fail any more, is gone, or could not run: then the list or the program is wrong.
"""
import re
import subprocess
import sys

# The old finality rule, which networks use until `finalityV2Height`. Not mended: finality v2 takes its place
KNOWN = {
    'finality_rules::double_vote_same_height_conflicting_lock_refused',
    'finality_rules::conflicting_lock_same_height_does_not_move_tip',
    'finality_rules::conflicting_lock_greater_height_refused',
}


def wrong(lines, code, known=KNOWN):
    """What is not as it should be, one sentence each"""
    program, open_, results, found = None, None, {}, []
    for x in lines:
        if m := re.match(r'\s+Running (?:unittests )?(\S+) \(', x):
            if open_:
                found.append(f'{open_} did not come to its end')
            program = open_ = re.split(r'[\\/]', m[1])[-1].removesuffix('.rs')
        elif re.match(r'\s+Doc-tests ', x):
            if open_:
                found.append(f'{open_} did not come to its end')
            program = open_ = 'doc'
        elif x.startswith('test result: '):
            open_ = None
        elif m := re.match(r'test (\S+)(?: - .*)? \.\.\. (ok|FAILED)', x):
            results[f'{program}::{m[1]}'] = m[2]
    if open_:
        found.append(f'{open_} did not come to its end')
    failed = {n for n, r in results.items() if r == 'FAILED'}
    found += [f'{n} fails, and is no known defect' for n in sorted(failed - known)]
    found += [f'{n} does not fail any more: take it out of the list, and its mark off' if n in results else f'{n} is in the list and did not run' for n in sorted(known - failed)]
    # cargo ends with 101 for a failed test, and also when something does not compile
    if code != (101 if failed else 0):
        found.append(f'cargo test ended with {code}, and {len(failed)} tests failed')
    return found


def own_trial():
    """The comparison itself, before it is relied on"""
    def run(*tests, end=True):
        return ['     Running tests/a.rs (target/release/deps/a-1)', 'running 2 tests', *tests, *(['test result: FAILED. 0 passed'] if end else [])]
    bad, good, other = 'test bad ... FAILED', 'test good ... ok', 'test other ... FAILED'
    for lines, code, right in [
        (run(bad, good), 101, True), (run(bad.replace(' ...', ' - should panic ...'), good), 101, True), (['   Running unittests src\\lib.rs (x)', good, 'test result: ok.', *run(bad)], 101, True),
        (run(bad, other), 101, False), (run('test bad ... ok'), 0, False), (run(good), 0, False), ([], 101, False),
        (run(bad, end=False), 101, False), (run(bad, end=False) + run(bad), 101, False), (run(bad), 1, False), (run(bad), 0, False),
        (run(bad) + ['     Running tests/b.rs (x)', bad, 'test result: FAILED.'], 101, False),
    ]:
        assert (not wrong(lines, code, {'a::bad'})) == right, (lines, code, wrong(lines, code, {'a::bad'}))


def main():
    own_trial()
    p = subprocess.Popen(['cargo', 'test', '--release', '--no-fail-fast', *sys.argv[1:], '--', '--ignored', '--skip', 'sweep'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = []
    for raw in p.stdout:
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        lines.append(raw.decode('utf-8', 'replace').rstrip())
    found = wrong(lines, p.wait())
    for x in found:
        print(f'::error::{x}')
    if not found:
        print(f'the {len(KNOWN)} known defects fail as before, and no other test does')
    return 1 if found else 0


if __name__ == '__main__':
    sys.exit(main())
