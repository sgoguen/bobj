#!/usr/bin/env python3
"""Record what the original Java version answers to the lessons.

    oracle.py [NAME ...]        writes tests/expected/NAME.json

Every item of a lesson (a module, a view, a command) becomes a file of its
own, with empty lines in front so that line numbers stay the same, and one
Java session reads them in turn. So an error ends only the item that has it.
Needs ../target/bobj-0.9.jar and a built ../lean/.lake/build/bin/webtest,
which only tells where the items begin and end.
"""
import json, os, re, select, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
JAR = os.path.join(HERE, '../target/bobj-0.9.jar')
SPLIT = os.path.join(HERE, '../lean/.lake/build/bin/webtest')
PROMPT = b'BOBJ> '


def record(path):
    text = open(path, encoding='utf-8').read()
    items = [json.loads(l) for l in subprocess.run([SPLIT, path], capture_output=True, text=True, check=True).stdout.splitlines()]
    out = []
    with tempfile.TemporaryDirectory() as d:
        java = subprocess.Popen(['java', '-Xss256m', '-jar', JAR], cwd=d, stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)

        def answer():
            got = b''
            while not got.endswith(PROMPT):
                if not select.select([java.stdout], [], [], 40)[0]:
                    java.kill()
                    sys.exit(f'{path}: no answer after 40 seconds; so far:\n{got.decode()}')
                c = os.read(java.stdout.fileno(), 65536)
                if not c:
                    break
                got += c
            return got.decode().removesuffix(PROMPT.decode())
        answer()
        for i, item in enumerate(items):
            # spaces keep the columns
            lead = re.sub(r'[^\n\t]', ' ', text[:item['from']])
            with open(os.path.join(d, f'i{i}.bob'), 'w', encoding='utf-8') as h:
                h.write(lead + text[item['from']:item['to']] + '\n')
            java.stdin.write(f'in i{i}\n'.encode())
            java.stdin.flush()
            out.append({'line': item['line'], 'key': item['key'], 'out': clean(answer())})
        java.stdin.close()
        java.kill()
    return out


def clean(s):
    s = re.sub(r'\d+ms', 'ms', s)
    s = re.sub(r'exiting .*\n', '', s)
    return '\n'.join(l.rstrip() for l in s.strip().split('\n'))


def main():
    names = sys.argv[1:] or sorted(f[:-4] for f in os.listdir(os.path.join(HERE, 'examples')) if f.endswith('.bob'))

    def one(n):
        r = record(os.path.join(HERE, 'examples', n + '.bob'))
        with open(os.path.join(HERE, 'tests/expected', n + '.json'), 'w', encoding='utf-8') as h:
            json.dump(r, h, ensure_ascii=False, indent=0)
        return n, len(r)
    with ThreadPoolExecutor(4) as ex:
        for n, k in ex.map(one, names):
            print(n, k, 'items')


if __name__ == '__main__':
    main()
