#!/usr/bin/env python3
"""Pack the lessons into library.json for the editor.

    library.py EXAMPLES OUT
"""
import json, os, sys

examples, out = sys.argv[1:]
read = lambda *p: open(os.path.join(*p), encoding='utf-8').read()
groups = json.loads(read(examples, 'index.json'))
listed = {f for g in groups for f in g['files']}
present = {f[:-4] for f in os.listdir(examples) if f.endswith('.bob')}
if listed != present:
    sys.exit(f'index.json and the files differ: {sorted(listed ^ present)}')


def lesson(name):
    text = read(examples, name + '.bob')
    title = text.split('\n')[1].strip()          # the line after ***(
    return {'name': name, 'title': title, 'text': text}


data = {'groups': [{'group': g['group'], 'about': g.get('about', ''),
                    'files': [lesson(f) for f in g['files']]}
                   for g in groups]}
with open(out, 'w', encoding='utf-8') as h:
    json.dump(data, h, ensure_ascii=False)
