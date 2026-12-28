"""Compare manuscript citations with the first numbered Lean dependencies."""
from pathlib import Path
from collections import defaultdict, deque
import sys, re, json
from extract import extract

here = Path(__file__).resolve().parent
def load(name):
    return json.loads((here / (name + '.json')).read_text(encoding='utf8'))

def graph(file):
    def local(s):
        if not s.strip().startswith('Manuscript.'): return s.strip()
        return s.strip()[11:]
    matches = re.findall(r'^(\S+) -> \[(.*?)\], transitive axioms \[(.*?)\]', Path(file).read_text(), re.S | re.M)
    g = {}
    for n, edges, axioms in matches:
        assert not (set(x.strip() for x in axioms.split(',')) - {'', 'propext', 'Classical.choice', 'Quot.sound'}), n
        g[local(n)] = sorted(local(e) for e in edges.split(',') if e.strip())
    assert g and not {v for ds in g.values() for v in ds if v not in g}
    return g

def paths(g, start, stop=()):
    """Shortest paths, with no numbered interior vertex when stop is supplied."""
    seen = {start: [start]}
    todo = deque([start])
    while todo:
        u = todo.popleft()
        if u in stop:
            continue
        for v in g[u]:
            if v not in seen:
                seen[v] = seen[u] + [v]
                todo.append(v)
    return seen

refs = load('refs')
labels = refs['labels']
numbers = {v['number']: k for k, v in labels.items()}
mapping = load('map')
assert labels.keys() == mapping.keys()
by_decl = defaultdict(set)
for label, ds in mapping.items():
    assert ds and len(ds) == len(set(ds))
    for d in ds:
        by_decl[d].add(label)

def compare(g):
    assert not by_decl.keys() - g.keys(), by_decl.keys() - g.keys()
    for label, item in refs['proofs'].items():
        # The public statement and its implementation are a single result.
        # A shared, stronger implementation can also be an intermediate lemma.
        root = mapping[label][0]
        own = set(mapping[label])
        direct = paths(g, root, by_decl.keys() - own)
        full = paths(g, root)
        assert own <= full.keys(), (label, own - full.keys())
        found = {j for v in direct for j in by_decl.get(v, ()) if j != label}
        cited = set(item['refs'])
        yield label, cited, found, direct, full

def number(lab):
    return labels.get(lab, {}).get('number', lab)

def figure(g):
    links = '1.2>1.1 1.1>1.3 1.3>1.4 3.2>1.2 3.2>1.4 4.2>3.2 4.3>3.2 5.1>4.2 6.1>4.3 7.6>4.3 6.3>6.5 6.5>6.1 7.4>7.6 6.5>7.6'
    def root(n):
        return mapping[numbers[n]][1]
    for edge in links.split():
        a, b = edge.split('>')
        source = root(a)
        target = mapping[numbers[b]][0]
        print(edge, paths(g, target)[source])

def main():
    if not __debug__:
        raise SystemExit('Run Python without -O.')
    if len(sys.argv) == 3:
        assert extract(sys.argv[2]) == refs, 'The manuscript references changed.'
    g = graph(sys.argv[1])
    expected = load('exceptions')
    witnesses = load('witnesses')
    assert expected.keys() == witnesses.keys()
    count = hit = indirect = 0
    checked = set()
    covered = set()
    errors = []
    for label, cited, found, direct, full in compare(g):
        covered.update(full)
        count += len(cited)
        hit += len(found & cited)
        indirect += sum(any(v in full for v in mapping.get(k, ())) for k in cited - found)
        print(number(label), label, mapping[label][0])
        print('  manuscript', *sorted(cited))
        print('  first hits', *sorted(found))
        for k in sorted(cited ^ found):
            side = 'paper' if k in cited else 'lean'
            key = '/'.join((label, side, k))
            checked.add(key)
            if not expected.get(key, '').strip():
                errors.append(key)
            graph_paths = full if side == 'paper' else direct
            ps = [graph_paths[v] for v in mapping.get(k, ()) if v in graph_paths]
            if witnesses.get(key) != min(ps, key=len, default=[]):
                errors.append('changed witness: ' + key)
            print(' ', side, k, expected.get(key, 'UNEXPLAINED'))
        for k in sorted(cited | found):
            choices = [full[x] for x in mapping.get(k, []) if x in full]
            if choices:
                print('   ', number(k), ' -> '.join(min(choices, key=len)))
    unused = {l for l, v in mapping.items() if not covered.intersection(v)}
    assert unused == {numbers[n] for n in ('(2.3)', '(2.4)', '(6.1)')}, unused
    print('Outline-only displays', sorted(unused))
    print('Citations by proof and label:', count, 'first hits:', hit,
          'behind numbered boundaries:', indirect, 'other:', count - hit - indirect)
    print('Figure 2')
    figure(g)
    errors.extend('stale: ' + k for k in set(expected) - checked)
    for name, proof in refs['proofs'].items():
        n = number(name)
        if n[0] in "4567ABC" and n not in ("4.1", "4.2"):
            used = paths(g, mapping[name][0])
            assert not {"abundant", "normalization", "countByContradiction", "Upper.upper"}.intersection(used), n
    for a,b in [('Kernel.rateFromAverage','Kernel.averageBound'), ('Upper.flow','Upper.derivativePiece'),
                ('Arc.slopeAnti','Arc.slopeAE'), ('Four.constructed','Ramp.rampData'), ('Four.constructed','Arc.arcData')]:
        assert b in paths(g,a), (a,b)
    routes = {
        "Upper.upper": ["Upper.pDiff", "Upper.localP", "Upper.potLocal", "Upper.flow"],
        "Arc.arcSmall": ["Arc.slopeLocal", "Arc.slopeAnti", "Arc.footAE", "Arc.acceleration"],
        "Back.scalarLemma": ["Back.rootLarge", "scalarLimits"],
        "Four.fourBlock": ["Four.constructed", "Four.firstOfBuilt"],
        "Four.ordinaryBlocks": ["Four.constructed"],
        "countByContradiction": ["normalization", "Upper.upper", "jointLower"]
    }
    for root, steps in routes.items():
        used = paths(g,root)
        for step in steps:
            assert step in used, (root,step)
            print('route', ' -> '.join(used[step]))
    assert 'Four.fourBlock' not in paths(g,'Four.ordinaryBlocks')
    if errors:
        raise SystemExit('Exceptions do not match:\n' + '\n'.join(sorted(errors)))
    print(f'PASS: {len(g)} local declarations, {len(refs["proofs"])} proofs, {len(labels)} labels, {len(checked)} explained differences.')

if __name__ == '__main__':
    main()
