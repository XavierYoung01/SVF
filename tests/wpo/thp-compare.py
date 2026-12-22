#!/usr/bin/env python3
"""Theorem P check (Boss #7758): compare the per-list task DAGs of dependence order and ICFG order.

Input: two AE_PRE_DAG_DUMP files (print-only, PreSchedule.cpp). A list is "L n id..." (a cycle as c<head>) or
"T n fun..." (the targets of an indirect call), followed by its "E i j" edges. Lists are matched by their
component tuple. For each matched list we compare the transitive closures of the two DAGs:
  extra  = ordered pairs in the dependence DAG that the ICFG DAG does not order (Theorem P violations),
  gained = ordered pairs in the ICFG DAG that the dependence DAG leaves unordered (parallelism gained).
"""
import sys
from collections import defaultdict

def load(path):
    lists = defaultdict(list)
    cur = None
    for line in open(path):
        f = line.split()
        if not f:
            continue
        if f[0] in ('L', 'T'):
            cur = [f[0], tuple(f[2:]), int(f[1]), []]
            lists[(f[0], tuple(f[2:]))].append(cur)
        elif f[0] == 'E':
            cur[3].append((int(f[1]), int(f[2])))
    return lists

def closure(n, edges):
    succ = [[] for _ in range(n)]
    for i, j in edges:
        succ[i].append(j)
    reach = [0] * n
    for i in range(n - 1, -1, -1):  # edges go forward in list order
        r = 0
        for j in succ[i]:
            assert j > i, (i, j)
            r |= (1 << j) | reach[j]
        reach[i] = r
    return reach

def main(dep_path, cf_path, label=''):
    dep, cf = load(dep_path), load(cf_path)
    stats = defaultdict(int)
    worst = []
    for key, dls in dep.items():
        cls = cf.get(key)
        if not cls or len(cls) != len(dls):
            stats['unmatched'] += len(dls)
            continue
        for d, c in zip(dls, cls):
            n = d[2]
            rd, rc = closure(n, d[3]), closure(n, c[3])
            ex = sum(bin(rd[i] & ~rc[i]).count('1') for i in range(n))
            ga = sum(bin(rc[i] & ~rd[i]).count('1') for i in range(n))
            pairs = n * (n - 1) // 2
            kind = d[0]
            stats[kind + '_lists'] += 1
            stats[kind + '_pairs'] += pairs
            stats[kind + '_dep_ordered'] += sum(bin(x).count('1') for x in rd)
            stats[kind + '_cf_ordered'] += sum(bin(x).count('1') for x in rc)
            stats[kind + '_extra'] += ex
            stats[kind + '_gained'] += ga
            if ex:
                stats[kind + '_lists_with_extra'] += 1
                worst.append((ex, kind, key[1][:6], n))
    stats['cf_only_lists'] = sum(len(v) for k, v in cf.items() if k not in dep)
    print(label, ' '.join(f'{k}={v}' for k, v in sorted(stats.items())))
    for w in sorted(worst, reverse=True)[:10]:
        print('  extra', w)

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else '')
