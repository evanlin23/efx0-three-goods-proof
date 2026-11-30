"""An implementation of the algorithm exactly as paper/k3-short/main.tex states it (peeling; draft; loop: augmenting
path if (NC) fails, else completion if U = N or a source can absorb, else the exchange cycle of Theorem 3), written
from that text, with every invariant the text claims asserted along the way:
  - validity after the draft and after every exchange (Lemmas 2, 4, 5);
  - the potential rises with every exchange, and at most 4n exchanges happen;
  - Theorem 3: when no source can absorb (under (NC), U != N), the cycle exists and is an exchange cycle;
  - the output is EFX0 by the raw definition (exact integer arithmetic) and has at most one bundle of > 2 goods.
It checks the small example of Section 6 and runs random instances with at most three relevant goods per agent,
including ties, unbalanced agents and goods nobody values.  Exit status 0 iff every check passes.
    python3 paper/k3-short/examples/check_short.py [RUNS]"""
import random, sys, collections


def efx0(n, m, v, X):
    bundles = [[g for g in range(m) if X[g] == i] for i in range(n)]
    for i in range(n):
        vi = sum(v[i][g] for g in bundles[i])
        for j in range(n):
            if i != j and bundles[j]:
                if any(sum(v[i][g] for g in bundles[j] if g != h) > vi for h in bundles[j]): return False
    return True


def solve(n, m, v):
    X = [None] * m
    A, G = list(range(n)), set(range(m))
    # peeling (Section 2)
    while len(A) >= 2:
        done = False
        for i in A:
            rel = [g for g in G if v[i][g] > 0]
            if not rel:
                A.remove(i); done = True; break
            p = max(rel, key=lambda g: (v[i][g], -g))
            if sum(v[i][g] for g in rel if g != p) <= v[i][p]:
                X[p] = i; A.remove(i); G.discard(p); done = True; break
        if not done: break
    if len(A) == 1:
        for g in G: X[g] = A[0]
        return X, 0
    # core case: every agent of A values exactly three goods of G and is strictly balanced
    a, b, c = {}, {}, {}
    for i in A:
        rel = sorted([g for g in G if v[i][g] > 0], key=lambda g: (-v[i][g], g))
        assert len(rel) == 3 and v[i][rel[0]] < v[i][rel[1]] + v[i][rel[2]], 'core case'
        a[i], b[i], c[i] = rel
    def rank(i, H):
        if H == frozenset([b[i], c[i]]): return 4
        if not H: return 0
        (g,) = H
        return {a[i]: 3, b[i]: 2, c[i]: 1}[g]
    # draft (Lemma 2)
    Y, taken = {}, set()
    for i in A:
        g = next((g for g in (a[i], b[i], c[i]) if g not in taken), None)
        Y[i] = frozenset([g]) if g is not None else frozenset()
        if g is not None: taken.add(g)
    def pool(): return G - set().union(*Y.values())
    def U(): return {i for i in A if rank(i, Y[i]) == 4}
    def prefers(i, g): return i not in U() and g in (a[i], b[i], c[i]) and {a[i]: 3, b[i]: 2, c[i]: 1}[g] > rank(i, Y[i])
    def edges_into(j):    # envy edges i -> j, in index order of i
        if len(Y[j]) != 1: return []
        (g,) = Y[j]
        return [i for i in A if i != j and prefers(i, g)]
    def valid():
        held_alone = {next(iter(Y[i])) for i in A if len(Y[i]) == 1}
        return all(g in held_alone for i in A for g in (a[i], b[i], c[i]) if prefers(i, g))
    def sources(): return [i for i in A if i not in U() and not edges_into(i)]
    def champion_into(o):  # list of (x, label) of champion edges x -> o
        if len(Y[o]) != 1: return []
        (y,) = Y[o]; P = pool(); out = []
        for x in A:
            if x != o and Y[x] == frozenset([a[x]]):
                pr = {b[x], c[x]}
                if y in pr and (pr - {y}) <= P: out.append((x, next(iter(pr - {y}))))
        return out
    Phi = lambda: sum(rank(i, Y[i]) for i in A)
    assert valid(), 'draft valid'
    exchanges = 0
    while True:
        P = pool()
        nc = next((x for x in A if Y[x] == frozenset([a[x]]) and b[x] in P and c[x] in P), None)
        before = Phi()
        if nc is not None:                       # augmenting path (Lemma 4)
            js, cycle = [nc], None
            while True:
                inc = edges_into(js[-1])
                if not inc: break
                nxt = inc[0]                     # the first agent with an edge nxt -> js[-1]
                if nxt in js:
                    cycle = js.index(nxt); break
                js.append(nxt)
            if cycle is not None:                # envy cycle js[s] -> js[-1] -> ... -> js[s+1] -> js[s]: rotate (Lemma 5)
                s_ = cycle
                cyc = [js[s_]] + list(reversed(js[s_ + 1:]))
                assert len(cyc) >= 2
                goods = [next(iter(Y[w])) for w in cyc]
                k = len(cyc)
                for t in range(k):
                    assert prefers(cyc[t], goods[(t + 1) % k]), 'envy cycle'
                for t in range(k): Y[cyc[t]] = frozenset([goods[(t + 1) % k]])
            else:                                # js[-1] is a source: shift along the path
                assert not edges_into(js[-1]) and js[-1] not in U()
                old = [Y[j] for j in js]
                Y[nc] = frozenset([b[nc], c[nc]])
                for t in range(1, len(js)): Y[js[t]] = old[t - 1]
        else:
            S = sources()
            if U() == set(A):
                o, H = A[0], set()
                break
            H = {o: {h for _, h in champion_into(o)} for o in S}
            o = next((o for o in S if len(H[o]) <= len(S) - 1), None)
            if o is not None:
                H = H[o]; break
            # Theorem 3: the exchange cycle
            for o_ in S: assert len(Y[o_]) == 1 and len(H[o_]) >= len(S), 'Theorem 3 premise'
            chosen, used = {}, set()
            for o_ in S:
                x, h = next((x, h) for x, h in champion_into(o_) if h not in used)
                chosen[o_] = (x, h); used.add(h)
            def pred(j): return chosen[j][0] if j in chosen else edges_into(j)[0]
            seq = [next(i for i in A if i not in U())]
            while pred(seq[-1]) not in seq: seq.append(pred(seq[-1]))
            s = seq.index(pred(seq[-1]))
            cyc = list(reversed(seq[s:]))        # cyc[t] -> cyc[t+1] are edges
            k = len(cyc); assert k >= 2
            goods = [next(iter(Y[w])) for w in cyc]
            for t in range(k):
                w, w1 = cyc[t], cyc[(t + 1) % k]
                if w1 in chosen and chosen[w1][0] == w:      # champion edge
                    Y[w] = frozenset([goods[(t + 1) % k], chosen[w1][1]])
                    assert Y[w] == frozenset([b[w], c[w]])
                else:
                    assert prefers(w, goods[(t + 1) % k]), 'envy edge'
                    Y[w] = frozenset([goods[(t + 1) % k]])
        exchanges += 1
        assert valid(), 'validity after an exchange'
        assert Phi() > before, 'potential rises'
        assert exchanges <= 4 * len(A), 'at most 4n exchanges'
    # completion (Theorem 1)
    S = sources(); P = pool()
    others = [s for s in S if s != o]
    for g, s in zip(sorted(H), others): X[g] = s
    for i in A:
        for g in Y[i]: X[g] = i
    for g in P - set(H): X[g] = o
    assert all(x is not None for x in X)
    return X, exchanges


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    # the example of Section 6: z, x, o = agents 0, 1, 2; goods g0..g4; values 4, 3, 2; nobody values g3
    v = [[0] * 5 for _ in range(3)]
    for i, (A_, B_, C_) in enumerate([(4, 0, 1), (0, 1, 2), (0, 4, 1)]):
        v[i][A_], v[i][B_], v[i][C_] = 4, 3, 2
    X, ex = solve(3, 5, v)
    assert X == [2, 1, 1, 0, 0] and ex == 1, ('example', X, ex)
    rng = random.Random(20261130); worst = 0
    for t in range(runs):
        n = rng.randint(2, 7); m = rng.randint(n, n + 6)
        v = [[0] * m for _ in range(n)]
        for i in range(n):
            for g in rng.sample(range(m), min(m, rng.randint(0, 3))): v[i][g] = rng.randint(1, 6)
        X, ex = solve(n, m, v)
        assert efx0(n, m, v, X), ('not EFX0', v, X)
        sizes = sorted((sum(1 for g in range(m) if X[g] == i) for i in range(n)), reverse=True)
        assert len(sizes) < 2 or sizes[1] <= 2, ('shape', v, X)
        worst = max(worst, ex)
    print('example of Section 6: output as stated in the paper, after one exchange')
    print('random instances:', runs, 'all EFX0 with at most one bundle of more than two goods; most exchanges in a run:', worst)
    # the six-agent instance of the earlier version (paper/k3-simple, Appendix B): every improving exchange cycle
    # there has two champion edges; agents x1, x1', x2, x2', o1, o2 = 0..5, goods g0..g9, values 4, 3, 2
    ranks = [(0, 4, 6), (1, 4, 7), (2, 5, 8), (3, 5, 9), (2, 3, 4), (0, 1, 5)]
    v = [[0] * 10 for _ in range(6)]
    for i, (A_, B_, C_) in enumerate(ranks): v[i][A_], v[i][B_], v[i][C_] = 4, 3, 2
    X, ex = solve(6, 10, v)
    want = {0: {4, 6}, 1: {1, 7, 9}, 2: {5, 8}, 3: {3}, 4: {2}, 5: {0}}
    assert all({g for g in range(10) if X[g] == i} == want[i] for i in want) and ex == 1, ('six-agent example', X, ex)
    print('six-agent example: one exchange cycle with two champion edges, then the output of the earlier version')
    # core instances: every agent values exactly three goods and is strictly balanced, with heavy contention
    worst2 = 0; cnt = collections.Counter()
    for t in range(runs):
        n = rng.randint(3, 8); m = rng.randint(n, n + 4)
        v = [[0] * m for _ in range(n)]
        for i in range(n):
            gs = rng.sample(range(m), 3)
            bb, cc = sorted([rng.randint(1, 9), rng.randint(1, 9)], reverse=True)
            aa = rng.randint(bb, bb + cc - 1)
            for g, x in zip(gs, (aa, bb, cc)): v[i][g] = x
        X, ex = solve(n, m, v)
        assert efx0(n, m, v, X), ('not EFX0', v, X)
        sizes = sorted((sum(1 for g in range(m) if X[g] == i) for i in range(n)), reverse=True)
        assert sizes[1] <= 2, ('shape', v, X)
        worst2 = max(worst2, ex); cnt[ex] += 1
    print('core instances:', runs, 'all EFX0 with at most one bundle of more than two goods; exchanges per run:',
          dict(sorted(cnt.items())))


if __name__ == '__main__':
    main()
