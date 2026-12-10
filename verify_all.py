"""
Independent stdlib-only verification suite for the Even-Strand Markov Theorem
(Resolution of Problem 42 from Fenn-Ilyutko-Kauffman-Manturov, arXiv:1409.2823).

Verifies:
1. Exact faithful Artin representation B_n -> Aut(F_n) and Artin relations.
2. Constructive compilation of arbitrary classical Markov chains (mixing odd & even
   strand counts) into purely even-strand Markov chains using only (EM1)-(EM4),
   verifying every single intermediate step in Aut(F_{2k}).
3. Explicit derivation of EM3 on B_2 (sigma_1 ~ sigma_1^{-1}) from EM1 + EM2 alone
   via the half-twist Delta_4 in B_4.
4. Unreduced Burau trace obstruction checks for direct 1-step conjugation in B_4 / B_6.
"""

import random


# =============================================================================
# 1. Exact Faithful Artin Representation B_n -> Aut(F_n)
# =============================================================================

def reduce_free(w):
    res = []
    for x in w:
        if res and res[-1] == -x:
            res.pop()
        else:
            res.append(x)
    return tuple(res)


def inv_free(w):
    return tuple(-x for x in reversed(w))


def inv_braid_word(w):
    return [-g for g in reversed(w)]


def apply_sigma_right(img, i, eps):
    """Right action of sigma_i^eps (1 <= i <= n-1) on Artin basis images."""
    a, b = img[i - 1], img[i]
    out = list(img)
    if eps == 1:
        out[i - 1] = reduce_free(a + b + inv_free(a))
        out[i] = a
    else:
        out[i - 1] = b
        out[i] = reduce_free(inv_free(b) + a + b)
    return out


def eval_braid(n, word):
    """Evaluate a braid word in B_n (strands 1..n, generators +/-1 .. +/-(n-1))."""
    for g in word:
        assert 1 <= abs(g) <= n - 1, f"Generator {g} out of range for B_{n}"
    img = [(k + 1,) for k in range(n)]
    for g in word:
        img = apply_sigma_right(img, abs(g), 1 if g > 0 else -1)
    return tuple(img)


def braids_equal(n, w1, w2):
    return eval_braid(n, w1) == eval_braid(n, w2)


def test_artin_relations():
    for n in range(2, 7):
        for i in range(1, n):
            assert braids_equal(n, [i, -i], [])
            assert braids_equal(n, [-i, i], [])
        for i in range(1, n):
            for j in range(i + 2, n):
                assert braids_equal(n, [i, j], [j, i])
                assert braids_equal(n, [-i, j], [j, -i])
                assert braids_equal(n, [i, -j], [-j, i])
                assert braids_equal(n, [-i, -j], [-j, -i])
        for i in range(1, n - 1):
            assert braids_equal(n, [i, i + 1, i], [i + 1, i, i + 1])
    print("[PASS] Artin braid relations verified in Aut(F_n) for n = 2..6.")


# =============================================================================
# 2. Constructive Compiler: Classical Markov Chain -> Even-Strand Markov Chain
# =============================================================================

def lift_even(n, w):
    """Lift (n, w) in B_n to even-strand (n', w') in B_{n'} (n' even)."""
    if n % 2 == 0:
        return (n, list(w))
    else:
        return (n + 1, list(w) + [n])


def verify_even_step(step_type, n1, w1, n2, w2, witness):
    """Independently verify a single even-strand Markov move (EM1)-(EM4)."""
    assert n1 % 2 == 0 and n1 >= 2, f"n1={n1} is not even >= 2"
    assert n2 % 2 == 0 and n2 >= 2, f"n2={n2} is not even >= 2"

    if step_type == "REFL":
        assert n1 == n2 and braids_equal(n1, w1, w2)
    elif step_type == "EM1":
        # Conjugation: w2 = g * w1 * g^{-1} in B_{n1}
        g = witness
        assert n1 == n2
        assert braids_equal(n1, g + w1 + inv_braid_word(g), w2)
    elif step_type == "EM2_UP":
        # Double stabilization: n2 = n1 + 2, w2 = w1 * s_{n1}^e1 * s_{n1+1}^e2
        e1, e2 = witness
        assert e1 in (1, -1) and e2 in (1, -1)
        assert n2 == n1 + 2
        assert braids_equal(n2, w1 + [e1 * n1, e2 * (n1 + 1)], w2)
    elif step_type == "EM2_DOWN":
        # Double destabilization: n1 = n2 + 2, w1 = w2 * s_{n2}^e1 * s_{n2+1}^e2
        e1, e2 = witness
        assert e1 in (1, -1) and e2 in (1, -1)
        assert n1 == n2 + 2
        assert braids_equal(n1, w2 + [e1 * n2, e2 * (n2 + 1)], w1)
    elif step_type == "EM3":
        # Curl sign flip: a last-strand-free in B_{n1}, w1 = a * s_{n1-1}^e, w2 = a * s_{n1-1}^{-e}
        a, e = witness
        assert n1 == n2 and e in (1, -1)
        assert all(1 <= abs(g) <= n1 - 2 for g in a), "a is not last-strand-free"
        assert braids_equal(n1, a + [e * (n1 - 1)], w1)
        assert braids_equal(n1, a + [-e * (n1 - 1)], w2)
    elif step_type == "EM4":
        # Curl slide: n1 >= 4, a last-strand-free in B_{n1},
        # w1 = a * s_{n1-1}, w2 = s_{n1-2}^e * a * s_{n1-2}^{-e} * s_{n1-1}
        a, e = witness
        assert n1 == n2 and n1 >= 4 and e in (1, -1)
        assert all(1 <= abs(g) <= n1 - 2 for g in a), "a is not last-strand-free"
        g_pen = e * (n1 - 2)
        if e == 1:
            assert braids_equal(n1, a + [n1 - 1], w1)
            assert braids_equal(n1, [g_pen] + a + [-g_pen, n1 - 1], w2)
        else:
            # Inverse direction of EM4: apply EM4 to a' = s_{n1-2}^{-1} a s_{n1-2}
            a_prime = [- (n1 - 2)] + a + [n1 - 2]
            assert all(1 <= abs(g) <= n1 - 2 for g in a_prime)
            assert braids_equal(n1, a_prime + [n1 - 1], w2)
            assert braids_equal(n1, [n1 - 2] + a_prime + [-(n1 - 2), n1 - 1], w1)
    else:
        raise ValueError(f"Unknown step type {step_type}")


def compile_single_markov_step(move):
    """Compile one classical Markov move into a list of verified even-strand moves."""
    kind = move[0]
    if kind == "M1":
        _, n, w, g = move
        w_next = g + w + inv_braid_word(g)
        if n % 2 == 0:
            return [("EM1", n, w, n, w_next, g)]
        else:
            # Odd strand count n -> lift to even n + 1
            n_ev = n + 1
            steps = []
            cur = list(w)
            # Conjugate sequentially by reversed(g) so that g * w * g^{-1} is built up
            for gen in reversed(g):
                nxt = [gen] + cur + [-gen]
                w1 = cur + [n]
                w2 = nxt + [n]
                if abs(gen) <= n - 2:
                    # Far commutativity: gen commutes with sigma_n -> EM1 in B_{n+1}
                    steps.append(("EM1", n_ev, w1, n_ev, w2, [gen]))
                else:
                    # abs(gen) == n - 1 -> EM4 in B_{n+1}
                    assert abs(gen) == n - 1
                    e = 1 if gen > 0 else -1
                    steps.append(("EM4", n_ev, w1, n_ev, w2, (cur, e)))
                cur = nxt
            return steps
    elif kind == "M2_UP":
        _, n, w, e = move
        w_next = w + [e * n]
        if n % 2 == 0:
            # Even n -> odd n+1: lifts to EM2_UP n -> n+2
            return [("EM2_UP", n, w, n + 2, w_next + [n + 1], (e, 1))]
        else:
            # Odd n -> even n+1: lifts to REFL (e=1) or EM3 (e=-1)
            if e == 1:
                return [("REFL", n + 1, w + [n], n + 1, w_next, None)]
            else:
                return [("EM3", n + 1, w + [n], n + 1, w_next, (w, 1))]
    elif kind == "M2_DOWN":
        _, n, w_prev, e = move
        # From (n+1, w_prev + [e*n]) to (n, w_prev)
        w_from = w_prev + [e * n]
        if n % 2 == 0:
            return [("EM2_DOWN", n + 2, w_from + [n + 1], n, w_prev, (e, 1))]
        else:
            if e == 1:
                return [("REFL", n + 1, w_from, n + 1, w_prev + [n], None)]
            else:
                return [("EM3", n + 1, w_from, n + 1, w_prev + [n], (w_prev, -1))]
    else:
        raise ValueError(kind)


def test_random_markov_chains():
    rng = random.Random(42)
    total_classical_steps = 0
    total_even_steps = 0

    for trial in range(20):
        # Start at an even strand count n = 2 or 4
        n = rng.choice([2, 4])
        w = [rng.choice([i, -i]) for _ in range(3) for i in [rng.randint(1, n - 1)]]
        start = (n, list(w))
        cur_n, cur_w = n, list(w)
        classical_moves = []

        # Generate a random chain of classical M1, M2_UP, M2_DOWN steps (mixing odd/even)
        for _ in range(8):
            choices = ["M1"]
            if cur_n < 6:
                choices.append("M2_UP")
            act = rng.choice(choices)
            if act == "M1":
                if cur_n == 1:
                    g = []
                else:
                    glen = rng.randint(1, 3)
                    g = [rng.choice([1, -1]) * rng.randint(1, cur_n - 1) for _ in range(glen)]
                classical_moves.append(("M1", cur_n, list(cur_w), g))
                cur_w = g + cur_w + inv_braid_word(g)
            elif act == "M2_UP":
                e = rng.choice([1, -1])
                classical_moves.append(("M2_UP", cur_n, list(cur_w), e))
                cur_w = cur_w + [e * cur_n]
                cur_n += 1

        # If ended at odd strand count, stabilize once to end at even strand count
        if cur_n % 2 == 1:
            e = rng.choice([1, -1])
            classical_moves.append(("M2_UP", cur_n, list(cur_w), e))
            cur_w = cur_w + [e * cur_n]
            cur_n += 1

        end = (cur_n, list(cur_w))

        # Compile to even-strand-only chain and verify every step!
        even_steps = []
        for mv in classical_moves:
            even_steps.extend(compile_single_markov_step(mv))

        assert len(even_steps) > 0
        # Check chain continuity and start/end match
        assert even_steps[0][1] == start[0] and braids_equal(start[0], even_steps[0][2], start[1])
        assert even_steps[-1][3] == end[0] and braids_equal(end[0], even_steps[-1][4], end[1])
        for idx, st in enumerate(even_steps):
            verify_even_step(*st)
            if idx + 1 < len(even_steps):
                nxt = even_steps[idx + 1]
                assert st[3] == nxt[1] and braids_equal(st[3], st[4], nxt[2])

        total_classical_steps += len(classical_moves)
        total_even_steps += len(even_steps)

    print(f"[PASS] Compiled and verified 20 random mixed-parity Markov chains "
          f"({total_classical_steps} classical steps -> {total_even_steps} purely even-strand steps).")


# =============================================================================
# 3. Explicit B_2 Curl Flip from EM1 + EM2 Alone
# =============================================================================

def test_b2_curl_flip_from_em1_em2():
    D4 = [1, 2, 3, 1, 2, 1]
    D4_inv = inv_braid_word(D4)
    # Check Delta_4 conjugation identities in B_4
    assert braids_equal(4, D4 + [1], [3] + D4)
    assert braids_equal(4, D4 + [2], [2] + D4)
    assert braids_equal(4, D4 + [3], [1] + D4)
    assert braids_equal(4, D4 + [1, -2, -3] + D4_inv, [3, -2, -1])
    g2 = [-3, -1]
    g2_inv = inv_braid_word(g2)
    assert braids_equal(4, g2 + [3, -2, -1] + g2_inv, [-1, -2, 3])
    # Verify full 4-step chain using ONLY EM1 and EM2
    verify_even_step("EM2_UP", 2, [1], 4, [1, -2, -3], (-1, -1))
    verify_even_step("EM1", 4, [1, -2, -3], 4, [3, -2, -1], D4)
    verify_even_step("EM1", 4, [3, -2, -1], 4, [-1, -2, 3], g2)
    verify_even_step("EM2_DOWN", 4, [-1, -2, 3], 2, [-1], (-1, 1))
    print("[PASS] Explicit B_2 curl flip (sigma_1 ~ sigma_1^{-1}) from EM1 + EM2 alone verified in Aut(F_4).")


# =============================================================================
# 4. Unreduced Burau Trace Check for Direct Conjugation Obstruction
# =============================================================================

def burau_trace(n, word, t, p):
    M = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    t_inv = pow(t, p - 2, p)
    for g in word:
        i = abs(g) - 1
        if g > 0:
            a, b, c, d = (1 - t) % p, t % p, 1, 0
        else:
            a, b, c, d = 0, 1, t_inv, (1 - t_inv) % p
        for r in range(n):
            x, y = M[r][i], M[r][i + 1]
            M[r][i] = (x * a + y * c) % p
            M[r][i + 1] = (x * b + y * d) % p
    return sum(M[i][i] for i in range(n)) % p


def test_burau_obstruction():
    p, t = 1000000007, 1234567
    alpha = [1, 1, 2, -1, 2, 2]
    plus_traces = {burau_trace(6, alpha + [3, 4 * e1, 5 * e2], t, p)
                   for e1 in (1, -1) for e2 in (1, -1)}
    minus_traces = {burau_trace(6, alpha + [-3, 4 * e1, 5 * e2], t, p)
                    for e1 in (1, -1) for e2 in (1, -1)}
    assert plus_traces.isdisjoint(minus_traces)
    assert burau_trace(4, alpha + [3], t, p) != burau_trace(4, [2] + alpha + [-2, 3], t, p)
    print("[PASS] Burau trace separation confirmed: direct 1-step conjugation in B_4/B_6 does not equate EM3/EM4 pairs.")


if __name__ == "__main__":
    test_artin_relations()
    test_random_markov_chains()
    test_b2_curl_flip_from_em1_em2()
    test_burau_obstruction()
    print("ALL VERIFICATIONS PASSED.")
