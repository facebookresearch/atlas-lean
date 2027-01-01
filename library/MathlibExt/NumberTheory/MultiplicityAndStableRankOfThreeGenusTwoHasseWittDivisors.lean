/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Three Hasse–Witt divisors for a genus-two family
-/
namespace GenusTwoHasseWittDivisors
open Polynomial Finset Matrix
private abbrev I :=
  Fin 3

private def p (i : I) : ℕ :=
  (![12, 18, 22] : I → ℕ) i + 1

private abbrev K (i : I) :=
  ZMod (p i)

private instance instHassePrime (i : I) : Fact (p i).Prime :=
  ⟨by fin_cases i <;> decide⟩

private def addL {R : Type*} [Ring R] (a b : List R) : List R :=
  List.zipWithAll (fun x y => x.getD 0 + y.getD 0) a b

private def subL {R : Type*} [Ring R] (a b : List R) : List R :=
  List.zipWithAll (fun x y => x.getD 0 - y.getD 0) a b

private def mulL {R : Type*} [Ring R] : List R → List R → List R
  | [], _ => []
  | a :: l, b => addL (b.map (a * ·)) (0 :: mulL l b)

private lemma addP {R : Type*} [Ring R] (a b : List R) :
    ofCoeffList (addL a b) = ofCoeffList a + ofCoeffList b :=
  ofCoeffList_zipWithAll_add ..

private lemma subP {R : Type*} [Ring R] (a b : List R) :
    ofCoeffList (subL a b) = ofCoeffList a - ofCoeffList b :=
  ofCoeffList_zipWithAll_sub ..

private lemma mulP {R : Type*} [CommRing R] (a b : List R) :
    ofCoeffList (mulL a b) = ofCoeffList a * ofCoeffList b := by
  induction a with
  | nil => simp [mulL]
  | cons a l
    ih =>
    rw [mulL, addP, ofCoeffList_map_mul, ofCoeffList_zero_cons, ih, ofCoeffList_cons]
    ring

private def normal {R : Type*} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | a :: l =>
    let v := normal l
    if a = 0 ∧ v = [] then [] else a :: v

private lemma normP {R : Type*} [Semiring R] [DecidableEq R] (a : List R) :
    ofCoeffList (normal a) = ofCoeffList a := by
  induction a with
  | nil => rfl
  | cons a l
    ih =>
    change
      ofCoeffList (if a = 0 ∧ normal l = [] then [] else a :: normal l) =
        ofCoeffList (a :: l)
    split_ifs with h
    · rw [ofCoeffList_cons, ← ih, h.1, h.2]; simp
    · rw [ofCoeffList_cons, ih, ofCoeffList_cons]

private lemma same {R : Type*} [Semiring R] [DecidableEq R] {a b : List R}
    (h : normal a = normal b) : ofCoeffList a = ofCoeffList b := by
  rw [← normP a, ← normP b, h]

private def digits (b : I) : ℕ → ℕ → List (K b)
  | 0, _ => []
  | l + 1, k => if k = 0 then [] else ((k % 64 : ℕ) : K b) :: digits b l (k / 64)

private def read (b : I) : ℕ → List (K b) :=
  digits b 7

private noncomputable def pol (b : I) (n : ℕ) : (K b)[X] :=
  ofCoeffList (read b n)

private def eqL {R : Type*} [Zero R] [DecidableEq R] (u v : List R) : Bool :=
  decide (normal u = normal v)

private lemma eqSound {R : Type*} [CommRing R] [DecidableEq R] {u v : List R}
    (e : eqL u v = true) : ofCoeffList u = ofCoeffList v :=
  same (of_decide_eq_true e)

/-
Certificate tables. Polynomials over $\mathbb F_p$ are coefficient lists, lowest degree first; a
polynomial of degree at most six with coefficients below 64 is packed as the number
$\sum_i c_i 64^i$ and unpacked by `read`, so `64` is $X$.

* `item i j` certifies that the `j`-th factor of the statement is irreducible (Rabin's test,
  checked by `valid`). `deg` is its degree $d$ and `code` the packed factor $f$. A linear factor
  needs nothing more. Otherwise `seq` lists, for each stage $m<d$ and each step $s$ of the
  addition chain for $p$ (squarings and multiplications, recorded in `square` and `expAt`), the
  word $q+2^{36}r$, where $q$ and $r$ are the packed quotient and remainder of the step's product
  divided by $f$. Stage $m$ starts at $X^{p^m}\bmod f$ (with $X$ at $m=0$) and ends at
  $X^{p^{m+1}}\bmod f$; the last stage returns $X$. `bez` holds, at each proper divisor $m$ of
  $d$, packed polynomials $(A,B)$ with $Af+B(X^{p^m}\bmod f-X)=1$, and $(0,0)$ elsewhere; $B$ is
  the inverse of $X^{p^m}\bmod f-X$ modulo $f$ and $A$ the exact quotient.
* `cert i j k` concerns the `k`-th entry of `ent`: the four entries of $H$, the four entries of
  $HH^{(p)}$ and the discriminant $3125+108t^5$. If bit `k` of `mask i j` is set, it is a pair
  $(a,b)$ with $av+bg=1$, where $v$ is the entry, $g$ the factor, $a$ the inverse of $v$ modulo
  $g$ and $b$ the exact quotient; otherwise $a=v/g$ exactly and $b$ is empty.
* `mult i j` is the multiplicity of the factor in $\det H$, and `rank0 i j`, `rankS i j` are the
  ranks of $H$ and $HH^{(p)}$ at its zeros, read off from `mask`.

The kernel re-checks every entry (`valids`, `facs`, `tested`), so correctness does not depend on
how the tables were made. The Python 3 program below, saved to a file and run with no arguments,
prints these tables as Lean terms; run with `--check <this file>` it recomputes them, together with
`Hs`, compares them with the file and prints `OK`.

#!/usr/bin/env python3
"""Regenerate the certificate tables `item`, `cert`, `mask`, `mult`, `rank0` and `rankS` of
MultiplicityAndStableRankOfThreeGenusTwoHasseWittDivisors.lean.

Polynomials over F_p are coefficient lists, lowest degree first, coefficients in 0..p-1.
A polynomial of degree at most 6 is packed as the base-64 number sum c_i 64^i (`read` in the
Lean file unpacks it). The irreducible factors are those listed in the theorem statement, in
that order.

Usage: python3 <this program> [--check FILE]
Without --check it prints the tables; with --check it compares them with FILE and prints OK.
"""
import re
import sys

PRIMES = [13, 19, 23]
FACTORS = [[[4, 1], [0, 1], [9, 1, 3, 9, 1]],
           [[0, 1], [5, 1], [6, 1, 1], [6, 13, 1]],
           [[0, 1], [18, 6, 1], [2, 10, 5, 19, 1], [2, 20, 5, 21, 1]]]


def norm(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b, p):
    n = max(len(a), len(b))
    return norm([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
                 for i in range(n)])


def neg(a, p):
    return [(-c) % p for c in a]


def mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return norm(out)


def divmod_(a, b, p):
    a = norm(a)
    b = norm(b)
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(len(a) - len(b) + 1, 0)
    r = list(a)
    while len(norm(r)) >= len(b):
        r = norm(r)
        d = len(r) - len(b)
        c = r[-1] * inv % p
        q[d] = c
        for i, y in enumerate(b):
            r[d + i] = (r[d + i] - c * y) % p
    return norm(q), norm(r)


def inverse_mod(a, f, p):
    """The unique b with deg b < deg f and a*b = 1 mod f (extended Euclid)."""
    r0, r1 = norm(f), divmod_(a, f, p)[1]
    s0, s1 = [], [1]
    while r1:
        q, r = divmod_(r0, r1, p)
        r0, r1 = r1, r
        s0, s1 = s1, add(s0, neg(mul(q, s1, p), p), p)
    assert len(r0) == 1, "not coprime"
    c = pow(r0[0], p - 2, p)
    return divmod_(mul(s0, [c], p), f, p)[1]


def code(a):
    assert len(a) <= 7 and all(c < 64 for c in a)
    return sum(c * 64 ** i for i, c in enumerate(a))


def chain(p):
    """Square (True) / multiply (False) steps reaching exponent p from 1, by binary digits."""
    steps = []
    for bit in bin(p)[3:]:
        steps.append(True)
        if bit == "1":
            steps.append(False)
    return steps


def item(f, p):
    d = len(f) - 1
    if d == 1:
        return (1, code(f), [], [])
    steps = chain(p)
    seq, res = [], [[0, 1]]
    for m in range(d):
        v = res[m]
        for sq in steps:
            q, r = divmod_(mul(v, v if sq else res[m], p), f, p)
            seq.append(code(q) + 2 ** 36 * code(r))
            v = r
        res.append(v)
    assert res[d] == [0, 1]
    top = max(m for m in range(1, d) if d % m == 0)
    bez = [(0, 0)]
    for m in range(1, top + 1):
        if d % m:
            bez.append((0, 0))
            continue
        g = add(res[m], neg([0, 1], p), p)
        b = inverse_mod(g, f, p)
        a, r = divmod_(add([1], neg(mul(b, g, p), p), p), f, p)
        assert not r
        bez.append((code(a), code(b)))
    return (d, code(f), seq, bez)


def hasse(p):
    """Hs i k l: the coefficient of x^(p(l+1)-(k+1)) in (x^5+t x^2+1)^((p-1)/2), in t."""
    n = (p - 1) // 2
    from math import comb
    table = {}
    for k in range(2):
        for l in range(2):
            e = p * (l + 1) - (k + 1)
            poly = [0] * (n + 1)
            for a in range(n + 1):
                for b in range(n + 1 - a):
                    if 5 * a + 2 * b == e:
                        c = comb(n, a) * comb(n - a, b)
                        poly[b] = (poly[b] + c) % p
            table[(k, l)] = norm(poly)
    return table


def tables(i):
    p = PRIMES[i]
    H = hasse(p)
    det = add(mul(H[(0, 0)], H[(1, 1)], p), neg(mul(H[(0, 1)], H[(1, 0)], p), p), p)
    stab = {(k, l): add(mul(H[(k, 0)], powp(H[(0, l)], p, p), p),
                        mul(H[(k, 1)], powp(H[(1, l)], p, p), p), p)
            for k in range(2) for l in range(2)}
    ents = [H[(t // 2, t % 2)] for t in range(4)]
    ents += [stab[((t - 4) // 2, t % 2)] for t in range(4, 8)]
    ents.append(norm([3125 % p, 0, 0, 0, 0, 108 % p]))
    items, certs, masks, mults, r0, rS = [], [], [], [], [], []
    for f in FACTORS[i]:
        items.append(item(f, p))
        m, rest = 0, det
        while True:
            q, r = divmod_(rest, f, p)
            if r:
                break
            m, rest = m + 1, q
        mults.append(m)
        row, mask = [], 0
        for t, v in enumerate(ents):
            q, r = divmod_(v, f, p)
            if r:
                mask |= 1 << t
                a = inverse_mod(v, f, p)
                b, r2 = divmod_(add([1], neg(mul(a, v, p), p), p), f, p)
                assert not r2
                row.append((a, b))
            else:
                row.append((q, []))
        certs.append(row)
        masks.append(mask)
        r0.append(0 if mask & 15 == 0 else 1)
        rS.append(0 if mask & 240 == 0 else 1)
    return H, items, certs, masks, mults, r0, rS


def powp(a, n, p):
    out = [1]
    for _ in range(n):
        out = mul(out, a, p)
    return out


def body(text, start, stop):
    s = text.index("\n" + start)
    return text[s:text.index(stop, s + 1)]


def main():
    allt = [tables(i) for i in range(3)]
    if len(sys.argv) == 3 and sys.argv[1] == "--check":
        text = open(sys.argv[2]).read()
        bad = 0
        it = body(text, "private def item ", "private def factor ")
        pat = r"⟨(\d+), (\d+),\s*#\[([^\]]*)\],\s*#\[([^\]]*)\]⟩"
        got = [(int(d), int(c), [int(x, 0) for x in re.findall(r"0x[0-9a-f]+|\d+", s)],
                [tuple(map(int, t)) for t in re.findall(r"\((\d+), (\d+)\)", z)])
               for d, c, s, z in re.findall(pat, it)]
        want = [x for t in allt for x in t[1]]
        if got != want:
            bad += 1
            print("mismatch item")
        print("item records:", len(got))
        ce = body(text, "private def cert ", "private def mask ")
        got = [([int(x) for x in re.findall(r"\d+", a)], [int(x) for x in re.findall(r"\d+", b)])
               for a, b in re.findall(r"⟨\[([^\]]*)\],\s*\[([^\]]*)\]⟩", ce)]
        want = [x for t in allt for row in t[2] for x in row]
        if got != want:
            bad += 1
            print("mismatch cert")
        print("cert records:", len(got))
        for name, idx in (("mask", 3), ("mult", 4), ("rank0", 5), ("rankS", 6)):
            b = body(text, f"private def {name} ", "\n\n")
            got = [[int(x) for x in re.findall(r"\d+", g)] for g in re.findall(r"#\[([^\]]*)\]", b)]
            if got != [t[idx] for t in allt]:
                bad += 1
                print("mismatch", name)
        b = body(text, "private def Hs ", "\n\n")
        got = [[int(x) for x in re.findall(r"\d+", g)]
               for g in re.findall(r"\[([0-9][0-9, ]*)\]", b)]
        want = [t[0][(k, l)] for t in allt for k in range(2) for l in range(2)]
        if got != want:
            bad += 1
            print("mismatch Hs")
        print("OK" if bad == 0 else f"{bad} mismatches")
        sys.exit(1 if bad else 0)
    def lst(a):
        return "[" + ", ".join(map(str, a)) + "]"

    def rec(t):
        d, c, seq, bez = t
        return (f"⟨{d}, {c}, #[{', '.join(hex(x) for x in seq)}], "
                f"#[{', '.join(f'({a}, {b})' for a, b in bez)}]⟩")

    print("item: (![" + ", ".join("#[" + ", ".join(rec(x) for x in t[1]) + "]" for t in allt)
          + "] i).getD j.val default")
    print("cert: ((![" + ", ".join("#[" + ", ".join(
        "#[" + ", ".join(f"⟨{lst(a)}, {lst(b)}⟩" for a, b in row) + "]" for row in t[2]) + "]"
        for t in allt) + "] i).getD j.val #[]).getD k.val default")
    for name, idx in (("mask", 3), ("mult", 4), ("rank0", 5), ("rankS", 6)):
        print(f"{name}: (![" + ", ".join("#" + lst(t[idx]) for t in allt) + "] i).getD j.val 0")

if __name__ == "__main__":
    main()
-/
private structure Item where
  deg : ℕ
  code : ℕ
  seq : Array ℕ
  bez : Array (ℕ × ℕ)
  deriving Inhabited

private def len (i : I) : ℕ :=
  ![5, 6, 7] i

private def entry (b : I) (a : Item) (m s : ℕ) : ℕ :=
  a.seq.getD (m * len b + s) 0

private def res (b : I) (a : Item) (m : ℕ) : ℕ :=
  if m = 0 then 64 else (entry b a (m - 1) (len b - 1)) / 2 ^ 36

private def v (b : I) (a : Item) (m s : ℕ) : ℕ :=
  if s = 0 then res b a m else entry b a m (s - 1) / 2 ^ 36

private def square (b : I) (s : ℕ) : Bool :=
  (![#[true, false, true, true, false], #[true, true, true, false, true, false],
          #[true, true, false, true, false, true, false]]
        b).getD
    s true

private def expAt (b : I) (s : ℕ) : ℕ :=
  (![#[1, 2, 3, 6, 12, 13], #[1, 2, 4, 8, 9, 18, 19], #[1, 2, 4, 5, 10, 11, 22, 23]]
        b).getD
    s 0

private def okArrow (b : I) (a : Item) (m s : ℕ) : Bool :=
  let u := read b (v b a m s)
  let z := read b (if square b s then v b a m s else res b a m)
  eqL (mulL u z)
    (addL (mulL (read b ((entry b a m s) % 2 ^ 36)) (read b a.code))
      (read b (v b a m (s + 1))))

private def okBez (b : I) (a : Item) (m : ℕ) : Bool :=
  let ab := a.bez.getD m (0, 0)
  eqL
    (addL (mulL (read b ab.1) (read b a.code))
      (mulL (read b ab.2) (subL (read b (res b a m)) (read b 64))))
    [1]

private def valid (b : I) (a : Item) : Prop :=
  0 < a.deg ∧
    (read b a.code).length = a.deg + 1 ∧
      (read b a.code).getD a.deg 0 = 1 ∧
        (a.deg = 1 ∨
          (res b a a.deg = 64 ∧
            (∀ m : Fin a.deg, ∀ s : Fin (len b), okArrow b a m.val s.val = true) ∧
              ∀ m : Fin a.deg, 0 < m.val → m.val ∣ a.deg → okBez b a m.val = true))

private instance instHasseFactorTest (b : I) (a : Item) : Decidable (valid b a) := by
  unfold valid; infer_instance

private lemma readX (b : I) : pol b 64 = X := by
  unfold pol
  rw [show read b 64 = ([0, 1] : List (K b)) by fin_cases b <;> decide]
  simp [ofCoeffList_cons]

private lemma irr (b : I) (a : Item) (ok : valid b a) :
    let g := pol b a.code
    g.Monic ∧ g.natDegree = a.deg ∧ Irreducible g := by
  let g := pol b a.code; obtain ⟨hd, hl, hc, z⟩ := ok
  have top : g.coeff a.deg = 1 := by
    rw [show g = ofCoeffList (read b a.code) from rfl, coeff_ofCoeffList, hc]
  have le : g.natDegree ≤ a.deg := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk; change (ofCoeffList _).coeff _ = 0
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  have hdg := natDegree_eq_of_le_of_coeff_ne_zero le (top.trans_ne one_ne_zero)
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ le top, hdg, ?_⟩
  rcases z with one | ⟨finish, steps, bez⟩
  · exact
      irreducible_of_degree_eq_one
        (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1) |>.mpr (hdg.trans one))
  let f := AdjoinRoot.mk g; let x := AdjoinRoot.root g
  have arrow (m s : ℕ) (hm : m < a.deg) (hs : s < len b) :
    f (pol b (v b a m (s + 1))) =
      f (pol b (v b a m s)) * f (pol b (if square b s then v b a m s else res b a m)) := by
    have e := eqSound (steps ⟨m, hm⟩ ⟨s, hs⟩)
    change ofCoeffList (mulL _ _) = ofCoeffList (addL (mulL _ _) _) at e
    rw [addP, mulP, mulP] at e; have u := congrArg f e
    have fg : f (pol b a.code) = 0 := AdjoinRoot.mk_self
    change f (pol b _ * pol b _) = f (pol b _ * pol b a.code + pol b _) at u
    rw [map_mul, map_add, map_mul, fg, mul_zero, zero_add] at u; exact u.symm
  have oneexp (m : ℕ) (hm : m < a.deg) (s : ℕ) (hs : s ≤ len b) :
    f (pol b (v b a m s)) = f (pol b (res b a m)) ^ expAt b s := by
    induction s with
    | zero => rw [show expAt b 0 = 1 by fin_cases b <;> rfl, pow_one]; rfl
    | succ s ih =>
      have lt : s < len b := by omega
      rw [arrow m s hm lt, ih (by omega)]
      have law :
        ∀ b : I,
          ∀ s : Fin (len b),
            expAt b (s.val + 1) =
              expAt b s.val + (if square b s.val then expAt b s.val else 1) :=
        by decide +kernel
      rw [law b ⟨s, lt⟩]; by_cases h : square b s = true
      · simp only [h, ↓reduceIte, pow_add, ih (by omega)]
      · simp only [ite_eq_right h, pow_succ]
  have powL (m : ℕ) (hm : m ≤ a.deg) : f (pol b (res b a m)) = x ^ ((p b) ^ m) := by
    induction m with
    | zero => rw [res, ite_eq_left rfl, readX, pow_zero, pow_one]; rfl
    | succ m ih =>
      have lt : m < a.deg := by omega
      have e := oneexp m lt (len b) le_rfl
      rw [show expAt b (len b) = p b by fin_cases b <;> rfl, ih (by omega), ← pow_mul, ←
        pow_succ] at e
      have h : v b a m (len b) = res b a (m + 1) := by
        unfold v res
        rw [ite_eq_right (by fin_cases b <;> decide : len b ≠ 0),
          ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      rwa [h] at e
  have card : Nat.card (K b) = p b := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
      (by omega : 0 < g.natDegree),
    hdg, card]
  constructor
  · apply AdjoinRoot.mk_eq_zero.mp; change f (X ^ ((p b) ^ a.deg) - X) = 0
    rw [map_sub, map_pow]; change x ^ ((p b) ^ a.deg) - x = 0
    rw [← powL a.deg le_rfl, finish, readX]; exact sub_self _
  · intro m hm hn; have lt : m < a.deg := by have := Nat.le_of_dvd hd hm; omega
    have pos : 0 < m := by
      by_contra! h; have e : m = 0 := by omega
      subst m; simp_all
    have be := eqSound (bez ⟨m, lt⟩ pos hm); let ab := a.bez.getD m (0, 0)
    change
      ofCoeffList (addL (mulL (read b ab.1) _) (mulL (read b ab.2) (subL _ _))) =
        ofCoeffList [1] at be
    rw [addP, mulP, mulP, subP] at be
    have e : f (pol b (res b a m)) = f (X ^ ((p b) ^ m)) := by
      rw [map_pow]
      exact powL _ lt.le
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp e
    refine ⟨pol b ab.1 + pol b ab.2 * q, pol b ab.2, ?_⟩
    change
      pol b ab.1 * g + pol b ab.2 * (pol b (res b a m) - pol b 64) = ofCoeffList [1] at be
    rw [readX] at be
    have h1 : (ofCoeffList [1] : (K b)[X]) = 1 := by simp [ofCoeffList_cons]
    rw [h1] at be; linear_combination be - pol b ab.2 * hq

private def size (i : I) : ℕ :=
  (![2, 3, 3] : I → ℕ) i + 1

private abbrev J (i : I) :=
  Fin (size i)

private def item (i : I) (j : J i) : Item :=
  (![#[⟨1, 68, #[], #[]⟩, ⟨1, 64, #[], #[]⟩,
            ⟨4, 19148873,
              #[0x1000000000000, 0x40000000000000, 0xc0000001100, 0x9000000000000,
                0x240000000000000, 0x240000003300, 0x30428c000000003, 0x40000000001243,
                0xc0000001100, 0x10a304000000001, 0xc0000000003049, 0x900000000c000,
                0x30428c000000003, 0x40000000001243, 0x3000000004000, 0x28c10a000000009,
                0xc0000000100, 0x9000000000000, 0x30428c000000003, 0x40000000280],
              #[(0, 0), (41731, 2384327), (45516, 1867913)]⟩],
          #[⟨1, 64, #[], #[]⟩, ⟨1, 69, #[], #[]⟩,
            ⟨2, 4166,
              #[0x48d000000001, 0x2cb000000001, 0x1c3000000007, 0x3cf000000007,
                0x40f000000010, 0x492000000010, 0x4e000000001, 0x200000000001,
                0x30f000000007, 0x100000000007, 0xd2000000010, 0x40000000010],
              #[(0, 0), (1, 645)]⟩,
            ⟨2, 4934,
              #[0x18d000000001, 0x2ca000000011, 0x3c1000000007, 0x3c500000000f,
                0x485000000010, 0x486000000012, 0x34b000000001, 0x200000000011,
                0x10f000000007, 0x10000000000f, 0x52000000010, 0x40000000012],
              #[(0, 0), (6, 202)]⟩],
          #[⟨1, 64, #[], #[]⟩,
            ⟨2, 4498,
              #[0x445000000001, 0x1500000000d, 0x540000000000, 0x594000000004,
                0xd2000000016, 0x201000000009, 0x591000000008, 0x192000000001,
                0x1500000000d, 0x8c000000000, 0x43000000004, 0x500000000016,
                0x3d6000000009, 0x40000000008],
              #[(0, 0), (18, 580)]⟩,
            ⟨4, 21779074,
              #[0x1000000000000, 0x112355000000001, 0x2d010f000000004, 0x448090000006201,
                0x1c91cc000000011, 0xe000000003003, 0x380000000000000, 0x1c928c00000c091,
                0x3d0508000003016, 0x3074d400000318d, 0x18f547000006201,
                0x59544100000f44b, 0x18b087000001214, 0x5523cf00000f1c4,
                0x495441000004354, 0x31650e000002145, 0x2d010f0000161d1,
                0x448090000006201, 0x10751100000c408, 0x59220e00001014b,
                0x2c51cc000002007, 0x54f4d00000064d2, 0x3cd405000004096,
                0x3074d4000004114, 0x18f547000006201, 0x34908a00001458e,
                0x483351000008347, 0x4000000e48a],
              #[(0, 0), (74316, 589952), (91342, 2912460)]⟩,
            ⟨4, 22304002,
              #[0x1000000000000, 0x920d5000000001, 0x590113000000002, 0x2c8092000001416,
                0x1d014100000000b, 0xe00000000300c, 0x380000000000000, 0x1d020100000c04b,
                0x4c4448000003008, 0x474d000000d34f, 0x30f545000001416, 0x45544c000007451,
                0x19150e00000d113, 0x3cd20d00000f3c5, 0x35544c000012315,
                0x30b28500000828c, 0x590113000013380, 0x2c8092000001416,
                0x10f50b000004488, 0x55220700001038b, 0x44a38c000010005, 0xc854400000d541,
                0x34d40e000009501, 0x474d000000e2c7, 0x30f545000001416, 0x49110a000014042,
                0x4d448a000002496, 0x400000010ce],
              #[(0, 0), (74636, 598543), (82442, 3723410)]⟩]]
        i).getD
    j.val default

private def factor (i : I) (j : J i) :=
  (read i (item i j).code)

private def mult (i : I) (j : J i) : ℕ :=
  (![#[1, 3, 1], #[2, 2, 2, 2], #[3, 1, 1, 1]] i).getD j.val 0

private def rank0 (i : I) (j : J i) : ℕ :=
  (![#[1, 1, 1], #[0, 1, 1, 1], #[1, 1, 1, 1]] i).getD j.val 0

private def rankS (i : I) (j : J i) : ℕ :=
  (![#[1, 0, 1], #[0, 1, 1, 1], #[0, 1, 1, 1]] i).getD j.val 0

private lemma valids : ∀ i : I, ∀ j : J i, valid i (item i j) := by decide +kernel

private def Hs (i : I) (k l : Fin 2) : List (K i) :=
  ((![#[[0, 8, 0, 0, 0, 0, 1], [6], [0, 0, 0, 8], [0, 0, 2]],
              #[[0, 0, 0, 0, 6, 0, 0, 0, 0, 1], [0, 15], [0, 10, 0, 0, 0, 0, 5],
                [0, 0, 0, 8]],
              #[[0, 10, 0, 0, 0, 0, 20, 0, 0, 0, 0, 1], [9],
                [0, 0, 0, 17, 0, 0, 0, 0, 12], [0, 0, 12]]]
            i).getD
        (2 * k.val + l.val) []).map
    Nat.cast

private noncomputable def coeffs {R : Type*} [CommRing R] (p : ℕ) (t : R) :
    Matrix (Fin 2) (Fin 2) R := fun k l =>
  ((X ^ 5 + C t * X ^ 2 + 1) ^ ((p - 1) / 2)).coeff (p * (l.val + 1) - (k.val + 1))

private lemma entries0 {R : Type*} [CommRing R] [CharP R 13] (t : R) :
    coeffs 13 t = !![8 * t ^ 1 + 1 * t ^ 6, 6; 8 * t ^ 3, 2 * t ^ 2] := by
  have z : (13 : R) = 0 := CharP.cast_eq_zero R 13
  have e :
    ((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 6 =
      C (1 * t ^ 0) * X ^ 0 + C (6 * t ^ 1) * X ^ 2 + C (15 * t ^ 2) * X ^ 4 +
                                                  C (6 * t ^ 0) * X ^ 5 +
                                                C (20 * t ^ 3) * X ^ 6 +
                                              C (30 * t ^ 1) * X ^ 7 +
                                            C (15 * t ^ 4) * X ^ 8 +
                                          C (60 * t ^ 2) * X ^ 9 +
                                        C (6 * t ^ 5 + 15 * t ^ 0) * X ^ 10 +
                                      C (60 * t ^ 3) * X ^ 11 +
                                    C (1 * t ^ 6 + 60 * t ^ 1) * X ^ 12 +
                                  C (30 * t ^ 4) * X ^ 13 +
                                C (90 * t ^ 2) * X ^ 14 +
                              C (6 * t ^ 5 + 20 * t ^ 0) * X ^ 15 +
                            C (60 * t ^ 3) * X ^ 16 +
                          C (60 * t ^ 1) * X ^ 17 +
                        C (15 * t ^ 4) * X ^ 18 +
                      C (60 * t ^ 2) * X ^ 19 +
                    C (15 * t ^ 0) * X ^ 20 +
                  C (20 * t ^ 3) * X ^ 21 +
                C (30 * t ^ 1) * X ^ 22 +
              C (15 * t ^ 2) * X ^ 24 +
            C (6 * t ^ 0) * X ^ 25 +
          C (6 * t ^ 1) * X ^ 27 +
        C (1 * t ^ 0) * X ^ 30 :=
    by simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  apply Matrix.ext; intro k l; fin_cases k <;> fin_cases l
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 6).coeff 12 = 8 * t ^ 1 + 1 * t ^ 6
    rw [e]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (4 * t ^ 1) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 6).coeff 25 = 6; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 6).coeff 11 = 8 * t ^ 3; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (4 * t ^ 3) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 6).coeff 24 = 2 * t ^ 2; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (1 * t ^ 2) * z

private lemma entries1 {R : Type*} [CommRing R] [CharP R 19] (t : R) :
    coeffs 19 t =
      !![6 * t ^ 4 + 1 * t ^ 9, 15 * t ^ 1; 10 * t ^ 1 + 5 * t ^ 6, 8 * t ^ 3] := by
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  have e :
    ((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 9 =
      C (1 * t ^ 0) * X ^ 0 + C (9 * t ^ 1) * X ^ 2 + C (36 * t ^ 2) * X ^ 4 +
                                                                                C
                                                                                    (9 *
                                                                                      t ^
                                                                                        0) *
                                                                                  X ^ 5 +
                                                                              C
                                                                                  (84 *
                                                                                    t ^
                                                                                      3) *
                                                                                X ^ 6 +
                                                                            C
                                                                                (72 *
                                                                                  t ^ 1) *
                                                                              X ^ 7 +
                                                                          C
                                                                              (126 *
                                                                                t ^ 4) *
                                                                            X ^ 8 +
                                                                        C (252 * t ^ 2) *
                                                                          X ^ 9 +
                                                                      C
                                                                          (126 * t ^ 5 +
                                                                            36 * t ^ 0) *
                                                                        X ^ 10 +
                                                                    C (504 * t ^ 3) *
                                                                      X ^ 11 +
                                                                  C
                                                                      (84 * t ^ 6 +
                                                                        252 * t ^ 1) *
                                                                    X ^ 12 +
                                                                C (630 * t ^ 4) * X ^ 13 +
                                                              C
                                                                  (36 * t ^ 7 +
                                                                    756 * t ^ 2) *
                                                                X ^ 14 +
                                                            C (504 * t ^ 5 + 84 * t ^ 0) *
                                                              X ^ 15 +
                                                          C (9 * t ^ 8 + 1260 * t ^ 3) *
                                                            X ^ 16 +
                                                        C (252 * t ^ 6 + 504 * t ^ 1) *
                                                          X ^ 17 +
                                                      C (1 * t ^ 9 + 1260 * t ^ 4) *
                                                        X ^ 18 +
                                                    C (72 * t ^ 7 + 1260 * t ^ 2) *
                                                      X ^ 19 +
                                                  C (756 * t ^ 5 + 126 * t ^ 0) * X ^ 20 +
                                                C (9 * t ^ 8 + 1680 * t ^ 3) * X ^ 21 +
                                              C (252 * t ^ 6 + 630 * t ^ 1) * X ^ 22 +
                                            C (1260 * t ^ 4) * X ^ 23 +
                                          C (36 * t ^ 7 + 1260 * t ^ 2) * X ^ 24 +
                                        C (504 * t ^ 5 + 126 * t ^ 0) * X ^ 25 +
                                      C (1260 * t ^ 3) * X ^ 26 +
                                    C (84 * t ^ 6 + 504 * t ^ 1) * X ^ 27 +
                                  C (630 * t ^ 4) * X ^ 28 +
                                C (756 * t ^ 2) * X ^ 29 +
                              C (126 * t ^ 5 + 84 * t ^ 0) * X ^ 30 +
                            C (504 * t ^ 3) * X ^ 31 +
                          C (252 * t ^ 1) * X ^ 32 +
                        C (126 * t ^ 4) * X ^ 33 +
                      C (252 * t ^ 2) * X ^ 34 +
                    C (36 * t ^ 0) * X ^ 35 +
                  C (84 * t ^ 3) * X ^ 36 +
                C (72 * t ^ 1) * X ^ 37 +
              C (36 * t ^ 2) * X ^ 39 +
            C (9 * t ^ 0) * X ^ 40 +
          C (9 * t ^ 1) * X ^ 42 +
        C (1 * t ^ 0) * X ^ 45 :=
    by simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  apply Matrix.ext; intro k l; fin_cases k <;> fin_cases l
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 9).coeff 18 = 6 * t ^ 4 + 1 * t ^ 9
    rw [e]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (66 * t ^ 4) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 9).coeff 37 = 15 * t ^ 1; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (3 * t ^ 1) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 9).coeff 17 = 10 * t ^ 1 + 5 * t ^ 6
    rw [e]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (13 * t ^ 6 + 26 * t ^ 1) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 9).coeff 36 = 8 * t ^ 3; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (4 * t ^ 3) * z

set_option maxHeartbeats 1600000 in
-- Expand the eleventh power and compare the four coefficients in characteristic 23.
private lemma entries2 {R : Type*} [CommRing R] [CharP R 23] (t : R) :
    coeffs 23 t =
      !![10 * t ^ 1 + 20 * t ^ 6 + 1 * t ^ 11, 9; 17 * t ^ 3 + 12 * t ^ 8, 12 * t ^ 2] := by
  have z : (23 : R) = 0 := CharP.cast_eq_zero R 23
  have e :
    ((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 11 =
      C (1 * t ^ 0) * X ^ 0 + C (11 * t ^ 1) * X ^ 2 + C (55 * t ^ 2) * X ^ 4 + C (11 * t ^
      0) * X ^ 5 + C (165 * t ^ 3) * X ^ 6 + C (110 * t ^ 1) * X ^ 7 + C (330 * t ^ 4) * X
      ^ 8 + C (495 * t ^ 2) * X ^ 9 + C (462 * t ^ 5 + 55 * t ^ 0) * X ^ 10 + C (1320 * t ^
      3) * X ^ 11 + C (462 * t ^ 6 + 495 * t ^ 1) * X ^ 12 + C (2310 * t ^ 4) * X ^ 13 + C
      (330 * t ^ 7 + 1980 * t ^ 2) * X ^ 14 + C (2772 * t ^ 5 + 165 * t ^ 0) * X ^ 15 + C
      (165 * t ^ 8 + 4620 * t ^ 3) * X ^ 16 + C (2310 * t ^ 6 + 1320 * t ^ 1) * X ^ 17 + C
      (55 * t ^ 9 + 6930 * t ^ 4) * X ^ 18 + C (1320 * t ^ 7 + 4620 * t ^ 2) * X ^ 19 + C
      (11 * t ^ 10 + 6930 * t ^ 5 + 330 * t ^ 0) * X ^ 20 + C (495 * t ^ 8 + 9240 * t ^ 3)
      * X ^ 21 + C (1 * t ^ 11 + 4620 * t ^ 6 + 2310 * t ^ 1) * X ^ 22 + C (110 * t ^ 9 +
      11550 * t ^ 4) * X ^ 23 + C (1980 * t ^ 7 + 6930 * t ^ 2) * X ^ 24 + C (11 * t ^ 10 +
      9240 * t ^ 5 + 462 * t ^ 0) * X ^ 25 + C (495 * t ^ 8 + 11550 * t ^ 3) * X ^ 26 + C
      (4620 * t ^ 6 + 2772 * t ^ 1) * X ^ 27 + C (55 * t ^ 9 + 11550 * t ^ 4) * X ^ 28 + C
      (1320 * t ^ 7 + 6930 * t ^ 2) * X ^ 29 + C (6930 * t ^ 5 + 462 * t ^ 0) * X ^ 30 + C
      (165 * t ^ 8 + 9240 * t ^ 3) * X ^ 31 + C (2310 * t ^ 6 + 2310 * t ^ 1) * X ^ 32 + C
      (6930 * t ^ 4) * X ^ 33 + C (330 * t ^ 7 + 4620 * t ^ 2) * X ^ 34 + C (2772 * t ^ 5 +
      330 * t ^ 0) * X ^ 35 + C (4620 * t ^ 3) * X ^ 36 + C (462 * t ^ 6 + 1320 * t ^ 1) *
      X ^ 37 + C (2310 * t ^ 4) * X ^ 38 + C (1980 * t ^ 2) * X ^ 39 + C (462 * t ^ 5 + 165
      * t ^ 0) * X ^ 40 + C (1320 * t ^ 3) * X ^ 41 + C (495 * t ^ 1) * X ^ 42 + C (330 * t
      ^ 4) * X ^ 43 + C (495 * t ^ 2) * X ^ 44 + C (55 * t ^ 0) * X ^ 45 + C (165 * t ^ 3)
      * X ^ 46 + C (110 * t ^ 1) * X ^ 47 + C (55 * t ^ 2) * X ^ 49 + C (11 * t ^ 0) * X ^
      50 + C (11 * t ^ 1) * X ^ 52 + C (1 * t ^ 0) * X ^ 55 :=
    by simp only [map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  apply Matrix.ext; intro k l; fin_cases k <;> fin_cases l
  · change
      (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 11).coeff 22 =
        10 * t ^ 1 + 20 * t ^ 6 + 1 * t ^ 11
    rw [e]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (200 * t ^ 6 + 100 * t ^ 1) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 11).coeff 45 = 9; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (2 * t ^ 0) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 11).coeff 21 = 17 * t ^ 3 + 12 * t ^ 8
    rw [e]; simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (21 * t ^ 8 + 401 * t ^ 3) * z
  · change (((X : R[X]) ^ 5 + C t * X ^ 2 + 1) ^ 11).coeff 44 = 12 * t ^ 2; rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]; norm_num
    linear_combination (21 * t ^ 2) * z

private lemma evfold {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : S)
    (v : List R) : eval₂ f t (ofCoeffList v) = v.foldr (fun a x => f a + t * x) 0 := by
  induction v with
  | nil => simp
  | cons a l ih =>
    simp only [ofCoeffList_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ih,
      List.foldr_cons]

private lemma formula (i : I) {R : Type*} [Field R] [CharP R (p i)] (t : R)
    (k l : Fin 2) :
    (coeffs (p i) t) k l =
      Polynomial.eval₂ (ZMod.castHom (dvd_refl (p i)) R) t (ofCoeffList (Hs i k l)) := by
  fin_cases i
  · have : CharP R 13 := ‹CharP R (p (0 : I))›; let f := ZMod.castHom (dvd_refl 13) R
    change coeffs 13 t k l = eval₂ f t (ofCoeffList (Hs 0 k l)); rw [entries0]
    fin_cases k <;> fin_cases l
    · change
        8 * t ^ 1 + 1 * t ^ 6 =
          eval₂ f t (ofCoeffList ([0, 8, 0, 0, 0, 0, 1] : List (ZMod 13)))
      rw [evfold]; simp [show f 8 = (8 : R) from map_ofNat f 8]; ring
    · change 6 = eval₂ f t (ofCoeffList ([6] : List (ZMod 13)))
      rw [evfold]; simp [show f 6 = (6 : R) from map_ofNat f 6]
    · change 8 * t ^ 3 = eval₂ f t (ofCoeffList ([0, 0, 0, 8] : List (ZMod 13)))
      rw [evfold]; simp [show f 8 = (8 : R) from map_ofNat f 8]; ring
    · change 2 * t ^ 2 = eval₂ f t (ofCoeffList ([0, 0, 2] : List (ZMod 13)))
      rw [evfold]; simp [show f 2 = (2 : R) from map_ofNat f 2]; ring
  · have : CharP R 19 := ‹CharP R (p (1 : I))›; let f := ZMod.castHom (dvd_refl 19) R
    change coeffs 19 t k l = eval₂ f t (ofCoeffList (Hs 1 k l)); rw [entries1]
    fin_cases k <;> fin_cases l
    · change
        6 * t ^ 4 + 1 * t ^ 9 =
          eval₂ f t (ofCoeffList ([0, 0, 0, 0, 6, 0, 0, 0, 0, 1] : List (ZMod 19)))
      rw [evfold]; simp [show f 6 = (6 : R) from map_ofNat f 6]; ring
    · change 15 * t ^ 1 = eval₂ f t (ofCoeffList ([0, 15] : List (ZMod 19)))
      rw [evfold]; simp [show f 15 = (15 : R) from map_ofNat f 15]; ring
    · change
        10 * t ^ 1 + 5 * t ^ 6 =
          eval₂ f t (ofCoeffList ([0, 10, 0, 0, 0, 0, 5] : List (ZMod 19)))
      rw [evfold]
      simp [show f 5 = (5 : R) from map_ofNat f 5,
        show f 10 = (10 : R) from map_ofNat f 10]
      ring
    · change 8 * t ^ 3 = eval₂ f t (ofCoeffList ([0, 0, 0, 8] : List (ZMod 19)))
      rw [evfold]; simp [show f 8 = (8 : R) from map_ofNat f 8]; ring
  · have : CharP R 23 := ‹CharP R (p (2 : I))›; let f := ZMod.castHom (dvd_refl 23) R
    change coeffs 23 t k l = eval₂ f t (ofCoeffList (Hs 2 k l)); rw [entries2]
    fin_cases k <;> fin_cases l
    · change
        10 * t ^ 1 + 20 * t ^ 6 + 1 * t ^ 11 =
          eval₂ f t
            (ofCoeffList ([0, 10, 0, 0, 0, 0, 20, 0, 0, 0, 0, 1] : List (ZMod 23)))
      rw [evfold]
      simp [show f 10 = (10 : R) from map_ofNat f 10,
        show f 20 = (20 : R) from map_ofNat f 20]
      ring
    · change 9 = eval₂ f t (ofCoeffList ([9] : List (ZMod 23)))
      rw [evfold]; simp [show f 9 = (9 : R) from map_ofNat f 9]
    · change
        17 * t ^ 3 + 12 * t ^ 8 =
          eval₂ f t (ofCoeffList ([0, 0, 0, 17, 0, 0, 0, 0, 12] : List (ZMod 23)))
      rw [evfold]
      simp [show f 12 = (12 : R) from map_ofNat f 12,
        show f 17 = (17 : R) from map_ofNat f 17]
      ring
    · change 12 * t ^ 2 = eval₂ f t (ofCoeffList ([0, 0, 12] : List (ZMod 23)))
      rw [evfold]; simp [show f 12 = (12 : R) from map_ofNat f 12]; ring

private noncomputable def HM (i : I) : Matrix (Fin 2) (Fin 2) (K i)[X] := fun k l =>
  ofCoeffList (Hs i k l)

private lemma rankTwo {R : Type*} [Field R] [DecidableEq R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.rank = (if M.det ≠ 0 then 2 else if M = 0 then 0 else 1) := by
  split_ifs with d z
  · exact Matrix.rank_of_det_ne_zero d
  · rw [z, Matrix.rank_zero]
  · have not2 : M.rank ≠ 2 := by
      intro e; apply d; apply isUnit_iff_ne_zero.mp
      apply (Matrix.isUnit_iff_isUnit_det M).mp
      apply Matrix.mulVec_surjective_iff_isUnit.mp
      apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr; exact e
    have nz : M.rank ≠ 0 := by
      intro e; apply z
      rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at e
      apply Matrix.ext; intro i j
      have c : M.col j ∈ Submodule.span R (Set.range M.col) :=
        Submodule.subset_span (Set.mem_range_self j)
      rw [e] at c; change M.col j = 0 at c; exact congrFun c i
    have h := M.rank_le_card_width; change M.rank ≤ 2 at h; omega

private def powL {R : Type*} [CommRing R] (a : List R) : ℕ → List R
  | 0 => [1]
  | n + 1 => mulL a (powL a n)

private lemma powP {R : Type*} [CommRing R] (a : List R) (n : ℕ) :
    ofCoeffList (powL a n) = (ofCoeffList a) ^ n := by
  induction n with
  | zero => simp [powL, ofCoeffList_cons]
  | succ n ih => rw [powL, mulP, ih, pow_succ']

private def prodL {R : Type*} [CommRing R] : List (List R) → List R
  | [] => [1]
  | a :: l => mulL a (prodL l)

private lemma prodP {R : Type*} [CommRing R] (l : List (List R)) :
    ofCoeffList (prodL l) = (l.map ofCoeffList).prod := by
  induction l with
  | nil => simp [prodL, ofCoeffList_cons]
  | cons a l ih => rw [prodL, mulP, ih, List.map_cons, List.prod_cons]

private def detL (i : I) : List (K i) :=
  subL (mulL (Hs i 0 0) (Hs i 1 1)) (mulL (Hs i 0 1) (Hs i 1 0))

private def stableL (i : I) (k l : Fin 2) : List (K i) :=
  addL (mulL (Hs i k 0) (powL (Hs i 0 l) (p i))) (mulL (Hs i k 1) (powL (Hs i 1 l) (p i)))

private def discL (i : I) : List (K i) :=
  [3125, 0, 0, 0, 0, 108]

private def lead : I → ℕ :=
  ![2, 8, 12]

private lemma detPoly (i : I) : ofCoeffList (detL i) = (HM i).det := by
  rw [det_fin_two, detL, subP, mulP, mulP]; rfl

private lemma facs (i : I) :
    (HM i).det = C (lead i : K i) * ∏ j : J i, ((ofCoeffList (factor i j)) ^ mult i j) := by
  let xs := List.ofFn fun j : J i => powL (factor i j) (mult i j)
  have h :
    ∀ i : I,
      eqL (detL i)
          ((prodL (List.ofFn (fun j : J i => powL (factor i j) (mult i j)))).map
            ((lead i : K i) * ·)) =
        true :=
    by decide +kernel
  rw [← detPoly]; have e := eqSound (h i)
  rw [ofCoeffList_map_mul, prodP, List.map_ofFn, List.prod_ofFn] at e
  simpa only [Function.comp_def, powP] using e

private def ent (i : I) (t : Fin 9) : List (K i) :=
  if t.val = 8 then discL i
  else
    if t.val < 4 then Hs i (Fin.ofNat 2 (t.val / 2)) (Fin.ofNat 2 (t.val % 2))
    else stableL i (Fin.ofNat 2 ((t.val - 4) / 2)) (Fin.ofNat 2 (t.val % 2))

private structure Bezout where
  a : List ℕ
  b : List ℕ
  deriving Inhabited

private def cert (i : I) (j : J i) (k : Fin 9) : Bezout :=
  ((![#[#[⟨[5], [10, 7, 8, 11, 7, 8]⟩, ⟨[11], []⟩, ⟨[5], [10, 4, 12]⟩, ⟨[11], [10, 4]⟩,
                  ⟨[5],
                    [10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 10, 4, 12, 10, 4,
                      2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 10, 4,
                      12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4,
                      12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4,
                      12, 10, 7, 8, 11, 7, 8]⟩,
                  ⟨[11],
                    [10, 2, 6, 5, 2, 6, 8, 11, 7, 8, 11, 7, 8, 11, 7, 8, 11, 7, 8, 11, 7,
                      8, 11, 7, 8, 11]⟩,
                  ⟨[5],
                    [10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 2, 6, 5,
                      2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2, 6, 5, 2,
                      12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4,
                      12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4, 12, 10, 4,
                      12, 10, 4, 12]⟩,
                  ⟨[11],
                    [10, 4, 12, 8, 11, 7, 8, 11, 7, 8, 11, 7, 8, 11, 7, 8, 11, 7, 8, 11,
                      7, 8, 11, 7, 8, 11, 7, 8]⟩,
                  ⟨[10], [4, 12, 10, 4, 12]⟩],
                #[⟨[8, 0, 0, 0, 0, 1], []⟩, ⟨[11], []⟩, ⟨[0, 0, 8], []⟩, ⟨[0, 2], []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 8, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1],
                    []⟩,
                  ⟨[9, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 12],
                    []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
                    []⟩,
                  ⟨[0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 4],
                    []⟩,
                  ⟨[8], [0, 0, 0, 0, 7]⟩],
                #[⟨[8, 11, 7, 8], [3, 7, 0, 0, 0, 5]⟩, ⟨[11], []⟩, ⟨[0, 0, 6], [3, 4]⟩,
                  ⟨[0, 0, 0, 11], [3, 4]⟩,
                  ⟨[0, 2],
                    [3, 4, 0, 0, 0, 1, 10, 0, 0, 0, 9, 12, 0, 0, 0, 9, 12, 0, 0, 0, 7, 5,
                      0, 0, 0, 11, 6, 0, 0, 0, 8, 2, 0, 0, 0, 7, 5, 0, 0, 0, 9, 12, 0, 0,
                      0, 3, 4, 0, 0, 0, 1, 10, 0, 0, 0, 9, 12, 0, 0, 0, 3, 4, 0, 0, 0, 1,
                      10, 0, 0, 0, 9, 12, 0, 0, 0, 3, 4, 0, 0, 0, 5, 11]⟩,
                  ⟨[2, 6, 5, 2],
                    [3, 2, 0, 0, 0, 7, 8, 0, 0, 0, 2, 7, 0, 0, 0, 5, 11, 0, 0, 0, 6, 8, 0,
                      0, 0, 2]⟩,
                  ⟨[8, 11, 7, 8],
                    [3, 4, 0, 0, 0, 1, 10, 0, 0, 0, 9, 12, 0, 0, 0, 3, 2, 0, 0, 0, 7, 5,
                      0, 0, 0, 11, 6, 0, 0, 0, 8, 2, 0, 0, 0, 7, 5, 0, 0, 0, 11, 12, 0, 0,
                      0, 3, 4, 0, 0, 0, 1, 10, 0, 0, 0, 9, 12, 0, 0, 0, 3, 4, 0, 0, 0, 1,
                      10, 0, 0, 0, 9, 12, 0, 0, 0, 3, 4, 0, 0, 0, 1]⟩,
                  ⟨[0, 0, 8],
                    [3, 4, 0, 0, 0, 6, 8, 0, 0, 0, 2, 7, 0, 0, 0, 5, 11, 0, 0, 0, 6, 8, 0,
                      0, 0, 2, 7]⟩,
                  ⟨[10], [9, 12]⟩]],
              #[#[⟨[0, 0, 0, 6, 0, 0, 0, 0, 1], []⟩, ⟨[15], []⟩,
                  ⟨[10, 0, 0, 0, 0, 5], []⟩, ⟨[0, 0, 8], []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1],
                    []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14,
                      0, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
                    []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 5],
                    []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0,
                      0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7],
                    []⟩,
                  ⟨[17], [0, 0, 0, 0, 7]⟩],
                #[⟨[16], [4, 3, 7, 10, 13, 5, 18, 4, 3]⟩, ⟨[1], [4]⟩,
                  ⟨[5], [4, 12, 9, 2, 11, 13]⟩, ⟨[11], [4, 3, 7]⟩,
                  ⟨[10],
                    [4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3,
                      11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11,
                      13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13,
                      5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13, 5,
                      18, 4, 3, 11, 13, 5, 18, 4, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2,
                      11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11,
                      15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15,
                      16, 12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16,
                      12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12,
                      9, 2, 11, 1, 15, 16, 12, 9]⟩,
                  ⟨[3],
                    [4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3,
                      7, 10, 17, 11, 13, 5, 18, 4, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14,
                      1, 15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1]⟩,
                  ⟨[15],
                    [4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3,
                      7, 10, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11,
                      13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13,
                      5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13, 5, 9,
                      2, 11, 13, 5, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11,
                      13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13,
                      5, 12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16,
                      12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12,
                      9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 17,
                      8, 6, 14, 1]⟩,
                  ⟨[14],
                    [4, 3, 7, 10, 17, 8, 6, 14, 1, 15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3,
                      5, 18, 4, 3, 7, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1,
                      15, 16, 12, 9, 2, 11, 13, 5, 18, 4, 3, 7, 10, 17, 8, 6, 14, 1, 15,
                      16]⟩,
                  ⟨[16], [17, 8, 6, 14, 1]⟩],
                #[⟨[0, 12], [16, 10, 2, 17, 0, 1, 3, 12, 7]⟩, ⟨[4, 4], [16]⟩,
                  ⟨[1, 1], [16, 2, 8, 11, 0, 14]⟩, ⟨[8, 14], [16, 10, 2]⟩,
                  ⟨[10],
                    [16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 16, 3, 0,
                      6, 18, 15, 4, 0, 12, 17, 11, 8, 0, 5, 15, 3, 16, 0, 10, 11, 6, 13,
                      0, 1, 3, 12, 7, 0, 2, 6, 5, 14, 0, 4, 12, 10, 9, 0, 8, 5, 1, 18, 0,
                      16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 16, 3, 0,
                      6, 18, 15, 4, 0, 2, 6, 5, 14, 0, 4, 12, 10, 9, 0, 8, 5, 1, 18, 0,
                      16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 3, 9, 17, 2, 0,
                      6, 18, 15, 4, 0, 12, 17, 11, 8, 0, 5, 15, 3, 16, 0, 10, 11, 6, 13,
                      0, 1, 3, 12, 7, 0, 2, 6, 5, 14, 0, 4, 12, 10, 9, 0, 8, 5, 1, 18, 0,
                      16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 4, 12, 10, 9]⟩,
                  ⟨[16, 9],
                    [16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 16, 3, 0,
                      9, 8, 13, 13, 0, 1, 3, 12, 5, 0, 15, 7, 9, 10, 0, 11, 14, 18, 1, 0,
                      3, 9, 17, 2, 0, 6, 18, 15, 4, 0, 12, 17, 11, 8, 0, 5, 15, 3]⟩,
                  ⟨[16, 12],
                    [16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 16, 3, 0,
                      9, 8, 15, 4, 0, 12, 17, 11, 8, 0, 5, 15, 3, 16, 0, 10, 11, 6, 13, 0,
                      1, 3, 12, 7, 0, 2, 6, 5, 14, 0, 4, 12, 10, 9, 0, 8, 5, 1, 18, 0, 16,
                      10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 8, 11, 0, 14,
                      4, 12, 7, 0, 2, 6, 5, 14, 0, 4, 12, 10, 9, 0, 8, 5, 1, 18, 0, 16,
                      10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 17, 2, 0, 6,
                      18, 15, 4, 0, 12, 17, 11, 8, 0, 5, 15, 3, 16, 0, 10, 11, 6, 13, 0,
                      1, 3, 12, 7, 0, 2, 6, 5, 14, 0, 4, 12, 10, 9, 0, 8, 5, 1, 18, 0, 16,
                      10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 13, 6, 0, 18, 16]⟩,
                  ⟨[14],
                    [16, 10, 2, 17, 0, 13, 1, 4, 15, 0, 7, 2, 8, 11, 0, 14, 4, 16, 3, 0,
                      1, 3, 12, 7, 0, 17, 13, 14, 5, 0, 15, 7, 9, 10, 0, 11, 14, 18, 1, 0,
                      3, 9, 17, 2, 0, 6, 18, 15, 4, 0, 12, 17, 11, 8, 0, 5, 15, 3, 16]⟩,
                  ⟨[16], [11, 14, 18, 1]⟩],
                #[⟨[0, 12], [16, 16, 7, 17, 0, 1, 1, 4, 7]⟩, ⟨[14, 4], [16]⟩,
                  ⟨[13, 1], [16, 7, 9, 11, 0, 14]⟩, ⟨[8, 11], [16, 16, 7]⟩,
                  ⟨[10],
                    [16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 18, 3,
                      0, 6, 6, 5, 4, 0, 12, 12, 10, 8, 0, 5, 5, 1, 16, 0, 10, 10, 2, 13,
                      0, 1, 1, 4, 7, 0, 2, 2, 8, 14, 0, 4, 4, 16, 9, 0, 8, 8, 13, 18, 0,
                      16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 18, 3,
                      0, 6, 6, 5, 4, 0, 2, 2, 8, 14, 0, 4, 4, 16, 9, 0, 8, 8, 13, 18, 0,
                      16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 3, 3, 12, 2, 0,
                      6, 6, 5, 4, 0, 12, 12, 10, 8, 0, 5, 5, 1, 16, 0, 10, 10, 2, 13, 0,
                      1, 1, 4, 7, 0, 2, 2, 8, 14, 0, 4, 4, 16, 9, 0, 8, 8, 13, 18, 0, 16,
                      16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 4, 4, 16, 9]⟩,
                  ⟨[16, 3],
                    [16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 18, 3,
                      0, 9, 9, 17, 13, 0, 1, 1, 4, 5, 0, 15, 15, 3, 10, 0, 11, 11, 6, 1,
                      0, 3, 3, 12, 2, 0, 6, 6, 5, 4, 0, 12, 12, 10, 8, 0, 5, 5, 1]⟩,
                  ⟨[18, 4],
                    [16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 18, 3,
                      0, 9, 9, 5, 4, 0, 12, 12, 10, 8, 0, 5, 5, 1, 16, 0, 10, 10, 2, 13,
                      0, 1, 1, 4, 7, 0, 2, 2, 8, 14, 0, 4, 4, 16, 9, 0, 8, 8, 13, 18, 0,
                      16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 9, 11,
                      0, 14, 14, 4, 7, 0, 2, 2, 8, 14, 0, 4, 4, 16, 9, 0, 8, 8, 13, 18, 0,
                      16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 12, 2,
                      0, 6, 6, 5, 4, 0, 12, 12, 10, 8, 0, 5, 5, 1, 16, 0, 10, 10, 2, 13,
                      0, 1, 1, 4, 7, 0, 2, 2, 8, 14, 0, 4, 4, 16, 9, 0, 8, 8, 13, 18, 0,
                      16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 17, 6, 0, 18, 18]⟩,
                  ⟨[14],
                    [16, 16, 7, 17, 0, 13, 13, 14, 15, 0, 7, 7, 9, 11, 0, 14, 14, 18, 3,
                      0, 1, 1, 4, 7, 0, 17, 17, 11, 5, 0, 15, 15, 3, 10, 0, 11, 11, 6, 1,
                      0, 3, 3, 12, 2, 0, 6, 6, 5, 4, 0, 12, 12, 10, 8, 0, 5, 5, 1, 16]⟩,
                  ⟨[16], [11, 11, 6, 1]⟩]],
              #[#[⟨[10, 0, 0, 0, 0, 20, 0, 0, 0, 0, 1], []⟩, ⟨[18], []⟩,
                  ⟨[0, 0, 17, 0, 0, 0, 0, 12], []⟩, ⟨[0, 12], []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      8, 0, 0, 0, 0, 16, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 16, 0, 0, 0, 0, 9, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 10, 0, 0, 0, 0, 20, 0, 0, 0, 0, 1],
                    []⟩,
                  ⟨[21, 0, 0, 0, 0, 19, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      16],
                    []⟩,
                  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 9, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 18, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 17, 0, 0, 0, 0, 12],
                    []⟩,
                  ⟨[0, 0, 15, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                      0, 6],
                    []⟩,
                  ⟨[15], [0, 0, 0, 0, 13]⟩],
                #[⟨[12], [9, 21, 4, 9, 7, 1, 0, 14, 3, 11]⟩, ⟨[18], []⟩,
                  ⟨[12, 4], [9, 20, 12, 4, 7, 0, 6, 21]⟩, ⟨[18, 6], [9, 20]⟩,
                  ⟨[12, 15],
                    [9, 20, 12, 0, 7, 13, 17, 0, 8, 5, 3, 0, 19, 9, 10, 0, 2, 7, 18, 0,
                      22, 8, 14, 0, 22, 9, 6, 9, 12, 4, 0, 10, 12, 21, 1, 17, 16, 18, 11,
                      3, 15, 14, 6, 10, 4, 16, 20, 18, 21, 15, 13, 14, 1, 4, 5, 16, 11,
                      21, 9, 15, 6, 1, 7, 4, 20, 11, 8, 21, 13, 19, 6, 11, 19, 2, 20, 6,
                      2, 22, 13, 20, 22, 12, 5, 13, 12, 17, 9, 5, 17, 3, 7, 9, 3, 10, 8,
                      7, 10, 18, 19, 8, 18, 14, 2, 19, 14, 16, 22, 2, 16, 15, 12, 22, 15,
                      4, 17, 12, 4, 21, 3, 17, 21, 1, 10, 3, 1, 11, 18, 10, 11, 6, 14, 18,
                      6, 20, 16, 14, 20, 13, 15, 13, 16, 8, 22, 5, 9, 2, 18, 22, 7, 1, 12,
                      10, 19, 11, 17, 18, 2, 6, 3, 14, 22, 20, 10, 16, 12, 13, 18, 15, 17,
                      5, 14, 4, 3, 9, 16, 21, 10, 7, 15, 1, 18, 8, 4, 11, 11, 22, 1, 1, 6,
                      12, 11, 11, 20, 17, 6, 6, 13, 3, 20, 20, 5, 10, 13, 13, 9, 18, 5, 5,
                      7, 14, 9, 9, 8, 16, 7, 7, 19, 15, 8, 8, 2, 4, 19, 19, 22, 21, 2, 2,
                      12, 1, 22, 22, 17, 11, 12, 12, 3, 6, 17, 17, 10, 20, 3, 3, 18, 13,
                      10, 10, 14, 5, 18, 18, 16, 9, 15, 13, 14, 1, 4, 7, 14, 9, 9, 8]⟩,
                  ⟨[18, 11],
                    [9, 22, 10, 21, 18, 12, 22, 20, 10, 16, 12, 4, 4, 1, 2, 21, 21, 11,
                      22, 1, 1, 6, 12, 11, 11, 20, 17, 6, 6, 13, 3, 20, 20, 5, 10, 13, 13,
                      9, 18, 5, 5, 7, 14, 9, 9, 8]⟩,
                  ⟨[14, 12],
                    [9, 20, 12, 0, 7, 13, 17, 0, 8, 5, 3, 0, 19, 9, 10, 0, 2, 7, 18, 0,
                      22, 8, 14, 0, 12, 19, 9, 4, 2, 17, 7, 12, 14, 10, 1, 17, 16, 18, 11,
                      3, 15, 14, 6, 10, 4, 16, 20, 18, 21, 15, 13, 14, 1, 4, 5, 16, 11,
                      21, 9, 15, 6, 1, 7, 4, 20, 11, 8, 21, 13, 6, 19, 11, 19, 2, 20, 6,
                      2, 22, 13, 20, 22, 12, 5, 13, 12, 17, 9, 5, 17, 3, 7, 9, 3, 10, 8,
                      7, 10, 18, 19, 8, 18, 14, 2, 19, 14, 16, 22, 2, 16, 15, 12, 22, 15,
                      4, 17, 12, 4, 21, 3, 17, 21, 1, 10, 3, 1, 11, 18, 10, 11, 6, 14, 18,
                      6, 20, 16, 14, 20, 13, 15, 16, 13, 14, 12, 8, 12, 16, 22, 3, 8, 1,
                      12, 10, 19, 11, 17, 18, 2, 6, 3, 14, 22, 20, 10, 16, 12, 13, 18, 15,
                      17, 5, 14, 4, 3, 9, 16, 21, 10, 7, 15, 1, 18, 8, 4, 11, 14, 19, 1,
                      1, 6, 12, 11, 11, 20, 17, 6, 6, 13, 3, 20, 20, 5, 10, 13, 13, 9, 18,
                      5, 5, 7, 14, 9, 9, 8, 16, 7, 7, 19, 15, 8, 8, 2, 4, 19, 19, 22, 21,
                      2, 2, 12, 1, 22, 22, 17, 11, 12, 12, 3, 6, 17, 17, 10, 20, 3, 3, 18,
                      13, 10, 10, 14, 5, 18, 18, 16, 9, 14, 14, 12, 12, 3, 6, 17]⟩,
                  ⟨[21, 18],
                    [9, 20, 12, 17, 17, 10, 20, 3, 15, 21, 19, 4, 4, 1, 2, 21, 21, 11, 22,
                      1, 1, 6, 12, 11, 11, 20, 17, 6, 6, 13, 3, 20, 20, 5, 10, 13, 13, 9,
                      18, 5, 5, 7, 14, 9, 9, 8, 16, 7]⟩,
                  ⟨[3, 10], [21, 10, 7, 15, 1]⟩],
                #[⟨[12, 14, 7, 22], [12, 18, 17, 20, 19, 18, 4, 7, 15, 20, 1]⟩,
                  ⟨[18], []⟩, ⟨[0, 0, 7], [12, 9, 17, 20, 19, 9, 8]⟩,
                  ⟨[22, 6, 2, 5], [12, 9]⟩,
                  ⟨[8, 10, 6, 20],
                    [12, 9, 17, 20, 19, 11, 21, 22, 11, 7, 17, 12, 21, 22, 14, 3, 18, 0,
                      0, 0, 14, 22, 16, 8, 17, 14, 21, 17, 20, 1, 15, 21, 0, 0, 6, 13, 5,
                      4, 2, 18, 14, 2, 13, 18, 1, 21, 14, 20, 10, 21, 18, 17, 22, 11, 7,
                      19, 2, 20, 10, 21, 1, 10, 19, 21, 5, 13, 1, 8, 4, 22, 16, 8, 19, 21,
                      5, 14, 19, 19, 21, 5, 20, 12, 16, 8, 3, 14, 11, 4, 2, 18, 11, 17, 3,
                      13, 2, 1, 3, 3, 13, 2, 8, 14, 11, 17, 15, 1, 9, 20, 10, 21, 9, 16,
                      15, 19, 10, 5, 15, 15, 19, 10, 17, 1, 9, 16, 6, 5, 22, 8, 4, 13, 22,
                      11, 6, 3, 4, 2, 6, 6, 3, 9, 3, 21, 20, 10, 8, 0, 9, 14, 7, 6, 14, 0,
                      15, 19, 10, 13, 21, 11, 17, 15, 9, 15, 16, 8, 3, 1, 7, 22, 11, 7, 1,
                      0, 6, 3, 4, 19, 13, 9, 16, 6, 22, 6, 11, 17, 20, 15, 5, 16, 8, 3, 6,
                      5, 8, 4, 13, 19, 3, 19, 21, 5, 5, 18, 12, 6, 8, 6, 2, 11, 17, 15, 7,
                      2, 17, 20, 19, 3, 15, 3, 13, 2, 2, 21, 14, 7, 17, 7, 10, 9, 16, 6,
                      12, 10, 16, 8, 3, 15, 6, 15, 19, 10, 10, 13, 1, 12, 16, 12, 4, 22,
                      11, 7, 14, 4, 11, 17, 21, 18, 17, 22, 11, 19, 20, 22, 6, 3]⟩,
                  ⟨[22, 2, 13, 11],
                    [12, 8, 1, 12, 16, 3, 1, 6, 3, 4, 7, 20, 18, 9, 12, 1, 20, 9, 16, 6,
                      7, 12, 7, 15, 20, 20, 3, 2, 1, 9, 1, 8, 21, 22, 14, 5, 8, 22, 11, 7,
                      12, 14, 12, 6, 8, 8]⟩,
                  ⟨[10, 20, 21, 17],
                    [12, 9, 17, 20, 19, 11, 21, 22, 11, 7, 17, 12, 21, 22, 14, 3, 18, 0,
                      0, 0, 14, 22, 16, 8, 3, 9, 14, 15, 19, 10, 6, 8, 9, 16, 6, 13, 5, 4,
                      2, 18, 14, 2, 13, 18, 1, 21, 14, 20, 10, 21, 18, 17, 22, 11, 7, 19,
                      2, 20, 10, 21, 1, 10, 19, 21, 5, 13, 1, 8, 4, 13, 21, 8, 19, 21, 5,
                      14, 19, 19, 21, 5, 20, 12, 16, 8, 3, 14, 11, 4, 2, 18, 11, 17, 3,
                      13, 2, 1, 3, 3, 13, 2, 8, 14, 11, 17, 15, 1, 9, 20, 10, 21, 9, 16,
                      15, 19, 10, 5, 15, 15, 19, 10, 17, 1, 9, 16, 6, 5, 22, 8, 4, 13, 22,
                      11, 6, 3, 4, 2, 6, 6, 3, 4, 16, 7, 16, 8, 3, 5, 6, 9, 16, 6, 14, 0,
                      15, 19, 10, 13, 21, 11, 17, 15, 9, 15, 16, 8, 3, 1, 7, 22, 11, 7, 1,
                      0, 6, 3, 4, 19, 13, 9, 16, 6, 22, 6, 11, 17, 15, 5, 5, 16, 8, 3, 6,
                      5, 8, 4, 13, 19, 3, 19, 21, 5, 5, 18, 12, 6, 8, 6, 2, 11, 17, 15, 7,
                      2, 17, 20, 19, 3, 15, 3, 13, 2, 2, 21, 14, 7, 17, 7, 10, 9, 16, 6,
                      12, 10, 16, 8, 3, 15, 6, 15, 19, 10, 10, 13, 1, 12, 16, 12, 4, 22,
                      11, 7, 14, 4, 11, 17, 15, 6, 14, 8, 4, 13, 3]⟩,
                  ⟨[17, 8, 8, 6],
                    [12, 9, 17, 19, 10, 10, 13, 1, 14, 11, 14, 20, 18, 9, 12, 1, 20, 9,
                      16, 6, 7, 12, 7, 15, 20, 20, 3, 2, 1, 9, 1, 8, 21, 22, 14, 5, 8, 22,
                      11, 7, 12, 14, 12, 6, 8, 8, 15, 10]⟩,
                  ⟨[20, 3, 12, 14], [19, 13, 9, 16, 6]⟩],
                #[⟨[12, 5, 7, 11], [12, 4, 20, 20, 15, 2, 5, 15, 15, 17, 12]⟩, ⟨[18], []⟩,
                  ⟨[0, 0, 7], [12, 18, 20, 20, 15, 16, 8]⟩, ⟨[11, 6, 2, 10], [12, 18]⟩,
                  ⟨[16, 1, 3, 20],
                    [12, 18, 20, 20, 15, 18, 11, 11, 11, 14, 22, 15, 22, 22, 5, 13, 18, 0,
                      0, 0, 14, 21, 8, 8, 11, 13, 7, 20, 20, 2, 19, 21, 0, 0, 12, 14, 22,
                      2, 2, 13, 17, 17, 18, 18, 2, 2, 7, 10, 10, 19, 10, 7, 11, 11, 14, 1,
                      18, 10, 10, 19, 16, 16, 21, 21, 10, 10, 12, 4, 4, 21, 12, 14, 21,
                      21, 10, 11, 2, 21, 21, 10, 17, 11, 8, 8, 6, 3, 5, 2, 2, 13, 14, 1,
                      13, 13, 4, 9, 10, 13, 13, 4, 16, 9, 17, 17, 7, 15, 2, 10, 10, 19, 1,
                      5, 19, 19, 20, 22, 4, 19, 19, 20, 11, 22, 16, 16, 12, 6, 10, 4, 4,
                      3, 5, 2, 3, 3, 8, 18, 20, 3, 3, 18, 16, 14, 10, 10, 16, 9, 11, 7, 7,
                      12, 15, 12, 19, 19, 20, 7, 16, 17, 17, 7, 0, 14, 8, 8, 6, 13, 20,
                      11, 11, 14, 6, 14, 3, 3, 8, 12, 11, 16, 16, 12, 0, 1, 17, 17, 17, 3,
                      4, 8, 8, 6, 18, 16, 4, 4, 3, 2, 9, 21, 21, 10, 2, 0, 6, 6, 16, 15,
                      20, 17, 17, 7, 21, 11, 20, 20, 15, 10, 22, 13, 13, 4, 10, 0, 7, 7,
                      11, 6, 8, 16, 16, 12, 13, 9, 8, 8, 6, 4, 18, 19, 19, 20, 4, 0, 12,
                      12, 9, 7, 17, 11, 11, 14, 19, 22, 17, 17, 19, 10, 7, 11, 11, 15, 4,
                      13, 3, 3]⟩,
                  ⟨[0, 15, 4, 9],
                    [12, 18, 12, 12, 9, 21, 15, 3, 3, 8, 0, 16, 9, 9, 1, 3, 18, 16, 16,
                      12, 8, 13, 15, 15, 17, 8, 0, 1, 1, 18, 14, 11, 22, 22, 5, 15, 21,
                      11, 11, 14, 17, 19, 6, 6, 16, 17]⟩,
                  ⟨[9, 6, 7, 5],
                    [12, 18, 20, 20, 15, 18, 11, 11, 11, 14, 22, 15, 22, 22, 5, 13, 18, 0,
                      0, 0, 14, 21, 8, 8, 6, 21, 3, 19, 19, 20, 0, 6, 16, 16, 12, 14, 22,
                      2, 2, 13, 17, 17, 18, 18, 2, 2, 7, 10, 10, 19, 10, 7, 11, 11, 14, 1,
                      18, 10, 10, 19, 16, 16, 21, 21, 10, 10, 12, 4, 4, 3, 4, 14, 21, 21,
                      10, 11, 2, 21, 21, 10, 17, 11, 8, 8, 6, 3, 5, 2, 2, 13, 14, 1, 13,
                      13, 4, 9, 10, 13, 13, 4, 16, 9, 17, 17, 7, 15, 2, 10, 10, 19, 1, 5,
                      19, 19, 20, 22, 4, 19, 19, 20, 11, 22, 16, 16, 12, 6, 10, 4, 4, 3,
                      5, 2, 3, 3, 8, 18, 20, 3, 3, 8, 9, 6, 8, 8, 6, 17, 4, 16, 16, 12,
                      15, 12, 19, 19, 20, 7, 16, 17, 17, 7, 0, 14, 8, 8, 6, 13, 20, 11,
                      11, 14, 6, 14, 3, 3, 8, 12, 11, 16, 16, 12, 0, 1, 17, 17, 7, 19, 4,
                      8, 8, 6, 18, 16, 4, 4, 3, 2, 9, 21, 21, 10, 2, 0, 6, 6, 16, 15, 20,
                      17, 17, 7, 21, 11, 20, 20, 15, 10, 22, 13, 13, 4, 10, 0, 7, 7, 11,
                      6, 8, 16, 16, 12, 13, 9, 8, 8, 6, 4, 18, 19, 19, 20, 4, 0, 12, 12,
                      9, 7, 17, 11, 11, 14, 19, 22, 17, 17, 7, 20, 2, 4, 4, 3, 9]⟩,
                  ⟨[17, 16, 17, 3],
                    [12, 18, 20, 19, 20, 4, 0, 12, 14, 22, 12, 16, 9, 9, 1, 3, 18, 16, 16,
                      12, 8, 13, 15, 15, 17, 8, 0, 1, 1, 18, 14, 11, 22, 22, 5, 15, 21,
                      11, 11, 14, 17, 19, 6, 6, 16, 17, 0, 5]⟩,
                  ⟨[0, 3, 12, 5], [12, 11, 16, 16, 12]⟩]]]
            i).getD
        j.val #[]).getD
    k.val default

private def mask (i : I) (j : J i) : ℕ :=
  (![#[511, 258, 511], #[256, 511, 511, 511], #[258, 511, 511, 511]] i).getD j.val 0

private def tag (i : I) (j : J i) (k : Fin 9) : Bool :=
  (mask i j).testBit k.val

private def test (i : I) (j : J i) (k : Fin 9) : Bool :=
  let a : List (K i) := (cert i j k).a.map Nat.cast
  let b : List (K i) := (cert i j k).b.map Nat.cast
  let v := ent i k
  let g := factor i j
  if tag i j k then eqL (addL (mulL a v) (mulL b g)) [1] else eqL v (mulL a g)

private lemma test0x0 : ∀ k : Fin 9, test 0 (⟨0, by decide⟩) k = true := by decide +kernel

private lemma test0x1 : ∀ k : Fin 9, test 0 (⟨1, by decide⟩) k = true := by decide +kernel

private lemma test0x2 : ∀ k : Fin 9, test 0 (⟨2, by decide⟩) k = true := by decide +kernel

private lemma test0 (j : J 0) : ∀ k : Fin 9, test 0 j k = true := by
  fin_cases j
  · exact test0x0
  · exact test0x1
  · exact test0x2

private lemma test1x0 : ∀ k : Fin 9, test 1 (⟨0, by decide⟩) k = true := by decide +kernel

private lemma test1x1 : ∀ k : Fin 9, test 1 (⟨1, by decide⟩) k = true := by decide +kernel

private lemma test1x2 : ∀ k : Fin 9, test 1 (⟨2, by decide⟩) k = true := by decide +kernel

private lemma test1x3 : ∀ k : Fin 9, test 1 (⟨3, by decide⟩) k = true := by decide +kernel

private lemma test1 (j : J 1) : ∀ k : Fin 9, test 1 j k = true := by
  fin_cases j
  · exact test1x0
  · exact test1x1
  · exact test1x2
  · exact test1x3

private lemma test2x0 : ∀ k : Fin 9, test 2 (⟨0, by decide⟩) k = true := by decide +kernel

private lemma test2x1 : ∀ k : Fin 9, test 2 (⟨1, by decide⟩) k = true := by decide +kernel

private lemma test2x2 : ∀ k : Fin 9, test 2 (⟨2, by decide⟩) k = true := by decide +kernel

private lemma test2x3 : ∀ k : Fin 9, test 2 (⟨3, by decide⟩) k = true := by decide +kernel

private lemma test2 (j : J 2) : ∀ k : Fin 9, test 2 j k = true := by
  fin_cases j
  · exact test2x0
  · exact test2x1
  · exact test2x2
  · exact test2x3

private lemma tested (i : I) (j : J i) (k : Fin 9) : test i j k = true := by
  fin_cases i
  · exact test0 j k
  · exact test1 j k
  · exact test2 j k

private lemma zeroAt (i : I) (j : J i) (k : Fin 9) {R : Type*} [Field R]
    (f : (K i)[X] →+* R) (h : f (ofCoeffList (factor i j)) = 0) :
    f (ofCoeffList (ent i k)) = 0 ↔ tag i j k = false := by
  have c := tested i j k; unfold test at c; dsimp only at c; cases v : tag i j k
  · rw [v] at c; have e := eqSound c; rw [e, mulP, map_mul, h, mul_zero]; simp
  · rw [v] at c; have e := eqSound c
    rw [addP, mulP, mulP,
      show (ofCoeffList [1] : (K i)[X]) = 1 by
    simp [ofCoeffList_cons]] at e
    have v := congrArg f e; change f (_ * _ + _ * _) = f 1 at v
    rw [map_add, map_mul, map_mul, h, mul_zero, add_zero, map_one] at v
    refine iff_of_false ?_ (by decide); intro eq; rw [eq, mul_zero] at v
    exact zero_ne_one v

private def idx (k l : Fin 2) : Fin 9 :=
  ⟨2 * k.val + l.val, by have := k.isLt; have := l.isLt; omega⟩

private def idxS (k l : Fin 2) : Fin 9 :=
  ⟨4 + 2 * k.val + l.val, by have := k.isLt; have := l.isLt; omega⟩

private lemma ents (i : I) (k l : Fin 2) :
    ent i (idx k l) = Hs i k l ∧ ent i (idxS k l) = stableL i k l := by
  fin_cases k <;> fin_cases l <;> exact ⟨rfl, rfl⟩

private lemma atFactor (i : I) (j : J i) {R : Type*} [Field R]
    (f : (K i)[X] →+* R) (h : f (ofCoeffList (factor i j)) = 0) :
    let H := (HM i).map f
    let S := H * H.map (· ^ p i)
    H.rank = rank0 i j ∧ S.rank = rankS i j ∧ f (ofCoeffList (discL i)) ≠ 0 := by
  classical
  let H := (HM i).map f; let S := H * H.map (· ^ p i)
  have hd : H.det = 0 := by
    rw [show H.det = f (HM i).det from (RingHom.map_det f (HM i)).symm, facs, map_mul,
      map_prod]
    apply mul_eq_zero_of_right; apply Finset.prod_eq_zero (mem_univ j)
    rw [map_pow, h, zero_pow ((by decide +kernel : ∀ i : I, ∀ j : J i, mult i j ≠ 0) i j)]
  have h0 (k l : Fin 2) : H k l = 0 ↔ tag i j (idx k l) = false := by
    have z := zeroAt i j (idx k l) f h; rw [(ents i k l).1] at z; exact z
  have hs (k l : Fin 2) : S k l = 0 ↔ tag i j (idxS k l) = false := by
    have z := zeroAt i j (idxS k l) f h
    rw [(ents i k l).2, stableL, addP, mulP, mulP, powP, powP, map_add, map_mul, map_mul,
      map_pow, map_pow] at z
    simpa only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, HM, H] using z
  have eq0 : H = 0 ↔ ∀ k l : Fin 2, tag i j (idx k l) = false := by
    constructor <;> intro z
    · intro k l; exact (h0 k l).mp (congrFun (congrFun z k) l)
    · exact Matrix.ext fun k l => (h0 k l).mpr (z k l)
  have eqS : S = 0 ↔ ∀ k l : Fin 2, tag i j (idxS k l) = false := by
    constructor <;> intro z
    · intro k l; exact (hs k l).mp (congrFun (congrFun z k) l)
    · exact Matrix.ext fun k l => (hs k l).mpr (z k l)
  have sd : S.det = 0 := by
    rw [show S = H * H.map (· ^ p i) from rfl, Matrix.det_mul, hd, zero_mul]
  have checks :
    ∀ i : I,
      ∀ j : J i,
        (if ∀ k l : Fin 2, tag i j (idx k l) = false then 0 else 1) = rank0 i j ∧
          (if ∀ k l : Fin 2, tag i j (idxS k l) = false then 0 else 1) = rankS i j ∧
            tag i j 8 = true :=
    by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · change H.rank = rank0 i j; rw [rankTwo, ite_eq_right (not_not.mpr hd)]
    simpa only [eq0] using (checks i j).1
  · change S.rank = rankS i j; rw [rankTwo, ite_eq_right (not_not.mpr sd)]
    simpa only [eqS] using (checks i j).2.1
  · intro e; have t : tag i j 8 = false := (zeroAt i j 8 f h).mp e
    rw [(checks i j).2.2] at t; contradiction

private def fs (i : I) (j : J i) : List ℕ :=
  (![#[[4, 1], [0, 1], [9, 1, 3, 9, 1]], #[[0, 1], [5, 1], [6, 1, 1], [6, 13, 1]],
          #[[0, 1], [18, 6, 1], [2, 10, 5, 19, 1], [2, 20, 5, 21, 1]]]
        i).getD
    j.val []

private def deg (i : I) (j : J i) : ℕ :=
  (![#[1, 1, 4], #[1, 1, 2, 2], #[1, 2, 4, 4]] i).getD j.val 0

private def ratCount (i : I) (k : Fin 3) : ℕ :=
  (![![1, 1, 10], ![1, 1, 16], ![1, 0, 21]] : I → Fin 3 → ℕ) i k

private lemma fsInfo :
    ∀ i : I, ∀ j : J i, factor i j = (fs i j).map Nat.cast ∧ (item i j).deg = deg i j :=
  by decide +kernel

private def evalL {R : Type*} [CommRing R] (t : R) : List R → R
  | [] => 0
  | a :: l => a + t * evalL t l

private lemma evalP {R : Type*} [CommRing R] (t : R) (l : List R) :
    Polynomial.eval t (ofCoeffList l) = evalL t l := by
  induction l with
  | nil => simp [evalL]
  | cons a l ih => simp [evalL, ofCoeffList_cons, ih]

private def hm (i : I) (t : K i) : Matrix (Fin 2) (Fin 2) (K i) := fun k l =>
  evalL t (Hs i k l)

private def rk {R : Type*} [Field R] [DecidableEq R] (A : Matrix (Fin 2) (Fin 2) R) : ℕ :=
  if A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 then 2 else if A = 0 then 0 else 1

private lemma rkEq {R : Type*} [Field R] [DecidableEq R] (A : Matrix (Fin 2) (Fin 2) R) :
    rk A = A.rank := by rw [rankTwo, rk, det_fin_two]

private def stable (i : I) (t : K i) : ℕ :=
  let A := hm i t
  rk (A * A.map (· ^ p i))

private lemma hReal (i : I) (t : K i) : coeffs (p i) t = hm i t := by
  apply Matrix.ext; intro k l; rw [formula]; change eval₂ _ t _ = evalL t (Hs i k l)
  rw [← evalP]
  have h : ZMod.castHom (dvd_refl (p i)) (K i) = RingHom.id _ := by ext a; simp
  rw [h, eval₂_id]

private lemma goodCount :
    ∀ i : I,
      ∀ k : Fin 3,
        (univ.filter (fun t : K i => 3125 + 108 * t ^ 5 ≠ 0 ∧ stable i t = k.val)).card =
          ratCount i k :=
  by decide +kernel

private lemma detAt (i : I) {R : Type*} [Field R] [CharP R (p i)] (t : R) :
    let f := eval₂RingHom (ZMod.castHom (dvd_refl (p i)) R) t
    coeffs (p i) t = (HM i).map f :=
  by apply Matrix.ext; intro k l; exact formula ..

private lemma irregular (i : I) {R : Type*} [Field R] [CharP R (p i)]
    (t : R) :
    let f := eval₂RingHom (ZMod.castHom (dvd_refl (p i)) R) t
    let H := coeffs (p i) t
    let S := H * H.map (· ^ p i)
    (H.det =
        f (C (lead i : K i)) * ∏ j : J i, (f (ofCoeffList (factor i j))) ^ mult i j) ∧
      (∀ j : J i,
          f (ofCoeffList (factor i j)) = 0 →
            H.rank = rank0 i j ∧ S.rank = rankS i j ∧ 3125 + 108 * t ^ 5 ≠ 0) ∧
        (H.det ≠ 0 → H.rank = 2 ∧ S.rank = 2) := by
  classical
  dsimp only; let f := eval₂RingHom (ZMod.castHom (dvd_refl (p i)) R) t
  have e := detAt i t
  refine ⟨?_, ?_, ?_⟩
  · change (coeffs (p i) t).det = f _ * _
    rw [e, show ((HM i).map f).det = f (HM i).det from (RingHom.map_det f (HM i)).symm,
      facs, map_mul, map_prod]
    congr 1; apply prod_congr rfl; intro j _; rw [map_pow]
  · intro j h; have z := atFactor i j f h; change (coeffs (p i) t).rank = _ ∧ _; rw [e]
    refine ⟨z.1, z.2.1, ?_⟩; have nz := z.2.2
    have disc : ofCoeffList (discL i) = 3125 + 108 * (X : (K i)[X]) ^ 5 := by
      have c : C (3125 : K i) = (3125 : (K i)[X]) := map_ofNat C 3125
      have d : C (108 : K i) = (108 : (K i)[X]) := map_ofNat C 108
      simp [discL, ofCoeffList_cons, c, d]; ring
    rw [disc, map_add, map_mul, map_pow, map_ofNat, map_ofNat] at nz
    simpa only [f, coe_eval₂RingHom, eval₂_X] using nz
  · intro h; refine ⟨Matrix.rank_of_det_ne_zero h, Matrix.rank_of_det_ne_zero ?_⟩
    rw [Matrix.det_mul]; apply mul_ne_zero h
    have m : ((coeffs (p i) t).map (· ^ p i)).det = ((coeffs (p i) t).det) ^ (p i) :=
      (RingHom.map_det (frobenius R (p i)) (coeffs (p i) t)).symm
    rw [m]; exact pow_ne_zero _ h

private lemma ratResult (i : I) (k : Fin 3) :
    (univ.filter
          (fun t : K i =>
            3125 + 108 * t ^ 5 ≠ 0 ∧
              ((coeffs (p i) t) * (coeffs (p i) t).map (· ^ p i)).rank = k.val)).card =
      ratCount i k := by
  have h (t : K i) :
    ((coeffs (p i) t) * (coeffs (p i) t).map (· ^ p i)).rank = stable i t := by
    rw [hReal]; exact (rkEq _).symm
  simp only [h]; exact goodCount i k

/-- **Multiplicity and stable rank of three Hasse–Witt divisors.**
Take $C_t:y^2=x^5+t x^2+1$ in characteristics $p=13,19,23$, with
$3125+108t^5\ne0$. Put $c_j=[x^j](x^5+t x^2+1)^{(p-1)/2}$ and
$H=\begin{pmatrix}c_{p-1}&c_{2p-1}\\c_{p-2}&c_{2p-2}\end{pmatrix}$.
At a closed parameter take the stable rank to be the rank of $HH^{(p)}$,
where the superscript raises entries to the $p$th power.

At thirteen, $\det H=2t^8+7t^3$. Its triple zero at the origin has rank one
and stable rank zero. Its other zeros, one rational point and one point of
degree four, are simple and have stable rank one. At nineteen,
$\det H=8t^{12}+11t^7+2t^2$. All zeros are double: the matrix vanishes at the
origin, and another rational point and two quadratic points have stable rank one.
At 23, $\det H=12t^{13}+17t^8+13t^3$. The triple origin again has rank one
and stable rank zero. One quadratic and two quartic points are simple and have
stable rank one. Every zero is smooth for the family. The counts of smooth
rational parameters of stable ranks zero, one and two are $1,1,10$ at thirteen,
$1,1,16$ at nineteen and $1,0,21$ at 23. Off the divisor both ranks are two.

Source: Ana Caraiani,
[Lecture notes on perfectoid Shimura varieties](https://swc-math.github.io/aws/2017/2017CaraianiNotes.pdf#page=31),
expanded version of the 2017 Arizona Winter School lecture notes, §4.1, Definition 4.1.5 and
Lemma 4.1.7, p. 31. The determinant criterion for ordinarity is the motivation. The family and its
divisor calculations are derived here. -/
public theorem multiplicity_and_stable_rank_of_three_genus_two_hasse_witt_divisors
    (i : Fin 3) :
    let p := (![12, 18, 22] : Fin 3 → ℕ) i + 1
    letI : Fact p.Prime := ⟨by fin_cases i <;> decide⟩
    let K := ZMod p
    let J := Fin ((![(2 : ℕ), 3, 3] : Fin 3 → ℕ) i + 1)
    let P (j : J) : K[X] :=
      ofCoeffList
        ((![#[[4, 1], [0, 1], [9, 1, 3, 9, 1]], #[[0, 1], [5, 1], [6, 1, 1], [6, 13, 1]],
                  #[[0, 1], [18, 6, 1], [2, 10, 5, 19, 1], [2, 20, 5, 21, 1]]]
                i).getD
            j.val [] |>.map
          Nat.cast)
    let m (j : J) : ℕ := (![#[1, 3, 1], #[2, 2, 2, 2], #[3, 1, 1, 1]] i).getD j.val 0
    let deg (j : J) : ℕ := (![#[1, 1, 4], #[1, 1, 2, 2], #[1, 2, 4, 4]] i).getD j.val 0
    let a (j : J) : ℕ := (![#[1, 1, 1], #[0, 1, 1, 1], #[1, 1, 1, 1]] i).getD j.val 0
    let b (j : J) : ℕ := (![#[1, 0, 1], #[0, 1, 1, 1], #[0, 1, 1, 1]] i).getD j.val 0
    let H (R : Type) [Field R] (t : R) : Matrix (Fin 2) (Fin 2) R := fun k l =>
      ((X ^ 5 + C t * X ^ 2 + 1) ^ ((p - 1) / 2)).coeff (p * (l.val + 1) - (k.val + 1))
    (∀ j : J, (P j).Monic ∧ (P j).natDegree = deg j ∧ Irreducible (P j)) ∧
      Function.Injective P ∧
        (∀ (R : Type) [Field R] [DecidableEq R] [CharP R p],
            ∀ t : R,
              let f := eval₂RingHom (ZMod.castHom (dvd_refl p) R) t
              let A := H R t
              let B := A * A.map (· ^ p)
              A.det =
                  f (C ((![(2 : ℕ), 8, 12] : Fin 3 → ℕ) i : K)) *
                    ∏ j : J, (f (P j)) ^ (m j) ∧
                (∀ j : J,
                    f (P j) = 0 → A.rank = a j ∧ B.rank = b j ∧ 3125 + 108 * t ^ 5 ≠ 0) ∧
                  (A.det ≠ 0 → A.rank = 2 ∧ B.rank = 2)) ∧
          ∀ k : Fin 3,
            (univ.filter
                  (fun t : K =>
                    3125 + 108 * t ^ 5 ≠ 0 ∧
                      ((H K t) * (H K t).map (· ^ p)).rank = k.val)).card =
              (![![1, 1, 10], ![1, 1, 16], ![1, 0, 21]] i) k := by
  intro p K J P m deg a b H; let f (j : J) := (ofCoeffList (factor i j))
  have e : P = f := by
    funext j
    change
      ofCoeffList ((fs i j).map (fun n : ℕ => (n : GenusTwoHasseWittDivisors.K i))) =
        ofCoeffList (factor i j)
    rw [(fsInfo i j).1]
  rw [e]; refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; have z := irr i (item i j) (valids i j)
    exact ⟨z.1, z.2.1.trans (fsInfo i j).2, z.2.2⟩
  · intro j k eq
    have g :
      ∀ i : I,
        ∀ j k : GenusTwoHasseWittDivisors.J i,
          (∀ z : Fin 5, (factor i j).getD z.val 0 = (factor i k).getD z.val 0) → j = k :=
      by decide +kernel
    apply g i j k; intro z
    exact
      (coeff_ofCoeffList ..).symm.trans
        ((congrArg (fun t : (ZMod (GenusTwoHasseWittDivisors.p i))[X] => t.coeff z.val)
              eq).trans
          (coeff_ofCoeffList ..))
  · intro R _ _ _ t; exact irregular i t
  · exact ratResult i


end GenusTwoHasseWittDivisors
