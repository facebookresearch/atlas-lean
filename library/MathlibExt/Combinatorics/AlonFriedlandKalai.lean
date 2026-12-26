/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Sym.Sym2

/-!
# The Alon–Friedland–Kalai conjecture is false for `k = 6`

In 1984 Alon, Friedland and Kalai (Conjecture 3.7) proposed that if `k ≥ 1` and a loopless
multigraph has `n ≥ 3` vertices and more than `(k - 1) * n` edges, then some nonempty set of its
edges meets every vertex in a number of edges divisible by `k`.
Bo Ning (arXiv:2612.06621v1, Theorem 3(i)) shows that it fails for `k = 6`. His
counterexample at `t = 6` has `265` vertices and `1326 = 5 * 265 + 1` edges. It uses a 76-term
zero-sumfree sequence in `(ℤ/6)^15` obtained from the construction of Gao, Geroldinger, Wang
and Zeng (arXiv:2611.24775).

This file formalizes the statement (`AFKConjecture`) and proves `¬ AFKConjecture 6`
(`not_afk_six`), including the zero-sumfreeness of the 76-term sequence (`zsf`), which is checked
by block dynamic programming on reachability bitmasks evaluated in the kernel.

## Main declarations

- `LGraph`, `LGraph.HasDivisibleSubgraph`, `AFKConjecture`: the statement.
- `Sp`, `zsf`: the 76-term sequence and the proof that it is zero-sumfree.
- `Edge`, `ends`: the 265-vertex, 1326-edge counterexample graph.
- `no_divisible`: no nonempty set of its edges has all degrees divisible by `6`.
- `not_afk_six`: `¬ AFKConjecture 6`.

## Proof outline

Six copies of a gadget graph share one vertex. Each term `j` of the sequence is a gadget: a chain
of inner vertices, each of degree `6`, whose ends touch the coordinate vertices so that the degree
of coordinate `i` modulo `6` is the coordinate `i` of the term. A set of edges with all degrees
divisible by `6` takes every gadget completely or not at all (the chain), so on each copy it
selects a subsequence of `Sp` with sum zero in `(ℤ/6)^15`, and is empty by `zsf`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AlonFriedlandKalai

/-! ### Digit codes and reachability masks -/

-- Digitwise (base 6, four digits) addition of codes.
@[nolint docBlame]
def addc (a b : ℕ) : ℕ :=
  (a % 6 + b % 6) % 6 + 6 * ((a / 6 % 6 + b / 6 % 6) % 6) +
    36 * ((a / 36 % 6 + b / 36 % 6) % 6) + 216 * ((a / 216 % 6 + b / 216 % 6) % 6)

/- Reading the four base-6 digits of a code built from digits. -/
lemma comb_dig (u0 u1 u2 u3 : ℕ) (h0 : u0 < 6) (h1 : u1 < 6) (h2 : u2 < 6) (h3 : u3 < 6) :
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) % 6 = u0 ∧
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) / 6 % 6 = u1 ∧
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) / 36 % 6 = u2 ∧
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) / 216 % 6 = u3 := by omega

/- Every code below `6 ^ 4` is the sum of its four base-6 digits. -/
lemma repr1296 (b : ℕ) (hb : b < 1296) :
    b = b % 6 + 6 * (b / 6 % 6) + 36 * (b / 36 % 6) + 216 * (b / 216 % 6) := by omega

/- Digitwise sums of codes stay below `6 ^ 4`. -/
lemma addc_lt (a b : ℕ) : addc a b < 1296 := by
  have h0 : (a % 6 + b % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h1 : (a / 6 % 6 + b / 6 % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h2 : (a / 36 % 6 + b / 36 % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h3 : (a / 216 % 6 + b / 216 % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold addc
  generalize (a % 6 + b % 6) % 6 = u0 at *
  generalize (a / 6 % 6 + b / 6 % 6) % 6 = u1 at *
  generalize (a / 36 % 6 + b / 36 % 6) % 6 = u2 at *
  generalize (a / 216 % 6 + b / 216 % 6) % 6 = u3 at *
  omega

/- The four digits of `addc a b`. -/
lemma addc_dig (a b : ℕ) :
    addc a b % 6 = (a % 6 + b % 6) % 6 ∧
    addc a b / 6 % 6 = (a / 6 % 6 + b / 6 % 6) % 6 ∧
    addc a b / 36 % 6 = (a / 36 % 6 + b / 36 % 6) % 6 ∧
    addc a b / 216 % 6 = (a / 216 % 6 + b / 216 % 6) % 6 :=
  comb_dig _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/- The zero code is a left identity for `addc` on codes below `6 ^ 4`. -/
lemma addc_zero_left (b : ℕ) (hb : b < 1296) : addc 0 b = b := by
  have e := repr1296 b hb
  unfold addc
  have h0 : (0 % 6 + b % 6) % 6 = b % 6 := by omega
  have h1 : (0 / 6 % 6 + b / 6 % 6) % 6 = b / 6 % 6 := by omega
  have h2 : (0 / 36 % 6 + b / 36 % 6) % 6 = b / 36 % 6 := by omega
  have h3 : (0 / 216 % 6 + b / 216 % 6) % 6 = b / 216 % 6 := by omega
  rw [h0, h1, h2, h3]
  exact e.symm

-- One DP step on reachable-set bitmasks.
@[nolint docBlame]
def stepMask (m c : ℕ) : ℕ :=
  (List.range 1296).foldl (fun acc b => if m.testBit b then acc ||| 2 ^ addc b c else acc) m

/- Folding `stepMask` only ever adds bits to the mask. -/
lemma foldl_mono (m c : ℕ) (l : List ℕ) (acc z : ℕ) (h : acc.testBit z = true) :
    (l.foldl (fun acc b => if m.testBit b then acc ||| 2 ^ addc b c else acc) acc).testBit z
      = true := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons b l ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · simp [Nat.testBit_or, h]
    · exact h

/- The bit `addc b c` is set at the end of the fold whenever the bit `b` is set in `m`. -/
lemma foldl_hit (m c : ℕ) (l : List ℕ) (acc b : ℕ) (hb : b ∈ l) (hm : m.testBit b = true) :
    (l.foldl (fun acc b => if m.testBit b then acc ||| 2 ^ addc b c else acc) acc).testBit
      (addc b c) = true := by
  induction l generalizing acc with
  | nil => simp at hb
  | cons b' l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with h | h
    · subst h
      apply foldl_mono
      simp [hm, Nat.testBit_or]
    · exact ih _ h

/- `stepMask` keeps every bit already present. -/
lemma stepMask_keep (m c b : ℕ) (h : m.testBit b = true) : (stepMask m c).testBit b = true :=
  foldl_mono m c _ _ _ h

/- `stepMask` sets the bit of `addc b c` whenever the bit `b` is set. -/
lemma stepMask_hit (m c b : ℕ) (hb : b < 1296) (h : m.testBit b = true) :
    (stepMask m c).testBit (addc b c) = true :=
  foldl_hit m c _ _ _ (List.mem_range.mpr hb) h

-- The bitmask of codes reachable as a sum over a subset of the first `n` terms.
@[nolint docBlame]
def rmask (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => stepMask (rmask t k) (t k)

-- The bitmask of codes reachable as a sum over a nonempty subset of the first `n` terms.
@[nolint docBlame]
def nmask (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stepMask (nmask t k) (t k) ||| 2 ^ addc 0 (t k)

-- The code of the sum of the chosen terms among the first `n`.
@[nolint docBlame]
def sumc (t : ℕ → ℕ) (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x k then addc (sumc t x k) (t k) else sumc t x k

/- Sums of codes stay below `6 ^ 4`. -/
lemma sumc_lt (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) : sumc t x k < 1296 := by
  induction k with
  | zero => simp [sumc]
  | succ k ih =>
    simp only [sumc]
    split_ifs
    · exact addc_lt _ _
    · exact ih

/- Every subset sum of the terms is a set bit of `rmask`. -/
lemma rmask_sound (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) :
    (rmask t k).testBit (sumc t x k) = true := by
  induction k with
  | zero => simp [rmask, sumc]
  | succ k ih =>
    simp only [rmask, sumc]
    split_ifs
    · exact stepMask_hit _ _ _ (sumc_lt t x k) ih
    · exact stepMask_keep _ _ _ ih

/- A subset with no chosen term sums to the zero code. -/
lemma sumc_zero (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) (h : ∀ j < k, x j = false) :
    sumc t x k = 0 := by
  induction k with
  | zero => simp [sumc]
  | succ k ih =>
    simp only [sumc]
    rw [h k (Nat.lt_succ_self k)]
    simp [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/- Every nonempty subset sum of the terms is a set bit of `nmask`. -/
lemma nmask_sound (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) (hne : ∃ j < k, x j = true)
    (ht : ∀ j < k, t j < 1296) :
    (nmask t k).testBit (sumc t x k) = true := by
  induction k with
  | zero => simp at hne
  | succ k ih =>
    obtain ⟨j, hj, hxj⟩ := hne
    simp only [nmask, sumc]
    by_cases hk : x k = true
    · simp only [hk, ite_true]
      by_cases hex : ∃ j < k, x j = true
      · have := stepMask_hit _ (t k) _ (sumc_lt t x k)
          (ih hex (fun j hj => ht j (Nat.lt_succ_of_lt hj)))
        simp [Nat.testBit_or, this]
      · have hall : ∀ j < k, x j = false := by
          intro j hj
          by_contra h
          exact hex ⟨j, hj, by simpa using h⟩
        have htk := ht k (Nat.lt_succ_self k)
        rw [sumc_zero t x k hall, addc_zero_left _ htk]
        simp [Nat.testBit_or]
    · have hk' : x k = false := by simpa using hk
      simp only [hk]
      have hjk : j < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h
        · subst h; rw [hk'] at hxj; simp at hxj
      have := stepMask_keep (nmask t k) (t k) _
        (ih ⟨j, hjk, hxj⟩ (fun j hj => ht j (Nat.lt_succ_of_lt hj)))
      simp [Nat.testBit_or, this]

/-! ### The sequence and its checked facts -/

/-- **Ning's 76-term sequence $S'$ in $(\mathbb{Z}/6\mathbb{Z})^{15}$.** The 76 terms of $S'$,
each given by its 15 coordinates in $\{0, \dots, 5\}$, numbered from $0$: three blocks of 19
terms, each supported on four coordinates, then four terms on coordinate 12, four on
coordinate 13, and eleven terms whose coordinate 14 equals 1.

Source: B. Ning, *Counterexamples to the Alon–Friedland–Kalai conjecture*, arXiv:2612.06621v1
(unrefereed preprint), §4, p. 5, where $S'$ comes from the exponent-six case of the construction of
W. Gao, A. Geroldinger, G. Wang and X. Zeng, *A disproof of the van Emde Boas–Kruyswijk conjecture
on the Davenport constant*, arXiv:2611.24775v3 (unrefereed preprint), Lemma 3.1 and the proof of
Theorem 1.1. -/
def Sp : List (List ℕ) :=
  [[1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 1],
  [5, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 1],
  [0, 5, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1],
  [0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 1, 0, 3, 1],
  [0, 0, 0, 1, 0, 5, 1, 0, 0, 0, 0, 1, 0, 3, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 0, 1]]

-- Coordinate `i` of the term `j` of `Sp`.
@[nolint docBlame]
def sp (j i : ℕ) : ℕ := (Sp.getD j []).getD i 0

-- The base-6 code of the four coordinates of block `b` of the term `j`.
@[nolint docBlame]
def bcode (b j : ℕ) : ℕ :=
  sp j (4 * b) + 6 * sp j (4 * b + 1) + 36 * sp j (4 * b + 2) + 216 * sp j (4 * b + 3)

-- The code of the `k`th term of the first block, the pattern shared by the three blocks.
@[nolint docBlame]
def wt (k : ℕ) : ℕ := bcode 0 k

-- The digitwise negative of a code.
@[nolint docBlame]
def negc (c : ℕ) : ℕ :=
  (6 - c % 6) % 6 + 6 * ((6 - c / 6 % 6) % 6) + 36 * ((6 - c / 36 % 6) % 6) +
    216 * ((6 - c / 216 % 6) % 6)

-- The code of block `b` of the subset `m` of the eleven final terms.
@[nolint docBlame]
def usum (b m : ℕ) : ℕ := sumc (fun k => bcode b (65 + k)) (fun k => m.testBit k) 11

-- The sum of coordinate `12 + j` over the subset `m` of the eleven final terms.
@[nolint docBlame]
def ufs (j m : ℕ) : ℕ := ∑ k ∈ Finset.range 11, if m.testBit k then sp (65 + k) (12 + j) else 0

-- The number of final terms in the subset `m`.
@[nolint docBlame]
def popc (m : ℕ) : ℕ := ∑ k ∈ Finset.range 11, if m.testBit k then 1 else 0

-- The reach mask of the block pattern `wt`.
@[nolint docBlame]
def Rw : ℕ := rmask wt 19

/- A subset `m` of the eleven final terms passes if the negative of each block code of its sum is
reachable by the block pattern `wt`, and the sums on coordinates `12` and `13` are not `1` mod 6. -/
@[nolint docBlame]
def okm (m : ℕ) : Bool :=
  Rw.testBit (negc (usum 0 m)) && Rw.testBit (negc (usum 1 m)) &&
    Rw.testBit (negc (usum 2 m)) && decide (ufs 0 m % 6 ≠ 1) && decide (ufs 1 m % 6 ≠ 1)

/- All entries of `Sp` are residues mod 6. -/
theorem sp_lt : ∀ j < 76, ∀ i < 15, sp j i < 6 := by decide +kernel

/- `Sp` has 76 terms. -/
theorem Sp_len : Sp.length = 76 := by decide +kernel

/- The three blocks of 19 terms carry the same pattern `wt`. -/
theorem wt_block : ∀ b < 3, ∀ k < 19, bcode b (19 * b + k) = wt k := by decide +kernel

/- Block terms vanish outside their own four coordinates. -/
theorem wt_zero : ∀ b < 3, ∀ k < 19, ∀ i < 15, (i < 4 * b ∨ 4 * b + 4 ≤ i) →
    sp (19 * b + k) i = 0 := by decide +kernel

/- The terms `57` to `60` are unit vectors on coordinate `12`. -/
theorem f1_row : ∀ k < 4, ∀ i < 15, sp (57 + k) i = if i = 12 then 1 else 0 := by decide +kernel

/- The terms `61` to `64` are unit vectors on coordinate `13`. -/
theorem f2_row : ∀ k < 4, ∀ i < 15, sp (61 + k) i = if i = 13 then 1 else 0 := by decide +kernel

/- The eleven final terms have coordinate `14` equal to one. -/
theorem u_one : ∀ k < 11, sp (65 + k) 14 = 1 := by decide +kernel

/- All earlier terms have coordinate `14` equal to zero. -/
theorem u_zero : ∀ j < 65, sp j 14 = 0 := by decide +kernel

/- No nonempty subset of the block pattern sums to zero. -/
theorem wt_nz : (nmask wt 19).testBit 0 = false := by decide +kernel

/- No six-element subset of the final terms passes the completion check. -/
theorem ucheck : ∀ m < 2048, popc m = 6 → okm m = false := by
  have h : ∀ q < 32, ∀ r < 64, popc (q * 64 + r) = 6 → okm (q * 64 + r) = false := by
    decide +kernel
  intro m hm hc
  have hq : m / 64 < 32 := by omega
  have hr : m % 64 < 64 := Nat.mod_lt _ (by decide)
  have he : m / 64 * 64 + m % 64 = m := by omega
  have ht := h (m / 64) hq (m % 64) hr
  rw [he] at ht
  exact ht hc

/-! ### Digit arithmetic for the main sum -/

-- The contribution of term `j` to coordinate `i` when it is selected by `x`.
@[nolint docBlame]
def fx (x : ℕ → Bool) (i j : ℕ) : ℕ := if x j then sp j i else 0

/- One digit step of the code arithmetic: `P = (p + q) % 6` and `p = A % 6` give
`P = (A + q) % 6`. -/
lemma dstep (P p q A : ℕ) (a : P = (p + q) % 6) (h : p = A % 6) : P = (A + q) % 6 := by
  subst h; omega

/- The digits of `sumc` are the digitwise sums of the chosen terms. -/
lemma sumc_dig (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) :
    sumc t x k % 6 = (∑ j ∈ Finset.range k, if x j then t j % 6 else 0) % 6 ∧
    sumc t x k / 6 % 6 = (∑ j ∈ Finset.range k, if x j then t j / 6 % 6 else 0) % 6 ∧
    sumc t x k / 36 % 6 = (∑ j ∈ Finset.range k, if x j then t j / 36 % 6 else 0) % 6 ∧
    sumc t x k / 216 % 6 = (∑ j ∈ Finset.range k, if x j then t j / 216 % 6 else 0) % 6 := by
  induction k with
  | zero => simp [sumc]
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    obtain ⟨a0, a1, a2, a3⟩ := addc_dig (sumc t x k) (t k)
    simp only [sumc, Finset.sum_range_succ]
    cases hx : x k
    · simp only [Bool.false_eq_true, ite_false, add_zero]
      exact ⟨h0, h1, h2, h3⟩
    · simp only [ite_true]
      exact ⟨dstep _ _ _ _ a0 h0, dstep _ _ _ _ a1 h1, dstep _ _ _ _ a2 h2, dstep _ _ _ _ a3 h3⟩

/- The index range `[0, 76)` splits into the three blocks of 19 terms, the four terms on
coordinate `12`, the four terms on coordinate `13` and the eleven final terms. -/
lemma split76 (f : ℕ → ℕ) : ∑ j ∈ Finset.range 76, f j =
    ∑ b ∈ Finset.range 3, ∑ k ∈ Finset.range 19, f (19 * b + k) +
    ∑ j ∈ Finset.range 4, f (57 + j) + ∑ j ∈ Finset.range 4, f (61 + j) +
    ∑ j ∈ Finset.range 11, f (65 + j) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul]
  omega

/- The digits of `bcode`. -/
lemma bcode_dig (b j : ℕ) (hb : b < 3) (hj : j < 76) :
    bcode b j % 6 = sp j (4 * b) ∧ bcode b j / 6 % 6 = sp j (4 * b + 1) ∧
    bcode b j / 36 % 6 = sp j (4 * b + 2) ∧ bcode b j / 216 % 6 = sp j (4 * b + 3) := by
  have e0 := sp_lt j hj (4 * b) (by omega)
  have e1 := sp_lt j hj (4 * b + 1) (by omega)
  have e2 := sp_lt j hj (4 * b + 2) (by omega)
  have e3 := sp_lt j hj (4 * b + 3) (by omega)
  unfold bcode
  omega

/- The digits of the code of a segment of block `b` are the coordinate sums of the selected
terms. -/
lemma seg_dig (b a n : ℕ) (hb : b < 3) (hn : a + n ≤ 76) (y x : ℕ → Bool) (t : ℕ → ℕ)
    (ht : ∀ k < n, t k = bcode b (a + k)) (hy : ∀ k < n, y k = x (a + k)) :
    sumc t y n % 6 = (∑ k ∈ Finset.range n, fx x (4 * b) (a + k)) % 6 ∧
    sumc t y n / 6 % 6 = (∑ k ∈ Finset.range n, fx x (4 * b + 1) (a + k)) % 6 ∧
    sumc t y n / 36 % 6 = (∑ k ∈ Finset.range n, fx x (4 * b + 2) (a + k)) % 6 ∧
    sumc t y n / 216 % 6 = (∑ k ∈ Finset.range n, fx x (4 * b + 3) (a + k)) % 6 := by
  obtain ⟨e0, e1, e2, e3⟩ := sumc_dig t y n
  have hk : ∀ k, k ∈ Finset.range n → k < n := fun k hk => Finset.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).1
    simp only [fx, hy k hk, ht k hk, this]
  · rw [e1]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).2.1
    simp only [fx, hy k hk, ht k hk, this]
  · rw [e2]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).2.2.1
    simp only [fx, hy k hk, ht k hk, this]
  · rw [e3]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).2.2.2
    simp only [fx, hy k hk, ht k hk, this]

/- A segment on which the coordinate `i` of every term vanishes contributes zero to that sum. -/
lemma seg_zero (x : ℕ → Bool) (i a n : ℕ) (h : ∀ k < n, sp (a + k) i = 0) :
    ∑ k ∈ Finset.range n, fx x i (a + k) = 0 :=
  Finset.sum_eq_zero (fun k hk => by simp [fx, h k (Finset.mem_range.mp hk)])

-- Bit mask of a selection of the first `n` positions.
@[nolint docBlame]
def mk (y : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mk y n ||| (if y n then 2 ^ n else 0)

/- Reading a bit of `mk`. -/
lemma mk_testBit (y : ℕ → Bool) (n k : ℕ) :
    (mk y n).testBit k = (decide (k < n) && y k) := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    simp only [mk, Nat.testBit_or, ih]
    by_cases hk : k = n
    · subst hk
      cases hy : y k <;> simp [Nat.testBit_two_pow_self]
    · have h2 : (2 ^ n).testBit k = false := Nat.testBit_two_pow_of_ne (Ne.symm hk)
      have h3 : (k < n + 1) ↔ (k < n) := by omega
      cases hy : y n <;> simp [h2, h3]

/- `mk` is below `2 ^ 11`. -/
lemma mk_lt (y : ℕ → Bool) (n : ℕ) : mk y n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [mk_testBit]
  simp [Nat.not_lt.mpr hi]

/-! ### Zero-sumfreeness of the sequence -/

/- Block pattern codes are below `6 ^ 4`. -/
theorem wt_lt : ∀ k < 19, wt k < 1296 := by decide +kernel

/- The negative of the zero code is the zero code. -/
lemma negc_zero : negc 0 = 0 := by decide

/- Digit helper: if `p` and `q` are residues of `A` and `B` and `A + B` is divisible by `6`
then so is `p + q`. -/
lemma dd (p q A B : ℕ) (ha : p = A % 6) (hb : q = B % 6) (e : (A + B) % 6 = 0) :
    (p + q) % 6 = 0 := by omega

/- Digit helper for `negc_eq`. -/
lemma dneg (s u : ℕ) (hs : s < 6) (hu : u < 6) (h : (s + u) % 6 = 0) : s = (6 - u) % 6 := by
  omega

/- If `s < 6 ^ 4` and `s` and `u` add to zero digitwise then `s` is `negc u`. -/
lemma negc_eq (s u : ℕ) (hs : s < 1296) (d0 : (s % 6 + u % 6) % 6 = 0)
    (d1 : (s / 6 % 6 + u / 6 % 6) % 6 = 0) (d2 : (s / 36 % 6 + u / 36 % 6) % 6 = 0)
    (d3 : (s / 216 % 6 + u / 216 % 6) % 6 = 0) : s = negc u := by
  have rs := repr1296 s hs
  have m0 : ∀ v : ℕ, v % 6 < 6 := fun v => Nat.mod_lt _ (by decide)
  have e0 := dneg (s % 6) (u % 6) (m0 _) (m0 _) d0
  have e1 := dneg (s / 6 % 6) (u / 6 % 6) (m0 _) (m0 _) d1
  have e2 := dneg (s / 36 % 6) (u / 36 % 6) (m0 _) (m0 _) d2
  have e3 := dneg (s / 216 % 6) (u / 216 % 6) (m0 _) (m0 _) d3
  unfold negc
  rw [← e0, ← e1, ← e2, ← e3]
  exact rs


/- A sum of at most four unit terms cannot cancel a coordinate sum that is `1` mod 6. -/
lemma ufs_ne (S V : ℕ) (hS : S ≤ 4) (h : (S + V) % 6 = 0) : V % 6 ≠ 1 := by omega

/- A count of at most 11 that is divisible by 6 is 0 or 6. -/
lemma pc6 (p : ℕ) (hp : p ≤ 11) (h : p % 6 = 0) : p = 0 ∨ p = 6 := by omega

/- A sum of at most four unit terms that cancels a zero residue is itself zero. -/
lemma zero_of (S V : ℕ) (hS : S ≤ 4) (hV : V = 0) (h : (S + V) % 6 = 0) : S = 0 := by omega

/-- **Ning's sequence $S'$ is zero-sumfree.** Let $s_0, \dots, s_{75}$ be the terms of Ning's
sequence $S'$, with coordinates in $\{0, \dots, 5\}$. If $J \subseteq \{0, \dots, 75\}$ is such
that for each of the 15 coordinates the sum over $j \in J$ of that coordinate of $s_j$ is
divisible by $6$, then $J$ is empty.

Source: B. Ning, *Counterexamples to the Alon–Friedland–Kalai conjecture*, arXiv:2612.06621v1
(unrefereed preprint), §4, p. 5. -/
theorem zsf (x : ℕ → Bool)
    (h : ∀ i < 15, (∑ j ∈ Finset.range 76, fx x i j) % 6 = 0) : ∀ j < 76, x j = false := by
  have hs : ∀ i < 15, (∑ b ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x i (19 * b + k) +
      ∑ j ∈ Finset.range 4, fx x i (57 + j) + ∑ j ∈ Finset.range 4, fx x i (61 + j) +
      ∑ j ∈ Finset.range 11, fx x i (65 + j)) % 6 = 0 := by
    intro i hi; rw [← split76 (fx x i)]; exact h i hi
  -- the three block coordinates systems
  have hblk : ∀ b < 3, ∀ d < 4,
      (∑ k ∈ Finset.range 19, fx x (4 * b + d) (19 * b + k) +
        ∑ k ∈ Finset.range 11, fx x (4 * b + d) (65 + k)) % 6 = 0 := by
    intro b hb d hd
    have h0 := hs (4 * b + d) (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x (4 * b + d) (19 * b' + k)
        = ∑ k ∈ Finset.range 19, fx x (4 * b + d) (19 * b + k) := by
      apply Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)
      intro b' hb' hne
      exact seg_zero x _ _ _ (fun k hk => wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
        (by omega))
    have hF1 : ∑ j ∈ Finset.range 4, fx x (4 * b + d) (57 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f1_row k hk _ (by omega)]; simp; omega)
    have hF2 : ∑ j ∈ Finset.range 4, fx x (4 * b + d) (61 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f2_row k hk _ (by omega)]; simp; omega)
    rw [hW, hF1, hF2] at h0
    simpa using h0
  have hF0 : (∑ k ∈ Finset.range 4, fx x 12 (57 + k) +
      ∑ k ∈ Finset.range 11, fx x 12 (65 + k)) % 6 = 0 := by
    have h0 := hs 12 (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x 12 (19 * b' + k) = 0 :=
      Finset.sum_eq_zero (fun b' hb' => seg_zero x _ _ _ (fun k hk =>
        wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
          (by have := Finset.mem_range.mp hb'; omega)))
    have hF2 : ∑ j ∈ Finset.range 4, fx x 12 (61 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f2_row k hk _ (by omega)]; simp)
    rw [hW, hF2] at h0
    simpa using h0
  have hF1 : (∑ k ∈ Finset.range 4, fx x 13 (61 + k) +
      ∑ k ∈ Finset.range 11, fx x 13 (65 + k)) % 6 = 0 := by
    have h0 := hs 13 (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x 13 (19 * b' + k) = 0 :=
      Finset.sum_eq_zero (fun b' hb' => seg_zero x _ _ _ (fun k hk =>
        wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
          (by have := Finset.mem_range.mp hb'; omega)))
    have hF1 : ∑ j ∈ Finset.range 4, fx x 13 (57 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f1_row k hk _ (by omega)]; simp)
    rw [hW, hF1] at h0
    simpa using h0
  have hU : (∑ k ∈ Finset.range 11, fx x 14 (65 + k)) % 6 = 0 := by
    have h0 := hs 14 (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x 14 (19 * b' + k) = 0 :=
      Finset.sum_eq_zero (fun b' hb' => seg_zero x _ _ _ (fun k hk =>
        wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
          (by have := Finset.mem_range.mp hb'; omega)))
    have hF1 : ∑ j ∈ Finset.range 4, fx x 14 (57 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f1_row k hk _ (by omega)]; simp)
    have hF2 : ∑ j ∈ Finset.range 4, fx x 14 (61 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f2_row k hk _ (by omega)]; simp)
    rw [hW, hF1, hF2] at h0
    simpa using h0
  -- the mask of the selection on the u-terms
  let m : ℕ := mk (fun k => x (65 + k)) 11
  have hm : ∀ k < 11, m.testBit k = x (65 + k) := by
    intro k hk; simp [m, mk_testBit, hk]
  have hm2 : m < 2048 := by
    have := mk_lt (fun k => x (65 + k)) 11; simpa using this
  have hcU : ∑ k ∈ Finset.range 11, fx x 14 (65 + k) = popc m := by
    unfold popc
    apply Finset.sum_congr rfl
    intro k hk
    have hk := Finset.mem_range.mp hk
    simp [fx, hm k hk, u_one k hk]
  have hufs0 : ufs 0 m = ∑ k ∈ Finset.range 11, fx x 12 (65 + k) := by
    unfold ufs
    apply Finset.sum_congr rfl
    intro k hk
    simp [fx, hm k (Finset.mem_range.mp hk)]
  have hufs1 : ufs 1 m = ∑ k ∈ Finset.range 11, fx x 13 (65 + k) := by
    unfold ufs
    apply Finset.sum_congr rfl
    intro k hk
    simp [fx, hm k (Finset.mem_range.mp hk)]
  have hle : ∀ (p : ℕ → Prop) [DecidablePred p] (n : ℕ),
      (∑ k ∈ Finset.range n, if p k then 1 else 0) ≤ n := by
    intro p _ n
    calc (∑ k ∈ Finset.range n, if p k then 1 else 0) ≤ ∑ k ∈ Finset.range n, 1 :=
          Finset.sum_le_sum (fun k _ => by split_ifs <;> simp)
      _ = n := by simp
  have hpopc_le : popc m ≤ 11 := by unfold popc; exact hle (fun k => m.testBit k = true) 11
  -- block equations
  have hblock : ∀ b < 3, sumc wt (fun k => x (19 * b + k)) 19 = negc (usum b m) := by
    intro b hb
    obtain ⟨a0, a1, a2, a3⟩ := seg_dig b (19 * b) 19 hb (by omega) (fun k => x (19 * b + k)) x wt
      (fun k hk => (wt_block b hb k hk).symm) (fun k _ => rfl)
    obtain ⟨u0, u1, u2, u3⟩ := seg_dig b 65 11 hb (by omega) (fun k => m.testBit k) x
      (fun k => bcode b (65 + k)) (fun k _ => rfl) (fun k hk => hm k hk)
    have e0 := hblk b hb 0 (by omega)
    have e1 := hblk b hb 1 (by omega)
    have e2 := hblk b hb 2 (by omega)
    have e3 := hblk b hb 3 (by omega)
    simp only [add_zero] at e0
    exact negc_eq _ _ (sumc_lt wt (fun k => x (19 * b + k)) 19) (dd _ _ _ _ a0 u0 e0)
      (dd _ _ _ _ a1 u1 e1) (dd _ _ _ _ a2 u2 e2) (dd _ _ _ _ a3 u3 e3)
  have hf1 : ∀ k < 4, fx x 12 (57 + k) = if x (57 + k) then 1 else 0 := by
    intro k hk; simp [fx, f1_row k hk 12 (by omega)]
  have hf2 : ∀ k < 4, fx x 13 (61 + k) = if x (61 + k) then 1 else 0 := by
    intro k hk; simp [fx, f2_row k hk 13 (by omega)]
  have hS1le : ∑ k ∈ Finset.range 4, fx x 12 (57 + k) ≤ 4 := by
    calc _ ≤ ∑ k ∈ Finset.range 4, 1 := Finset.sum_le_sum (fun k hk => by
          rw [hf1 k (Finset.mem_range.mp hk)]; split_ifs <;> simp)
      _ = 4 := by simp
  have hS2le : ∑ k ∈ Finset.range 4, fx x 13 (61 + k) ≤ 4 := by
    calc _ ≤ ∑ k ∈ Finset.range 4, 1 := Finset.sum_le_sum (fun k hk => by
          rw [hf2 k (Finset.mem_range.mp hk)]; split_ifs <;> simp)
      _ = 4 := by simp
  have hcU6 : popc m = 0 ∨ popc m = 6 := by
    have := hU; rw [hcU] at this; exact pc6 _ hpopc_le this
  rcases hcU6 with h0 | h6
  · -- no u-term selected
    have hu : ∀ k < 11, x (65 + k) = false := by
      intro k hk
      have h0' : ∑ k ∈ Finset.range 11, fx x 14 (65 + k) = 0 := by rw [hcU]; exact h0
      have := (Finset.sum_eq_zero_iff.mp h0') k (Finset.mem_range.mpr hk)
      simpa [fx, u_one k hk] using this
    have usum0 : ∀ b, usum b m = 0 := by
      intro b
      unfold usum
      apply sumc_zero
      intro k hk
      show m.testBit k = false
      rw [hm k hk]; exact hu k hk
    have hblk0 : ∀ b < 3, ∀ k < 19, x (19 * b + k) = false := by
      intro b hb k hk
      by_contra hne
      have hne' : ∃ j < 19, (fun k => x (19 * b + k)) j = true :=
        ⟨k, hk, by simpa using hne⟩
      have := nmask_sound wt (fun k => x (19 * b + k)) 19 hne' (fun j hj => wt_lt j hj)
      rw [hblock b hb, usum0 b, negc_zero, wt_nz] at this
      exact absurd this (by decide)
    have hF1z : ∀ k < 4, x (57 + k) = false := by
      have hV : ∑ k ∈ Finset.range 11, fx x 12 (65 + k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [fx, hu k (Finset.mem_range.mp hk)])
      have hS : ∑ k ∈ Finset.range 4, fx x 12 (57 + k) = 0 := zero_of _ _ hS1le hV hF0
      intro k hk
      have := (Finset.sum_eq_zero_iff.mp hS) k (Finset.mem_range.mpr hk)
      simpa [fx, f1_row k hk 12 (by omega)] using this
    have hF2z : ∀ k < 4, x (61 + k) = false := by
      have hV : ∑ k ∈ Finset.range 11, fx x 13 (65 + k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [fx, hu k (Finset.mem_range.mp hk)])
      have hS : ∑ k ∈ Finset.range 4, fx x 13 (61 + k) = 0 := zero_of _ _ hS2le hV hF1
      intro k hk
      have := (Finset.sum_eq_zero_iff.mp hS) k (Finset.mem_range.mpr hk)
      simpa [fx, f2_row k hk 13 (by omega)] using this
    intro j hj
    by_cases h1 : j < 57
    · have := hblk0 (j / 19) (by omega) (j % 19) (Nat.mod_lt _ (by omega))
      rwa [show 19 * (j / 19) + j % 19 = j by omega] at this
    · by_cases h2 : j < 61
      · have := hF1z (j - 57) (by omega)
        rwa [show 57 + (j - 57) = j by omega] at this
      · by_cases h3 : j < 65
        · have := hF2z (j - 61) (by omega)
          rwa [show 61 + (j - 61) = j by omega] at this
        · have := hu (j - 65) (by omega)
          rwa [show 65 + (j - 65) = j by omega] at this
  · -- six u-terms selected: impossible
    exfalso
    have hok := ucheck m hm2 h6
    have r : ∀ b < 3, Rw.testBit (negc (usum b m)) = true := by
      intro b hb
      rw [← hblock b hb]
      exact rmask_sound wt _ 19
    have hu0 : ufs 0 m % 6 ≠ 1 := by rw [hufs0]; exact ufs_ne _ _ hS1le hF0
    have hu1 : ufs 1 m % 6 ≠ 1 := by rw [hufs1]; exact ufs_ne _ _ hS2le hF1
    have r0 := r 0 (by omega)
    have r1 := r 1 (by omega)
    have r2 := r 2 (by omega)
    unfold okm at hok
    simp [r0, r1, r2, hu0, hu1] at hok

/-! ### The gadgets -/

/- The 76 gadgets, one per term of `Sp`, as lists of edges on 45 base vertices. Vertices
`0`–`14` are the coordinate vertices, `15` is the shared padding vertex, and `16`–`44` are the
inner vertices (every inner vertex has degree 6 in the 6 copies together). -/
@[nolint docBlame]
def baseGad : List (List (ℕ × ℕ)) :=
  [[(16, 0), (16, 1), (16, 2), (16, 3), (16, 3), (16, 17), (17, 3), (17, 3), (17, 15),
    (17, 15), (17, 15)],
   [(3, 15)],
   [(3, 15)],
   [(3, 15)],
   [(0, 15)],
   [(0, 15)],
   [(0, 3)],
   [(0, 3)],
   [(0, 3)],
   [(1, 15)],
   [(1, 15)],
   [(1, 3)],
   [(1, 3)],
   [(1, 3)],
   [(2, 15)],
   [(2, 15)],
   [(2, 3)],
   [(2, 3)],
   [(2, 3)],
   [(18, 4), (18, 5), (18, 6), (18, 7), (18, 7), (18, 19), (19, 7), (19, 7), (19, 15),
    (19, 15), (19, 15)],
   [(7, 15)],
   [(7, 15)],
   [(7, 15)],
   [(4, 15)],
   [(4, 15)],
   [(4, 7)],
   [(4, 7)],
   [(4, 7)],
   [(5, 15)],
   [(5, 15)],
   [(5, 7)],
   [(5, 7)],
   [(5, 7)],
   [(6, 15)],
   [(6, 15)],
   [(6, 7)],
   [(6, 7)],
   [(6, 7)],
   [(20, 8), (20, 9), (20, 10), (20, 11), (20, 11), (20, 21), (21, 11), (21, 11),
    (21, 15), (21, 15), (21, 15)],
   [(11, 15)],
   [(11, 15)],
   [(11, 15)],
   [(8, 15)],
   [(8, 15)],
   [(8, 11)],
   [(8, 11)],
   [(8, 11)],
   [(9, 15)],
   [(9, 15)],
   [(9, 11)],
   [(9, 11)],
   [(9, 11)],
   [(10, 15)],
   [(10, 15)],
   [(10, 11)],
   [(10, 11)],
   [(10, 11)],
   [(12, 15)],
   [(12, 15)],
   [(12, 15)],
   [(12, 15)],
   [(13, 15)],
   [(13, 15)],
   [(13, 15)],
   [(13, 15)],
   [(22, 12), (22, 12), (22, 12), (22, 12), (22, 12), (22, 23), (23, 13), (23, 13),
    (23, 13), (23, 13), (23, 24), (24, 13), (24, 14), (24, 15), (24, 15), (24, 15)],
   [(25, 0), (25, 0), (25, 0), (25, 0), (25, 0), (25, 26), (26, 1), (26, 7), (26, 11),
    (26, 12), (26, 27), (27, 12), (27, 12), (27, 14), (27, 15), (27, 15)],
   [(28, 1), (28, 1), (28, 1), (28, 1), (28, 1), (28, 29), (29, 2), (29, 7), (29, 11),
    (29, 12), (29, 30), (30, 12), (30, 12), (30, 14), (30, 15), (30, 15)],
   [(31, 3), (31, 7), (31, 11), (31, 12), (31, 12), (31, 14)],
   [(32, 3), (32, 7), (32, 11), (32, 12), (32, 12), (32, 14)],
   [(33, 3), (33, 4), (33, 4), (33, 4), (33, 4), (33, 34), (34, 4), (34, 5), (34, 11),
    (34, 13), (34, 35), (35, 13), (35, 13), (35, 14), (35, 15), (35, 15)],
   [(36, 3), (36, 5), (36, 5), (36, 5), (36, 5), (36, 37), (37, 5), (37, 6), (37, 11),
    (37, 13), (37, 38), (38, 13), (38, 13), (38, 14), (38, 15), (38, 15)],
   [(39, 3), (39, 7), (39, 11), (39, 13), (39, 13), (39, 14)],
   [(40, 3), (40, 7), (40, 11), (40, 13), (40, 13), (40, 14)],
   [(41, 3), (41, 7), (41, 8), (41, 8), (41, 8), (41, 42), (42, 8), (42, 8), (42, 9),
    (42, 14), (42, 15)],
   [(43, 3), (43, 7), (43, 9), (43, 9), (43, 9), (43, 44), (44, 9), (44, 9), (44, 10),
    (44, 14), (44, 15)]]

/- Embedding of a base vertex into copy `c`: coordinate vertices and inner vertices are private
to the copy, vertex `15` is shared by all copies. -/
@[nolint docBlame]
def emb (c v : ℕ) : ℕ :=
  if v < 15 then 15 * c + v else if v = 15 then 90 else 91 + 29 * c + (v - 16)

-- The gadget of the term `j`.
@[nolint docBlame]
def bg (j : ℕ) : List (ℕ × ℕ) := baseGad.getD j []

-- The number of edges of the gadget of the term `j`.
@[nolint docBlame]
def gsz (j : ℕ) : ℕ := (bg j).length
-- First endpoint of the `t`th edge of the gadget `j` in copy `c`.
@[nolint docBlame]
def EA (c j t : ℕ) : ℕ := emb c ((bg j).getD t (0, 0)).1
-- Second endpoint of the `t`th edge of the gadget `j` in copy `c`.
@[nolint docBlame]
def EB (c j t : ℕ) : ℕ := emb c ((bg j).getD t (0, 0)).2

-- The sum of `f` over `[0, n)` by recursion, suitable for kernel evaluation.
@[nolint docBlame]
def sumR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumR f n + f n

/- `sumR` is the finite sum over `Finset.range`. -/
lemma sumR_eq (f : ℕ → ℕ) (n : ℕ) : sumR f n = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp [sumR, Finset.sum_range_succ, ih]

-- Whether vertex `v` is an endpoint of the `t`th edge of gadget `j` in copy `c`.
@[nolint docBlame]
def inc (v c j t : ℕ) : ℕ := if v = EA c j t ∨ v = EB c j t then 1 else 0
-- The number of edges of gadget `j` in copy `c` meeting `v`.
@[nolint docBlame]
def cnt (c j v : ℕ) : ℕ := sumR (fun t => inc v c j t) (gsz j)
-- The degree of `v` in the whole graph.
@[nolint docBlame]
def deg (v : ℕ) : ℕ := sumR (fun c => sumR (fun j => cnt c j v) 76) 6

-- Number of gadget edges meeting the base vertex `v`.
@[nolint docBlame]
def bcnt (v : ℕ) (g : List (ℕ × ℕ)) : ℕ := g.countP (fun e => decide (v = e.1 ∨ v = e.2))

set_option maxRecDepth 100000

/- There are 76 gadgets. -/
theorem bg_len : baseGad.length = 76 := by decide +kernel

/- Gadget edges are between distinct base vertices below 45. -/
theorem bf_valid : ∀ g ∈ baseGad, ∀ e ∈ g, e.1 < 45 ∧ e.2 < 45 ∧ e.1 ≠ e.2 := by decide +kernel

/- Every gadget has an edge. -/
theorem bf_pos : ∀ g ∈ baseGad, 0 < g.length := by decide +kernel

/- Consecutive edges of a gadget share an inner vertex. -/
theorem bf_chain : ∀ g ∈ baseGad, ∀ t < g.length, t + 1 < g.length →
    ∃ v < 45, 16 ≤ v ∧ (v = (g.getD t (0, 0)).1 ∨ v = (g.getD t (0, 0)).2) ∧
      (v = (g.getD (t + 1) (0, 0)).1 ∨ v = (g.getD (t + 1) (0, 0)).2) := by decide +kernel

/- Every inner base vertex has degree 6 over the 76 gadgets. -/
theorem bf_deg : ∀ v < 45, 16 ≤ v → sumR (fun j => bcnt v (bg j)) 76 = 6 := by decide +kernel

/- The degree of a coordinate vertex in a gadget is the corresponding coordinate of `Sp` mod 6. -/
theorem bf_self : ∀ j < 76, ∀ i < 15, bcnt i (bg j) % 6 = sp j i := by decide +kernel

/- The 76 gadgets have 221 edges together. -/
theorem bf_size : sumR gsz 76 = 221 := by decide +kernel

/- `List.getD` stays in the list inside the length. -/
lemma getD_mem' {α : Type} (l : List α) (d : α) (t : ℕ) (h : t < l.length) : l.getD t d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/- Gadgets are members of `baseGad`. -/
lemma bg_mem (j : ℕ) (hj : j < 76) : bg j ∈ baseGad := by
  have h : j < baseGad.length := by rw [bg_len]; exact hj
  unfold bg
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/- `emb` lands below 265. -/
lemma emb_lt (c a : ℕ) (hc : c < 6) (ha : a < 45) : emb c a < 265 := by
  unfold emb; split_ifs <;> omega

/- `emb c` is injective on the base vertices. -/
lemma emb_inj (c a b : ℕ) (hc : c < 6) (ha : a < 45) (hb : b < 45) (h : emb c a = emb c b) :
    a = b := by
  unfold emb at h; split_ifs at h <;> omega

/- The preimage of an inner vertex under the embeddings: its copy and its base vertex. -/
lemma emb_inner (p c a : ℕ) (hp : 91 ≤ p) (hp2 : p < 265) (hc : c < 6) (ha : a < 45) :
    p = emb c a ↔ (c = (p - 91) / 29 ∧ a = 16 + (p - 91) % 29) := by
  unfold emb; split_ifs <;> omega

/- The preimage of a coordinate vertex under the embeddings: its copy and its coordinate. -/
lemma emb_coord (c c' i a : ℕ) (hc : c < 6) (hc' : c' < 6) (hi : i < 15) (ha : a < 45) :
    15 * c + i = emb c' a ↔ (c' = c ∧ a = i) := by
  unfold emb; split_ifs <;> omega

/- `List.countP` as a finite sum over positions. -/
lemma countP_sum {α : Type} (l : List α) (d : α) (p : α → Bool) :
    l.countP p = ∑ t ∈ Finset.range l.length, if p (l.getD t d) = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp

/- `cnt` as a count over the base gadget. -/
lemma cnt_eq (c j v : ℕ) :
    cnt c j v = (bg j).countP (fun e => decide (v = emb c e.1 ∨ v = emb c e.2)) := by
  unfold cnt inc EA EB gsz
  rw [sumR_eq, countP_sum (bg j) (0, 0)]
  simp only [decide_eq_true_eq]

/- Validity of the base gadgets. -/
lemma bg_valid (j : ℕ) (hj : j < 76) : ∀ e ∈ bg j, e.1 < 45 ∧ e.2 < 45 ∧ e.1 ≠ e.2 :=
  bf_valid _ (bg_mem j hj)

/- Edge endpoints are distinct vertices below 265. -/
theorem k_valid : ∀ c < 6, ∀ j < 76, ∀ t < gsz j,
    EA c j t < 265 ∧ EB c j t < 265 ∧ EA c j t ≠ EB c j t := by
  intro c hc j hj t ht
  have hv := bg_valid j hj _ (getD_mem' (bg j) (0, 0) t ht)
  exact ⟨emb_lt c _ hc hv.1, emb_lt c _ hc hv.2.1, fun h => hv.2.2 (emb_inj c _ _ hc hv.1 hv.2.1 h)⟩

/- All gadgets are nonempty. -/
theorem k_pos : ∀ j < 76, 0 < gsz j := fun j hj => bf_pos _ (bg_mem j hj)

/- The graph has `1326 = 5 * 265 + 1` edges. -/
theorem k_size : sumR (fun _ => sumR gsz 76) 6 = 1326 := by
  rw [bf_size]; decide

/- Along a gadget, consecutive edges share an inner vertex. -/
theorem k_chain : ∀ c < 6, ∀ j < 76, ∀ t < gsz j, t + 1 < gsz j →
    ∃ p < 265, 91 ≤ p ∧ (p = EA c j t ∨ p = EB c j t) ∧
      (p = EA c j (t + 1) ∨ p = EB c j (t + 1)) := by
  intro c hc j hj t ht ht1
  obtain ⟨v, hv45, hv16, hva, hvb⟩ := bf_chain (bg j) (bg_mem j hj) t ht ht1
  refine ⟨emb c v, emb_lt c v hc hv45, ?_, ?_, ?_⟩
  · unfold emb; split_ifs <;> omega
  · unfold EA EB
    rcases hva with h | h <;> rw [h] <;> simp
  · unfold EA EB
    rcases hvb with h | h <;> rw [h] <;> simp

/- The degree of a coordinate vertex in a gadget is the term coordinate mod 6. -/
theorem k_cnt_self : ∀ c < 6, ∀ j < 76, ∀ i < 15, cnt c j (15 * c + i) % 6 = sp j i := by
  intro c hc j hj i hi
  rw [← bf_self j hj i hi, cnt_eq]
  unfold bcnt
  congr 1
  apply List.countP_congr
  intro e he
  have hv := bg_valid j hj e he
  have h1 := emb_coord c c i e.1 hc hc hi hv.1
  have h2 := emb_coord c c i e.2 hc hc hi hv.2.1
  simp only [decide_eq_true_eq]
  rw [h1, h2]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr ⟨rfl, h.symm⟩

/- Edges of a different copy do not meet the coordinate vertices of copy `c`. -/
theorem k_cnt_other : ∀ c < 6, ∀ c' < 6, c' ≠ c → ∀ j < 76, ∀ i < 15,
    cnt c' j (15 * c + i) = 0 := by
  intro c hc c' hc' hne j hj i hi
  rw [cnt_eq, List.countP_eq_zero]
  intro e he
  have hv := bg_valid j hj e he
  have h1 := emb_coord c c' i e.1 hc hc' hi hv.1
  have h2 := emb_coord c c' i e.2 hc hc' hi hv.2.1
  simp only [decide_eq_true_eq]
  rw [h1, h2]
  rintro (⟨h', _⟩ | ⟨h', _⟩) <;> exact hne h'

/- Every inner vertex has degree 6. -/
theorem k_deg : ∀ p < 265, 91 ≤ p → deg p = 6 := by
  intro p hp hp91
  have hc0 : (p - 91) / 29 < 6 := by omega
  have hv45 : 16 + (p - 91) % 29 < 45 := by omega
  have hcnt : ∀ c < 6, ∀ j < 76, cnt c j p =
      if c = (p - 91) / 29 then bcnt (16 + (p - 91) % 29) (bg j) else 0 := by
    intro c hc j hj
    rw [cnt_eq]
    split_ifs with h
    · unfold bcnt
      apply List.countP_congr
      intro e he
      have hv := bg_valid j hj e he
      have h1 := emb_inner p c e.1 hp91 hp hc hv.1
      have h2 := emb_inner p c e.2 hp91 hp hc hv.2.1
      simp only [decide_eq_true_eq]
      rw [h1, h2]
      constructor
      · rintro (⟨_, h'⟩ | ⟨_, h'⟩)
        · exact Or.inl h'.symm
        · exact Or.inr h'.symm
      · rintro (h' | h')
        · exact Or.inl ⟨h, h'.symm⟩
        · exact Or.inr ⟨h, h'.symm⟩
    · rw [List.countP_eq_zero]
      intro e he
      have hv := bg_valid j hj e he
      have h1 := emb_inner p c e.1 hp91 hp hc hv.1
      have h2 := emb_inner p c e.2 hp91 hp hc hv.2.1
      simp only [decide_eq_true_eq]
      rw [h1, h2]
      rintro (⟨h', _⟩ | ⟨h', _⟩) <;> exact h h'
  unfold deg
  rw [sumR_eq, Finset.sum_eq_single ((p - 91) / 29)]
  · have : sumR (fun j => cnt ((p - 91) / 29) j p) 76 =
        sumR (fun j => bcnt (16 + (p - 91) % 29) (bg j)) 76 := by
      rw [sumR_eq, sumR_eq]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcnt _ hc0 j (Finset.mem_range.mp hj)]
      simp
    rw [this]
    exact bf_deg _ hv45 (by omega)
  · intro c hc hne
    rw [sumR_eq]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hcnt c (Finset.mem_range.mp hc) j (Finset.mem_range.mp hj)]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_range.mpr hc0) h

/-! ### The graph -/

-- The edges of the graph: a copy, a gadget and an edge of that gadget.
@[nolint docBlame]
abbrev Edge : Type := Σ _ : Fin 6, Σ j : Fin 76, Fin (gsz j.val)

-- The first endpoint of an edge as a natural number.
@[nolint docBlame]
def endA (e : Edge) : ℕ := EA e.1.val e.2.1.val e.2.2.val
-- The second endpoint of an edge as a natural number.
@[nolint docBlame]
def endB (e : Edge) : ℕ := EB e.1.val e.2.1.val e.2.2.val

/- The first endpoint is below 265. -/
lemma endA_lt (e : Edge) : endA e < 265 :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).1

/- The second endpoint is below 265. -/
lemma endB_lt (e : Edge) : endB e < 265 :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).2.1

/- The endpoints of an edge differ. -/
lemma endA_ne (e : Edge) : endA e ≠ endB e :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).2.2

-- The two endpoints of an edge of the gadget graph.
@[nolint docBlame]
def ends (e : Edge) : Sym2 (Fin 265) := s(⟨endA e, endA_lt e⟩, ⟨endB e, endB_lt e⟩)

/- The graph has no loops. -/
lemma ends_loopless (e : Edge) : ¬ (ends e).IsDiag := by
  unfold ends
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact endA_ne e (congrArg Fin.val h)

/- A vertex lies on an edge iff it is one of its endpoints. -/
lemma mem_ends (e : Edge) (v : Fin 265) : v ∈ ends e ↔ v.val = endA e ∨ v.val = endB e := by
  unfold ends
  rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]

/- Sums over `Edge` as nested sums over copy, gadget and position. -/
lemma sum_edge (g : ℕ → ℕ → ℕ → ℕ) :
    ∑ e : Edge, g e.1.val e.2.1.val e.2.2.val =
      sumR (fun c => sumR (fun j => sumR (fun t => g c j t) (gsz j)) 76) 6 := by
  have h1 : ∀ (c j : ℕ), ∑ t : Fin (gsz j), g c j t.val = sumR (fun t => g c j t) (gsz j) := by
    intro c j
    rw [sumR_eq]
    exact Fin.sum_univ_eq_sum_range (fun t => g c j t) (gsz j)
  have h2 : ∀ c : ℕ, ∑ j : Fin 76, sumR (fun t => g c j.val t) (gsz j.val) =
      sumR (fun j => sumR (fun t => g c j t) (gsz j)) 76 := by
    intro c
    rw [sumR_eq]
    exact Fin.sum_univ_eq_sum_range (fun j => sumR (fun t => g c j t) (gsz j)) 76
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, h1, h2]
  rw [sumR_eq]
  exact Fin.sum_univ_eq_sum_range (fun c => sumR (fun j => sumR (fun t => g c j t) (gsz j)) 76) 6

/- The graph has 1326 edges. -/
theorem card_edge : Fintype.card Edge = 1326 := by
  rw [Fintype.card_eq_sum_ones]
  refine (sum_edge (fun _ _ _ => 1)).trans ?_
  decide +kernel

/- The number of edges meeting `p` is `deg p`. -/
lemma card_inc (p : Fin 265) :
    (Finset.univ.filter fun e : Edge => p ∈ ends e).card = deg p.val := by
  rw [Finset.card_filter]
  have h := sum_edge (fun c j t => inc p.val c j t)
  simp only [mem_ends]
  exact h

/- Sums of termwise congruent functions are congruent mod 6. -/
lemma sum_mod_congr {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i % 6 = g i % 6) : (∑ i ∈ s, f i) % 6 = (∑ i ∈ s, g i) % 6 := by
  rw [Finset.sum_nat_mod s 6 f, Finset.sum_nat_mod s 6 g]
  congr 1
  exact Finset.sum_congr rfl h

/- The degree of `v` in a union of whole gadgets is a sum of `cnt`. -/
lemma deg_T_eq (selb : Fin 6 → Fin 76 → Bool) (T : Finset Edge)
    (hmem : ∀ e : Edge, e ∈ T ↔ selb e.1 e.2.1 = true) (v : Fin 265) :
    (T.filter (fun e => v ∈ ends e)).card =
      ∑ c : Fin 6, ∑ j : Fin 76, if selb c j = true then cnt c.val j.val v.val else 0 := by
  have h1 : T.filter (fun e => v ∈ ends e) =
      Finset.univ.filter (fun e : Edge => selb e.1 e.2.1 = true ∧ v ∈ ends e) := by
    ext e
    simp [hmem]
  rw [h1, Finset.card_filter]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : selb c j = true
  · simp only [hs, true_and, ite_true]
    unfold cnt
    rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun t => inc v.val c.val j.val t) (gsz j.val)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [inc, mem_ends]
    rfl
  · simp [hs]

/-- **Ning's 265-vertex multigraph has no nonempty $6$-divisible edge set.** In the loopless
multigraph on the vertices $0, \dots, 264$ with 1326 edges that realizes six copies of $S'$,
one gadget per term in each copy, with all six copies sharing one vertex, every nonempty set
of edges has a vertex at which the number of its edges is not divisible by $6$.

Source: B. Ning, *Counterexamples to the Alon–Friedland–Kalai conjecture*, arXiv:2612.06621v1
(unrefereed preprint), Theorem 3(i) at $t = 6$, pp. 2–3, with the construction in its proof,
p. 6. -/
theorem no_divisible (T : Finset Edge) (hT : T.Nonempty) :
    ∃ v : Fin 265, ¬ 6 ∣ (T.filter (fun e => v ∈ ends e)).card := by
  by_contra hcon
  push Not at hcon
  -- an inner vertex has degree exactly 6, so a divisible set takes all or none of its edges
  have hforce : ∀ (e1 e2 : Edge) (p : Fin 265), 91 ≤ p.val → p ∈ ends e1 → p ∈ ends e2 →
      (e1 ∈ T ↔ e2 ∈ T) := by
    intro e1 e2 p hp h1 h2
    have hcard : (Finset.univ.filter fun e : Edge => p ∈ ends e).card = 6 := by
      rw [card_inc]; exact k_deg p.val p.2 hp
    have hsub : T.filter (fun e => p ∈ ends e) ⊆
        Finset.univ.filter (fun e : Edge => p ∈ ends e) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.2
    have hle := Finset.card_le_card hsub
    obtain ⟨k, hk⟩ := hcon p
    rw [hcard] at hle
    have h06 : (T.filter (fun e => p ∈ ends e)).card = 0 ∨
        (T.filter (fun e => p ∈ ends e)).card = 6 := by omega
    rcases h06 with h0 | h6
    · have hnot : ∀ e, p ∈ ends e → e ∉ T := by
        intro e he heT
        have : e ∈ T.filter (fun e => p ∈ ends e) := Finset.mem_filter.mpr ⟨heT, he⟩
        rw [Finset.card_eq_zero.mp h0] at this
        simp at this
      exact ⟨fun h => absurd h (hnot e1 h1), fun h => absurd h (hnot e2 h2)⟩
    · have heq : T.filter (fun e => p ∈ ends e) =
          Finset.univ.filter (fun e : Edge => p ∈ ends e) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hall : ∀ e, p ∈ ends e → e ∈ T := by
        intro e he
        have : e ∈ Finset.univ.filter (fun e : Edge => p ∈ ends e) := by simp [he]
        rw [← heq] at this
        exact (Finset.mem_filter.mp this).1
      exact ⟨fun _ => hall e2 h2, fun _ => hall e1 h1⟩
  -- chains of edges through inner vertices force whole gadgets
  have hgad : ∀ (c : Fin 6) (j : Fin 76) (t : ℕ) (ht : t < gsz j.val),
      ((⟨c, j, ⟨t, ht⟩⟩ : Edge) ∈ T ↔ (⟨c, j, ⟨0, k_pos j.val j.2⟩⟩ : Edge) ∈ T) := by
    intro c j t
    induction t with
    | zero => intro ht; exact Iff.rfl
    | succ t ih =>
      intro ht
      obtain ⟨p, hp265, hp91, hpt, hpt1⟩ := k_chain c.val c.2 j.val j.2 t (by omega) ht
      have h := hforce ⟨c, j, ⟨t, by omega⟩⟩ ⟨c, j, ⟨t + 1, ht⟩⟩ ⟨p, hp265⟩ hp91
        ((mem_ends _ _).mpr hpt) ((mem_ends _ _).mpr hpt1)
      exact h.symm.trans (ih (by omega))
  let selb : Fin 6 → Fin 76 → Bool := fun c j =>
    decide ((⟨c, j, ⟨0, k_pos j.val j.2⟩⟩ : Edge) ∈ T)
  have hmem : ∀ e : Edge, e ∈ T ↔ selb e.1 e.2.1 = true := by
    rintro ⟨c, j, ⟨t, ht⟩⟩
    simp only [selb, decide_eq_true_eq]
    exact hgad c j t ht
  let xc : Fin 6 → ℕ → Bool := fun c j => if h : j < 76 then selb c ⟨j, h⟩ else false
  have hsel : ∀ c : Fin 6, ∀ i < 15,
      (∑ j ∈ Finset.range 76, fx (xc c) i j) % 6 = 0 := by
    intro c i hi
    have hv : 15 * c.val + i < 265 := by have := c.2; omega
    have hdiv := hcon ⟨15 * c.val + i, hv⟩
    rw [deg_T_eq selb T hmem] at hdiv
    have hc : ∑ c' : Fin 6, ∑ j : Fin 76,
        (if selb c' j = true then cnt c'.val j.val (15 * c.val + i) else 0) =
        ∑ j : Fin 76, if selb c j = true then cnt c.val j.val (15 * c.val + i) else 0 := by
      apply Finset.sum_eq_single c
      · intro c' _ hne
        apply Finset.sum_eq_zero
        intro j _
        have : cnt c'.val j.val (15 * c.val + i) = 0 :=
          k_cnt_other c.val c.2 c'.val c'.2 (fun h => hne (Fin.ext h)) j.val j.2 i hi
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ c) h
    have hdiv' : 6 ∣ ∑ j : Fin 76,
        if selb c j = true then cnt c.val j.val (15 * c.val + i) else 0 := by
      have := hdiv
      simp only at this
      rw [hc] at this
      exact this
    have hmod := sum_mod_congr (Finset.univ : Finset (Fin 76))
      (fun j => if selb c j = true then cnt c.val j.val (15 * c.val + i) else 0)
      (fun j => if selb c j = true then sp j.val i else 0) (by
        intro j _
        by_cases hs : selb c j = true
        · simp only [hs, ite_true]
          rw [k_cnt_self c.val c.2 j.val j.2 i hi]
          exact (Nat.mod_eq_of_lt (sp_lt j.val j.2 i hi)).symm
        · simp [hs])
    have hsum : (∑ j : Fin 76, if selb c j = true then sp j.val i else 0) =
        ∑ j ∈ Finset.range 76, fx (xc c) i j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => fx (xc c) i j) 76]
      apply Finset.sum_congr rfl
      intro j _
      simp [fx, xc]
    rw [← hsum, ← hmod]
    exact Nat.mod_eq_zero_of_dvd hdiv'
  obtain ⟨⟨c, j, ⟨t, ht⟩⟩, he⟩ := hT
  have h1 : selb c j = true := (hmem _).mp he
  have h2 : xc c j.val = false := zsf (xc c) (hsel c) j.val j.2
  have h3 : xc c j.val = selb c j := by simp [xc, j.2]
  rw [h3] at h2
  rw [h2] at h1
  exact Bool.false_ne_true h1

/-! ### The conjecture and its refutation -/

/-- **Loopless multigraph.** A loopless multigraph $G$ with vertex set $V$ and edge set $E$.
Each edge has an unordered pair of distinct endpoints, and parallel edges are allowed.

Derived here: the encoding by an endpoint pair per edge is the formalization's own choice. -/
structure LGraph (V E : Type) where
  /-- The unordered pair of endpoints of each edge. -/
  ends : E → Sym2 V
  loopless : ∀ e, ¬ (ends e).IsDiag

/-- **Nontrivial $k$-divisible subgraph.** A loopless multigraph $G$ has a nontrivial
$k$-divisible subgraph if some nonempty finite set $T$ of its edges meets every vertex in a
number of edges divisible by $k$.

Source: B. Ning, *Counterexamples to the Alon–Friedland–Kalai conjecture*, arXiv:2612.06621v1
(unrefereed preprint), p. 2, the definitions of $k$-divisible and nontrivial. -/
def LGraph.HasDivisibleSubgraph {V E : Type} [DecidableEq V] (k : ℕ) (G : LGraph V E) : Prop :=
  ∃ T : Finset E, T.Nonempty ∧ ∀ v : V, k ∣ (T.filter (fun e => v ∈ G.ends e)).card

/-- **The Alon–Friedland–Kalai conjecture for $k$.** For a natural number $k$, every finite
loopless multigraph with $n \ge 3$ vertices and more than $(k - 1)n$ edges has a nonempty set of
edges in which every vertex has degree divisible by $k$. The subtraction is in the natural numbers.

Source: N. Alon, S. Friedland and G. Kalai, *Regular subgraphs of almost regular graphs*,
J. Combin. Theory Ser. B 37 (1984), 79–91, Conjecture 3.7, p. 85, for positive $k$, as stated in
B. Ning, *Counterexamples to the Alon–Friedland–Kalai conjecture*, arXiv:2612.06621v1
(unrefereed preprint), Conjecture 1, p. 2. -/
def AFKConjecture (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : LGraph V E),
    3 ≤ Fintype.card V → (k - 1) * Fintype.card V < Fintype.card E →
      G.HasDivisibleSubgraph k

/-- **The Alon–Friedland–Kalai conjecture fails for $k = 6$.** The witness is a loopless multigraph
with $265$ vertices and $1326 = 5 \cdot 265 + 1$ edges in which no nonempty set of edges gives
every vertex a degree divisible by $6$.

Source: B. Ning, *Counterexamples to the Alon–Friedland–Kalai conjecture*, arXiv:2612.06621v1
(unrefereed preprint), Theorem 3(i) at $t = 6$, pp. 2–3, with the construction in its proof,
p. 6. The sequence comes from W. Gao, A. Geroldinger, G. Wang and X. Zeng, *A disproof of the
van Emde Boas–Kruyswijk conjecture on the Davenport constant*, arXiv:2611.24775v3 (unrefereed
preprint), Lemma 3.1 and the proof of Theorem 1.1. -/
theorem not_afk_six : ¬ AFKConjecture 6 := by
  intro h
  obtain ⟨T, hT, hdiv⟩ := h (Fin 265) Edge ⟨ends, ends_loopless⟩ (by simp)
    (by have := card_edge; simp only [Fintype.card_fin]; omega)
  obtain ⟨v, hv⟩ := no_divisible T hT
  exact hv (hdiv v)

end MathlibExt.Combinatorics.AlonFriedlandKalai
