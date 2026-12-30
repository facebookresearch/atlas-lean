/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf101110
import MathlibExt.Combinatorics.Enumerative.InversionRepeatedMaximum
import MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import MathlibExt.Combinatorics.Enumerative.InversionSequenceAvoid011102120
import MathlibExt.Combinatorics.Enumerative.InversionSequenceAvoidSeven
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternReductions
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000100120201210
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000102120FiveClass
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf010102120FiveClasses
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGFNinePatterns
import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGF010101102201210Catalan
import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The number of I-Wilf classes of sets of length-3 patterns

There are thirteen patterns of length 3. Two sets of patterns are I-Wilf-equivalent when, for
every `n`, the same number of inversion sequences of length `n` avoid them. This file counts the
classes of this relation among the sets of `d` patterns, for `5 ≤ d ≤ 13`.

## Main results

* `MetaMathlibExt.invSeq_wilfClassCount`: the sets of `5, 6, …, 13` patterns form `219`, `167`,
  `105`, `61`, `35`, `21`, `10`, `4` and `1` classes.

## Proof

A set of patterns is a bitmask below `2 ^ 13`. Adding the patterns that
`MetaMathlibExt.invSeq_reducible_pattern_sets` allows to add does not change the counts, and leaves
490 sets.

*Upper bound.* 181 pairs of these sets are shown to have the same counts. After a prefix, the
continuations depend only on the values that may still be used and on the ordered pairs of values
that may not both follow. For most sets these data take finitely many shapes, with two sizes as
parameters. A machine lists the shapes and the moves between them, and its correctness is a finite
check. Two machines are compared either by linear relations between their states that the moves
preserve, or by generating functions of the states that satisfy the equations given by the moves.
Six pairs are treated separately, three of them with the known results
`MetaMathlibExt.invSeqAvoidGF_011_102_120`,
`MetaMathlibExt.invSeqAvoidGF_010_101_102_201_210_catalan` and
`MetaMathlibExt.invSeq_wilf_000_010_100_120_101_110`.

*Lower bound.* The counts for lengths up to 9, computed from the same recursion, separate the
remaining classes of each size.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76.
-/

namespace MetaMathlibExt

open PowerSeries

/-- A pair `(a, b)` of 13-bit pattern-set bitmasks or rule parameters. -/
private abbrev MaskPair := ℕ × ℕ

/-- A table of bitmask rows used in the finite-automaton transition check. -/
private abbrev MaskTable := List (List ℕ)

/-- The comparison of `a` with `b`: `0` for less, `1` for equal and `2` for greater. -/
private def cp (a b : ℕ) : ℕ := if a < b then 0 else if a = b then 1 else 2

/-- For the comparisons of a triple, the number of its pattern among the thirteen patterns, and
`13` when the triple has no pattern in the list or the comparisons are inconsistent. -/
private def tab : List ℕ :=
  [4, 3, 5, 13, 13, 2, 13, 13, 10, 1, 13, 13, 13, 0, 13, 13, 13, 9, 8, 13, 13, 7, 13, 13, 11, 6, 12]

/-- Whether the pattern set `m` forbids a triple with the given three comparisons. -/
private def bd (m a b c : ℕ) : Bool :=
  decide (tab.getD (9 * a + 3 * b + c) 13 < 13) && m.testBit (tab.getD (9 * a + 3 * b + c) 13)

/-- The thirteen patterns. -/
private def pat (i : ℕ) : Fin 3 → ℕ :=
  [![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![0, 2, 1], ![1, 0, 0],
    ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]].getD i ![0, 0, 0]

/-- The pattern set with bitmask `m`. -/
private def patSet (m : ℕ) : Finset (Fin 3 → ℕ) :=
  ((Finset.range 13).filter fun i => m.testBit i = true).image pat

private theorem cp_lt {a b : ℕ} (h : a < b) : cp a b = 0 := by simp [cp, h]

private theorem cp_eq {a b : ℕ} (h : a = b) : cp a b = 1 := by simp [cp, h]

private theorem cp_gt {a b : ℕ} (h : b < a) : cp a b = 2 := by
  unfold cp; split_ifs <;> omega

private theorem sameOrder_pat (x y z i : ℕ) (hi : i < 13) :
    InvSeqPatternSameOrder x y z (pat i) ↔ tab.getD (9 * cp x y + 3 * cp x z + cp y z) 13 = i := by
  rw [invSeqPatternSameOrder_iff]
  rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy x z with h2 | h2 | h2 <;>
    rcases lt_trichotomy y z with h3 | h3 | h3 <;> try omega
  all_goals
    first | rw [cp_lt h1] | rw [cp_eq h1] | rw [cp_gt h1]
    first | rw [cp_lt h2] | rw [cp_eq h2] | rw [cp_gt h2]
    first | rw [cp_lt h3] | rw [cp_eq h3] | rw [cp_gt h3]
    interval_cases i <;> simp [pat, tab] <;> omega

/-- The number of ways to append `r` entries at position `k` when `S` lists the values still
allowed and `N` the ordered pairs of values that may no longer both follow. -/
private def ext (m : ℕ) : ℕ → (ℕ → Bool) → (ℕ → ℕ → Bool) → ℕ → ℕ
  | 0, _, _, _ => 1
  | r + 1, S, N, k => ∑ i ∈ (Finset.range (k + 1)).filter (fun i => S i = true),
      ext m r (fun v => S v && !N i v)
        (fun y z => N y z || bd m (cp i y) (cp i z) (cp y z)) (k + 1)

/-- The sequences counted by `ext`. -/
private def Good (m : ℕ) (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k r : ℕ) (e : Fin r → ℕ) : Prop :=
  (∀ i, e i ≤ k + i) ∧ (∀ i, S (e i) = true) ∧ (∀ i j, i < j → N (e i) (e j) = false) ∧
    ∀ i j l, i < j → j < l → bd m (cp (e i) (e j)) (cp (e i) (e l)) (cp (e j) (e l)) = false

private theorem good_cons (m : ℕ) (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k r x : ℕ)
    (e : Fin r → ℕ) : Good m S N k (r + 1) (Fin.cons x e) ↔ (x ≤ k ∧ S x = true) ∧
      Good m (fun v => S v && !N x v)
        (fun y z => N y z || bd m (cp x y) (cp x z) (cp y z)) (k + 1) r e := by
  have hk (i : Fin r) : k + (i.val + 1) = k + 1 + i.val := by omega
  simp only [Good, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, add_zero, hk, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero,
    false_imp_iff, true_imp_iff, true_and, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, forall_and, implies_true]
  tauto

/-- Splitting off the first entry. -/
private def consEquiv (m : ℕ) (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k r : ℕ) :
    {e // Good m S N k (r + 1) e} ≃
      Σ x : {x : ℕ // x ≤ k ∧ S x = true}, {e // Good m (fun v => S v && !N x v)
        (fun y z => N y z || bd m (cp x y) (cp x z) (cp y z)) (k + 1) r e} where
  toFun e :=
    have h := (good_cons m S N k r (e.1 0) (Fin.tail e.1)).mp
      (by simpa only [Fin.cons_self_tail] using e.2)
    ⟨⟨e.1 0, h.1⟩, ⟨Fin.tail e.1, h.2⟩⟩
  invFun q := ⟨Fin.cons q.1.1 q.2.1, (good_cons m S N k r _ _).mpr ⟨q.1.2, q.2.2⟩⟩
  left_inv e := Subtype.ext (Fin.cons_self_tail e.1)
  right_inv _ := rfl

private theorem card_good (m r : ℕ) : ∀ (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k : ℕ),
    Finite {e // Good m S N k r e} ∧ Nat.card {e // Good m S N k r e} = ext m r S N k := by
  induction r with
  | zero =>
    intro S N k
    have hu : Unique {e // Good m S N k 0 e} :=
      { default := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0⟩
        uniq := fun e => Subtype.ext (funext fun i => i.elim0) }
    exact ⟨inferInstance, Nat.card_unique⟩
  | succ r ih =>
    intro S N k
    have hp (x : ℕ) : x ∈ (Finset.range (k + 1)).filter (fun i => S i = true) ↔
        x ≤ k ∧ S x = true := by simp
    let ft : Fintype {x : ℕ // x ≤ k ∧ S x = true} := Fintype.subtype _ hp
    have hf (x : {x : ℕ // x ≤ k ∧ S x = true}) := (ih (fun v => S v && !N x v)
      (fun y z => N y z || bd m (cp x y) (cp x z) (cp y z)) (k + 1)).1
    refine ⟨Finite.of_equiv _ (consEquiv m S N k r).symm, ?_⟩
    rw [Nat.card_congr (consEquiv m S N k r), Nat.card_sigma, ext, Finset.sum_subtype _ hp]
    exact Finset.sum_congr rfl fun x _ => (ih _ _ _).2

private theorem getD_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD, h]

/-- One kind of continuation. For `k = 0` it is a single choice, for `k = 1` a choice in the run of
size `s` and for `k = 2` a choice in the last run; the target has number `t`, run size
`c + a * s + b * j` (`c + (s - 1 - j)` for `b = 2`) and slack `d + h` or `d + (h - j)`. -/
private structure Mv where
  /-- the kind -/
  k : ℕ
  /-- the coefficient of the run size -/
  a : ℕ
  /-- the coefficient of the summation index -/
  b : ℕ
  /-- the constant in the new run size -/
  c : ℕ
  /-- the constant in the new slack -/
  d : ℕ
  /-- the target -/
  t : ℕ
deriving DecidableEq

private def Mv.ap (e : Mv) (g : ℕ → ℕ → ℤ) (s h : ℕ) : ℤ :=
  match e.k with
  | 0 => g (e.c + e.a * s) (e.d + h)
  | 1 => ∑ j ∈ Finset.range s, g (e.c + if e.b = 2 then s - 1 - j else e.b * j) (e.d + h)
  | _ => ∑ j ∈ Finset.range h, g (e.c + e.a * s + e.b * j) (e.d + (h - j))

/-- The numbers of continuations of length `r` from the states of a machine. -/
private def G (A : List (List Mv)) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 1
  | r + 1, q, s, h => ((A.getD q []).map fun e => e.ap (G A r e.t) s h).sum

/-- A linear form in the run size `s`, the summation index `j` and the slack `h`. -/
private structure Fm where
  /-- the constant term -/
  c : ℤ
  /-- the coefficient of `s` -/
  x : ℤ
  /-- the coefficient of `j` -/
  y : ℤ
  /-- the coefficient of `h` -/
  z : ℤ
deriving DecidableEq

private def Fm.ev (f : Fm) (s j h : ℕ) : ℤ := f.c + f.x * s + f.y * j + f.z * h

private def Fm.add (f g : Fm) : Fm := ⟨f.c + g.c, f.x + g.x, f.y + g.y, f.z + g.z⟩

private theorem Fm.ev_add (f g : Fm) (s j h : ℕ) :
    (f.add g).ev s j h = f.ev s j h + g.ev s j h := by
  simp only [Fm.ev, Fm.add]; ring

private def fsum : List Fm → Fm
  | [] => ⟨0, 0, 0, 0⟩
  | f :: l => f.add (fsum l)

private theorem ev_fsum (l : List Fm) (s j h : ℕ) :
    (fsum l).ev s j h = (l.map fun f => f.ev s j h).sum := by
  induction l with
  | nil => simp [fsum, Fm.ev]
  | cons f l ih => rw [fsum, Fm.ev_add, ih, List.map_cons, List.sum_cons]

/-- A state: the allowed values are partitioned into ordered items of kind `0` (one value), `1`
(a run of `s` allowed values), or `2` (the top item, containing every `v > k` and exactly `h`
allowed values `≤ k`, where `k` is the next position). `M` marks forbidden item pairs. -/
private structure Sh where
  /-- the kinds of the items -/
  K : List ℕ
  /-- the forbidden pairs -/
  M : ℕ
deriving DecidableEq

private def Sh.kd (σ : Sh) (a : ℕ) : ℕ := σ.K.getD a 3

private def Sh.T (σ : Sh) (c a b : ℕ) : Bool := σ.M.testBit (3 * (8 * a + b) + c)

private def Sh.top (σ : Sh) : Bool := σ.kd (σ.K.length - 1) == 2

private def kf : ℕ → Fm
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

/-- Realization of a shape at next position `k`: kind-`0`/`1` items hold `1`/`s` allowed values,
and a kind-`2` top item (when present) contains every `v > k` together with `h` allowed values
`≤ k`. -/
private structure Real (σ : Sh) (s h : ℕ) (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k : ℕ)
    (π : ℕ → ℕ) : Prop where
  mono : ∀ y z, S y = true → S z = true → y ≤ z → π y ≤ π z
  lt : ∀ v, S v = true → π v < σ.K.length
  card : ∀ a < σ.K.length, (((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = a).card : ℤ)
    = (kf (σ.kd a)).ev s 0 h
  top : ∀ v, k < v → if σ.top then S v = true ∧ π v = σ.K.length - 1 else S v = false
  pair : ∀ y z, S y = true → S z = true → N y z = σ.T (cp y z) (π y) (π z)

/-- After a choice in item `a` the items are `0, …, a - 1`, the parts of `a` below, at and above
the chosen value, and the later items. `bI` is the old item of a new one. -/
private def bI (a u : ℕ) : ℕ := if u ≤ a then u else if u ≤ a + 2 then a else u - 2

/-- The comparison of a new item with the chosen value. -/
private def pI (a u : ℕ) : ℕ := if u ≤ a then 0 else if u = a + 1 then 1 else 2

/-- The new item exists and stays allowed. -/
private def gd (σ : Sh) (a u : ℕ) : Bool :=
  (σ.kd a != 0 || (u != a && u != a + 2)) && !σ.T (2 - pI a u) a (bI a u)

/-- The size of a new item. -/
private def pf (σ : Sh) (a u : ℕ) : Fm :=
  if u = a then ⟨0, 0, 1, 0⟩ else if u = a + 1 then ⟨1, 0, 0, 0⟩ else
    if u = a + 2 then (kf (σ.kd a)).add ⟨-1, 0, -1, 0⟩ else kf (σ.kd (bI a u))

/-- The comparison `c` is possible for values of the new items `u` and `w`. -/
private def okc (σ : Sh) (a c u w : ℕ) : Bool :=
  (c == 0 && decide (u < w)) || (c == 2 && decide (w < u)) ||
    (u == w && (c == 1 || (u != a + 1 && σ.kd (bI a u) != 0)))

private def tf (sf hf : Fm) : ℕ → Fm
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => sf
  | _ => hf

/-- The state `τ` with sizes `sf` and `hf` results from a choice in item `a` of `σ`, when `μ`
sends the new items to those of `τ`. -/
private def chk (m : ℕ) (σ : Sh) (a : ℕ) (μ : List ℕ) (τ : Sh) (sf hf : Fm) : Bool :=
  ((List.range (σ.K.length + 2)).all fun u => !gd σ a u || (decide (μ.getD u 0 < τ.K.length) &&
    (List.range (σ.K.length + 2)).all fun w => !gd σ a w ||
      ((decide (w < u) || decide (μ.getD u 0 ≤ μ.getD w 0)) &&
        (List.range 3).all fun c => !okc σ a c u w ||
          (τ.T c (μ.getD u 0) (μ.getD w 0) ==
            (σ.T c (bI a u) (bI a w) || bd m (2 - pI a u) (2 - pI a w) c))))) &&
  ((List.range τ.K.length).all fun b => decide ((fsum ((List.range (σ.K.length + 2)).map fun u =>
      if gd σ a u && μ.getD u 0 == b then pf σ a u else ⟨0, 0, 0, 0⟩)).add
      (if σ.top && gd σ a (σ.K.length + 1) && b == τ.K.length - 1 then ⟨1, 0, 0, 0⟩
        else ⟨0, 0, 0, 0⟩) = tf sf hf (τ.kd b))) &&
  (if σ.top && gd σ a (σ.K.length + 1) then τ.top && μ.getD (σ.K.length + 1) 0 == τ.K.length - 1
    else !τ.top)

private theorem cp_swap (a b : ℕ) : cp a b = 2 - cp b a := by
  rcases lt_trichotomy a b with h | h | h
  · rw [cp_lt h, cp_gt h]
  · rw [cp_eq h, cp_eq h.symm]
  · rw [cp_gt h, cp_lt h]

private theorem cp_mono {a b i : ℕ} (h : a ≤ b) : cp a i ≤ cp b i := by
  unfold cp; split_ifs <;> omega

private theorem Real.single {σ : Sh} {s h k : ℕ} {S : ℕ → Bool} {N : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (R : Real σ s h S N k π) {y z : ℕ} (hy : S y = true) (hz : S z = true) (hp : π y = π z)
    (hk : σ.kd (π y) = 0) : y = z := by
  have hle (v : ℕ) (hv : S v = true) (hv0 : σ.kd (π v) = 0) : v ∈ Finset.range (k + 1) := by
    by_contra hc
    have := R.top v (by simpa using hc)
    split at this
    · next ht =>
      rw [Sh.top, ← this.2, hv0] at ht
      simp at ht
    · simp [hv] at this
  have hc := R.card (π y) (R.lt y hy)
  rw [hk] at hc
  have h1 : ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = π y).card ≤ 1 := by
    have : ((1 : ℕ) : ℤ) = (kf 0).ev s 0 h := by simp [kf, Fm.ev]
    rw [← this] at hc
    exact (Int.ofNat_inj.mp hc).le
  exact Finset.card_le_one.mp h1 y (Finset.mem_filter.mpr ⟨hle y hy hk, hy, rfl⟩) z
    (Finset.mem_filter.mpr ⟨hle z hz (hp ▸ hk), hz, hp.symm⟩)

/-- The new item of a value. -/
private theorem item_eq {σ : Sh} {s h k : ℕ} {S : ℕ → Bool} {N : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (R : Real σ s h S N k π) {i v : ℕ} (hi : S i = true) (hv : S v = true) :
    bI (π i) (π v + cp v i) = π v ∧ pI (π i) (π v + cp v i) = cp v i ∧
      π v + cp v i < σ.K.length + 2 := by
  have hl := R.lt v hv
  rcases lt_trichotomy v i with h | h | h
  · have := R.mono v i hv hi h.le
    rw [cp_lt h, bI, pI]
    simp only [add_zero, this, ite_true, true_and]
    omega
  · subst h
    rw [cp_eq rfl, bI, pI]
    simp only [show ¬ (π v + 1 ≤ π v) by omega, show π v + 1 ≤ π v + 2 by omega, ite_true,
      ite_false, true_and]
    omega
  · have := R.mono i v hi hv h.le
    rw [cp_gt h, bI, pI]
    simp only [show ¬ (π v + 2 ≤ π i) by omega, show ¬ (π v + 2 = π i + 1) by omega, ite_false,
      true_and]
    refine ⟨?_, by omega⟩
    split_ifs <;> omega

private theorem alive_iff {σ : Sh} {s h k : ℕ} {S : ℕ → Bool} {N : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (R : Real σ s h S N k π) {i : ℕ} (hi : S i = true) (v : ℕ) :
    (S v && !N i v) = true ↔ S v = true ∧ gd σ (π i) (π v + cp v i) = true := by
  rw [Bool.and_eq_true]
  refine and_congr_right fun hv => ?_
  obtain ⟨h1, h2, -⟩ := item_eq R hi hv
  rw [R.pair i v hi hv, gd, h1, h2, ← cp_swap, Bool.and_eq_true]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_cases h0 : σ.kd (π i) = 0
  · have : π v = π i → v = i := fun h => (R.single hi hv h.symm h0).symm
    have h3 := cp_eq (rfl : i = i)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true]
    refine Or.inr ⟨fun h4 => ?_, fun h4 => ?_⟩
    · rcases lt_trichotomy v i with h | h | h
      · rw [cp_lt h] at h4; exact h.ne (this h4)
      · rw [cp_eq h] at h4; subst h; omega
      · rw [cp_gt h] at h4; have := R.mono i v hi hv h.le; omega
    · rcases lt_trichotomy v i with h | h | h
      · rw [cp_lt h] at h4; have := R.mono v i hv hi h.le; omega
      · rw [cp_eq h] at h4; subst h; omega
      · rw [cp_gt h] at h4; exact h.ne' (this (by omega))
  · simp [h0]

private theorem sum_rank {β : Type*} [AddCommMonoid β] (A : Finset ℕ) (g : ℕ → β) :
    ∑ i ∈ A, g (A.filter (· < i)).card = ∑ j ∈ Finset.range A.card, g j := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert x B hB ih =>
    have hx : x ∉ B := fun h => lt_irrefl _ (hB x h)
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Finset.sum_range_succ, ← ih,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.filter_insert, (hB i hi).not_gt]
    · rw [Finset.filter_insert, Finset.filter_true_of_mem hB]
      simp

private theorem sum_list_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The rank of `i` among the allowed values of its item. -/
private def rk (S : ℕ → Bool) (k : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = π i ∧ v < i).card

private theorem sum_items {σ : Sh} {s h k : ℕ} {S : ℕ → Bool} {N : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (R : Real σ s h S N k π) (Φ : ℕ → ℕ → ℤ) :
    ∑ i ∈ (Finset.range (k + 1)).filter (fun i => S i = true), Φ (π i) (rk S k π i) =
      ∑ a ∈ Finset.range σ.K.length, ∑ j ∈ Finset.range
        ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = a).card, Φ a j := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range σ.K.length) (g := π)
    (fun i hi => Finset.mem_range.mpr (R.lt i (Finset.mem_filter.mp hi).2))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_rank, Finset.filter_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ha := (Finset.mem_filter.mp hi).2.2
  rw [rk, Finset.filter_filter, ha]
  simp only [and_assoc]

private theorem part_card {σ : Sh} {s h k : ℕ} {S : ℕ → Bool} {N : ℕ → ℕ → Bool} {π : ℕ → ℕ}
    (R : Real σ s h S N k π) {i : ℕ} (hik : i ∈ Finset.range (k + 1)) (hi : S i = true) {u : ℕ}
    (hu : u < σ.K.length + 2) :
    (((Finset.range (k + 1)).filter fun v => S v = true ∧ π v + cp v i = u).card : ℤ) =
      (pf σ (π i) u).ev s (rk S k π i) h := by
  have hl := R.lt i hi
  have key (v : ℕ) (hv : S v = true) : (v < i ∧ π v ≤ π i ∧ cp v i = 0) ∨
      (v = i ∧ π v = π i ∧ cp v i = 1) ∨ (i < v ∧ π i ≤ π v ∧ cp v i = 2) := by
    rcases lt_trichotomy v i with h | h | h
    · exact Or.inl ⟨h, R.mono v i hv hi h.le, cp_lt h⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h], cp_eq h⟩)
    · exact Or.inr (Or.inr ⟨h, R.mono i v hi hv h.le, cp_gt h⟩)
  have hcongr (p : ℕ → Prop) [DecidablePred p]
      (hp : ∀ v, S v = true → (π v + cp v i = u ↔ p v)) :
      ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v + cp v i = u) =
        (Finset.range (k + 1)).filter fun v => S v = true ∧ p v :=
    Finset.filter_congr fun v _ => and_congr_right fun hv => hp v hv
  rw [pf]
  split_ifs with h1 h2 h3
  · rw [hcongr (fun v => π v = π i ∧ v < i) fun v hv => by
      rcases key v hv with h | h | h <;> omega]
    simp [Fm.ev, rk]
  · rw [hcongr (fun v => v = i) fun v hv => by rcases key v hv with h | h | h <;> omega]
    have : ((Finset.range (k + 1)).filter fun v => S v = true ∧ v = i) = {i} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2.2, by rintro rfl; exact ⟨hik, hi, rfl⟩⟩
    rw [this]
    simp [Fm.ev]
  · rw [hcongr (fun v => π v = π i ∧ i < v) fun v hv => by
      rcases key v hv with h | h | h <;> omega]
    rw [Fm.ev_add]
    have h4 := R.card (π i) hl
    have h5 : (Finset.range (k + 1)).filter (fun v => S v = true ∧ π v = π i) =
        insert i (((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = π i ∧ v < i) ∪
          (Finset.range (k + 1)).filter fun v => S v = true ∧ π v = π i ∧ i < v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨h, h', h''⟩
        rcases lt_trichotomy v i with h6 | h6 | h6 <;> tauto
      · rintro (rfl | h | h) <;> tauto
    rw [h5, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint] at h4
    · rw [show (kf (σ.kd (π i))).ev s (rk S k π i) h = (kf (σ.kd (π i))).ev s 0 h by
        cases hk : σ.kd (π i) with
        | zero => simp [kf, Fm.ev]
        | succ n => cases n <;> simp [kf, Fm.ev], ← h4]
      simp only [Fm.ev, rk]
      push_cast
      ring
    · rw [Finset.disjoint_filter]
      intro v _ h h'
      omega
  · have hb : π i + 2 < u ∨ u < π i := by omega
    rw [hcongr (fun v => π v = bI (π i) u) fun v hv => by
      unfold bI; rcases key v hv with h | h | h <;> split_ifs <;> omega]
    rw [R.card _ (by unfold bI; split_ifs <;> omega)]
    cases hk : σ.kd (bI (π i) u) with
    | zero => simp [kf, Fm.ev]
    | succ n => cases n <;> simp [kf, Fm.ev]

private theorem Real.step {m : ℕ} {σ : Sh} {s h k : ℕ} {S : ℕ → Bool} {N : ℕ → ℕ → Bool}
    {π : ℕ → ℕ} (R : Real σ s h S N k π) {i : ℕ} (hik : i ∈ Finset.range (k + 1))
    (hi : S i = true) {μ : List ℕ} {τ : Sh} {sf hf : Fm} {s' h' : ℕ}
    (hc : chk m σ (π i) μ τ sf hf = true) (hs : (s' : ℤ) = sf.ev s (rk S k π i) h)
    (hh : (h' : ℤ) = hf.ev s (rk S k π i) h) :
    Real τ s' h' (fun v => S v && !N i v)
      (fun y z => N y z || bd m (cp i y) (cp i z) (cp y z)) (k + 1)
      (fun v => μ.getD (π v + cp v i) 0) := by
  rw [chk, Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  have hc1' (u : ℕ) (hu : u < σ.K.length + 2) (gu : gd σ (π i) u = true) :
      μ.getD u 0 < τ.K.length ∧ ∀ w < σ.K.length + 2, gd σ (π i) w = true →
        (u ≤ w → μ.getD u 0 ≤ μ.getD w 0) ∧ ∀ c < 3, okc σ (π i) c u w = true →
          τ.T c (μ.getD u 0) (μ.getD w 0) = (σ.T c (bI (π i) u) (bI (π i) w) ||
            bd m (2 - pI (π i) u) (2 - pI (π i) w) c) := by
    have h1 := List.all_eq_true.mp hc1 u (List.mem_range.mpr hu)
    rw [gu, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun w hw gw => ?_⟩
    have h2 := List.all_eq_true.mp h1.2 w (List.mem_range.mpr hw)
    rw [gw, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at h2
    refine ⟨fun h => h2.1.resolve_left (by omega), fun c hc3 ho => ?_⟩
    have h3 := List.all_eq_true.mp h2.2 c (List.mem_range.mpr hc3)
    rw [ho, Bool.not_true, Bool.false_or, beq_iff_eq] at h3
    exact h3
  have item (v : ℕ) (hv : (S v && !N i v) = true) := (alive_iff R hi v).mp hv
  have ulast (v : ℕ) (hv : k < v) (ht : σ.top = true) :
      S v = true ∧ π v + cp v i = σ.K.length + 1 := by
    have h1 := R.top v hv
    rw [ht] at h1
    have h2 := R.lt v h1.1
    rw [cp_gt (by have := Finset.mem_range.mp hik; omega)]
    refine ⟨h1.1, ?_⟩
    have := h1.2
    omega
  constructor
  · intro y z hy hz hyz
    obtain ⟨hy1, hy2⟩ := item y hy
    obtain ⟨hz1, hz2⟩ := item z hz
    exact ((hc1' _ (item_eq R hi hy1).2.2 hy2).2 _ (item_eq R hi hz1).2.2 hz2).1
      (Nat.add_le_add (R.mono y z hy1 hz1 hyz) (cp_mono hyz))
  · intro v hv
    obtain ⟨h1, h2⟩ := item v hv
    exact (hc1' _ (item_eq R hi h1).2.2 h2).1
  · intro b hb
    have h1 := of_decide_eq_true (List.all_eq_true.mp hc2 b (List.mem_range.mpr hb))
    have h2 : (kf (τ.kd b)).ev s' 0 h' = (tf sf hf (τ.kd b)).ev s (rk S k π i) h := by
      cases hk : τ.kd b with
      | zero => simp [kf, tf, Fm.ev]
      | succ n =>
        cases n with
        | zero => simp [kf, tf, Fm.ev, hs]
        | succ n => simp [kf, tf, Fm.ev, hh]
    rw [h2, ← h1, Fm.ev_add, ev_fsum, List.map_map, sum_list_range, Finset.range_add_one,
      Finset.filter_insert]
    have h3 : (((Finset.range (k + 1)).filter fun v => (S v && !N i v) = true ∧
        μ.getD (π v + cp v i) 0 = b).card : ℤ) = ∑ u ∈ Finset.range (σ.K.length + 2),
          ((fun f : Fm => f.ev s (rk S k π i) h) ∘ fun u =>
            if (gd σ (π i) u && μ.getD u 0 == b) = true then pf σ (π i) u
              else ⟨0, 0, 0, 0⟩) u := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v => π v + cp v i)
        (t := Finset.range (σ.K.length + 2))]
      · push_cast
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.filter_filter, Function.comp]
        by_cases hg : (gd σ (π i) u && μ.getD u 0 == b) = true
        · rw [ite_eq_left hg, ← part_card R hik hi (Finset.mem_range.mp hu)]
          rw [Bool.and_eq_true, beq_iff_eq] at hg
          congr 2
          refine Finset.filter_congr fun v _ => ?_
          rw [alive_iff R hi]
          constructor
          · rintro ⟨⟨⟨h, -⟩, -⟩, h'⟩; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨⟨⟨h, h' ▸ hg.1⟩, h' ▸ hg.2⟩, h'⟩
        · rw [ite_eq_right hg]
          rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)]
          · simp [Fm.ev]
          · rintro v - ⟨⟨h, h'⟩, h''⟩
            rw [alive_iff R hi] at h
            subst h''
            exact hg (by rw [h.2, h', Bool.true_and, beq_self_eq_true])
      · intro v hv
        have := (Finset.mem_filter.mp hv).2.1
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (item_eq R hi (item v this).1).2.2)
    rw [← h3]
    by_cases ht : σ.top = true
    · obtain ⟨h4, h5⟩ := ulast (k + 1) (by omega) ht
      by_cases hg : gd σ (π i) (σ.K.length + 1) = true
      · rw [ht, hg] at hc3 ⊢
        simp only [Bool.and_self, ite_true, Bool.and_eq_true, beq_iff_eq] at hc3
        have h6 : (S (k + 1) && !N i (k + 1)) = true := (alive_iff R hi _).mpr ⟨h4, h5 ▸ hg⟩
        rw [h5, hc3.2, h6]
        by_cases hb' : τ.K.length - 1 = b
        · simp only [hb', and_self, ite_true, Bool.and_self, beq_self_eq_true]
          rw [Finset.card_insert_of_notMem (by simp)]
          simp [Fm.ev]
        · simp [hb', Ne.symm hb', Fm.ev]
      · have h6 : ¬ (S (k + 1) && !N i (k + 1)) = true := fun h =>
          hg (h5 ▸ ((alive_iff R hi _).mp h).2)
        simp [h6, hg, Fm.ev]
    · have h4 := R.top (k + 1) (by omega)
      rw [ite_eq_right ht] at h4
      simp [h4, ht, Fm.ev]
  · intro v hv
    by_cases ht : σ.top = true
    · obtain ⟨h4, h5⟩ := ulast v (by omega) ht
      by_cases hg : gd σ (π i) (σ.K.length + 1) = true
      · rw [ht, hg] at hc3
        simp only [Bool.and_self, ite_true, Bool.and_eq_true, beq_iff_eq] at hc3
        rw [ite_eq_left hc3.1, h5]
        exact ⟨(alive_iff R hi _).mpr ⟨h4, h5 ▸ hg⟩, hc3.2⟩
      · rw [ite_eq_right (by simp [hg]), Bool.not_eq_true'] at hc3
        rw [ite_eq_right (by simp [hc3])]
        exact Bool.eq_false_iff.mpr fun h => hg (h5 ▸ ((alive_iff R hi _).mp h).2)
    · have h4 := R.top v (by omega)
      rw [ite_eq_right ht] at h4
      rw [ite_eq_right (by simp [ht]), Bool.not_eq_true'] at hc3
      rw [ite_eq_right (by simp [hc3])]
      simp [h4]
  · intro y z hy hz
    obtain ⟨hy1, hy2⟩ := item y hy
    obtain ⟨hz1, hz2⟩ := item z hz
    obtain ⟨by1, by2, by3⟩ := item_eq R hi hy1
    obtain ⟨bz1, bz2, bz3⟩ := item_eq R hi hz1
    have h1 := ((hc1' _ by3 hy2).2 _ bz3 hz2).2 (cp y z)
      (by unfold cp; split_ifs <;> omega) ?_
    · rw [h1, by1, bz1, by2, bz2, ← cp_swap, ← cp_swap, R.pair y z hy1 hz1]
    · have hne : y ≠ z → π y + cp y i = π z + cp z i →
          π y + cp y i ≠ π i + 1 ∧ σ.kd (π y) ≠ 0 := by
        intro hn he
        have hp : π y = π z := by rw [← by1, ← bz1, he]
        have hq : cp y i = cp z i := by omega
        refine ⟨fun h => hn ?_, fun h => hn (R.single hy1 hz1 hp h)⟩
        have h2 : cp y i = 1 := by
          rw [← by2, h, pI]; simp
        have h3 : ∀ x, cp x i = 1 → x = i := fun x hx => by
          rcases lt_trichotomy x i with h | h | h
          · rw [cp_lt h] at hx; omega
          · exact h
          · rw [cp_gt h] at hx; omega
        rw [h3 y h2, h3 z (hq ▸ h2)]
      rw [okc, by1]
      rcases lt_trichotomy y z with h | h | h
      · have hle := Nat.add_le_add (R.mono y z hy1 hz1 h.le) (cp_mono (i := i) h.le)
        rcases hle.lt_or_eq with h' | h'
        · simp [cp_lt h, h']
        · have := hne h.ne h'
          simp [cp_lt h, h', h' ▸ this.1, this.2]
      · subst h; simp [cp_eq]
      · have hle := Nat.add_le_add (R.mono z y hz1 hy1 h.le) (cp_mono (i := i) h.le)
        rcases hle.lt_or_eq with h' | h'
        · simp [cp_gt h, h']
        · have := hne h.ne' h'.symm
          simp [cp_gt h, h'.symm, h' ▸ this.1, this.2]

private theorem count_eq_ext (m n : ℕ) :
    invSeqAvoidCount (patSet m : Set (Fin 3 → ℕ)) n =
      ext m n (fun _ => true) (fun _ _ => false) 0 := by
  rw [← (card_good m n _ _ 0).2, invSeqAvoidCount]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
  simp only [Good, zero_add, implies_true, true_and]
  refine and_congr_right fun _ => ⟨fun h i j l hij hjl => ?_, fun h p hp hc => ?_⟩
  · by_contra hb
    rw [Bool.not_eq_false, bd, Bool.and_eq_true, decide_eq_true_eq] at hb
    refine h (pat (tab.getD (9 * cp (e i) (e j) + 3 * cp (e i) (e l) + cp (e j) (e l)) 13)) ?_ ?_
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.1, hb.2⟩))
    · exact (invSeqContainsPattern_iff_exists_indices e _).mpr
        ⟨i, j, l, hij, hjl, (sameOrder_pat _ _ _ _ hb.1).mpr rfl⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨i, j, l, hij, hjl, hs⟩ := (invSeqContainsPattern_iff_exists_indices e _).mp hc
    rw [sameOrder_pat _ _ _ _ ht.1] at hs
    have := h i j l hij hjl
    rw [bd, hs, ht.2] at this
    simp [ht.1] at this

/-- The allowed values after the initial entry `0`. -/
private def S0 (_ : ℕ) : Bool := true

/-- The forbidden pairs after the initial entry `0`. -/
private def N0 (m y z : ℕ) : Bool := bd m (cp 0 y) (cp 0 z) (cp y z)

private theorem count_succ (m n : ℕ) :
    invSeqAvoidCount (patSet m : Set (Fin 3 → ℕ)) (n + 1) = ext m n S0 (N0 m) 1 := by
  rw [count_eq_ext, ext]
  simp
  rfl

private def Mv.sf (e : Mv) : Fm :=
  match e.k with
  | 0 => ⟨e.c, e.a, 0, 0⟩
  | 1 => if e.b = 2 then ⟨e.c - 1, 1, -1, 0⟩ else ⟨e.c, 0, e.b, 0⟩
  | _ => ⟨e.c, e.a, e.b, 0⟩

private def Mv.hf (e : Mv) : Fm :=
  match e.k with
  | 0 => ⟨e.d, 0, 0, 1⟩
  | 1 => ⟨e.d, 0, 0, 1⟩
  | _ => ⟨e.d, 0, -1, 1⟩

/-- A machine: its states, each with a move and a map of items for every item. -/
private abbrev Mach := List (Sh × List (Mv × List ℕ))

private def Mach.tb (X : Mach) : List (List Mv) := X.map fun x => x.2.map Prod.fst

private def Mach.st (X : Mach) (q : ℕ) : Sh := (X.getD q (⟨[], 0⟩, [])).1

private def Mach.ok (m : ℕ) (X : Mach) : Bool :=
  X.all fun x => x.2.length == x.1.K.length && (List.range x.1.K.length).all fun a =>
    let y := x.2.getD a (⟨0, 0, 0, 0, 0, 0⟩, [])
    y.1.k == x.1.kd a && decide (y.1.k < 3) && decide (y.1.t < X.length) &&
      chk m x.1 a y.2 (X.st y.1.t) y.1.sf y.1.hf

private theorem ext_eq_G {m : ℕ} {X : Mach} (hX : X.ok m = true) (r : ℕ) :
    ∀ (q s h : ℕ) (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k : ℕ) (π : ℕ → ℕ), q < X.length →
      Real (X.st q) s h S N k π → (ext m r S N k : ℤ) = G X.tb r q s h := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro q s h S N k π hq R
    have hx := List.all_eq_true.mp hX _ (List.getElem_mem hq)
    have hst : X.st q = X[q].1 := by rw [Mach.st, getD_lt _ _ hq]
    set x := X[q] with hxdef
    rw [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hlen, hall⟩ := hx
    rw [hst] at R
    have hy (a : ℕ) (ha : a < x.1.K.length) :=
      List.all_eq_true.mp hall a (List.mem_range.mpr ha)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
    rw [ext, Nat.cast_sum]
    let Φ (a j : ℕ) : ℤ :=
      let e := (x.2.getD a (⟨0, 0, 0, 0, 0, 0⟩, [])).1
      G X.tb r e.t (e.sf.ev s j h).toNat (e.hf.ev s j h).toNat
    have hstep (i : ℕ) (hi : i ∈ (Finset.range (k + 1)).filter fun i => S i = true) :
        (ext m r (fun v => S v && !N i v)
          (fun y z => N y z || bd m (cp i y) (cp i z) (cp y z)) (k + 1) : ℤ) =
            Φ (π i) (rk S k π i) := by
      obtain ⟨hik, hSi⟩ := Finset.mem_filter.mp hi
      have hl := R.lt i hSi
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hy (π i) hl
      have hj : ((rk S k π i : ℕ) : ℤ) < (kf (x.1.kd (π i))).ev s 0 h := by
        rw [← R.card _ hl, Nat.cast_lt, rk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun he => ?_⟩)
        · simp only [Finset.mem_filter] at hv ⊢; tauto
        · have : i ∈ (Finset.range (k + 1)).filter fun v => S v = true ∧ π v = π i :=
            Finset.mem_filter.mpr ⟨hik, hSi, rfl⟩
          rw [← he] at this
          simp at this
      refine ih _ _ _ _ _ _ _ h3 (R.step hik hSi h4 (Int.toNat_of_nonneg ?_)
        (Int.toNat_of_nonneg ?_))
      all_goals
        rw [← h1] at hj
        generalize (x.2.getD (π i) (⟨0, 0, 0, 0, 0, 0⟩, [])).1 = e at *
        obtain ⟨kk, a, b, c, d, t⟩ := e
        have h2' : kk < 3 := h2
        interval_cases kk <;> simp only [Mv.sf, Mv.hf, kf] at hj ⊢ <;> (try split_ifs) <;>
          simp only [Fm.ev] at hj ⊢ <;> push_cast at hj ⊢ <;>
            first | positivity | nlinarith
    rw [Finset.sum_congr rfl hstep, sum_items R Φ, G, Mach.tb, getD_lt _ _
      (by simpa using hq), List.getElem_map, ← hxdef, List.map_map]
    have hlist : x.2 = (List.range x.1.K.length).map fun a =>
        x.2.getD a (⟨0, 0, 0, 0, 0, 0⟩, []) := by
      refine List.ext_getElem (by simp [hlen]) fun a h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact (getD_lt _ _ h1).symm
    conv_rhs => rw [hlist]
    rw [List.map_map, sum_list_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hy a ha'
    have hc := R.card a ha'
    rw [← h1] at hc
    simp only [Φ, Function.comp]
    generalize (x.2.getD a (⟨0, 0, 0, 0, 0, 0⟩, [])).1 = e at *
    obtain ⟨kk, a', b, c, d, t⟩ := e
    have h2' : kk < 3 := h2
    interval_cases kk <;> simp only [kf, Fm.ev, Mv.ap, Mv.sf, Mv.hf] at hc ⊢
    · have hc1 : ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = a).card = 1 := by
        push_cast at hc; omega
      rw [hc1, Finset.sum_range_one]
      congr 1 <;> push_cast <;> omega
    · have hc1 : ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = a).card = s := by
        push_cast at hc; omega
      rw [hc1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      split_ifs <;> congr 1 <;> push_cast <;> omega
    · have hc1 : ((Finset.range (k + 1)).filter fun v => S v = true ∧ π v = a).card = h := by
        push_cast at hc; omega
      rw [hc1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      congr 1 <;> omega

/-- The state before the initial entry `0`. -/
private def σ₀ : Sh := ⟨[0, 2], 0⟩

/-- A machine with the pattern set it belongs to: the bitmask, the slack and the map of items after
the initial entry `0`, and the states. -/
private abbrev Me := ℕ × ℕ × List ℕ × Mach

private def Me.ok (x : Me) : Bool :=
  x.2.2.2.ok x.1 && decide (0 < x.2.2.2.length) &&
    chk x.1 σ₀ 0 x.2.2.1 (x.2.2.2.st 0) ⟨0, 0, 0, 0⟩ ⟨x.2.1, 0, 0, 1⟩

private theorem count_mach {x : Me} (hx : x.ok = true) (n : ℕ) :
    (invSeqAvoidCount (patSet x.1 : Set (Fin 3 → ℕ)) (n + 1) : ℤ) = G x.2.2.2.tb n 0 0 x.2.1 := by
  simp only [Me.ok, Bool.and_eq_true, decide_eq_true_eq] at hx
  have R : Real σ₀ 0 0 (fun _ => true) (fun _ _ => false) 0 (fun v => if v = 0 then 0 else 1) := by
    constructor
    · intro y z _ _ h; split_ifs <;> omega
    · intro v _; simp only [σ₀, List.length_cons, List.length_nil]; split_ifs <;> omega
    · intro a ha
      have : a = 0 ∨ a = 1 := by simp only [σ₀, List.length_cons, List.length_nil] at ha; omega
      rcases this with rfl | rfl <;> simp [σ₀, Sh.kd, kf, Fm.ev]
    · intro v hv
      simp [σ₀, Sh.top, Sh.kd, show v ≠ 0 by omega]
    · intro y z _ _; simp [σ₀, Sh.T]
  have R' := R.step (m := x.1) (i := 0) (by simp) rfl hx.2 (s' := 0) (h' := x.2.1)
    (by simp [Fm.ev]) (by simp [Fm.ev])
  rw [← ext_eq_G hx.1.1 n 0 0 x.2.1 _ _ _ _ hx.1.2 R', count_eq_ext, ext]
  simp

/-- Iterated summation over the run size. -/
private def Xp : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | m + 1, f => fun s => ∑ j ∈ Finset.range s, Xp m f j

private theorem Xp_add (m : ℕ) (f g : ℕ → ℤ) : ∀ s,
    Xp m (fun s => f s + g s) s = Xp m f s + Xp m g s := by
  induction m with
  | zero => intro s; rfl
  | succ m ih => intro s; simp only [Xp, ih, Finset.sum_add_distrib]

private theorem Xp_mul (m : ℕ) (k : ℤ) (f : ℕ → ℤ) : ∀ s,
    Xp m (fun s => k * f s) s = k * Xp m f s := by
  induction m with
  | zero => intro s; rfl
  | succ m ih => intro s; simp only [Xp, ih, Finset.mul_sum]

private theorem Xp_zero (m : ℕ) : ∀ s, Xp m (fun _ => 0) s = 0 := by
  induction m with
  | zero => intro s; rfl
  | succ m ih => intro s; simp only [Xp, ih, Finset.sum_const_zero]

private theorem Xp_Xp (m n : ℕ) (f : ℕ → ℤ) : ∀ s, Xp n (Xp m f) s = Xp (m + n) f s := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; simp only [Xp, ih]; rfl

/-- The function `s ↦ g q (s + e) (h + f)`, or the constant `g q e (h + f)` when `z` holds,
summed `m` times over the run size. -/
private structure Tm where
  /-- the number of summations -/
  m : ℕ
  /-- whether the run size is fixed -/
  z : Bool
  /-- the shift of the run size, or its value -/
  e : ℕ
  /-- the state -/
  q : ℕ
  /-- the shift of the slack -/
  f : ℕ
deriving DecidableEq

private def Tm.v (g : ℕ → ℕ → ℕ → ℤ) (t : Tm) (s h : ℕ) : ℤ :=
  Xp t.m (fun s => g t.q (bif t.z then t.e else s + t.e) (h + t.f)) s

/-- A formal combination of terms. -/
private abbrev Cb := List (ℤ × Tm)

private def cv (g : ℕ → ℕ → ℕ → ℤ) (c : Cb) (s h : ℕ) : ℤ := (c.map fun p => p.1 * p.2.v g s h).sum

private theorem cv_nil (g : ℕ → ℕ → ℕ → ℤ) (s h : ℕ) : cv g [] s h = 0 := rfl

private theorem cv_cons (g : ℕ → ℕ → ℕ → ℤ) (p : ℤ × Tm) (c : Cb) (s h : ℕ) :
    cv g (p :: c) s h = p.1 * p.2.v g s h + cv g c s h := List.sum_cons

private theorem cv_append (g : ℕ → ℕ → ℕ → ℤ) (c d : Cb) (s h : ℕ) :
    cv g (c ++ d) s h = cv g c s h + cv g d s h := by
  simp only [cv, List.map_append, List.sum_append]

private def sc (k : ℤ) (c : Cb) : Cb := c.map fun p => (k * p.1, p.2)

private theorem cv_sc (g : ℕ → ℕ → ℕ → ℤ) (k : ℤ) (c : Cb) (s h : ℕ) :
    cv g (sc k c) s h = k * cv g c s h := by
  induction c with
  | nil => simp [sc, cv]
  | cons p c ih =>
    rw [sc, List.map_cons, cv_cons, cv_cons, ← sc, ih]; ring

/-- Sum a combination `n` more times. -/
private def up (n : ℕ) (c : Cb) : Cb := c.map fun p => (p.1, { p.2 with m := p.2.m + n })

private theorem cv_up (g : ℕ → ℕ → ℕ → ℤ) (n : ℕ) (c : Cb) (s h : ℕ) :
    cv g (up n c) s h = Xp n (fun s => cv g c s h) s := by
  induction c with
  | nil => exact (Xp_zero n s).symm
  | cons p c ih =>
    rw [up, List.map_cons, cv_cons, ← up, ih]
    simp only [cv_cons, Xp_add, Xp_mul, Tm.v]
    rw [← Xp_Xp]

/-- Shift the slack. -/
private def shf (n : ℕ) (c : Cb) : Cb := c.map fun p => (p.1, { p.2 with f := p.2.f + n })

private theorem cv_shf (g : ℕ → ℕ → ℕ → ℤ) (n : ℕ) (c : Cb) (s h : ℕ) :
    cv g (shf n c) s h = cv g c s (h + n) := by
  simp only [cv, shf, List.map_map, Function.comp_def, Tm.v]
  simp only [show ∀ x : ℕ, h + (x + n) = h + n + x by intro x; omega]

/-- Shift the run size. -/
private def esT (t : Tm) : Cb :=
  match t.m with
  | 0 => [(1, { t with e := bif t.z then t.e else t.e + 1 })]
  | m + 1 => [(1, t), (1, { t with m := m })]

private def es (c : Cb) : Cb := c.flatMap fun p => sc p.1 (esT p.2)

private theorem cv_esT (g : ℕ → ℕ → ℕ → ℤ) (t : Tm) (s h : ℕ) :
    cv g (esT t) s h = t.v g (s + 1) h := by
  obtain ⟨m, z, e, q, f⟩ := t
  cases m with
  | zero => cases z <;> simp [esT, cv, Tm.v, Xp, add_right_comm, add_assoc]
  | succ m => simp [esT, cv, Tm.v, Xp, Finset.sum_range_succ]

private theorem cv_es (g : ℕ → ℕ → ℕ → ℤ) (c : Cb) (s h : ℕ) :
    cv g (es c) s h = cv g c (s + 1) h := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    have : es (p :: c) = sc p.1 (esT p.2) ++ es c := rfl
    rw [this, cv_append, cv_sc, cv_esT, ih, cv_cons]

/-- Fix the run size. -/
private def evT (z : Bool) (e q f : ℕ) : ℕ → ℕ → Cb
  | 0, s => [(1, ⟨0, true, bif z then e else s + e, q, f⟩)]
  | m + 1, s => (List.range s).flatMap (evT z e q f m)

private def evc (s : ℕ) (c : Cb) : Cb :=
  c.flatMap fun p => sc p.1 (evT p.2.z p.2.e p.2.q p.2.f p.2.m s)

private theorem cv_evT (g : ℕ → ℕ → ℕ → ℤ) (z : Bool) (e q f m : ℕ) : ∀ s₀ s h,
    cv g (evT z e q f m s₀) s h = (⟨m, z, e, q, f⟩ : Tm).v g s₀ h := by
  induction m with
  | zero => intro s₀ s h; simp [evT, cv, Tm.v, Xp]
  | succ m ih =>
    intro s₀ s h
    have : ∀ n, cv g ((List.range n).flatMap (evT z e q f m)) s h =
        ∑ j ∈ Finset.range n, (⟨m, z, e, q, f⟩ : Tm).v g j h := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, List.flatMap_append, cv_append, ihn, Finset.sum_range_succ]
        simp [ih]
    rw [evT, this]
    rfl

private theorem cv_evc (g : ℕ → ℕ → ℕ → ℤ) (c : Cb) (s₀ s h : ℕ) :
    cv g (evc s₀ c) s h = cv g c s₀ h := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    have : evc s₀ (p :: c) = sc p.1 (evT p.2.z p.2.e p.2.q p.2.f p.2.m s₀) ++ evc s₀ c := rfl
    rw [this, cv_append, cv_sc, cv_evT, ih, cv_cons]

private def ins (k : ℤ) (t : Tm) : Cb → Cb
  | [] => [(k, t)]
  | (k', t') :: c => if t = t' then (k + k', t') :: c else (k', t') :: ins k t c

private theorem cv_ins (g : ℕ → ℕ → ℕ → ℤ) (k : ℤ) (t : Tm) (c : Cb) (s h : ℕ) :
    cv g (ins k t c) s h = k * t.v g s h + cv g c s h := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨k', t'⟩ := p
    rw [ins]
    split
    · subst_vars; simp only [cv_cons]; ring
    · rw [cv_cons, ih, cv_cons]; ring

/-- A sum over a shifted run, rewritten without the shift. -/
private def nz (q f : ℕ) : ℕ → ℕ → Cb
  | 0, m => [(1, ⟨m, false, 0, q, f⟩)]
  | e + 1, 0 => [(1, ⟨0, false, e + 1, q, f⟩)]
  | e + 1, m + 1 => nz q f e (m + 1) ++ (nz q f e m ++ [(-1, ⟨m, true, e, q, f⟩)])

private theorem Xp_shift (m : ℕ) (f : ℕ → ℤ) : ∀ s, Xp (m + 1) (fun s => f (s + 1)) s =
    Xp (m + 1) f s + Xp m f s - Xp m (fun _ => f 0) s := by
  induction m with
  | zero =>
    intro s
    have := Finset.sum_range_succ' f s
    rw [Finset.sum_range_succ] at this
    simp only [Xp]
    linarith
  | succ m ih =>
    intro s
    rw [Xp]
    simp only [ih, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl

private theorem cv_nz (g : ℕ → ℕ → ℕ → ℤ) (q f s h : ℕ) : ∀ e m,
    cv g (nz q f e m) s h = (⟨m, false, e, q, f⟩ : Tm).v g s h := by
  intro e
  induction e with
  | zero => intro m; simp [nz, cv]
  | succ e ih =>
    intro m
    cases m with
    | zero => simp [nz, cv]
    | succ m =>
      rw [nz, cv_append, cv_append, ih, ih, cv_cons, cv_nil]
      have := Xp_shift m (fun s => g q (s + e) (h + f)) s
      simp only [Tm.v, Bool.cond_false, Bool.cond_true] at this ⊢
      rw [show (fun s => g q (s + (e + 1)) (h + f)) = fun s => g q (s + 1 + e) (h + f) by
        funext s; congr 1; omega, this]
      simp only [zero_add]
      ring

/-- Normalise a combination, where the states in `H` do not depend on the slack. -/
private def nrm (H : List ℕ) (c : Cb) : Cb :=
  c.foldr (fun p d =>
    let f := if H.contains p.2.q then 0 else p.2.f
    (sc p.1 (bif p.2.z then [(1, { p.2 with f := f })] else nz p.2.q f p.2.e p.2.m)).foldr
      (fun y d => ins y.1 y.2 d) d) []

private theorem cv_nrm (g : ℕ → ℕ → ℕ → ℤ) (H : List ℕ)
    (hH : ∀ q ∈ H, ∀ s h h', g q s h = g q s h') (c : Cb) (s h : ℕ) :
    cv g (nrm H c) s h = cv g c s h := by
  have hf (d e : Cb) : cv g (d.foldr (fun y d => ins y.1 y.2 d) e) s h =
      cv g d s h + cv g e s h := by
    induction d with
    | nil => simp [cv]
    | cons p d ih => rw [List.foldr_cons, cv_ins, ih, cv_cons]; ring
  induction c with
  | nil => rfl
  | cons p c ih =>
    rw [nrm, List.foldr_cons, ← nrm, hf, ih, cv_cons, cv_sc]
    congr 2
    obtain ⟨k, m, z, e, q, f⟩ := p
    have hv (f' : ℕ) (hf' : f' = if H.contains q then 0 else f) :
        (⟨m, z, e, q, f'⟩ : Tm).v g s h = (⟨m, z, e, q, f⟩ : Tm).v g s h := by
      subst hf'
      split
      · next hq =>
        simp only [Tm.v]
        congr 1
        funext s
        exact hH q (by simpa using hq) _ _ _
      · rfl
    rw [← hv _ rfl]
    cases z
    · simp only [Bool.cond_false]; exact cv_nz g q _ s h e m
    · simp only [Bool.cond_true]; rw [cv_cons, cv_nil]; ring

private def Mv.good (y : Mv) : Bool :=
  (y.k == 0 && decide (y.a ≤ 1)) || (y.k == 1 && decide (y.b ≤ 2)) ||
    (y.k == 2 && ((y.a == 0 && decide (y.b ≤ 1)) || (y.a == 1 && y.b == 1)))

/-- The part of a move from a shifted state that needs no sum over the last run. -/
private def mvA (y : Mv) (z : Bool) (e f : ℕ) : Cb :=
  match y.k with
  | 0 => [(1, ⟨0, z || y.a == 0, y.c + y.a * e, y.t, y.d + f⟩)]
  | 1 => bif z then (List.range e).map fun j =>
        (1, ⟨0, true, y.c + bif y.b == 0 then 0 else j, y.t, y.d + f⟩)
      else (1, ⟨1, y.b == 0, y.c, y.t, y.d + f⟩) :: (List.range e).map fun j =>
        (1, ⟨0, y.b == 0, y.c + bif y.b == 0 then 0 else j, y.t, y.d + f⟩)
  | _ => (List.range f).map fun j =>
      (1, ⟨0, z || y.a == 0, y.c + y.a * e + y.b * j, y.t, y.d + (f - j)⟩)

/-- The remaining sum over the last run, as a sum of `t` along `(s + j, h - j)` or
`(j, h - j)`. -/
private def mvJ (y : Mv) (z : Bool) (e f : ℕ) : List (Bool × Tm) :=
  bif y.k == 2 then [(!(z || y.a == 0), ⟨0, y.b == 0, y.c + y.a * e + y.b * f, y.t, y.d⟩)] else []

private def jv (g : ℕ → ℕ → ℕ → ℤ) (x : Bool × Tm) (s h : ℕ) : ℤ :=
  ∑ j ∈ Finset.range h, x.2.v g (bif x.1 then s + j else j) (h - j)

private theorem cv_map_range (g : ℕ → ℕ → ℕ → ℤ) (t : ℕ → Tm) (n s h : ℕ) :
    cv g ((List.range n).map fun j => (1, t j)) s h = ∑ j ∈ Finset.range n, (t j).v g s h := by
  rw [cv, List.map_map, sum_list_range]
  simp

private theorem ap_eq (g : ℕ → ℕ → ℕ → ℤ) (y : Mv) (hy : y.good = true) (z : Bool)
    (e f s h : ℕ) : y.ap (g y.t) (bif z then e else s + e) (h + f) =
      cv g (mvA y z e f) s h + ((mvJ y z e f).map fun x => jv g x s h).sum := by
  obtain ⟨k, a, b, c, d, t⟩ := y
  simp only [Mv.good, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
  rcases hy with (⟨rfl, ha⟩ | ⟨rfl, hb⟩) | ⟨rfl, hab⟩
  · interval_cases a <;> cases z <;>
      simp [Mv.ap, mvA, mvJ, cv, Tm.v, Xp, add_assoc, add_comm, add_left_comm]
  · have hsum : ∀ n, (∑ j ∈ Finset.range n, g t (c + if b = 2 then n - 1 - j else b * j)
        (d + (h + f))) = ∑ j ∈ Finset.range n, g t (c + bif b == 0 then 0 else j)
          (h + (d + f)) := by
      intro n
      rw [show h + (d + f) = d + (h + f) by omega]
      interval_cases b
      · simp
      · simp
      · simp only [ite_true]
        exact Finset.sum_range_reflect (fun j => g t (c + j) (d + (h + f))) n
    simp only [Mv.ap, mvJ]
    rw [hsum]
    cases z
    · simp only [mvA, Bool.cond_false, cv_cons, cv_map_range]
      rw [Finset.sum_range_add]
      interval_cases b <;> simp [Tm.v, Xp, add_comm, add_left_comm]
    · simp only [mvA, Bool.cond_true, cv_map_range]
      simp [Tm.v, Xp]
  · simp only [Mv.ap, mvJ, mvA, cv_map_range]
    rw [add_comm h f, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show d + (f + h - j) = h + (d + (f - j)) by omega]
      rcases hab with ⟨rfl, hb⟩ | ⟨rfl, rfl⟩ <;> cases z <;>
        simp [Tm.v, Xp, add_comm, add_left_comm]
    · simp only [beq_self_eq_true, Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, jv]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show d + (f + h - (f + j)) = h - j + d by omega]
      rcases hab with ⟨rfl, hb⟩ | ⟨rfl, rfl⟩
      · interval_cases b <;> cases z <;>
          simp [Tm.v, Xp, add_comm, add_left_comm]
      · cases z <;> simp [Tm.v, Xp, add_comm, add_left_comm]

private def TA (A : List (List Mv)) (c : Cb) : Cb := c.flatMap fun p =>
  (A.getD p.2.q []).flatMap fun y => sc p.1 (up p.2.m (mvA y p.2.z p.2.e p.2.f))

private def TJ (A : List (List Mv)) (c : Cb) : List (ℤ × ℕ × Bool × Tm) := c.flatMap fun p =>
  (A.getD p.2.q []).flatMap fun y => (mvJ y p.2.z p.2.e p.2.f).map fun x => (p.1, p.2.m, x)

private def Jv (g : ℕ → ℕ → ℕ → ℤ) (h : ℕ) (x : ℤ × ℕ × Bool × Tm) (s : ℕ) : ℤ :=
  x.1 * Xp x.2.1 (fun s => jv g x.2.2 s h) s

private theorem cv_succ (A : List (List Mv)) (hA : ∀ l ∈ A, ∀ y ∈ l, y.good = true) (r : ℕ)
    (c : Cb) (s h : ℕ) : cv (G A (r + 1)) c s h =
      cv (G A r) (TA A c) s h + ((TJ A c).map fun x => Jv (G A r) h x s).sum := by
  induction c with
  | nil => simp [cv, TA, TJ]
  | cons p c ih =>
    have h1 : TA A (p :: c) = ((A.getD p.2.q []).flatMap fun y =>
      sc p.1 (up p.2.m (mvA y p.2.z p.2.e p.2.f))) ++ TA A c := rfl
    have h2 : TJ A (p :: c) = ((A.getD p.2.q []).flatMap fun y =>
      (mvJ y p.2.z p.2.e p.2.f).map fun x => (p.1, p.2.m, x)) ++ TJ A c := rfl
    rw [cv_cons, ih, h1, h2, cv_append, List.map_append, List.sum_append]
    have hl : ∀ y ∈ A.getD p.2.q [], y.good = true := by
      intro y hy
      by_cases hq : p.2.q < A.length
      · rw [getD_lt _ _ hq] at hy
        exact hA _ (List.getElem_mem hq) y hy
      · rw [List.getD, List.getElem?_eq_none (by omega)] at hy
        simp at hy
    have h3 : p.1 * p.2.v (G A (r + 1)) s h =
        cv (G A r) ((A.getD p.2.q []).flatMap fun y =>
          sc p.1 (up p.2.m (mvA y p.2.z p.2.e p.2.f))) s h +
        (((A.getD p.2.q []).flatMap fun y => (mvJ y p.2.z p.2.e p.2.f).map fun x =>
          (p.1, p.2.m, x)).map fun x => Jv (G A r) h x s).sum := by
      simp only [Tm.v, G]
      generalize A.getD p.2.q [] = l at hl
      induction l with
      | nil => simp [cv, Xp_zero]
      | cons y l ihl =>
        simp only [List.map_cons, List.sum_cons, Xp_add, mul_add, List.flatMap_cons, cv_append,
          List.map_append, List.sum_append]
        rw [ihl fun y hy => hl y (List.mem_cons_of_mem _ hy)]
        simp only [ap_eq (G A r) y (hl y List.mem_cons_self)]
        rw [cv_sc, cv_up, Xp_add, mul_add]
        have h4 : ∀ L : List (Bool × Tm),
            p.1 * Xp p.2.m (fun s => (L.map fun x => jv (G A r) x s h).sum) s =
              ((L.map fun x => (p.1, p.2.m, x)).map fun x => Jv (G A r) h x s).sum := by
          intro L
          induction L with
          | nil => simp [Xp_zero]
          | cons x L ihL =>
            simp only [List.map_cons, List.sum_cons, Xp_add, mul_add, ihL]
            rfl
        rw [h4]
        ring
    rw [h3]
    ring

/-- The terms summed `m` times over the run size, with last-run sum of kind `b`. -/
private def sel (m : ℕ) (b : Bool) (l : List (ℤ × ℕ × Bool × Tm)) : Cb :=
  (l.filter fun x => x.2.1 == m && x.2.2.1 == b).map fun x => (x.1, x.2.2.2)

private theorem sum_Jv (g : ℕ → ℕ → ℕ → ℤ) (s h : ℕ) (l : List (ℤ × ℕ × Bool × Tm))
    (hl : ∀ x ∈ l, x.2.1 < 3) : (l.map fun x => Jv g h x s).sum =
      ∑ m ∈ Finset.range 3, ∑ b : Bool, Xp m (fun s => ∑ j ∈ Finset.range h,
        cv g (sel m b l) (bif b then s + j else j) (h - j)) s := by
  induction l with
  | nil => simp [sel, cv, Xp_zero]
  | cons x l ih =>
    obtain ⟨k, m', b', t⟩ := x
    have hm := hl _ List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
    have h1 (m : ℕ) (b : Bool) : Xp m (fun s => ∑ j ∈ Finset.range h,
        cv g (sel m b ((k, m', b', t) :: l)) (bif b then s + j else j) (h - j)) s =
        (if m = m' then if b = b' then Jv g h (k, m', b', t) s else 0 else 0) +
          Xp m (fun s => ∑ j ∈ Finset.range h,
            cv g (sel m b l) (bif b then s + j else j) (h - j)) s := by
      by_cases h2 : m = m'
      · by_cases h3 : b = b'
        · subst h2 h3
          have : sel m b ((k, m, b, t) :: l) = (k, t) :: sel m b l := by simp [sel]
          simp only [this, cv_cons, Finset.sum_add_distrib, Xp_add, ite_true, Jv, jv,
            ← Finset.mul_sum, Xp_mul]
        · have : sel m b ((k, m', b', t) :: l) = sel m b l := by simp [sel, Ne.symm h3]
          simp [this, h3]
      · have : sel m b ((k, m', b', t) :: l) = sel m b l := by simp [sel, Ne.symm h2]
        simp [this, h2]
    simp only [h1, Finset.sum_add_distrib]
    congr 1
    have hm' : m' ∈ Finset.range 3 := Finset.mem_range.mpr hm
    simp [Finset.sum_ite_eq', hm']

/-- An instance of the relation `ρ` with leading term `t`. -/
private def mt (t : Tm) (ρ : Cb) : Option Cb :=
  match ρ with
  | [] => none
  | (k, u) :: _ =>
    bif t.q == u.q && decide (u.f ≤ t.f) && (k == 1 || k == -1) then
      let d := shf (t.f - u.f) ρ
      bif u.z then
        bif t.z && t.e == u.e && decide (u.m ≤ t.m) then some (sc k (up (t.m - u.m) d)) else none
      else bif t.z then
        bif u.m == 0 && decide (u.e ≤ t.e) then some (sc k (up t.m (evc (t.e - u.e) d))) else none
      else bif t.e == u.e && decide (u.m ≤ t.m) then some (sc k (up (t.m - u.m) d))
      else bif t.m == 0 && u.m == 0 && t.e == u.e + 1 then some (sc k (es d)) else none
    else none

private theorem mt_zero (g : ℕ → ℕ → ℕ → ℤ) (t : Tm) (ρ d : Cb) (h : mt t ρ = some d)
    (hρ : ∀ s h, cv g ρ s h = 0) (s h : ℕ) : cv g d s h = 0 := by
  have hup (n m : ℕ) : cv g (up n (shf m ρ)) s h = 0 := by
    rw [cv_up]; simp only [cv_shf, hρ]; exact Xp_zero n s
  cases ρ with
  | nil => simp [mt] at h
  | cons p ρ' =>
    obtain ⟨k, u⟩ := p
    simp only [mt, cond_eq_ite] at h
    split_ifs at h
    all_goals
      rw [Option.some.injEq] at h
      subst h
      rw [cv_sc]
    · rw [hup, mul_zero]
    · rw [cv_up]
      simp only [cv_evc, cv_shf, hρ]
      rw [Xp_zero, mul_zero]
    · rw [hup, mul_zero]
    · rw [cv_es, cv_shf, hρ, mul_zero]

private def cadd (c d : Cb) : Cb := c.foldr (fun p d => ins p.1 p.2 d) d

private theorem cv_cadd (g : ℕ → ℕ → ℕ → ℤ) (c d : Cb) (s h : ℕ) :
    cv g (cadd c d) s h = cv g c s h + cv g d s h := by
  induction c with
  | nil => simp [cadd, cv]
  | cons p c ih => rw [cadd, List.foldr_cons, ← cadd, cv_ins, ih, cv_cons]; ring

/-- Reduce a combination to zero with the relations in `R`; `o` collects the irreducible terms. -/
private def rd (H : List ℕ) (R : List Cb) : ℕ → Cb → Cb → Bool
  | 0, _, _ => false
  | _ + 1, [], o => o.all fun p => p.1 == 0
  | n + 1, (k, t) :: c, o =>
    if k = 0 then rd H R n c o else
      match R.findSome? (mt t) with
      | none => rd H R n c (ins k t o)
      | some d => rd H R n (cadd (nrm H (sc (-k) d)) ((k, t) :: c)) o

private theorem rd_zero' (g : ℕ → ℕ → ℕ → ℤ) (H : List ℕ) (R : List Cb)
    (hH : ∀ q ∈ H, ∀ s h h', g q s h = g q s h') (hR : ∀ ρ ∈ R, ∀ s h, cv g ρ s h = 0) (n : ℕ) :
    ∀ c o, rd H R n c o = true → ∀ s h, cv g c s h + cv g o s h = 0 := by
  induction n with
  | zero => intro c o hc; simp [rd] at hc
  | succ n ih =>
    intro c o hc s h
    match c with
    | [] =>
      rw [rd] at hc
      rw [cv_nil, zero_add, cv]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      rw [beq_iff_eq.mp (List.all_eq_true.mp hc p hp), zero_mul]
    | (k, t) :: c =>
      rw [rd] at hc
      split at hc
      · next hk => rw [cv_cons, hk, zero_mul, zero_add]; exact ih c o hc s h
      · split at hc
        · have h1 := ih _ _ hc s h
          rw [cv_ins] at h1
          rw [cv_cons]
          linarith
        · next d hd =>
          have h1 := ih _ _ hc s h
          obtain ⟨ρ, hρ, hm⟩ := List.exists_of_findSome?_eq_some hd
          rw [cv_cadd, cv_nrm g H hH, cv_sc, mt_zero g t ρ d hm (hR ρ hρ), mul_zero, zero_add]
            at h1
          exact h1

private theorem rd_zero (g : ℕ → ℕ → ℕ → ℤ) (H : List ℕ) (R : List Cb)
    (hH : ∀ q ∈ H, ∀ s h h', g q s h = g q s h') (hR : ∀ ρ ∈ R, ∀ s h, cv g ρ s h = 0) (n : ℕ)
    (c : Cb) (hc : rd H R n c [] = true) (s h : ℕ) : cv g c s h = 0 := by
  simpa [cv_nil] using rd_zero' g H R hH hR n c [] hc s h

/-- The states in `H` have no last run. -/
private def Hok (A : List (List Mv)) (H : List ℕ) : Bool :=
  H.all fun q => (A.getD q []).all fun y => decide (y.k < 2) && H.contains y.t

private theorem G_indep (A : List (List Mv)) (H : List ℕ) (hH : Hok A H = true) (r : ℕ) :
    ∀ q ∈ H, ∀ s h h', G A r q s h = G A r q s h' := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro q hq s h h'
    have h1 := List.all_eq_true.mp hH q hq
    rw [G, G]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    have h2 := List.all_eq_true.mp h1 y hy
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    have h3 := ih y.t (by simpa using h2.2)
    obtain ⟨k, a, b, c, d, t⟩ := y
    have h2' : k < 2 := h2.1
    interval_cases k
    · exact h3 _ _ _
    · exact Finset.sum_congr rfl fun j _ => h3 _ _ _

/-- The relations in `R` hold for all sizes and are preserved by the recursion. -/
private def relOk (A : List (List Mv)) (H : List ℕ) (R : List Cb) : Bool :=
  Hok A H && (A.all fun l => l.all Mv.good) && R.all fun ρ =>
    rd [] [] 80 (cadd (ρ.map fun p => (p.1, ⟨p.2.m, true, 0, 0, 0⟩)) []) [] &&
    (ρ.all fun p => decide (p.2.m < 3)) &&
    rd H R 80 (nrm H (TA A ρ)) [] &&
    (List.range 3).all fun m => rd H R 80 (nrm H (sel m false (TJ A ρ))) [] &&
      rd H R 80 (nrm H (sel m true (TJ A ρ))) []

private theorem rel_zero (A : List (List Mv)) (H : List ℕ) (R : List Cb)
    (hR : relOk A H R = true) (r : ℕ) : ∀ ρ ∈ R, ∀ s h, cv (G A r) ρ s h = 0 := by
  rw [relOk, Bool.and_eq_true, Bool.and_eq_true] at hR
  obtain ⟨⟨hH, hA⟩, hR⟩ := hR
  have hA' : ∀ l ∈ A, ∀ y ∈ l, y.good = true := fun l hl y hy =>
    List.all_eq_true.mp (List.all_eq_true.mp hA l hl) y hy
  induction r with
  | zero =>
    intro ρ hρ s h
    have h1 := List.all_eq_true.mp hR ρ hρ
    simp only [Bool.and_eq_true] at h1
    have h2 := rd_zero (G A 0) [] [] (by simp) (by simp) _ _ h1.1.1.1 s h
    rw [cv_cadd, cv_nil, add_zero] at h2
    rw [← h2, cv, cv, List.map_map]
    rfl
  | succ r ih =>
    intro ρ hρ s h
    have h1 := List.all_eq_true.mp hR ρ hρ
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨⟨-, h2⟩, h3⟩, h4⟩ := h1
    have hi := G_indep A H hH r
    have h5 := rd_zero (G A r) H R hi ih _ _ h3
    simp only [cv_nrm _ H hi] at h5
    rw [cv_succ A hA', h5, zero_add, sum_Jv]
    · refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun b _ => ?_
      have h6 := List.all_eq_true.mp h4 m (List.mem_range.mpr (Finset.mem_range.mp hm))
      rw [Bool.and_eq_true] at h6
      have h7 : ∀ s h, cv (G A r) (sel m b (TJ A ρ)) s h = 0 := by
        intro s h
        rw [← cv_nrm _ H hi]
        cases b
        · exact rd_zero (G A r) H R hi ih _ _ h6.1 s h
        · exact rd_zero (G A r) H R hi ih _ _ h6.2 s h
      simp only [h7, Finset.sum_const_zero]
      exact Xp_zero m s
    · intro x hx
      simp only [TJ, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨p, hp, y, -, z, -, rfl⟩ := hx
      exact of_decide_eq_true (List.all_eq_true.mp h2 p hp)

/-- The machine `A` followed by `B`. -/
private def join (A B : List (List Mv)) : List (List Mv) :=
  A ++ B.map fun l => l.map fun y => { y with t := A.length + y.t }

private theorem G_left (A B : List (List Mv)) (hA : ∀ l ∈ A, ∀ y ∈ l, y.t < A.length) (r : ℕ) :
    ∀ q < A.length, G (join A B) r q = G A r q := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro q hq
    funext s h
    rw [G, G, getD_lt _ _ hq, getD_lt _ _ (by simp [join]; omega)]
    simp only [join, List.getElem_append_left hq]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [← join, ih _ (hA _ (List.getElem_mem hq) y hy)]

private theorem G_right (A B : List (List Mv)) (r : ℕ) :
    ∀ q, G (join A B) r (A.length + q) = G B r q := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro q
    funext s h
    have h1 : (join A B).getD (A.length + q) [] =
        (B.getD q []).map fun y => { y with t := A.length + y.t } := by
      simp only [join, List.getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_map]
      cases B[q]? <;> rfl
    rw [G, G, h1, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    simp only [Function.comp, Mv.ap, ih]

/-- The sets with the bitmasks `a` and `b` have the same numbers of avoiding sequences. -/
private def Eqv (a b : ℕ) : Prop :=
  invSeqAvoidCount (patSet a : Set (Fin 3 → ℕ)) = invSeqAvoidCount (patSet b : Set (Fin 3 → ℕ))

private theorem eqv_of_succ {a b : ℕ}
    (h : ∀ n, (invSeqAvoidCount (patSet a : Set (Fin 3 → ℕ)) (n + 1) : ℤ) =
      invSeqAvoidCount (patSet b : Set (Fin 3 → ℕ)) (n + 1)) : Eqv a b := by
  funext n
  cases n with
  | zero => rw [count_eq_ext, count_eq_ext, ext, ext]
  | succ n => exact_mod_cast h n

/-- A move with its target renamed, and the coefficient of an absent run normalised. -/
private def nm1 (b : Bool) (φ : List ℕ) (e : Mv) : Mv :=
  ⟨e.k, if b then e.a else if e.k = 2 ∧ e.b = 1 then 1 else 0, if e.k = 1 ∧ e.b = 2 then 1 else e.b,
    e.c, e.d, φ.getD e.t 0⟩

private def rdc (hs : List Bool) (φ : List ℕ) (J : List (List Mv)) : List (List Mv) :=
  (List.range J.length).map fun q => (J.getD q []).map (nm1 (hs.getD q true) φ)

private def rdOk (hs : List Bool) (φ : List ℕ) (J : List (List Mv)) : Bool :=
  (List.range J.length).all fun q => decide (φ.getD q 0 < J.length) &&
    ((J.getD q []).map (nm1 (hs.getD q true) φ)).isPerm ((rdc hs φ J).getD (φ.getD q 0) []) &&
    (J.getD q []).all fun e => decide (e.t < J.length) && decide (e.k < 3) && (hs.getD e.t true ||
      (e.c == 0 && (e.a == 0 || !hs.getD q true) && e.b == 0))

private theorem G_rdc {hs : List Bool} {φ : List ℕ} {J : List (List Mv)} (hJ : rdOk hs φ J = true)
    (r : ℕ) : ∀ q < J.length, ∀ s h, (hs.getD q true = true ∨ s = 0) →
      G (rdc hs φ J) r (φ.getD q 0) s h = G J r q s h := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro q hq s h hs0
    have h1 := List.all_eq_true.mp hJ q (List.mem_range.mpr hq)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [G, G, ← ((List.isPerm_iff.mp h1.1.2).map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    have h2 := List.all_eq_true.mp h1.2 e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h2
    obtain ⟨⟨h3, h5⟩, h4⟩ := h2
    have h6 := ih e.t h3
    obtain ⟨k, a, b, c, d, t⟩ := e
    simp only at h3 h4 h5 h6
    have hz (j : ℕ) (hb : b = 0 → hs.getD t true = false → j = 0) :
        hs.getD t true = true ∨ c + a * s + j = 0 := by
      rcases h4 with h4 | ⟨⟨h7, h8⟩, h9⟩
      · exact Or.inl h4
      · by_cases ht : hs.getD t true = true
        · exact Or.inl ht
        · refine Or.inr ?_
          rw [hb h9 (by simpa using ht), h7]
          rcases h8 with h8 | h8
          · simp [h8]
          · rw [hs0.resolve_left (by rw [h8]; exact Bool.false_ne_true)]; simp
    have ha : (if hs.getD q true = true then a else if k = 2 ∧ b = 1 then 1 else 0) * s =
        a * s := by
      by_cases h7 : hs.getD q true = true
      · simp only [h7, ite_true]
      · rw [hs0.resolve_left h7]; simp
    interval_cases k
    · simp only [Function.comp, nm1, Mv.ap]
      rw [ha]
      exact h6 _ _ (hz 0 fun _ _ => rfl)
    · simp only [Function.comp, nm1, Mv.ap, true_and]
      by_cases hb : b = 2
      · subst hb
        simp only [ite_true, show ¬ ((1 : ℕ) = 2) by omega, ite_false, one_mul]
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j _ => h6 _ _ ?_
        exact h4.imp_right fun h => absurd h.2 (by omega)
      · simp only [hb, ite_false]
        refine Finset.sum_congr rfl fun j _ => h6 _ _ ?_
        exact h4.imp_right fun h => by simp [h.1.1, h.2]
    · simp only [Function.comp, nm1, Mv.ap, show ¬ ((2 : ℕ) = 1) by omega, false_and, ite_false]
      simp only [true_and] at ha ⊢
      rw [ha]
      exact Finset.sum_congr rfl fun j _ => h6 _ _ (hz _ fun h _ => by simp [h])

/-- The states without a last run. -/
private def hof (A : List (List Mv)) : List ℕ :=
  (fun H => H.filter fun q =>
    (A.getD q []).all fun y => decide (y.k < 2) && H.contains y.t)^[A.length]
    (List.range A.length)

/-- A certificate that two pattern sets have the same counts: the classes of states and the
relations. -/
private def certOk (x y : Me) (φ : List ℕ) (R : List Cb) : Bool :=
  let X := x.2.2.2.tb
  let hs := (x.2.2.2 ++ y.2.2.2).map fun x => x.1.K.contains 1
  let J := join X y.2.2.2.tb
  let A := rdc hs φ J
  let H := hof A
  decide (0 < X.length) && decide (0 < y.2.2.2.length) &&
    (X.all fun l => l.all fun y => decide (y.t < X.length)) &&
    rdOk hs φ J && relOk A H R &&
    rd H R 80 (nrm H [(1, ⟨0, true, 0, φ.getD 0 0, x.2.1⟩),
      (-1, ⟨0, true, 0, φ.getD X.length 0, y.2.1⟩)]) []

private theorem cert_eqv {x y : Me} (h1 : x.ok = true) (h2 : y.ok = true) {φ : List ℕ}
    {R : List Cb} (h : certOk x y φ R = true) : Eqv x.1 y.1 := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hX, hY⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine eqv_of_succ fun n => ?_
  have hJ : (join x.2.2.2.tb y.2.2.2.tb).length = x.2.2.2.tb.length + y.2.2.2.length := by
    simp [join, Mach.tb]
  rw [count_mach h1, count_mach h2, ← G_left x.2.2.2.tb y.2.2.2.tb (fun l hl y hy =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h3 l hl) y hy)) n 0 hX,
    ← G_right x.2.2.2.tb y.2.2.2.tb n 0, add_zero]
  have hi := G_indep _ _ (by
    have := h5; simp only [relOk, Bool.and_eq_true] at this; exact this.1.1) n
  have h7 := rd_zero _ _ _ hi (rel_zero _ _ _ h5 n) _ _ h6 0 0
  rw [cv_nrm _ _ hi] at h7
  simp only [cv, Tm.v, Xp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.cond_true, zero_add] at h7
  rw [G_rdc h4 n 0 (by omega) 0 _ (Or.inr rfl), G_rdc h4 n _ (by omega) 0 _ (Or.inr rfl)] at h7
  linarith

section Claims

variable {R : Type*} [CommRing R]

/-- The value at `τ` of an integer polynomial, given by its coefficients from the lowest degree. -/
private def pe (τ : R) : List ℤ → R
  | [] => 0
  | a :: p => a + τ * pe τ p

private def pa : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: pa p q

private theorem pe_pa (τ : R) (p : List ℤ) : ∀ q, pe τ (pa p q) = pe τ p + pe τ q := by
  induction p with
  | nil => intro q; simp [pa, pe]
  | cons a p ih =>
    intro q
    cases q with
    | nil => simp [pa, pe]
    | cons b q => simp only [pa, pe, ih]; push_cast; ring

private def pk (k : ℤ) (p : List ℤ) : List ℤ := p.map (k * ·)

private theorem pe_pk (τ : R) (k : ℤ) (p : List ℤ) : pe τ (pk k p) = k * pe τ p := by
  induction p with
  | nil => simp [pk, pe]
  | cons a p ih => rw [pk, List.map_cons, pe, ← pk, ih, pe]; push_cast; ring

private def pm : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => pa (pk a q) (0 :: pm p q)

private theorem pe_pm (τ : R) (p q : List ℤ) : pe τ (pm p q) = pe τ p * pe τ q := by
  induction p with
  | nil => simp [pm, pe]
  | cons a p ih => rw [pm, pe_pa, pe_pk, pe, ih, pe]; push_cast; ring

/-- A product of powers. -/
private def ue : List R → List ℕ → R
  | u :: us, k :: e => u ^ k * ue us e
  | _, _ => 1

private theorem ue_cons (u : R) (us : List R) (e : List ℕ) :
    ue (u :: us) e = u ^ e.headD 0 * ue us e.tail := by
  cases e with
  | nil => cases us <;> simp [ue]
  | cons k e => simp [ue]

private def mx : List ℕ → List ℕ → List ℕ
  | [], m => m
  | k :: e, [] => k :: e
  | k :: e, l :: m => max k l :: mx e m

private def ad : List ℕ → List ℕ → List ℕ
  | [], m => m
  | k :: e, [] => k :: e
  | k :: e, l :: m => (k + l) :: ad e m

private theorem ue_ad (us : List R) : ∀ e m, ue us (ad e m) = ue us e * ue us m := by
  induction us with
  | nil => intro e m; simp [ue]
  | cons u us ih =>
    intro e m
    cases e with
    | nil => simp [ad, ue]
    | cons k e =>
      cases m with
      | nil => simp [ad, ue]
      | cons l m => simp only [ad, ue, ih, pow_add]; ring

/-- Bring a numerator with denominator exponents `e` to the exponents `m`. -/
private def li : List (List ℤ) → List ℕ → List ℕ → List ℤ → List ℤ
  | d :: ds, l :: m, e, n => li ds m e.tail ((pm d)^[l - e.headD 0] n)
  | _, _, _, n => n

private def le' : List ℕ → List ℕ → Prop
  | [], _ => True
  | k :: e, m => k ≤ m.headD 0 ∧ le' e m.tail

private theorem le'_mx_left : ∀ e m, le' e (mx e m)
  | [], _ => trivial
  | k :: e, [] => ⟨by simp [mx], by
      have := le'_mx_left e []
      cases e <;> simpa [mx] using this⟩
  | k :: e, l :: m => ⟨by simp [mx], by simpa [mx] using le'_mx_left e m⟩

private theorem le'_refl : ∀ e, le' e e
  | [] => trivial
  | _ :: e => ⟨le_rfl, le'_refl e⟩

private theorem le'_mx_right : ∀ e m, le' m (mx e m)
  | [], m => by simpa [mx] using le'_refl m
  | _ :: _, [] => trivial
  | k :: e, l :: m => ⟨by simp [mx], by simpa [mx] using le'_mx_right e m⟩

private theorem ue_le'_nil (us : List R) : ∀ e, le' e [] → ue us e = 1 := by
  induction us with
  | nil => intro e _; simp [ue]
  | cons u us ih =>
    intro e he
    cases e with
    | nil => rfl
    | cons k e =>
      have h1 : k = 0 := by simpa using he.1
      rw [ue, h1, ih e he.2, pow_zero, mul_one]

private theorem li_spec {τ : R} {ds : List (List ℤ)} {us : List R}
    (h : List.Forall₂ (fun d u => pe τ d * u = 1) ds us) : ∀ m e n, le' e m →
      pe τ (li ds m e n) * ue us m = pe τ n * ue us e := by
  induction h with
  | nil => intro m e n _; simp [li, ue]
  | @cons d u ds us hd _ ih =>
    intro m e n he
    cases m with
    | nil => rw [ue_le'_nil _ e he]; simp [li, ue]
    | cons l m =>
      have h1 : e.headD 0 ≤ l ∧ le' e.tail m := by
        cases e with
        | nil => exact ⟨Nat.zero_le _, trivial⟩
        | cons k e => exact he
      have h2 (j : ℕ) : pe τ ((pm d)^[j] n) = pe τ d ^ j * pe τ n := by
        induction j with
        | zero => simp
        | succ j ihj => rw [Function.iterate_succ_apply', pe_pm, ihj, pow_succ]; ring
      rw [li, ue, ue_cons, mul_left_comm, ih _ _ _ h1.2, h2]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1.1
      rw [Nat.add_sub_cancel_left, pow_add]
      have h3 : pe τ d ^ j * u ^ j = 1 := by rw [← mul_pow, hd, one_pow]
      linear_combination (pe τ n * u ^ e.headD 0 * ue us e.tail) * h3

/-- A fraction: the numerator and the exponents of the denominators. -/
private abbrev Fr := List ℤ × List ℕ

private def Fr.v (τ : R) (us : List R) (a : Fr) : R := pe τ a.1 * ue us a.2

private def Fr.mul (a b : Fr) : Fr := (pm a.1 b.1, ad a.2 b.2)

private def Fr.neg (a : Fr) : Fr := (pk (-1) a.1, a.2)

private def Fr.add (ds : List (List ℤ)) (a b : Fr) : Fr :=
  let m := mx a.2 b.2
  (pa (li ds m a.2 a.1) (li ds m b.2 b.1), m)

private theorem Fr.v_mul (τ : R) (us : List R) (a b : Fr) :
    (a.mul b).v τ us = a.v τ us * b.v τ us := by
  simp only [Fr.v, Fr.mul, pe_pm, ue_ad]; ring

private theorem Fr.v_neg (τ : R) (us : List R) (a : Fr) : a.neg.v τ us = -a.v τ us := by
  simp only [Fr.v, Fr.neg, pe_pk]; push_cast; ring

private theorem Fr.v_add {τ : R} {ds : List (List ℤ)} {us : List R}
    (h : List.Forall₂ (fun d u => pe τ d * u = 1) ds us) (a b : Fr) :
    (Fr.add ds a b).v τ us = a.v τ us + b.v τ us := by
  simp only [Fr.v, Fr.add, pe_pa, add_mul, li_spec h _ _ _ (le'_mx_left _ _),
    li_spec h _ _ _ (le'_mx_right _ _)]

/-- Rules for basis functions of one variable: the value at `0`, and the value at `n + 1` as a
combination of the values at `n`. -/
private abbrev Ru := List (Fr × List (Fr × ℕ))

private def Ru.at (B : Ru) (i : ℕ) : Fr × List (Fr × ℕ) := B.getD i (([], []), [])

private def Ub (τ : R) (us : List R) (B : Ru) : ℕ → ℕ → R
  | 0, i => (B.at i).1.v τ us
  | n + 1, i => ((B.at i).2.map fun x => x.1.v τ us * Ub τ us B n x.2).sum

/-- A combination of products of a basis function of `s` and one of `h`. -/
private abbrev Cm := List (Fr × ℕ × ℕ)

private def cw (τ : R) (us : List R) (B : Ru) (c : Cm) (s h : ℕ) : R :=
  (c.map fun x => x.1.v τ us * (Ub τ us B s x.2.1 * Ub τ us B h x.2.2)).sum

private def cin (ds : List (List ℤ)) (x : Fr × ℕ × ℕ) : Cm → Cm
  | [] => [x]
  | y :: c => if x.2 = y.2 then (Fr.add ds x.1 y.1, y.2) :: c else y :: cin ds x c

private def nc (ds : List (List ℤ)) (c : Cm) : Cm := c.foldr (cin ds) []

private def cn (k : Fr) (c : Cm) : Cm := c.map fun x => (k.mul x.1, x.2)

private def shS (ds : List (List ℤ)) (B : Ru) (c : Cm) : Cm :=
  nc ds (c.flatMap fun x => (B.at x.2.1).2.map fun y => (x.1.mul y.1, y.2, x.2.2))

private def shH (ds : List (List ℤ)) (B : Ru) (c : Cm) : Cm :=
  nc ds (c.flatMap fun x => (B.at x.2.2).2.map fun y => (x.1.mul y.1, x.2.1, y.2))

private def zS (ds : List (List ℤ)) (B : Ru) (c : Cm) : Cm :=
  nc ds (c.map fun x => (x.1.mul (B.at x.2.1).1, 0, x.2.2))

private def zH (ds : List (List ℤ)) (B : Ru) (c : Cm) : Cm :=
  nc ds (c.map fun x => (x.1.mul (B.at x.2.2).1, x.2.1, 0))

private def isZ (ds : List (List ℤ)) (c : Cm) : Bool :=
  (nc ds c).all fun x => x.1.1.all (· == 0)

section

variable {τ : R} {ds : List (List ℤ)} {us : List R} {B : Ru}

private theorem cw_cons (x : Fr × ℕ × ℕ) (c : Cm) (s h : ℕ) : cw τ us B (x :: c) s h =
    x.1.v τ us * (Ub τ us B s x.2.1 * Ub τ us B h x.2.2) + cw τ us B c s h := List.sum_cons

private theorem cw_append (c d : Cm) (s h : ℕ) :
    cw τ us B (c ++ d) s h = cw τ us B c s h + cw τ us B d s h := by
  simp only [cw, List.map_append, List.sum_append]

private theorem cw_nc (H : List.Forall₂ (fun d u => pe τ d * u = 1) ds us) (c : Cm) (s h : ℕ) :
    cw τ us B (nc ds c) s h = cw τ us B c s h := by
  have h1 (x : Fr × ℕ × ℕ) (c : Cm) : cw τ us B (cin ds x c) s h =
      x.1.v τ us * (Ub τ us B s x.2.1 * Ub τ us B h x.2.2) + cw τ us B c s h := by
    induction c with
    | nil => exact cw_cons x [] s h
    | cons y c ih =>
      rw [cin]
      split
      · next he => rw [cw_cons, cw_cons, Fr.v_add H, he]; ring
      · rw [cw_cons, ih, cw_cons]; ring
  induction c with
  | nil => rfl
  | cons x c ih => rw [nc, List.foldr_cons, ← nc, h1, ih, cw_cons]

private theorem cw_cn (k : Fr) (c : Cm) (s h : ℕ) :
    cw τ us B (cn k c) s h = k.v τ us * cw τ us B c s h := by
  induction c with
  | nil => simp [cn, cw]
  | cons x c ih => rw [cn, List.map_cons, cw_cons, ← cn, ih, cw_cons, Fr.v_mul]; ring

private theorem cw_shS (H : List.Forall₂ (fun d u => pe τ d * u = 1) ds us) (c : Cm) (s h : ℕ) :
    cw τ us B (shS ds B c) s h = cw τ us B c (s + 1) h := by
  rw [shS, cw_nc H]
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [List.flatMap_cons, cw_append, ih, cw_cons, Ub]
    congr 1
    generalize (B.at x.2.1).2 = l
    induction l with
    | nil => simp [cw]
    | cons y l ihl =>
      rw [List.map_cons, cw_cons, ihl, List.map_cons, List.sum_cons, Fr.v_mul]; ring

private theorem cw_shH (H : List.Forall₂ (fun d u => pe τ d * u = 1) ds us) (c : Cm) (s h : ℕ) :
    cw τ us B (shH ds B c) s h = cw τ us B c s (h + 1) := by
  rw [shH, cw_nc H]
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [List.flatMap_cons, cw_append, ih, cw_cons, Ub]
    congr 1
    generalize (B.at x.2.2).2 = l
    induction l with
    | nil => simp [cw]
    | cons y l ihl =>
      rw [List.map_cons, cw_cons, ihl, List.map_cons, List.sum_cons, Fr.v_mul]; ring

private theorem cw_zS (H : List.Forall₂ (fun d u => pe τ d * u = 1) ds us)
    (h1 : ∀ n, Ub τ us B n 0 = 1) (c : Cm) (s h : ℕ) :
    cw τ us B (zS ds B c) s h = cw τ us B c 0 h := by
  rw [zS, cw_nc H]
  induction c with
  | nil => rfl
  | cons x c ih => rw [List.map_cons, cw_cons, ih, cw_cons, Fr.v_mul, h1, Ub]; ring

private theorem cw_zH (H : List.Forall₂ (fun d u => pe τ d * u = 1) ds us)
    (h1 : ∀ n, Ub τ us B n 0 = 1) (c : Cm) (s h : ℕ) :
    cw τ us B (zH ds B c) s h = cw τ us B c s 0 := by
  rw [zH, cw_nc H]
  induction c with
  | nil => rfl
  | cons x c ih => rw [List.map_cons, cw_cons, ih, cw_cons, Fr.v_mul, h1, Ub]; ring

private theorem isZ_spec (H : List.Forall₂ (fun d u => pe τ d * u = 1) ds us) (c : Cm)
    (hc : isZ ds c = true) (s h : ℕ) : cw τ us B c s h = 0 := by
  rw [← cw_nc H, cw]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have h1 := List.all_eq_true.mp hc x hx
  have h2 : ∀ p : List ℤ, p.all (· == 0) = true → pe τ p = 0 := by
    intro p
    induction p with
    | nil => intro _; rfl
    | cons a p ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      rw [pe, h.1, ih h.2]; simp
  rw [Fr.v, h2 _ h1, zero_mul, zero_mul]

end

end Claims

/-- The numbers of continuations of length `r` from the states of a table, where state `q` starts
with the value `ι q`. -/
private def GI (ι : ℕ → ℤ) (A : List (List Mv)) : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, q, _, _ => ι q
  | r + 1, q, s, h => ((A.getD q []).map fun e => e.ap (GI ι A r e.t) s h).sum

private theorem G_eq_GI (A : List (List Mv)) (r : ℕ) : G A r = GI (fun _ => 1) A r := by
  induction r with
  | zero => rfl
  | succ r ih => funext q s h; rw [G, GI, ih]

/-- The effect of a move on functions with values in a ring. -/
private def Mv.aq {R : Type*} [CommRing R] (e : Mv) (g : ℕ → ℕ → R) (s h : ℕ) : R :=
  match e.k with
  | 0 => g (e.c + e.a * s) (e.d + h)
  | 1 => ∑ j ∈ Finset.range s, g (e.c + if e.b = 2 then s - 1 - j else e.b * j) (e.d + h)
  | _ => ∑ j ∈ Finset.range h, g (e.c + e.a * s + e.b * j) (e.d + (h - j))

/-- The data of a set of claims: the denominators, the basis functions, the fraction for the
variable, the claimed functions of the states and those of the sums. -/
private structure Kd where
  /-- the denominators -/
  ds : List (List ℤ)
  /-- the basis functions -/
  B : Ru
  /-- the variable -/
  x : Fr
  /-- the claims for states -/
  cl : List Cm
  /-- the claims for sums -/
  ax : List (Mv × Cm)

private def Kd.C (K : Kd) (i : ℕ) : Cm := K.cl.getD i []

/-- The claim `i` at `(c + a * s, d + h)`, multiplied by the variable. -/
private def Kd.sb (K : Kd) (i a c d : ℕ) : Cm :=
  let u := (shS K.ds K.B)^[c] (K.C i)
  cn K.x ((shH K.ds K.B)^[d] (if a = 0 then zS K.ds K.B u else u))

private def Kd.x0 (K : Kd) : Cm := [(K.x.neg, 0, 0)]

private def ng (c : Cm) : Cm := cn ([-1], []) c

private def Kd.axOk (K : Kd) : Bool := K.ax.all fun p =>
  let e := p.1
  let W := p.2 ++ K.x0
  if e.k = 1 then decide (e.b ≤ 1) && isZ K.ds (zS K.ds K.B W) &&
      isZ K.ds (shS K.ds K.B W ++ (ng W ++ ng (K.sb e.t e.b e.c e.d)))
    else decide (e.k = 2) && decide (e.a ≤ 1) && isZ K.ds (zH K.ds K.B W) &&
      ((e.b == 0 && isZ K.ds (shH K.ds K.B W ++ (ng W ++ ng (K.sb e.t e.a e.c (e.d + 1))))) ||
        (e.b == 1 && e.a == 1 &&
          isZ K.ds (shH K.ds K.B W ++ (ng (shS K.ds K.B W) ++ ng (K.sb e.t 1 e.c (e.d + 1))))))

/-- The contribution of a move to the claim of its state. -/
private def Kd.mv (K : Kd) (φ : ℕ → ℕ) (e : Mv) : Bool × Cm :=
  if e.k = 0 then (decide (e.a ≤ 1), K.sb (φ e.t) e.a e.c e.d) else
    let w := decide (e.k = 2) && e.a == 0 && e.b == 1
    let e' : Mv := ⟨e.k, if e.k = 1 then 0 else if e.b = 1 then 1 else e.a,
      if e.k = 1 ∧ e.b = 2 then 1 else e.b, e.c, e.d, φ e.t⟩
    match K.ax.find? fun p => decide (p.1 = e') with
    | none => (false, [])
    | some p => (decide (e.k = 1) || w || e.a == e'.a,
        if w then zS K.ds K.B p.2 ++ K.x0 else p.2 ++ K.x0)

private def Kd.rows (K : Kd) (ι : ℕ → ℤ) (φ : ℕ → ℕ) (A : List (List Mv)) : Bool :=
  (List.range A.length).all fun q => (A.getD q []).all (fun e => decide (e.t < A.length) &&
    (K.mv φ e).1) && isZ K.ds (K.C (φ q) ++ (cn ([ι q], []) K.x0 ++
      ng ((A.getD q []).flatMap fun e => (K.mv φ e).2)))

private structure Kd.Sem {R : Type*} [CommRing R] (K : Kd) (τ : R) (us : List R) (x : R) :
    Prop where
  ds : List.Forall₂ (fun d u => pe τ d * u = 1) K.ds us
  one : ∀ n, Ub τ us K.B n 0 = 1
  x : K.x.v τ us = x

section

variable {R : Type*} [CommRing R] {K : Kd} {τ : R} {us : List R} {x : R}

private theorem cw_x0 (H : K.Sem τ us x) (s h : ℕ) : cw τ us K.B K.x0 s h = -x := by
  simp [Kd.x0, cw, H.one, Fr.v_neg, H.x]

private theorem cw_ng (c : Cm) (s h : ℕ) : cw τ us K.B (ng c) s h = -cw τ us K.B c s h := by
  have : Fr.v τ us ([-1], []) = -1 := by cases us <;> simp [Fr.v, pe, ue]
  rw [ng, cw_cn, this]; ring

private theorem cw_sb (H : K.Sem τ us x) (i a c d s h : ℕ) (ha : a ≤ 1) :
    cw τ us K.B (K.sb i a c d) s h = x * cw τ us K.B (K.C i) (c + a * s) (d + h) := by
  have h1 (n : ℕ) (u : Cm) : ∀ s h, cw τ us K.B ((shH K.ds K.B)^[n] u) s h =
      cw τ us K.B u s (n + h) := by
    induction n with
    | zero => intro s h; simp
    | succ n ih =>
      intro s h
      rw [Function.iterate_succ_apply', cw_shH H.ds, ih]
      congr 1; omega
  have h2 (n : ℕ) (u : Cm) : ∀ s h, cw τ us K.B ((shS K.ds K.B)^[n] u) s h =
      cw τ us K.B u (n + s) h := by
    induction n with
    | zero => intro s h; simp
    | succ n ih =>
      intro s h
      rw [Function.iterate_succ_apply', cw_shS H.ds, ih]
      congr 1; omega
  rw [Kd.sb, cw_cn, H.x, h1]
  split
  · next h0 => rw [cw_zS H.ds H.one, h2, h0]; simp
  · next h0 => rw [h2, show a = 1 by omega, one_mul]

private theorem ax_spec (H : K.Sem τ us x) (hK : K.axOk = true) {p : Mv × Cm} (hp : p ∈ K.ax)
    (s h : ℕ) : cw τ us K.B p.2 s h = x + x * p.1.aq (cw τ us K.B (K.C p.1.t)) s h := by
  have h0 := List.all_eq_true.mp hK p hp
  obtain ⟨⟨k, a, b, c, d, t⟩, Φ⟩ := p
  have hW (s h : ℕ) : cw τ us K.B (Φ ++ K.x0) s h = cw τ us K.B Φ s h - x := by
    rw [cw_append, cw_x0 H]; ring
  rw [← sub_eq_iff_eq_add', ← hW]
  simp only at h0
  generalize Φ ++ K.x0 = W at h0 ⊢
  split at h0
  · next hk =>
    subst hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨hb, hz⟩, hs⟩ := h0
    have hz' := isZ_spec (B := K.B) H.ds _ hz 0 h
    rw [cw_zS H.ds H.one] at hz'
    have hb' : ¬ b = 2 := by omega
    simp only [Mv.aq, hb', ite_false]
    induction s with
    | zero => simpa using hz'
    | succ s ih =>
      have := isZ_spec (B := K.B) H.ds _ hs s h
      rw [cw_append, cw_append, cw_ng, cw_ng, cw_shS H.ds, cw_sb H _ _ _ _ _ _ hb] at this
      rw [Finset.sum_range_succ, mul_add, ← ih]
      linear_combination this
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
    obtain ⟨⟨⟨hk, ha⟩, hz⟩, hs⟩ := h0
    subst hk
    have hz' (s : ℕ) := isZ_spec (B := K.B) H.ds _ hz s 0
    simp only [cw_zH H.ds H.one] at hz'
    simp only [Mv.aq]
    rcases hs with ⟨hb, hs⟩ | ⟨⟨hb, ha1⟩, hs⟩
    · subst hb
      induction h with
      | zero => simpa using hz' s
      | succ h ih =>
        have := isZ_spec (B := K.B) H.ds _ hs s h
        rw [cw_append, cw_append, cw_ng, cw_ng, cw_shH H.ds, cw_sb H _ _ _ _ _ _ ha] at this
        rw [Finset.sum_range_succ', mul_add]
        have h3 : ∀ j ∈ Finset.range h, cw τ us K.B (K.C t) (c + a * s + 0 * (j + 1))
            (d + (h + 1 - (j + 1))) = cw τ us K.B (K.C t) (c + a * s + 0 * j) (d + (h - j)) := by
          intro j _
          simp [Nat.add_sub_add_right]
        rw [Finset.sum_congr rfl h3, ← ih]
        have h4 : d + (h + 1 - 0) = d + 1 + h := by omega
        rw [h4]
        simp only [mul_zero, add_zero]
        linear_combination this
    · subst hb ha1
      induction h generalizing s with
      | zero => simpa using hz' s
      | succ h ih =>
        have := isZ_spec (B := K.B) H.ds _ hs s h
        rw [cw_append, cw_append, cw_ng, cw_ng, cw_shH H.ds, cw_shS H.ds,
          cw_sb H _ _ _ _ _ _ le_rfl] at this
        rw [Finset.sum_range_succ', mul_add]
        have h3 : ∀ j ∈ Finset.range h, cw τ us K.B (K.C t) (c + 1 * s + 1 * (j + 1))
            (d + (h + 1 - (j + 1))) =
              cw τ us K.B (K.C t) (c + 1 * (s + 1) + 1 * j) (d + (h - j)) := by
          intro j _
          rw [Nat.add_sub_add_right]
          congr 1
          omega
        rw [Finset.sum_congr rfl h3, ← ih]
        have h4 : d + (h + 1 - 0) = d + 1 + h := by omega
        rw [h4]
        simp only [mul_zero, add_zero]
        linear_combination this

private theorem mv_spec (H : K.Sem τ us x) (hK : K.axOk = true) (φ : ℕ → ℕ) (e : Mv)
    (he : (K.mv φ e).1 = true) (s h : ℕ) : cw τ us K.B (K.mv φ e).2 s h =
      x * e.aq (cw τ us K.B (K.C (φ e.t))) s h := by
  obtain ⟨k, a, b, c, d, t⟩ := e
  by_cases hk : k = 0
  · subst hk
    simp only [Kd.mv, ite_true, decide_eq_true_eq] at he ⊢
    rw [cw_sb H _ _ _ _ _ _ he]; rfl
  · simp only [Kd.mv, hk, ite_false] at he ⊢
    split at he
    · simp at he
    · next p hp =>
      have hq := List.find?_some hp
      rw [decide_eq_true_eq] at hq
      have hm := ax_spec H hK (List.mem_of_find?_eq_some hp)
      have hax := List.all_eq_true.mp hK p (List.mem_of_find?_eq_some hp)
      rw [hq] at hm
      simp only [hq] at hax
      simp only at he ⊢
      by_cases hk1 : k = 1
      · subst hk1
        have hw : (decide ((1 : ℕ) = 2) && a == 0 && b == 1) = false := by simp
        simp only [hw, Bool.false_eq_true, ite_false, cw_append, cw_x0 H, hm]
        rw [add_right_comm, add_neg_cancel, zero_add]
        congr 1
        by_cases hb : b = 2
        · subst hb
          simp only [Mv.aq, true_and, ite_true, show ¬ ((1 : ℕ) = 2) by omega, ite_false, one_mul]
          exact (Finset.sum_range_reflect
            (fun j => cw τ us K.B (K.C (φ t)) (c + j) (d + h)) s).symm
        · simp [Mv.aq, hb]
      · simp only [hk1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hax
        have hk2 : k = 2 := hax.1.1.1
        subst hk2
        simp only [show ¬ ((2 : ℕ) = 1) by omega, ite_false, false_and] at hm he ⊢
        by_cases hb : b = 1
        · subst hb
          simp only [ite_true] at hm he ⊢
          by_cases ha : a = 0
          · subst ha
            simp only [decide_true, beq_self_eq_true, Bool.and_self, ite_true, cw_append,
              cw_x0 H, cw_zS H.ds H.one, hm]
            simp [Mv.aq]
          · have ha1 : a = 1 := by simpa [ha] using he
            subst ha1
            simp [cw_append, cw_x0 H, hm, Mv.aq]
        · simp [hb, cw_append, cw_x0 H, hm, Mv.aq]

private theorem rows_spec (H : K.Sem τ us x) (hK : K.axOk = true) {ι : ℕ → ℤ} {φ : ℕ → ℕ}
    {A : List (List Mv)} (hA : K.rows ι φ A = true) {q : ℕ} (hq : q < A.length) (s h : ℕ) :
    cw τ us K.B (K.C (φ q)) s h =
      ι q * x + x * ((A.getD q []).map fun e => e.aq (cw τ us K.B (K.C (φ e.t))) s h).sum := by
  have h0 := List.all_eq_true.mp hA q (List.mem_range.mpr hq)
  rw [Bool.and_eq_true] at h0
  have h1 := isZ_spec (B := K.B) H.ds _ h0.2 s h
  have h2 : Fr.v τ us ([ι q], []) = ι q := by cases us <;> simp [Fr.v, pe, ue]
  rw [cw_append, cw_append, cw_ng, cw_cn, h2, cw_x0 H] at h1
  have h3 : ∀ l : List Mv, (l.all fun e => decide (e.t < A.length) && (K.mv φ e).1) = true →
      cw τ us K.B (l.flatMap fun e => (K.mv φ e).2) s h =
        x * (l.map fun e => e.aq (cw τ us K.B (K.C (φ e.t))) s h).sum := by
    intro l
    induction l with
    | nil => intro _; simp [cw]
    | cons e l ih =>
      intro hl
      rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at hl
      rw [List.flatMap_cons, cw_append, ih hl.2, mv_spec H hK φ e hl.1.2, List.map_cons,
        List.sum_cons, mul_add]
  rw [h3 _ h0.1] at h1
  linear_combination h1

end

/-- The claims give the numbers of continuations. -/
private theorem coeff_claim {K : Kd} {τ : ℚ⟦X⟧} {us : List ℚ⟦X⟧} (H : K.Sem τ us X)
    (hK : K.axOk = true) {ι : ℕ → ℤ} {φ : ℕ → ℕ} {A : List (List Mv)}
    (hA : K.rows ι φ A = true) (r : ℕ) : ∀ q < A.length, ∀ s h,
      coeff 0 (cw τ us K.B (K.C (φ q)) s h) = 0 ∧
        coeff (r + 1) (cw τ us K.B (K.C (φ q)) s h) = (GI ι A r q s h : ℚ) := by
  have h0 : ∀ q < A.length, ∀ s h, coeff 0 (cw τ us K.B (K.C (φ q)) s h) = 0 := by
    intro q hq s h
    rw [rows_spec H hK hA hq]
    simp
  have hap (n : ℕ) (e : Mv) (g : ℕ → ℕ → ℚ⟦X⟧) (f : ℕ → ℕ → ℤ)
      (hg : ∀ s h, coeff n (g s h) = (f s h : ℚ)) (s h : ℕ) :
      coeff n (e.aq g s h) = ((e.ap f s h : ℤ) : ℚ) := by
    unfold Mv.aq Mv.ap
    split <;> simp [map_sum, hg]
  have hsum (n : ℕ) (l : List Mv) (f : ℕ → ℕ → ℕ → ℤ) (s h : ℕ)
      (hl : ∀ e ∈ l, ∀ s h, coeff n (cw τ us K.B (K.C (φ e.t)) s h) = (f e.t s h : ℚ)) :
      coeff n ((l.map fun e => e.aq (cw τ us K.B (K.C (φ e.t))) s h).sum) =
        (((l.map fun e => e.ap (f e.t) s h).sum : ℤ) : ℚ) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih fun e he => hl e (List.mem_cons_of_mem _ he),
        hap n e _ _ (hl e List.mem_cons_self), List.map_cons, List.sum_cons, Int.cast_add]
  have ht (q : ℕ) (hq : q < A.length) (e : Mv) (he : e ∈ A.getD q []) : e.t < A.length := by
    have h1 := List.all_eq_true.mp hA q (List.mem_range.mpr hq)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1 e he
    rw [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.1
  have hι (q : ℕ) : ((ι q : ℤ) : ℚ⟦X⟧) * X = C (ι q : ℚ) * X := by simp
  refine fun q hq s h => ⟨h0 q hq s h, ?_⟩
  induction r generalizing q s h with
  | zero =>
    rw [rows_spec H hK hA hq, hι, map_add, mul_comm X, coeff_succ_mul_X, coeff_succ_mul_X,
      hsum 0 _ (fun _ _ _ => 0) s h fun e he s h => by simp [h0 _ (ht q hq e he)]]
    have h1 (e : Mv) : e.ap (fun _ _ => 0) s h = 0 := by unfold Mv.ap; split <;> simp
    simp [h1, GI]
  | succ r ih =>
    rw [rows_spec H hK hA hq, hι, map_add, mul_comm X, coeff_succ_mul_X, coeff_succ_mul_X,
      hsum (r + 1) _ (GI ι A r) s h fun e he s h => ih _ (ht q hq e he) s h]
    rw [coeff_C, ite_eq_right (Nat.succ_ne_zero r), zero_add, GI]

private def u1 : Fr := ([1], [])

private noncomputable def Kd.us (K : Kd) (τ : ℚ⟦X⟧) : List ℚ⟦X⟧ := K.ds.map fun d => (pe τ d)⁻¹

private theorem sem_of (K : Kd) {τ : ℚ⟦X⟧} (hτ : constantCoeff τ = 0)
    (hd : (K.ds.all fun d => d.headD 0 != 0) = true) (hB : K.B.at 0 = (u1, [(u1, 0)]))
    (hx : K.x.v τ (K.us τ) = X) : K.Sem τ (K.us τ) X := by
  refine ⟨?_, ?_, hx⟩
  · rw [Kd.us, List.forall₂_map_right_iff, List.forall₂_same]
    intro d hd'
    refine PowerSeries.mul_inv_cancel _ ?_
    have h1 := List.all_eq_true.mp hd d hd'
    cases d with
    | nil => simp at h1
    | cons a p =>
      simp only [List.headD_cons, bne_iff_ne, ne_eq] at h1
      simpa [pe, hτ] using h1
  · have h1 : u1.v τ (K.us τ) = 1 := by cases K.us τ <;> simp [u1, Fr.v, pe, ue]
    intro n
    induction n with
    | zero => rw [Ub, hB, h1]
    | succ n ih => rw [Ub, hB]; simp [ih, h1]

/-- The equation `τ = X * (1 + p * τ + τ ^ 2)` has a solution without constant term. -/
private theorem exists_root (p : ℚ⟦X⟧) : ∃ τ : ℚ⟦X⟧, constantCoeff τ = 0 ∧
    τ = X * (1 + p * τ + τ ^ 2) := by
  let f (a : ℚ⟦X⟧) : ℚ⟦X⟧ := X * (1 + p * a + a ^ 2)
  have hf (a b : ℚ⟦X⟧) (n : ℕ) (h : X ^ n ∣ a - b) : X ^ (n + 1) ∣ f a - f b := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c * (p + a + b), ?_⟩
    simp only [f]
    linear_combination (X * (p + a + b)) * hc
  let g (n : ℕ) : ℚ⟦X⟧ := f^[n] 0
  have hg (n : ℕ) : g (n + 1) = f (g n) := Function.iterate_succ_apply' f n 0
  have h1 (n : ℕ) : X ^ n ∣ g (n + 1) - g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hf _ _ _ ih
      rwa [← hg, ← hg] at this
  have h2 (n k : ℕ) : X ^ n ∣ g (n + k) - g n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := dvd_add ((pow_dvd_pow X (Nat.le_add_right n k)).trans (h1 (n + k))) ih
      rwa [sub_add_sub_cancel] at this
  let τ : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff n (g (n + 1))
  have h3 (n : ℕ) : X ^ n ∣ τ - g n := by
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    have := X_pow_dvd_iff.mp (h2 (m + 1) k) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at this ⊢
    rw [show m + k + 1 = m + 1 + k by omega, this]
    simp [τ]
  have h4 : τ = f τ := by
    rw [← sub_eq_zero]
    ext n
    have h5 : X ^ (n + 1) ∣ τ - f τ := by
      have h6 := hf _ _ _ (h3 n)
      rw [← hg] at h6
      have := dvd_sub (h3 (n + 1)) h6
      rwa [sub_sub_sub_cancel_right] at this
    simpa using X_pow_dvd_iff.mp h5 n (Nat.lt_succ_self n)
  refine ⟨τ, ?_, h4⟩
  rw [h4]
  simp [f]

/-- The claimed generating function of a machine. -/
private def Kd.rt (K : Kd) (q h : ℕ) : Cm :=
  zH K.ds K.B ((shH K.ds K.B)^[h] (zS K.ds K.B (K.C q)))

/-- The claims for the states of the machine `x` satisfy the equations of its moves. -/
private def Kd.on (K : Kd) (x : Me) (φ : List ℕ) : Bool :=
  decide (0 < x.2.2.2.tb.length) && K.rows (fun _ => 1) (fun q => φ.getD q 0) x.2.2.2.tb

section

variable {K : Kd} {τ : ℚ⟦X⟧} {us : List ℚ⟦X⟧}

private theorem cw_rt (H : K.Sem τ us X) (q h : ℕ) :
    cw τ us K.B (K.rt q h) 0 0 = cw τ us K.B (K.C q) 0 h := by
  have h1 (n : ℕ) (u : Cm) : ∀ s h, cw τ us K.B ((shH K.ds K.B)^[n] u) s h =
      cw τ us K.B u s (n + h) := by
    induction n with
    | zero => intro s h; simp
    | succ n ih =>
      intro s h
      rw [Function.iterate_succ_apply', cw_shH H.ds, ih]
      congr 1; omega
  rw [Kd.rt, cw_zH H.ds H.one, h1, cw_zS H.ds H.one, add_zero]

private theorem coeff_rt (H : K.Sem τ us X) (hK : K.axOk = true) {x : Me} {φ : List ℕ}
    (hx : x.ok = true) (hc : K.on x φ = true) (n : ℕ) :
    coeff 0 (cw τ us K.B (K.rt (φ.getD 0 0) x.2.1) 0 0) = 0 ∧
    coeff (n + 1) (cw τ us K.B (K.rt (φ.getD 0 0) x.2.1) 0 0) =
      (invSeqAvoidCount (patSet x.1 : Set (Fin 3 → ℕ)) (n + 1) : ℚ) := by
  rw [Kd.on, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h1 := coeff_claim H hK hc.2 n 0 hc.1 0 x.2.1
  rw [cw_rt H]
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [← G_eq_GI, ← count_mach hx]
  simp

/-- The claims for two machines give the same generating function. -/
private def Kd.same (K : Kd) (x y : Me) (φ ψ : List ℕ) : Bool :=
  isZ K.ds (K.rt (φ.getD 0 0) x.2.1 ++ ng (K.rt (ψ.getD 0 0) y.2.1))

private theorem claim_eqv (H : K.Sem τ us X) (hK : K.axOk = true) {x y : Me} {φ ψ : List ℕ}
    (hx : x.ok = true) (hy : y.ok = true) (cx : K.on x φ = true) (cy : K.on y ψ = true)
    (h : K.same x y φ ψ = true) : Eqv x.1 y.1 := by
  refine eqv_of_succ fun n => ?_
  have h1 := isZ_spec (B := K.B) H.ds _ h 0 0
  rw [cw_append, cw_ng, ← sub_eq_add_neg, sub_eq_zero] at h1
  have h2 := (coeff_rt H hK hx cx n).2
  rw [h1, (coeff_rt H hK hy cy n).2] at h2
  exact_mod_cast h2.symm

end

/-- An affine function of the run size, summed along the last run. -/
private theorem affine_sum {f : ℕ → ℕ → ℤ} (hf : ∀ s h, f s h = f 0 h + s * (f 1 h - f 0 h))
    (c s h : ℕ) : ∑ j ∈ Finset.range h, f (c + s + j) (h - j) =
      ∑ j ∈ Finset.range h, f (c + j) (h - j) + s * (∑ j ∈ Finset.range h, f (c + 1 + j) (h - j) -
        ∑ j ∈ Finset.range h, f (c + j) (h - j)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf (c + s + j), hf (c + j), hf (c + 1 + j)]
  push_cast
  ring

private def tA : List (List Mv) :=
  [[⟨0, 0, 0, 0, 1, 1⟩, ⟨2, 0, 1, 1, 0, 2⟩], [⟨2, 0, 1, 0, 0, 2⟩],
    [⟨1, 0, 0, 0, 1, 1⟩, ⟨0, 1, 0, 0, 1, 3⟩, ⟨2, 1, 1, 1, 0, 2⟩],
    [⟨1, 0, 0, 0, 1, 1⟩, ⟨2, 1, 1, 0, 0, 2⟩]]

private def tB : List (List Mv) :=
  [[⟨0, 0, 0, 0, 1, 1⟩, ⟨2, 0, 1, 1, 0, 2⟩], [⟨2, 0, 1, 0, 0, 2⟩],
    [⟨1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨2, 1, 1, 1, 0, 2⟩]]

private theorem tA_eq_tB (r : ℕ) : (∀ h, G tA r 0 0 h = G tB r 0 0 h) ∧
    (∀ h, G tA r 1 0 h = G tB r 1 0 h) ∧ (∀ s h, G tA r 2 s h = G tB r 2 s h) ∧
    (∀ s h, G tA r 3 s h = G tA r 1 0 h + s * (G tA r 0 0 h - G tA r 1 0 h)) ∧
    ∀ s h, G tA r 2 s h = G tA r 2 0 h + s * (G tA r 2 1 h - G tA r 2 0 h) := by
  induction r with
  | zero => simp [G]
  | succ r ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    have a0 (h : ℕ) : G tA (r + 1) 0 0 h = G tA r 1 0 (h + 1) +
        ∑ j ∈ Finset.range h, G tA r 2 (1 + j) (h - j) := by
      simp [G, tA, Mv.ap, add_comm 1 h]
    have a1 (h : ℕ) : G tA (r + 1) 1 0 h = ∑ j ∈ Finset.range h, G tA r 2 (0 + j) (h - j) := by
      simp [G, tA, Mv.ap]
    have a2 (s h : ℕ) : G tA (r + 1) 2 s h = s * G tA r 1 0 (h + 1) + (G tA r 3 s (h + 1) +
        ∑ j ∈ Finset.range h, G tA r 2 (1 + s + j) (h - j)) := by
      simp [G, tA, Mv.ap, add_comm 1 h]
    have a3 (s h : ℕ) : G tA (r + 1) 3 s h = s * G tA r 1 0 (h + 1) +
        ∑ j ∈ Finset.range h, G tA r 2 (0 + s + j) (h - j) := by
      simp [G, tA, Mv.ap, add_comm 1 h]
    have b0 (h : ℕ) : G tB (r + 1) 0 0 h = G tB r 1 0 (h + 1) +
        ∑ j ∈ Finset.range h, G tB r 2 (1 + j) (h - j) := by
      simp [G, tB, Mv.ap, add_comm 1 h]
    have b1 (h : ℕ) : G tB (r + 1) 1 0 h = ∑ j ∈ Finset.range h, G tB r 2 (0 + j) (h - j) := by
      simp [G, tB, Mv.ap]
    have b2 (s h : ℕ) : G tB (r + 1) 2 s h = s * G tB r 0 0 (h + 1) + (G tB r 1 0 (h + 1) +
        ∑ j ∈ Finset.range h, G tB r 2 (1 + s + j) (h - j)) := by
      simp [G, tB, Mv.ap, add_comm 1 h]
    refine ⟨fun h => ?_, fun h => ?_, fun s h => ?_, fun s h => ?_, fun s h => ?_⟩
    · rw [a0, b0, h1]; simp only [h2]
    · rw [a1, b1]; simp only [h2]
    · rw [a2, b2, h3, h0, h1]; simp only [h2]; ring
    · rw [a3, a1, a0, affine_sum h4]; ring
    · rw [a2 s, a2 0, a2 1, affine_sum h4 1 s, affine_sum h4 1 1, h3 s, h3 1, h3 0]
      simp only [Nat.cast_zero, Nat.cast_one, add_zero]
      ring

private theorem eqv_6337_6721 {x y : Me} (hx : x.ok = true) (hy : y.ok = true)
    (h1 : x.1 = 6337 ∧ x.2.1 = 1 ∧ x.2.2.2.tb = tA)
    (h2 : y.1 = 6721 ∧ y.2.1 = 1 ∧ y.2.2.2.tb = tB) :
    Eqv 6337 6721 := by
  rw [← h1.1, ← h2.1]
  refine eqv_of_succ fun n => ?_
  rw [count_mach hx, count_mach hy, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
  exact (tA_eq_tB n).1 1

private theorem eqv_of_gf {a b : ℕ} (h : invSeqAvoidGF (patSet a : Set (Fin 3 → ℕ)) =
    invSeqAvoidGF (patSet b : Set (Fin 3 → ℕ))) : Eqv a b := by
  refine eqv_of_succ fun n => ?_
  have h1 := (coeff_invSeqAvoidGF (patSet a : Set (Fin 3 → ℕ)) n).2
  rw [h, (coeff_invSeqAvoidGF _ n).2] at h1
  exact_mod_cast h1.symm

private theorem eqv_1221_1605 : Eqv 1221 1605 := by
  have h1 : patSet 1221 = {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0]} := by
    decide +kernel
  have h2 : patSet 1605 = {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0]} := by
    decide +kernel
  rw [Eqv, h1, h2]
  push_cast
  exact invSeq_wilf_000_010_100_120_101_110

private theorem eqv_6532_6792 : Eqv 6532 6792 := by
  have h1 : patSet 6532 = {![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 1, 0]} := by
    decide +kernel
  have h2 : patSet 6792 = {![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]} := by
    decide +kernel
  refine eqv_of_gf ?_
  rw [h1, h2]
  push_cast
  exact invSeqAvoidGF_010_101_102_201_210_catalan.1

/-- The reductions of `invSeq_reducible_pattern_sets`: the bitmask of a set and the number of the
pattern that avoiding this set excludes. -/
private def rules : List MaskPair :=
  [(2, 7), (2, 8), (2, 11), (8, 7), (8, 9), (16, 8), (16, 10), (32, 11), (32, 12), (3, 6), (9, 6),
    (9, 11), (9, 12), (17, 11), (17, 12), (33, 6), (6, 5), (6, 6), (6, 9), (6, 10), (6, 12),
    (10, 5), (18, 5), (514, 12), (1026, 12), (12, 6), (20, 7), (20, 11), (36, 6), (36, 7), (36, 8),
    (36, 9), (36, 10), (26, 12), (74, 12), (82, 12)]

/-- Avoiding the set `A` excludes the pattern with number `t`. -/
private def Red (A t : ℕ) : Prop := ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, e i ≤ i) →
  (∀ p ∈ (patSet A : Set (Fin 3 → ℕ)), ¬ InvSeqContainsPattern e p) →
    ¬ InvSeqContainsPattern e (pat t)

private theorem red_rules : ∀ e ∈ rules, Red e.1 e.2 := by
  have H := invSeq_reducible_pattern_sets
  have key (A t : ℕ) (Q : Finset (Fin 3 → ℕ)) (hQ : patSet A = Q)
      (h : ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, e i ≤ i) →
        (∀ p ∈ (Q : Set (Fin 3 → ℕ)), ¬ InvSeqContainsPattern e p) →
          ¬ InvSeqContainsPattern e (pat t)) : Red A t := by
    rw [Red, hQ]; exact h
  simp only [rules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at H
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
    r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35⟩ := H
  exact ⟨key _ _ {![0, 0, 1]} (by decide +kernel) (by push_cast; exact r0),
    key _ _ {![0, 0, 1]} (by decide +kernel) (by push_cast; exact r1),
    key _ _ {![0, 0, 1]} (by decide +kernel) (by push_cast; exact r2),
    key _ _ {![0, 1, 1]} (by decide +kernel) (by push_cast; exact r3),
    key _ _ {![0, 1, 1]} (by decide +kernel) (by push_cast; exact r4),
    key _ _ {![0, 1, 2]} (by decide +kernel) (by push_cast; exact r5),
    key _ _ {![0, 1, 2]} (by decide +kernel) (by push_cast; exact r6),
    key _ _ {![0, 2, 1]} (by decide +kernel) (by push_cast; exact r7),
    key _ _ {![0, 2, 1]} (by decide +kernel) (by push_cast; exact r8),
    key _ _ {![0, 0, 0], ![0, 0, 1]} (by decide +kernel) (by push_cast; exact r9),
    key _ _ {![0, 0, 0], ![0, 1, 1]} (by decide +kernel) (by push_cast; exact r10),
    key _ _ {![0, 0, 0], ![0, 1, 1]} (by decide +kernel) (by push_cast; exact r11),
    key _ _ {![0, 0, 0], ![0, 1, 1]} (by decide +kernel) (by push_cast; exact r12),
    key _ _ {![0, 0, 0], ![0, 1, 2]} (by decide +kernel) (by push_cast; exact r13),
    key _ _ {![0, 0, 0], ![0, 1, 2]} (by decide +kernel) (by push_cast; exact r14),
    key _ _ {![0, 0, 0], ![0, 2, 1]} (by decide +kernel) (by push_cast; exact r15),
    key _ _ {![0, 0, 1], ![0, 1, 0]} (by decide +kernel) (by push_cast; exact r16),
    key _ _ {![0, 0, 1], ![0, 1, 0]} (by decide +kernel) (by push_cast; exact r17),
    key _ _ {![0, 0, 1], ![0, 1, 0]} (by decide +kernel) (by push_cast; exact r18),
    key _ _ {![0, 0, 1], ![0, 1, 0]} (by decide +kernel) (by push_cast; exact r19),
    key _ _ {![0, 0, 1], ![0, 1, 0]} (by decide +kernel) (by push_cast; exact r20),
    key _ _ {![0, 0, 1], ![0, 1, 1]} (by decide +kernel) (by push_cast; exact r21),
    key _ _ {![0, 0, 1], ![0, 1, 2]} (by decide +kernel) (by push_cast; exact r22),
    key _ _ {![0, 0, 1], ![1, 1, 0]} (by decide +kernel) (by push_cast; exact r23),
    key _ _ {![0, 0, 1], ![1, 2, 0]} (by decide +kernel) (by push_cast; exact r24),
    key _ _ {![0, 1, 0], ![0, 1, 1]} (by decide +kernel) (by push_cast; exact r25),
    key _ _ {![0, 1, 0], ![0, 1, 2]} (by decide +kernel) (by push_cast; exact r26),
    key _ _ {![0, 1, 0], ![0, 1, 2]} (by decide +kernel) (by push_cast; exact r27),
    key _ _ {![0, 1, 0], ![0, 2, 1]} (by decide +kernel) (by push_cast; exact r28),
    key _ _ {![0, 1, 0], ![0, 2, 1]} (by decide +kernel) (by push_cast; exact r29),
    key _ _ {![0, 1, 0], ![0, 2, 1]} (by decide +kernel) (by push_cast; exact r30),
    key _ _ {![0, 1, 0], ![0, 2, 1]} (by decide +kernel) (by push_cast; exact r31),
    key _ _ {![0, 1, 0], ![0, 2, 1]} (by decide +kernel) (by push_cast; exact r32),
    key _ _ {![0, 0, 1], ![0, 1, 1], ![0, 1, 2]} (by decide +kernel) (by push_cast; exact r33),
    key _ _ {![0, 0, 1], ![0, 1, 1], ![1, 0, 0]} (by decide +kernel) (by push_cast; exact r34),
    key _ _ {![0, 0, 1], ![0, 1, 2], ![1, 0, 0]} (by decide +kernel) (by push_cast; exact r35)⟩

private theorem mem_patSet {m : ℕ} {p : Fin 3 → ℕ} :
    p ∈ patSet m ↔ ∃ i < 13, m.testBit i = true ∧ pat i = p := by
  simp only [patSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]

private theorem count_congr {A B : Set (Fin 3 → ℕ)} (n : ℕ)
    (h : ∀ e : Fin n → ℕ, (∀ i, e i ≤ i) → ((∀ p ∈ A, ¬ InvSeqContainsPattern e p) ↔
      ∀ p ∈ B, ¬ InvSeqContainsPattern e p)) : invSeqAvoidCount A n = invSeqAvoidCount B n := by
  rw [invSeqAvoidCount, invSeqAvoidCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right (h e))

private theorem eqv_rule {A t m : ℕ} (hr : Red A t) (hA : m &&& A = A) : Eqv m (m ||| 2 ^ t) := by
  funext n
  refine count_congr n fun e he => ⟨fun h p hp => ?_, fun h p hp => h p ?_⟩
  · obtain ⟨i, hi, hb, rfl⟩ := mem_patSet.mp (Finset.mem_coe.mp hp)
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
    rcases hb with hb | rfl
    · exact h _ (Finset.mem_coe.mpr (mem_patSet.mpr ⟨i, hi, hb, rfl⟩))
    · refine hr n e he fun p hp => h p ?_
      obtain ⟨j, hj, hb, rfl⟩ := mem_patSet.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (mem_patSet.mpr ⟨j, hj, ?_, rfl⟩)
      rw [← hA, Nat.testBit_and, Bool.and_eq_true] at hb
      exact hb.1
  · obtain ⟨i, hi, hb, rfl⟩ := mem_patSet.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (mem_patSet.mpr ⟨i, hi, by rw [Nat.testBit_or, hb, Bool.true_or], rfl⟩)

/-- Add all patterns that `rules` allows to add. -/
private def clo (m : ℕ) : ℕ :=
  rules.foldl (fun x e => if x &&& e.1 = e.1 then x ||| 2 ^ e.2 else x) m

private theorem eqv_foldl (l : List (ℕ × ℕ)) : (∀ e ∈ l, Red e.1 e.2) → ∀ m,
    Eqv m (l.foldl (fun x e => if x &&& e.1 = e.1 then x ||| 2 ^ e.2 else x) m) := by
  induction l with
  | nil => intro _ m; rfl
  | cons e l ih =>
    intro h m
    have h2 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    rw [List.foldl_cons]
    split_ifs with h1
    · exact (eqv_rule (h e List.mem_cons_self) h1).trans (h2 _)
    · exact h2 _

private theorem eqv_clo (m : ℕ) : Eqv m (clo m) := eqv_foldl rules red_rules m

/-- The number of patterns in the set with bitmask `m`. -/
private def pop (m : ℕ) : ℕ := (List.range 13).countP fun i => m.testBit i

private theorem card_patSet (m : ℕ) : (patSet m).card = pop m := by
  have h : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13, pat i = pat j → i = j := by
    decide +kernel
  rw [patSet, Finset.card_image_of_injOn, pop, List.countP_eq_length_filter]
  · rfl
  · intro i hi j hj
    exact h i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1

private theorem exists_mask (B : Finset (Fin 3 → ℕ)) (hB : B ⊆ (Finset.range 13).image pat) :
    ∃ m < 8192, patSet m = B := by
  have h (I : Finset ℕ) (hI : I ⊆ Finset.range 13) :
      ∃ m < 2 ^ 13, ∀ i, m.testBit i = decide (i ∈ I) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert a I _ ih =>
      obtain ⟨m, hm, h1⟩ := ih fun i hi => hI (Finset.mem_insert_of_mem hi)
      have ha := Finset.mem_range.mp (hI (Finset.mem_insert_self a I))
      refine ⟨m ||| 2 ^ a, Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by omega) ha), fun i => ?_⟩
      rw [Nat.testBit_or, h1, Nat.testBit_two_pow, ← Bool.decide_or]
      simp [Finset.mem_insert, or_comm, eq_comm]
  obtain ⟨m, hm, h1⟩ := h ((Finset.range 13).filter fun i => pat i ∈ B) (Finset.filter_subset _ _)
  refine ⟨m, hm, ?_⟩
  ext p
  rw [mem_patSet]
  constructor
  · rintro ⟨i, _, hb, rfl⟩
    rw [h1, decide_eq_true_eq, Finset.mem_filter] at hb
    exact hb.2
  · intro hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hB hp)
    refine ⟨i, Finset.mem_range.mp hi, ?_, rfl⟩
    rw [h1, decide_eq_true_eq, Finset.mem_filter]
    exact ⟨hi, hp⟩

private theorem sum_rank_gt {β : Type*} [AddCommMonoid β] (A : Finset ℕ) (g : ℕ → β) :
    ∑ i ∈ A, g (A.filter (i < ·)).card = ∑ j ∈ Finset.range A.card, g j := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert x B hB ih =>
    have hx : x ∉ B := fun h => lt_irrefl _ (hB x h)
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Finset.sum_range_succ, ← ih,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.filter_insert, (hB i hi).not_gt]
    · rw [Finset.filter_insert, Finset.filter_true_of_mem hB]
      simp

/-- Sums over the allowed values below, at and above `M`. -/
private theorem sum_split {β : Type*} [AddCommMonoid β] (S : ℕ → Bool) (E : ℕ → β) (M h : ℕ)
    (hS : ∀ v, M < v → v ≤ M + h → S v = true) :
    ∑ i ∈ (Finset.range (M + h + 1)).filter (fun i => S i = true), E i =
      ∑ i ∈ (Finset.range M).filter (fun i => S i = true), E i +
        ((if S M = true then E M else 0) + ∑ j ∈ Finset.range h, E (M + 1 + j)) := by
  rw [show M + h + 1 = M + 1 + h by omega, Finset.sum_filter, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_filter, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [hS (M + 1 + j) (by omega) (by have := Finset.mem_range.mp hj; omega)]

/-- Power series that satisfy the equations of a table give its numbers of continuations. -/
private theorem coeff_G {A : List (List Mv)} {Ψ : ℕ → ℕ → ℕ → ℚ⟦X⟧}
    (hΨ : ∀ q s h, Ψ q s h = 1 + X * ((A.getD q []).map fun e => e.aq (Ψ e.t) s h).sum) (r : ℕ) :
    ∀ q s h, coeff r (Ψ q s h) = (G A r q s h : ℚ) := by
  induction r with
  | zero => intro q s h; rw [hΨ]; simp [G]
  | succ r ih =>
    intro q s h
    rw [hΨ, map_add, coeff_succ_X_mul, coeff_one, ite_eq_right (Nat.succ_ne_zero r), zero_add, G]
    generalize A.getD q [] = l
    induction l with
    | nil => simp
    | cons e l il =>
      rw [List.map_cons, List.sum_cons, map_add, il, List.map_cons, List.sum_cons, Int.cast_add]
      congr 1
      unfold Mv.aq Mv.ap
      split <;> simp [map_sum, ih]

private theorem sum_refl {f g : ℕ → ℚ⟦X⟧} (h0 : g 0 = 0) (hs : ∀ h, g (h + 1) = g h + X * f (h + 1))
    (h : ℕ) : X * ∑ j ∈ Finset.range h, f (h - j) = g h := by
  induction h with
  | zero => simp [h0]
  | succ h ih =>
    rw [Finset.sum_range_succ', mul_add, hs, ← ih]
    simp

section Series

variable {q w : ℚ⟦X⟧}

private theorem exists_qw : ∃ q w : ℚ⟦X⟧, q = 1 + X * q ∧ w = 1 + 2 * X * w := by
  refine ⟨(1 - X)⁻¹, (1 - 2 * X)⁻¹, ?_, ?_⟩
  · have := PowerSeries.mul_inv_cancel (1 - X : ℚ⟦X⟧) (by simp)
    linear_combination this
  · have := PowerSeries.mul_inv_cancel (1 - 2 * X : ℚ⟦X⟧) (by simp)
    linear_combination this

private theorem geo (hq : q = 1 + X * q) (h : ℕ) :
    X * ∑ j ∈ Finset.range h, q ^ (h - j) = q ^ h - 1 := by
  refine sum_refl (f := fun h => q ^ h) (g := fun h => q ^ h - 1) (by simp) (fun h => ?_) h
  linear_combination q ^ h * hq

private def tC : List (List Mv) :=
  [[⟨0, 0, 0, 0, 1, 0⟩, ⟨2, 0, 1, 1, 0, 1⟩], [⟨1, 0, 0, 0, 0, 2⟩, ⟨2, 1, 1, 0, 0, 1⟩], []]

private def tD : List (List Mv) :=
  [[⟨0, 0, 0, 0, 1, 0⟩, ⟨2, 0, 0, 0, 0, 1⟩], [⟨0, 0, 0, 0, 1, 2⟩, ⟨2, 0, 0, 0, 0, 1⟩],
    [⟨2, 0, 0, 0, 0, 2⟩]]

private theorem fix_v (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) :
    (1 - X) * w = 1 + X * q * ((1 - X) * w) := by
  linear_combination hw - (X * w) * hq

/-- The generating functions of the states of `tC`. -/
private noncomputable def fC (q v : ℚ⟦X⟧) (i s h : ℕ) : ℚ⟦X⟧ :=
  match i with
  | 0 => 1 + X * q ^ h * ((1 + (h : ℚ⟦X⟧)) * v + X * q * v ^ 2)
  | 1 => 1 + X * ((s : ℚ⟦X⟧) + (h : ℚ⟦X⟧)) * q ^ h
  | _ => 1

private theorem G_tC (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) (r : ℕ) :
    (G tC r 0 0 1 : ℚ) = coeff r (((1 - X) * w) ^ 2) := by
  have hv := fix_v hq hw
  generalize (1 - X) * w = v at hv ⊢
  rw [← coeff_G (Ψ := fC q v) (fun i s h => ?_)]
  · congr 1
    simp only [fC, Nat.cast_one, pow_one]
    linear_combination (-1 - v - X * q * v) * hv
  · have h1 (c : ℚ⟦X⟧) (s : ℕ) (hc : ∀ j < h, (((s + j : ℕ) : ℚ⟦X⟧) + ((h - j : ℕ) : ℚ⟦X⟧)) = c) :
        X * ∑ j ∈ Finset.range h, (1 + X * (((s + j : ℕ) : ℚ⟦X⟧) + ((h - j : ℕ) : ℚ⟦X⟧)) *
          q ^ (h - j)) = X * (h : ℚ⟦X⟧) + X * c * (q ^ h - 1) := by
      rw [← geo hq h, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      · simp [mul_comm]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hc j (Finset.mem_range.mp hj)]; ring
    rcases i with _ | _ | i
    · have h2 := h1 (1 + h) 1 fun j hj => by
        rw [← Nat.cast_add, show 1 + j + (h - j) = 1 + h by have := hj; omega]; simp
      simp only [tC, List.getD_cons_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Mv.aq, fC, zero_mul, add_zero, one_mul, zero_add]
      rw [mul_add X (_ + _), h2]
      push_cast
      rw [pow_add]
      linear_combination (X * q ^ h * (1 + h) + X ^ 2 * q * q ^ h * v) * hv
    · have h2 := h1 (s + h) s fun j hj => by
        rw [← Nat.cast_add, show s + j + (h - j) = s + h by have := hj; omega]; simp
      simp only [tC, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Mv.aq, fC, add_zero, one_mul, zero_add]
      rw [Finset.sum_const, Finset.card_range, nsmul_one]
      linear_combination -h2
    · rcases i with _ | i <;> simp [tC, fC]

/-- The generating functions of the states of `tD`. -/
private noncomputable def fD (q v : ℚ⟦X⟧) (i _ h : ℕ) : ℚ⟦X⟧ :=
  match i with
  | 0 => q ^ h * v + X ^ 2 * q ^ h * q ^ 2 * ((h : ℚ⟦X⟧) * v + X * q * v ^ 2)
  | 1 => q ^ h * q + (h : ℚ⟦X⟧) * X ^ 2 * q ^ h * q ^ 2
  | 2 => q ^ h
  | _ => 1

private theorem fD_one (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) :
    fD q ((1 - X) * w) 0 0 1 = X * w ^ 2 + q := by
  have a1 : q * ((1 - X) * w) = w := by linear_combination w * hq
  have a2 : 1 + X * w = (1 - X) * w := by linear_combination - hw
  have a3 : q * w = 2 * w - q := by linear_combination 2 * w * hq - q * hw
  generalize (1 - X) * w = v at a1 a2
  simp only [fD, Nat.cast_one, pow_one, one_mul]
  linear_combination (1 + X ^ 2 * q ^ 2 + X ^ 3 * q ^ 2 * (q * v + w) + X ^ 2 * q * w) * a1 +
    X ^ 2 * q ^ 2 * w * a2 + (X ^ 2 * w - X ^ 2) * a3 - (1 + X) * hq + (1 - X * w + X) * hw

private theorem G_tD (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) (r : ℕ) :
    (G tD r 0 0 1 : ℚ) = coeff r (X * w ^ 2 + q) := by
  rw [← fD_one hq hw]
  have hv := fix_v hq hw
  generalize (1 - X) * w = v at hv ⊢
  refine (coeff_G (Ψ := fD q v) (fun i s h => ?_) r 0 0 1).symm
  have h1 : X * ∑ j ∈ Finset.range h, (q ^ (h - j) * q + ((h - j : ℕ) : ℚ⟦X⟧) * X ^ 2 *
      q ^ (h - j) * q ^ 2) =
        q ^ h * q + (h : ℚ⟦X⟧) * X ^ 2 * q ^ h * q ^ 2 - 1 - X * q ^ h * q := by
    refine sum_refl (f := fun h => q ^ h * q + (h : ℚ⟦X⟧) * X ^ 2 * q ^ h * q ^ 2)
      (g := fun h => q ^ h * q + (h : ℚ⟦X⟧) * X ^ 2 * q ^ h * q ^ 2 - 1 - X * q ^ h * q)
      ?_ (fun h => ?_) h
    · simp; linear_combination hq
    · push_cast
      linear_combination (q ^ h * q + (h + 1) * X ^ 2 * q ^ h * q ^ 2 - X * q ^ h * q) * hq
  rcases i with _ | _ | _ | i
  · simp only [tD, List.getD_cons_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Mv.aq, fD, add_zero, zero_add, mul_add X, h1]
    push_cast
    linear_combination (q ^ h + X ^ 2 * q ^ h * q ^ 2 * (h + X * q * v)) * hv - q ^ h * hq
  · simp only [tD, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Mv.aq, fD, add_zero, zero_add, mul_add X, h1]
    ring
  · simp only [tD, List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Mv.aq, fD, add_zero, zero_add, geo hq h]
    ring
  · simp [tD, fD]

private theorem eqv_1928_7112 {x : Me} (hx : x.ok = true)
    (h1 : x.1 = 7112 ∧ x.2.1 = 1 ∧ x.2.2.2.tb = tC) : Eqv 1928 7112 := by
  obtain ⟨q, w, hq, hw⟩ := exists_qw
  refine eqv_of_succ fun n => ?_
  have h2 := count_mach hx n
  rw [h1.1, h1.2.1, h1.2.2] at h2
  have h3 := G_tC hq hw n
  rw [← h2] at h3
  have h4 : invSeqAvoidGF (patSet 1928 : Set (Fin 3 → ℕ)) =
      invSeqAvoidGF ({![0, 1, 1], ![1, 0, 2], ![1, 2, 0]} : Set (Fin 3 → ℕ)) := by
    have h7 : patSet 1288 = {![0, 1, 1], ![1, 0, 2], ![1, 2, 0]} := by decide +kernel
    have h8 := eqv_clo 1288
    rw [show clo 1288 = 1928 by decide +kernel, Eqv, h7] at h8
    push_cast at h8
    ext n
    cases n with
    | zero => rw [(coeff_invSeqAvoidGF _ 0).1, (coeff_invSeqAvoidGF _ 0).1]
    | succ n => rw [(coeff_invSeqAvoidGF _ n).2, (coeff_invSeqAvoidGF _ n).2, h8]
  have h5 := invSeqAvoidGF_011_102_120
  rw [← h4] at h5
  have h6 : invSeqAvoidGF (patSet 1928 : Set (Fin 3 → ℕ)) = X * ((1 - X) * w) ^ 2 := by
    have h7 : (1 - 2 * X) * w = 1 := by linear_combination hw
    calc _ = ((1 - 2 * X) * w) ^ 2 * invSeqAvoidGF (patSet 1928 : Set (Fin 3 → ℕ)) := by
          rw [h7]; ring
      _ = _ := by linear_combination w ^ 2 * h5
  have h8 := (coeff_invSeqAvoidGF (patSet 1928 : Set (Fin 3 → ℕ)) n).2
  rw [h6, coeff_succ_X_mul, ← h3] at h8
  exact_mod_cast h8.symm

end Series

private theorem bd_pair (c : Bool) (x y z : ℕ) :
    bd (bif c then 4801 else 2753) (cp x y) (cp x z) (cp y z) = true ↔ (x = y ∧ z ≤ x) ∨
      (y < x ∧ (z = y ∨ z = x ∨ (c = true ∧ z < y) ∨ (c = false ∧ y < z ∧ z < x))) := by
  cases c <;> rcases lt_trichotomy x y with h1 | h1 | h1 <;>
    rcases lt_trichotomy x z with h2 | h2 | h2 <;>
    rcases lt_trichotomy y z with h3 | h3 | h3 <;> try omega
  all_goals
    first | rw [cp_lt h1] | rw [cp_eq h1] | rw [cp_gt h1]
    first | rw [cp_lt h2] | rw [cp_eq h2] | rw [cp_gt h2]
    first | rw [cp_lt h3] | rw [cp_eq h3] | rw [cp_gt h3]
    first
      | exact iff_of_true (by decide) (by simp; omega)
      | exact iff_of_false (by decide) (by simp; omega)

/-- The numbers of continuations for `ext_pair`: the part that depends on whether the largest value
is allowed, and the contribution of an allowed smaller value. -/
private def bg : ℕ → (Bool → ℕ → ℕ) × (ℕ → ℕ → ℕ)
  | 0 => (fun _ _ => 1, fun _ _ => 0)
  | r + 1 => (fun t h => (if t = true then (bg r).1 false (h + 1) else 0) +
      ∑ j ∈ Finset.range h, ((bg r).1 true (h - j) +
        ((if t = true then (bg r).2 j (h - j) else 0) + ∑ l ∈ Finset.range j, (bg r).2 l (h - j))),
    fun f h => (bg r).1 false (h + 1) + ∑ j ∈ Finset.range f, (bg r).2 j (h + 1) +
      ∑ j ∈ Finset.range h, (bg r).2 (f + j) (h - j))

/-- The number of allowed unused values between `i` and `M`. -/
private def fr (S F : ℕ → Bool) (M i : ℕ) : ℕ :=
  ((Finset.range M).filter fun v => S v = true ∧ F v = true ∧ i < v).card

private theorem fr_new (S F : ℕ → Bool) (M : ℕ) (hS : ∀ v, M < v → S v = true ∧ F v = true)
    (hF : F M = false) (y j : ℕ) : fr S F (M + 1 + j) y = fr S F M y + (M + j - max M y) := by
  induction j with
  | zero =>
    have : (Finset.range (M + 1)).filter (fun v => S v = true ∧ F v = true ∧ y < v) =
        (Finset.range M).filter fun v => S v = true ∧ F v = true ∧ y < v := by
      rw [Finset.range_add_one, Finset.filter_insert]
      simp [hF]
    simp only [fr, add_zero, this]
    omega
  | succ j ih =>
    have h1 := hS (M + 1 + j) (by omega)
    rw [fr, ← add_assoc, Finset.range_add_one, Finset.filter_insert]
    rw [fr] at ih
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      have := h.2.2
      omega
    · rw [ih]
      have : ¬ y < M + 1 + j := fun h' => h ⟨h1.1, h1.2, h'⟩
      omega

/-- In both cases `F` marks the unused values and `M` is the largest value so far. -/
private theorem ext_pair (c : Bool) (r : ℕ) : ∀ (S F : ℕ → Bool) (N : ℕ → ℕ → Bool) (M h : ℕ),
    (∀ v, M < v → S v = true ∧ F v = true) → F M = false →
    (∀ y z, S y = true → S z = true → (N y z = true ↔ y ≤ M ∧ ¬ (M < z ∨
      (c = true ∧ y < z ∧ F z = true) ∨ (c = false ∧ z < y ∧ F y = true)))) →
    ext (bif c then 4801 else 2753) r S N (M + h) = (bg r).1 (S M) h +
      ∑ i ∈ (Finset.range M).filter (fun i => S i = true), (bg r).2 (fr S F M i) h := by
  induction r with
  | zero => intros; simp [ext, bg]
  | succ r ih =>
    intro S F N M h hS hF hN
    set m : ℕ := bif c then 4801 else 2753 with hm
    let E (i : ℕ) : ℕ := ext m r (fun v => S v && !N i v)
      (fun y z => N y z || bd m (cp i y) (cp i z) (cp y z)) (M + h + 1)
    have hE : ext m (r + 1) S N (M + h) = ∑ i ∈ (Finset.range (M + h + 1)).filter
      (fun i => S i = true), E i := rfl
    -- a choice of an old value
    have h1 (i : ℕ) (hi : i ≤ M) (hSi : S i = true) : E i = (bg r).1 false (h + 1) +
        ∑ y ∈ (Finset.range M).filter (fun v => (S v && !N i v) = true),
          (bg r).2 (fr (fun v => S v && !N i v) F M y) (h + 1) := by
      have h2 (v : ℕ) (hv : S v = true) := hN i v hSi hv
      have h3 : (S M && !N i M) = false := by
        by_cases hM : S M = true
        · have := (h2 M hM).mpr ⟨hi, by simp [hF]; omega⟩
          simp [this]
        · simp [hM]
      have h4 := ih (fun v => S v && !N i v) F
        (fun y z => N y z || bd m (cp i y) (cp i z) (cp y z)) M (h + 1) ?_ hF ?_
      · simp only [h3] at h4
        exact h4
      · intro v hv
        obtain ⟨h5, h6⟩ := hS v hv
        refine ⟨?_, h6⟩
        have := h2 v h5
        grind
      · intro y z hy hz
        rw [Bool.and_eq_true] at hy hz
        have h5 := hN y z hy.1 hz.1
        have h6 := h2 y hy.1
        have h7 := h2 z hz.1
        rw [Bool.or_eq_true, bd_pair, h5]
        grind
    -- a new largest value
    have h2 (j : ℕ) (hj : j < h) : E (M + 1 + j) = (bg r).1 true (h - j) +
        (∑ i ∈ (Finset.range M).filter (fun i => S i = true), (bg r).2 (fr S F M i + j) (h - j) +
          ((if S M = true then (bg r).2 j (h - j) else 0) +
            ∑ l ∈ Finset.range j, (bg r).2 l (h - j))) := by
      set i := M + 1 + j with hi
      have h3 : (fun v => S v && !N i v) = S := by
        funext v
        cases hv : S v with
        | false => rfl
        | true =>
          have := hN i v (hS i (by omega)).1 hv
          grind
      have h4 := ih S (fun v => F v && decide (v ≠ i))
        (fun y z => N y z || bd m (cp i y) (cp i z) (cp y z)) i (h - j) ?_ (by simp) ?_
      · simp only [E]
        rw [h3, show M + h + 1 = i + (h - j) by omega, h4, (hS i (by omega)).1]
        have h5 (y : ℕ) : fr S (fun v => F v && decide (v ≠ i)) i y =
            fr S F M y + (M + j - max M y) := by
          rw [← fr_new S F M hS hF, fr, fr]
          congr 1
          refine Finset.filter_congr fun v hv => ?_
          have := Finset.mem_range.mp hv
          simp [show v ≠ i by omega]
        congr 1
        simp only [h5]
        rw [show i = M + j + 1 by omega, sum_split S _ M j fun v hv _ => (hS v hv).1]
        congr 1
        · refine Finset.sum_congr rfl fun y hy => ?_
          have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
          rw [show M + j - max M y = j by omega]
        · have h6 (y : ℕ) (hy : M ≤ y) : fr S F M y = 0 := by
            rw [fr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v hv
            have := Finset.mem_range.mp hv
            omega
          rw [h6 M le_rfl, ← Finset.sum_range_reflect (fun l => (bg r).2 l (h - j))]
          congr 1
          · rw [show 0 + (M + j - max M M) = j by omega]
          · refine Finset.sum_congr rfl fun l hl => ?_
            have := Finset.mem_range.mp hl
            rw [h6 _ (by omega), show 0 + (M + j - max M (M + 1 + l)) = j - 1 - l by omega]
      · intro v hv
        have := hS v (by omega)
        simp [this, show v ≠ i by omega]
      · intro y z hy hz
        have h5 := hN y z hy hz
        have h6 := hS y
        have h7 := hS z
        rw [Bool.or_eq_true, bd_pair, h5]
        grind
    have h3 : (if S M = true then E M else 0) =
        if S M = true then (bg r).1 false (h + 1) else 0 := by
      split_ifs with hM
      · rw [h1 M le_rfl hM, Finset.sum_eq_zero, add_zero]
        intro v hv
        obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hv
        rw [Bool.and_eq_true] at h5
        have h6 := hN M v hM h5.1
        have h7 := Finset.mem_range.mp h4
        grind
      · rfl
    have h4 : ∑ i ∈ (Finset.range M).filter (fun i => S i = true), E i =
        ∑ i ∈ (Finset.range M).filter (fun i => S i = true), ((bg r).1 false (h + 1) +
          ∑ j ∈ Finset.range (fr S F M i), (bg r).2 j (h + 1)) := by
      rcases Bool.eq_false_or_eq_true c with hc | hc
      · refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hi1, hSi⟩ := Finset.mem_filter.mp hi
        rw [h1 i (Finset.mem_range.mp hi1).le hSi, fr, ← sum_rank_gt _ fun j => (bg r).2 j (h + 1)]
        congr 1
        refine Finset.sum_congr ?_ fun y hy => ?_
        · refine Finset.filter_congr fun v hv => ?_
          have h5 := hN i v hSi
          have h6 := Finset.mem_range.mp hv
          grind
        · rw [fr, Finset.filter_filter]
          refine congrArg (fun n => (bg r).2 n (h + 1)) (congrArg Finset.card ?_)
          refine Finset.filter_congr fun v hv => ?_
          have h5 := hN i v hSi
          have h6 := Finset.mem_range.mp hv
          grind
      · rw [Finset.sum_congr rfl fun i hi => h1 i
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le (Finset.mem_filter.mp hi).2,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm' (t' := (Finset.range M).filter fun i => S i = true)
          (s' := fun y => (Finset.range M).filter fun v => S v = true ∧ F v = true ∧ y < v)]
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [fr, ← sum_rank _ fun j => (bg r).2 j (h + 1)]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [fr, Finset.filter_filter]
          refine congrArg (fun n => (bg r).2 n (h + 1)) (congrArg Finset.card ?_)
          refine Finset.filter_congr fun v hv => ?_
          obtain ⟨h7, h8⟩ := Finset.mem_filter.mp hi
          have h5 := hN i v h8.1
          have h6 := Finset.mem_range.mp hv
          have h9 := Finset.mem_range.mp h7
          grind
        · intro i y
          simp only [Finset.mem_filter, Finset.mem_range]
          have h5 := hN i y
          grind
    rw [hE, sum_split S E M h fun v hv _ => (hS v hv).1, h3, h4,
      Finset.sum_congr rfl fun j hj => h2 j (Finset.mem_range.mp hj)]
    simp only [bg, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.range M).filter _)]
    ring

private theorem eqv_2753_4801 : Eqv 2753 4801 := by
  have h1 (c : Bool) (n : ℕ) : ext (bif c then 4801 else 2753) n S0
      (N0 (bif c then 4801 else 2753)) (0 + 1) = (bg n).1 true 1 := by
    rw [ext_pair c n S0 (fun v => decide (0 < v)) _ 0 1 (fun v hv => ⟨rfl, by simpa using hv⟩)
      (by simp) ?_]
    · simp [S0]
    · intro y z _ _
      rw [N0, bd_pair]
      grind
  refine eqv_of_succ fun n => ?_
  rw [count_succ, count_succ]
  exact_mod_cast (h1 false n).trans (h1 true n).symm

private theorem bd_5000 (x y z : ℕ) : bd 5000 (cp x y) (cp x z) (cp y z) = true ↔
    (x < y ∧ y = z) ∨ (y < x ∧ (x ≤ z ∨ z < y)) ∨ (x = y ∧ z < x) := by
  rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy x z with h2 | h2 | h2 <;>
    rcases lt_trichotomy y z with h3 | h3 | h3 <;> try omega
  all_goals
    first | rw [cp_lt h1] | rw [cp_eq h1] | rw [cp_gt h1]
    first | rw [cp_lt h2] | rw [cp_eq h2] | rw [cp_gt h2]
    first | rw [cp_lt h3] | rw [cp_eq h3] | rw [cp_gt h3]
    first
      | exact iff_of_true (by decide) (by omega)
      | exact iff_of_false (by decide) (by omega)

private theorem sum_zero {β : Type*} [AddCommMonoid β] (S : ℕ → Bool) (E : ℕ → β) (n : ℕ) :
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => S i = true), E i =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => S i = true ∧ 0 < i), E i +
        if S 0 = true then E 0 else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ', Finset.sum_range_succ' _ n]
  simp

section Blocks

variable {q w : ℚ⟦X⟧}

private theorem geo_p (n : ℕ) :
    (1 + X : ℚ⟦X⟧) ^ n = 1 + X * ∑ j ∈ Finset.range n, (1 + X : ℚ⟦X⟧) ^ j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih]; ring

private theorem coeff_zero_q (hq : q = 1 + X * q) : constantCoeff q = 1 := by
  rw [hq]; simp

/-- After a descent the allowed values are used in increasing order, except that `0` may repeat. -/
private theorem ext_chain (hq : q = 1 + X * q) (r : ℕ) : ∀ (S : ℕ → Bool) (N : ℕ → ℕ → Bool)
    (k : ℕ), (∀ v, k < v → S v = false) → (∀ y z, S y = true → S z = true →
      (N y z = true ↔ ¬ (y < z ∨ (y = 0 ∧ z = 0)))) →
    (ext 5000 r S N k : ℚ) = coeff r ((if S 0 = true then q else 1) * (1 + X) ^
      ((Finset.range (k + 1)).filter fun v => S v = true ∧ 0 < v).card) := by
  induction r with
  | zero =>
    intro S N k _ _
    rw [ext]
    split_ifs <;> simp [coeff_zero_q hq]
  | succ r ih =>
    intro S N k hS hN
    set T := (Finset.range (k + 1)).filter fun v => S v = true ∧ 0 < v with hT
    have h1 (i : ℕ) (hi : S i = true) :
        (ext 5000 r (fun v => S v && !N i v)
          (fun y z => N y z || bd 5000 (cp i y) (cp i z) (cp y z)) (k + 1) : ℚ) =
        coeff r ((if i = 0 then q else 1) * (1 + X) ^ (T.filter (i < ·)).card) := by
      rw [ih _ _ (k + 1) ?_ ?_]
      · have h2 : (S 0 && !N i 0) = true ↔ i = 0 := by
          rw [Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨h3, h4⟩
            have := hN i 0 hi h3
            grind
          · rintro rfl
            have := hN 0 0 hi hi
            grind
        simp only [h2]
        congr 4
        ext v
        simp only [hT, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true']
        have h3 := hS v
        have h4 := hN i v hi
        grind
      · intro v hv
        simp [hS v (by omega)]
      · intro y z hy hz
        rw [Bool.and_eq_true] at hy hz
        have h2 := hN i y hi hy.1
        have h3 := hN i z hi hz.1
        have h4 := hN y z hy.1 hz.1
        rw [Bool.or_eq_true, bd_5000, h4]
        grind
    rw [ext, Nat.cast_sum, Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_filter.mp hi).2,
      sum_zero, ← hT]
    have h2 : ∑ i ∈ T, coeff r ((if i = 0 then q else 1) * (1 + X) ^ (T.filter (i < ·)).card) =
        coeff r (∑ j ∈ Finset.range T.card, (1 + X : ℚ⟦X⟧) ^ j) := by
      rw [map_sum, ← sum_rank_gt T fun n => coeff r ((1 + X : ℚ⟦X⟧) ^ n)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (by have := (Finset.mem_filter.mp hi).2.2; omega), one_mul]
    have h3 : T.filter (0 < ·) = T := Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_filter.mp hi).2.2
    rw [h2, h3]
    have h4 := geo_p T.card
    rw [show (if (0 : ℕ) = 0 then q else 1) = q from rfl]
    split_ifs with h0
    · rw [← map_add, ← coeff_succ_X_mul]
      have h5 : q * (1 + X) ^ T.card = 1 + X * (∑ j ∈ Finset.range T.card, (1 + X : ℚ⟦X⟧) ^ j +
          q * (1 + X) ^ T.card) := by linear_combination (1 + X) ^ T.card * hq + h4
      rw [h5, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero r), zero_add, ← h5]
    · rw [add_zero, ← coeff_succ_X_mul, one_mul, h4, map_add, coeff_one,
        ite_eq_right (Nat.succ_ne_zero r), zero_add]

private noncomputable def bP (q : ℚ⟦X⟧) (h : ℕ) : ℚ⟦X⟧ :=
  ∑ j ∈ Finset.range h, (1 + X) ^ j * q ^ (h - j)

private noncomputable def bB (q : ℚ⟦X⟧) (h : ℕ) : ℚ⟦X⟧ := (1 + (h : ℚ⟦X⟧)) * q ^ h - bP q h

private noncomputable def bW (q w : ℚ⟦X⟧) (h : ℕ) : ℚ⟦X⟧ :=
  q ^ h * ((1 + (h : ℚ⟦X⟧)) * ((1 - X) * w) + X * q * ((1 - X) * w) ^ 2) - q * bP q h -
    q ^ h * q * w + q ^ h * q * ((1 - X) * w)

private theorem bP_succ (q : ℚ⟦X⟧) (h : ℕ) : bP q (h + 1) = q * bP q h + q * (1 + X) ^ h := by
  rw [bP, Finset.sum_range_succ, bP, Finset.mul_sum, Nat.add_sub_cancel_left, pow_one,
    mul_comm q ((1 + X) ^ h)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show h + 1 - j = h - j + 1 by have := Finset.mem_range.mp hj; omega]
  ring

private theorem bP_eq (hq : q = 1 + X * q) (h : ℕ) : X ^ 2 * bP q h = q ^ h - (1 + X) ^ h := by
  induction h with
  | zero => simp [bP]
  | succ h ih => rw [bP_succ]; linear_combination q * ih - (1 + X) ^ h * (1 + X) * hq

private theorem bB_sum (hq : q = 1 + X * q) (h : ℕ) : X * ∑ j ∈ Finset.range h, (bB q (h - j) +
    X * q ^ (h - j) * ∑ l ∈ Finset.range j, (1 + X) ^ l) = bB q h - 1 := by
  have h1 : X * ∑ j ∈ Finset.range h, bB q (h - j) = bB q h - 1 - X * bP q h + q ^ h - 1 := by
    refine sum_refl (f := bB q) (g := fun h => bB q h - 1 - X * bP q h + q ^ h - 1)
      (by simp [bB, bP]) (fun h => ?_) h
    simp only [bB, bP_succ]
    push_cast
    linear_combination ((2 + h) * q ^ h - (1 + X) * bP q h) * hq - q * bP_eq hq h
  have h2 : ∑ j ∈ Finset.range h, X * q ^ (h - j) * ∑ l ∈ Finset.range j, (1 + X : ℚ⟦X⟧) ^ l =
      bP q h - ∑ j ∈ Finset.range h, q ^ (h - j) := by
    rw [bP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination -q ^ (h - j) * geo_p j
  rw [Finset.sum_add_distrib, mul_add, h1, h2, mul_sub, geo hq]
  ring

private theorem bW_eq (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) (h : ℕ) :
    bW q w h = 1 + X * (bW q w (h + 1) + ∑ j ∈ Finset.range h, (bB q (h - j) +
      X * q ^ (h - j) * (q * (1 + X) ^ j + ∑ l ∈ Finset.range j, (1 + X) ^ l))) := by
  have a3 : q * w = 2 * w - q := by linear_combination 2 * w * hq - q * hw
  have h1 : ∑ j ∈ Finset.range h, (bB q (h - j) +
      X * q ^ (h - j) * (q * (1 + X) ^ j + ∑ l ∈ Finset.range j, (1 + X : ℚ⟦X⟧) ^ l)) =
      ∑ j ∈ Finset.range h, (bB q (h - j) + X * q ^ (h - j) *
        ∑ l ∈ Finset.range j, (1 + X) ^ l) + X * q * bP q h := by
    rw [bP, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_add, mul_add, bB_sum hq, bW, bW, bP_succ, bB]
  push_cast
  linear_combination q ^ h * (1 + h + X * q * ((1 - X) * w)) * fix_v hq hw +
    bP q h * (-1 + X * q + X ^ 2 * q) * hq + X * q ^ 2 * bP_eq hq h +
    q ^ h * X * q * (a3 - w * hq)

private theorem bW_one (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) :
    bW q w 1 = X * w ^ 2 + q := by
  have a1 : q * ((1 - X) * w) = w := by linear_combination w * hq
  have a3 : q * w = 2 * w - q := by linear_combination 2 * w * hq - q * hw
  simp only [bW, bP, Finset.sum_range_one, pow_zero, Nat.sub_zero, pow_one, one_mul, Nat.cast_one]
  linear_combination (2 + X * (q * ((1 - X) * w) + w) + q) * a1 - (1 + q) * a3

/-- The number of allowed values after `i` and before `u i`. -/
private def bl (S : ℕ → Bool) (u : ℕ → ℕ) (M i : ℕ) : ℕ :=
  ((Finset.range M).filter fun v => S v = true ∧ i < v ∧ v < u i).card

private theorem bl_sum (q : ℚ⟦X⟧) {S S' : ℕ → Bool} {u : ℕ → ℕ} {M : ℕ} (j : ℕ) (hM0 : 0 < M)
    (hM : S M = false) (hS : ∀ v, M < v → S v = true) (hu : ∀ y, y < M → u y ≤ M)
    (hS' : ∀ v, v < M + j + 1 → S' v = S v) :
    ∑ i ∈ (Finset.range (M + j + 1)).filter (fun i => S' i = true), (if i = 0 then q else 1) *
      (1 + X) ^ bl S' (fun v => if v < M then u v else M + j + 1) (M + j + 1) i =
    ∑ i ∈ (Finset.range M).filter (fun i => S i = true),
      (if i = 0 then q else 1) * (1 + X) ^ bl S u M i + ∑ l ∈ Finset.range j, (1 + X) ^ l := by
  have h1 (y : ℕ) (hy : y < M) :
      bl S' (fun v => if v < M then u v else M + j + 1) (M + j + 1) y = bl S u M y := by
    rw [bl, bl]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_range]
    have h3 := hS' v
    have h4 := hu y hy
    grind
  have h2 (l : ℕ) (hl : l < j) :
      bl S' (fun v => if v < M then u v else M + j + 1) (M + j + 1) (M + 1 + l) = j - 1 - l := by
    have h3 : ((Finset.range (M + j + 1)).filter fun v => S' v = true ∧ M + 1 + l < v ∧
        v < if M + 1 + l < M then u (M + 1 + l) else M + j + 1) =
          Finset.Ioo (M + 1 + l) (M + j + 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      have h3 := hS v
      have h4 := hS' v
      grind
    rw [bl, h3, Nat.card_Ioo]
    omega
  rw [sum_split S' _ M j (fun v hv hv' => by rw [hS' v (by omega)]; exact hS v hv),
    hS' M (by omega), hM]
  simp only [Bool.false_eq_true, ite_false, zero_add]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun v hv => ?_) fun y hy => ?_
    · rw [hS' v (by have := Finset.mem_range.mp hv; omega)]
    · rw [h1 y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)]
  · rw [← Finset.sum_range_reflect (fun l => (1 + X : ℚ⟦X⟧) ^ l)]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [h2 l (Finset.mem_range.mp hl), ite_eq_right (by omega), one_mul]

private theorem bl_sum_zero (q : ℚ⟦X⟧) {S : ℕ → Bool} (j : ℕ) (hS : ∀ v, v < j + 1 → S v = true) :
    ∑ i ∈ (Finset.range (j + 1)).filter (fun i => S i = true), (if i = 0 then q else 1) *
      (1 + X) ^ bl S (fun _ => j + 1) (j + 1) i =
        q * (1 + X) ^ j + ∑ l ∈ Finset.range j, (1 + X) ^ l := by
  have h1 (i : ℕ) : bl S (fun _ => j + 1) (j + 1) i = j - i := by
    have h3 : ((Finset.range (j + 1)).filter fun v => S v = true ∧ i < v ∧ v < j + 1) =
        Finset.Ioo i (j + 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      have h3 := hS v
      grind
    rw [bl, h3, Nat.card_Ioo]
    omega
  rw [Finset.filter_true_of_mem fun v hv => hS v (Finset.mem_range.mp hv), Finset.sum_range_succ',
    add_comm, ← Finset.sum_range_reflect (fun l => (1 + X : ℚ⟦X⟧) ^ l)]
  congr 1
  · simp [h1]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1, ite_eq_right (by omega), one_mul, show j - (l + 1) = j - 1 - l by omega]

/-- The entries so far have no descent, `M > 0` is the largest one and `u y` is the least used
value above `y`. -/
private theorem ext_blocks (hq : q = 1 + X * q) (r : ℕ) : ∀ (S : ℕ → Bool) (N : ℕ → ℕ → Bool)
    (u : ℕ → ℕ) (M h : ℕ), 0 < M → S M = false → (∀ v, M < v → S v = true) →
    (∀ y, y < M → u y ≤ M) → (∀ y z, y < z → z < u y → u z = u y) →
    (∀ y z, S y = true → S z = true → (N y z = true ↔ (M < y ∧ y = z) ∨
      (y ≤ M ∧ ¬ ((y < z ∧ z < u y) ∨ (y = 0 ∧ z = 0))))) →
    (ext 5000 r S N (M + h) : ℚ) = coeff r (bB q h + X * q ^ h *
      ∑ i ∈ (Finset.range M).filter (fun i => S i = true),
        (if i = 0 then q else 1) * (1 + X) ^ bl S u M i) := by
  induction r with
  | zero =>
    intro S N u M h _ _ _ _ _ _
    simp [ext, bB, bP, coeff_zero_q hq]
  | succ r ih =>
    intro S N u M h hM0 hM hS hu hu' hN
    set Y := ∑ i ∈ (Finset.range M).filter (fun i => S i = true),
      (if i = 0 then q else 1) * (1 + X) ^ bl S u M i with hY
    let E (i : ℕ) : ℕ := ext 5000 r (fun v => S v && !N i v)
      (fun y z => N y z || bd 5000 (cp i y) (cp i z) (cp y z)) (M + h + 1)
    have hE : ext 5000 (r + 1) S N (M + h) = ∑ i ∈ (Finset.range (M + h + 1)).filter
      (fun i => S i = true), E i := rfl
    have h1 (i : ℕ) (hi : i < M) (hSi : S i = true) :
        (E i : ℚ) = coeff r ((if i = 0 then q else 1) * (1 + X) ^ bl S u M i) := by
      have h2 (v : ℕ) (hv : S v = true) := hN i v hSi hv
      have h3 := hu i hi
      simp only [E]
      rw [ext_chain hq r _ _ _ ?_ ?_]
      · have h4 : (S 0 && !N i 0) = true ↔ i = 0 := by
          rw [Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨h3, h4⟩
            have := h2 0 h3
            grind
          · rintro rfl
            have := h2 0 hSi
            grind
        simp only [h4]
        congr 4
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true']
        have h4 := h2 v
        grind
      · intro v hv
        have h4 := h2 v (hS v (by omega))
        have h5 := hS v (by omega)
        grind
      · intro y z hy hz
        rw [Bool.and_eq_true] at hy hz
        have h4 := h2 y hy.1
        have h5 := h2 z hz.1
        have h6 := hN y z hy.1 hz.1
        have h7 := hu' i y
        rw [Bool.or_eq_true, bd_5000, h6]
        grind
    have h2 (j : ℕ) (hj : j < h) : (E (M + 1 + j) : ℚ) = coeff r (bB q (h - j) +
        X * q ^ (h - j) * (Y + ∑ l ∈ Finset.range j, (1 + X) ^ l)) := by
      rw [show M + 1 + j = M + j + 1 by omega]
      have h3 (v : ℕ) (hv : S v = true) := hN (M + j + 1) v (hS _ (by omega)) hv
      have h4 (v : ℕ) (hv : v ≠ M + j + 1) : (S v && !N (M + j + 1) v) = S v := by
        by_cases h5 : S v = true
        · have h6 : N (M + j + 1) v = false := by
            rw [Bool.eq_false_iff, ne_eq, h3 v h5]
            omega
          simp [h5, h6]
        · simp [h5]
      rw [hY, ← bl_sum q j hM0 hM hS hu fun v hv => h4 v (by omega)]
      simp only [E]
      rw [show M + h + 1 = M + j + 1 + (h - j) by omega]
      refine ih _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_ ?_
      · have h5 := h3 (M + j + 1)
        grind
      · intro v hv
        rw [h4 v (by omega)]
        exact hS v (by omega)
      · intro y hy
        have h5 := hu y
        grind
      · intro y z hy hz
        have h5 := hu y
        have h6 := hu' y z hy
        grind
      · intro y z hy hz
        rw [Bool.and_eq_true] at hy hz
        have h5 := h3 y hy.1
        have h6 := h3 z hz.1
        have h7 := hN y z hy.1 hz.1
        have h8 := hu y
        rw [Bool.or_eq_true, bd_5000, h7]
        grind
    rw [hE, sum_split S E M h fun v hv _ => hS v hv, hM, Nat.cast_add, Nat.cast_add, Nat.cast_sum,
      Nat.cast_sum, Finset.sum_congr rfl fun j hj => h2 j (Finset.mem_range.mp hj),
      Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2, ← map_sum, ← map_sum, ← hY]
    simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, zero_add]
    rw [← map_add, ← coeff_succ_X_mul]
    have h3 : bB q h + X * q ^ h * Y = 1 + X * (Y + ∑ j ∈ Finset.range h, (bB q (h - j) +
        X * q ^ (h - j) * (Y + ∑ l ∈ Finset.range j, (1 + X) ^ l))) := by
      have h4 : ∑ j ∈ Finset.range h, (bB q (h - j) + X * q ^ (h - j) *
          (Y + ∑ l ∈ Finset.range j, (1 + X : ℚ⟦X⟧) ^ l)) =
          ∑ j ∈ Finset.range h, (bB q (h - j) + X * q ^ (h - j) *
            ∑ l ∈ Finset.range j, (1 + X) ^ l) + X * Y * ∑ j ∈ Finset.range h, q ^ (h - j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4]
      linear_combination -bB_sum hq h - X * Y * geo hq h
    rw [h3, map_add (coeff (r + 1)), coeff_one, ite_eq_right (Nat.succ_ne_zero r), zero_add]

/-- All entries so far are `0`. -/
private theorem ext_zeros (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) (r : ℕ) :
    ∀ (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (k : ℕ), (∀ v, S v = true) →
      (∀ y z, N y z = true ↔ y = z ∧ 0 < y) → (ext 5000 r S N k : ℚ) = coeff r (bW q w k) := by
  induction r with
  | zero =>
    intro S N k _ _
    have hw0 : constantCoeff w = 1 := by rw [hw]; simp
    simp [ext, bW, bP, coeff_zero_q hq, hw0]
  | succ r ih =>
    intro S N k hS hN
    let E (i : ℕ) : ℕ := ext 5000 r (fun v => S v && !N i v)
      (fun y z => N y z || bd 5000 (cp i y) (cp i z) (cp y z)) (k + 1)
    have hE : ext 5000 (r + 1) S N k = ∑ i ∈ (Finset.range (k + 1)).filter
      (fun i => S i = true), E i := rfl
    have h1 : (E 0 : ℚ) = coeff r (bW q w (k + 1)) := by
      refine ih _ _ _ (fun v => ?_) fun y z => ?_
      · have h2 := hN 0 v
        have h3 := hS v
        grind
      · have h2 := hN y z
        rw [Bool.or_eq_true, bd_5000]
        grind
    have h2 (j : ℕ) (hj : j < k) : (E (0 + 1 + j) : ℚ) = coeff r (bB q (k - j) +
        X * q ^ (k - j) * (q * (1 + X) ^ j + ∑ l ∈ Finset.range j, (1 + X) ^ l)) := by
      rw [show 0 + 1 + j = j + 1 by omega]
      have h4 (v : ℕ) (hv : v ≠ j + 1) : (S v && !N (j + 1) v) = true := by
        have h5 := hN (j + 1) v
        have h6 := hS v
        grind
      rw [← bl_sum_zero q j fun v hv => h4 v (by omega)]
      simp only [E]
      rw [show k + 1 = j + 1 + (k - j) by omega]
      refine ext_blocks hq r _ _ _ _ _ (by omega) ?_ (fun v hv => h4 v (by omega))
        (fun _ _ => le_rfl) (fun _ _ _ _ => rfl) ?_
      · have h5 := hN (j + 1) (j + 1)
        grind
      · intro y z hy hz
        rw [Bool.and_eq_true] at hy hz
        have h5 := hN (j + 1) y
        have h6 := hN (j + 1) z
        have h7 := hN y z
        rw [Bool.or_eq_true, bd_5000]
        grind
    rw [hE, show k + 1 = 0 + k + 1 by omega, sum_split S E 0 k fun v _ _ => hS v, hS 0,
      Finset.range_zero, Finset.filter_empty, Finset.sum_empty, zero_add, ite_eq_left rfl,
      Nat.cast_add, Nat.cast_sum, h1,
      Finset.sum_congr rfl fun j hj => h2 j (Finset.mem_range.mp hj), ← map_sum, ← map_add,
      ← coeff_succ_X_mul, bW_eq hq hw k, map_add (coeff (r + 1)), coeff_one,
      ite_eq_right (Nat.succ_ne_zero r), zero_add]

private theorem count_5000 (hq : q = 1 + X * q) (hw : w = 1 + 2 * X * w) (n : ℕ) :
    (invSeqAvoidCount (patSet 5000 : Set (Fin 3 → ℕ)) (n + 1) : ℚ) = coeff n (X * w ^ 2 + q) := by
  rw [count_succ, ext_zeros hq hw n S0 (N0 5000) 1 (fun _ => rfl) (fun y z => ?_), bW_one hq hw]
  rw [N0, bd_5000]
  omega

end Blocks

/-- Precomputed transition bitmask rows for entry values `i < 9` (`0` through `8`). -/
private def alT : MaskTable :=
  [[2417851639229258349412350, 2417851639229258349411327, 2417851639229258348363775,
      2417851639229257275670527, 2417851639228158837784575, 2417851638103358442569727,
      2417850486307753742565375, 2416671047608540938108927, 1208925819614629174706175],
    [2417851639229258349411841, 2417851639229258349152255, 2417851639229258217291775,
      2417851639229191777419263, 2417851639196273000579071, 2417851623466659653615615,
      2417844721700230708330495, 2415490455987823526805503, 2417851639229258349412351],
    [2413120031324700113894911, 2408388423420141878378495, 2398925207611025408393215,
      2379998775992793541115903, 2342145912757428244447231, 2266440187411498046324735,
      2115029888515242350084095, 1813388729421943762059263, 2417851639229258349412351],
    [1207744073945406663293951, 1207744073945406663294975, 1207744073945406664343551,
      1207744073945407738085375, 1207744073946507249713151, 1207744075072407156555775,
      1207745227993911763402751, 1208925819614629174706175, 2417851639229258349412351],
    [2415483522663145136719871, 2415483522663145136979967, 2415483522663145269100543,
      2415483522663211841093631, 2415483522696197189926911, 2415483538458795885723647,
      2415490455987823526805503, 2417851639229258349412351, 2417851639229258349412351],
    [1217207289754523134328831, 1226670505563639605362687, 1245596937181872546381823,
      1283449800418337354678271, 1359155526890167459643391, 1510566978707927762731007,
      1813388729421943762059263, 2417851639229258349412351, 2417851639229258349412351],
    [2417851639229258349412351, 2417851639229258349412350, 2417851639229258349411326,
      2417851639229258348362750, 2417851639229257274620926, 2417851639228157762993150,
      2417851638102257856150526, 2417850485180753249303550, 2416669893560035838000126],
    [2417851639229258349412351, 2417851639229258349412349, 2417851639229258349410299,
      2417851639229258347311095, 2417851639229256197726191, 2417851639227055022784479,
      2417851636973051882471359, 2417849328873836201836415, 2415485835276979231653631],
    [2417851639229258349412351, 2417851639229258349411843, 2417851639229258349153799,
      2417851639229258219134479, 2417851639229193798827551, 2417851639198411776622143,
      2417851625692019547766399, 2417847018518414054260479, 2417851639229258349412351],
    [2417851639229258349412351, 2417851639229258349411839, 2417851639229258348625919,
      2417851639229257409888255, 2417851639228227557261311, 2417851638138542814658559,
      2417850504322152252047359, 2416680270980577792884735, 1213648186097498819919871],
    [2417851639229258349412351, 2413120031324700113895423, 2403656815515583643647999,
      2384730383897351642152959, 2346877520661917626007551, 2271171795280803055796223,
      2119761478370148850073599, 1818111095904813407272959, 2417851639229258349412351],
    [2417851639229258349412351, 2417851639229258349412351, 2417851639229258349412349,
      2417851639229258349410297, 2417851639229258347309041, 2417851639229256195622881,
      2417851639227052868995009, 2417851636970846402054017, 2417849326615424254478081],
    [2417851639229258349412351, 2417851639229258349412351, 2417851639229258349411839,
      2417851639229258348625407, 2417851639229257409101311, 2417851639228226616950271,
      2417851638137511082196479, 2417850503230404984831487, 2416679134981724428303871]]

private def alp (p i : ℕ) : ℕ := (alT.getD p []).getD i 0

private theorem alT_spec : ((List.range 13).all fun p => (List.range 9).all fun i =>
    (List.range 9).all fun y => (List.range 9).all fun z => (alp p i).testBit (9 * y + z) ==
      !decide (tab.getD (9 * cp i y + 3 * cp i z + cp y z) 13 = p)) = true := by
  decide +kernel

/-- The pairs of values that may both follow `i` when the patterns in `m` are avoided. -/
private def al (m i : ℕ) : ℕ :=
  (List.range 13).foldl (fun a p => if m.testBit p = true then a &&& alp p i else a) (2 ^ 81 - 1)

/-- The numbers of elements of the sets with the bitmasks `0, …, 511`, in hexadecimal digits. -/
private def pT : ℕ := (List.range 512).foldl (fun a x =>
  a + (((List.range 9).filter fun i => x.testBit i).length <<< (4 * x))) 0

private theorem pT_spec : ((List.range 512).all fun x => (List.range 9).all fun k =>
    (pT >>> (4 * (x &&& (2 ^ (k + 1) - 1)))) % 16 ==
      ((List.range (k + 1)).map fun i => bif x.testBit i then 1 else 0).sum) = true := by
  decide +kernel

/-- The number of ways to append `r` entries, for bitmasks `S` of the allowed values and `A` of the
allowed pairs; `L` lists the pairs allowed after each value. -/
private def cb (L : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | 1, S, _, k => (pT >>> (4 * (S &&& (2 ^ (k + 1) - 1)))) % 16
  | r + 2, S, A, k => ((List.range (k + 1)).map fun i => bif S.testBit i then
      cb L (r + 1) (S &&& (A >>> (9 * i))) (A &&& L.getD i 0) (k + 1) else 0).sum

private theorem cb_succ (L : List ℕ) (r S A k : ℕ) (hS : S < 512) (hk : k < 9) :
    cb L (r + 1) S A k = ((List.range (k + 1)).map fun i => bif S.testBit i then
      cb L r (S &&& (A >>> (9 * i))) (A &&& L.getD i 0) (k + 1) else 0).sum := by
  cases r with
  | zero =>
    have h1 := List.all_eq_true.mp pT_spec S (List.mem_range.mpr hS)
    exact beq_iff_eq.mp (List.all_eq_true.mp h1 k (List.mem_range.mpr hk))
  | succ r => rfl

private theorem al_spec (m : ℕ) {i y z : ℕ} (hi : i < 9) (hy : y < 9) (hz : z < 9) :
    (al m i).testBit (9 * y + z) = !bd m (cp i y) (cp i z) (cp y z) := by
  have h0 (p : ℕ) (hp : p < 13) : (alp p i).testBit (9 * y + z) =
      !decide (tab.getD (9 * cp i y + 3 * cp i z + cp y z) 13 = p) := by
    have h1 := List.all_eq_true.mp alT_spec p (List.mem_range.mpr hp)
    have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    have h3 := List.all_eq_true.mp h2 y (List.mem_range.mpr hy)
    exact beq_iff_eq.mp (List.all_eq_true.mp h3 z (List.mem_range.mpr hz))
  have h1 (l : List ℕ) (hl : ∀ p ∈ l, p < 13) : ∀ a : ℕ, (l.foldl (fun a p =>
      if m.testBit p = true then a &&& alp p i else a) a).testBit (9 * y + z) =
      (a.testBit (9 * y + z) && !(decide (tab.getD (9 * cp i y + 3 * cp i z + cp y z) 13 ∈ l) &&
        m.testBit (tab.getD (9 * cp i y + 3 * cp i z + cp y z) 13))) := by
    induction l with
    | nil => intro a; simp
    | cons p l ih =>
      intro a
      rw [List.foldl_cons, ih fun p hp => hl p (List.mem_cons_of_mem _ hp)]
      have h2 := h0 p (hl p List.mem_cons_self)
      generalize tab.getD (9 * cp i y + 3 * cp i z + cp y z) 13 = t at h2 ⊢
      by_cases hm : m.testBit p = true
      · rw [ite_eq_left hm, Nat.testBit_and, h2]
        by_cases ht : t = p
        · subst ht; simp [hm]
        · simp [ht]
      · rw [ite_eq_right hm]
        by_cases ht : t = p
        · subst ht; simp [hm]
        · simp [ht]
  rw [al, h1 _ fun p hp => List.mem_range.mp hp, bd, Nat.testBit_two_pow_sub_one]
  simp [show 9 * y + z < 81 by omega]

private theorem ext_eq_cb (m r : ℕ) : ∀ (S : ℕ → Bool) (N : ℕ → ℕ → Bool) (T A k : ℕ),
    k + r ≤ 9 → T < 512 → (∀ v < 9, S v = T.testBit v) →
    (∀ y < 9, ∀ z < 9, A.testBit (9 * y + z) = !N y z) →
      ext m r S N k = cb ((List.range 9).map (al m)) r T A k := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro S N T A k hk hT hS hN
    rw [ext, cb_succ _ _ _ _ _ hT (by omega), Finset.sum_filter,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi9 : i < 9 := by have := Finset.mem_range.mp hi; omega
    rw [hS i hi9, getD_lt _ _ (by simpa using hi9), List.getElem_map, List.getElem_range]
    rw [Bool.cond_eq_ite]
    refine if_congr Iff.rfl (ih _ _ _ _ _ (by omega) (Nat.and_le_left.trans_lt hT) (fun v hv => ?_)
      fun y hy z hz => ?_) rfl
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, hN i hi9 v hv, hS v hv]
    · rw [Nat.testBit_and, hN y hy z hz, al_spec m hi9 hy hz, Bool.not_or]

/-- Avoidance counts up to length `l + 2` for `l ≤ 7` (as certified by `vec_spec`). -/
private def vec (m l : ℕ) : List ℕ :=
  let L := (List.range 9).map (al m)
  (List.range l).map fun j => cb L (j + 3) (2 ^ 9 - 1) (2 ^ 81 - 1) 0

private theorem vec_spec (m l j : ℕ) (hl : l ≤ 7) (hj : j < l) : (vec m l).getD j 0 =
    invSeqAvoidCount (patSet m : Set (Fin 3 → ℕ)) (j + 3) := by
  rw [vec, getD_lt _ _ (by simpa using hj), List.getElem_map, List.getElem_range, count_eq_ext]
  refine (ext_eq_cb m (j + 3) _ _ _ _ 0 (by omega) (by omega) (fun v hv => ?_)
    fun y hy z hz => ?_).symm
  · rw [Nat.testBit_two_pow_sub_one]; simpa using hv
  · rw [Nat.testBit_two_pow_sub_one]; simp; omega

private def Mt0 : List (Me) :=
  [(1936, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0, 1, 0], 10133100369543232⟩, [(⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨1, 0, 1, 0, 0, 1⟩, [0, 1, 2, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0])]), (⟨[0, 1],
    134217728⟩, [(⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨1, 0, 1, 0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0],
    0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (1944, 1, [0, 0, 0, 1], [(⟨[0, 2], 402653184⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 0])]), (⟨[0, 1], 402653184⟩, [(⟨0, 1, 0, 0, 0, 1⟩, [0, 0, 0, 1]), (⟨1, 0,
    1, 0, 0, 1⟩, [0, 1, 0, 0])])]),
    (2245, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199523176459⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 3⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0,
    1]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (2498, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2], 1073741899⟩,
    [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 1, 0, 0]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])]), (⟨[1, 0], 11⟩, [(⟨1, 0,
    1, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 1, 0])])]),
    (2499, 1, [0, 0, 0, 1], [(⟨[0, 2], 10⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 2, 0,
    2⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, []), (⟨[1, 2], 11⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 1,
    1, 1, 0, 2⟩, [0, 0, 0, 1])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])])]),
    (2629, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285315⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (2693, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285321⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 1, 0, 0, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (2756, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 9007199321849867⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2],
    3⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (2757, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285323⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 3⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0,
    1]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (2760, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 268435459⟩, [(⟨1, 0, 1, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 1,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (2764, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544320⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 268435459⟩, [(⟨1, 0, 1, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 1,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (3205, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019081⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 1, 0, 0, 2]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108865⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 1,
    0, 2]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])])]

private def Mt1 : List (Me) :=
  [(3265, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0, 2⟩,
    [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2], 1125900175278091⟩,
    [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108867⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0,
    0, 2⟩, [0, 0, 1, 2])])]),
    (3268, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583627⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2],
    67108867⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (3269, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    1, 0, 2⟩, [0, 0, 0, 1])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 1])]), (⟨[1, 2], 67108867⟩,
    [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1])])]),
    (3396, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583683⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0],
    67108875⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[1],
    3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0])])]),
    (3408, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0, 1, 0], 1476395018⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]),
    (⟨1, 0, 1, 1, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 1⟩, [0, 1, 0, 2, 0])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])])]),
    (3457, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0,
    2⟩, [0, 1, 2, 3])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 3⟩, [0, 1, 2])]), (⟨[0, 1, 0, 2],
    170005229412114044551754⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0, 0]), (⟨1, 0, 1, 0, 0, 5⟩, [0,
    1, 2, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 6⟩, [0, 1, 0, 0, 0, 2]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2,
    3])]), (⟨[1, 0, 2], 1125900175278153⟩, [(⟨1, 0, 1, 0, 0, 7⟩, [0, 1, 0, 0, 0]), (⟨0, 1, 0, 0, 1,
    8⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2, 3])]), (⟨[], 0⟩, []), (⟨[0, 1, 0],
    36028798226923594⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0]), (⟨1, 0, 1, 0, 0, 5⟩, [0, 1, 2, 0,
    0]), (⟨0, 1, 0, 0, 0, 9⟩, [0, 1, 0, 0, 0])]), (⟨[0, 1, 2], 10133100369543242⟩, [(⟨0, 0, 0, 0,
    0, 4⟩, [0, 0, 0, 0, 0]), (⟨1, 0, 1, 0, 0, 5⟩, [0, 1, 2, 0, 0]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 0,
    1, 2])]), (⟨[1, 0], 268435465⟩, [(⟨1, 0, 1, 0, 0, 7⟩, [0, 1, 0, 0]), (⟨0, 1, 0, 0, 0, 10⟩, [0,
    0, 0, 0])]), (⟨[1, 2], 67108873⟩, [(⟨1, 0, 1, 0, 0, 7⟩, [0, 1, 0, 0]), (⟨2, 0, 1, 0, 0, 3⟩, [0,
    0, 1, 2])]), (⟨[0, 1], 134217738⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0]), (⟨1, 0, 1, 0, 0, 5⟩,
    [0, 1, 2, 0])]), (⟨[1], 1⟩, [(⟨1, 0, 1, 0, 0, 7⟩, [0, 1, 0])])]),
    (3460, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583689⟩, [(⟨1, 0, 1, 1, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 1⟩,
    [(⟨1, 0, 1, 1, 0, 2⟩, [0, 0, 0])])]),
    (3461, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019145⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 1, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0], 268435465⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0,
    1, 0, 0]), (⟨0, 1, 0, 0, 0, 5⟩, [0, 0, 0, 0])]), (⟨[1, 2], 67108873⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0,
    1, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[1], 1⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 1,
    0])])]),
    (3472, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    2, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 1⟩, [(⟨1, 0, 1, 1, 0, 1⟩, [0, 0, 0])])]),
    (3476, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326592⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 1⟩, [(⟨1, 0, 1, 1, 0, 1⟩, [0, 0, 0])])]),
    (3520, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899906842699⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0,
    2]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (3521, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900175278155⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])]),
    (⟨[1, 2], 67108875⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1,
    2])])])]

private def Mt2 : List (Me) :=
  [(3524, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0,
    0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583691⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩,
    [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (3525, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019147⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])]),
    (⟨[1, 2], 67108875⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1,
    2])])]),
    (3536, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 11⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (3540, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326592⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 11⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (3649, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242386947⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (3652, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692483⟩, [(⟨1, 0, 1, 0, 1, 1⟩, [0, 0, 0, 1,
    2]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (3653, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127939⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (3716, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692489⟩, [(⟨1, 0, 1, 0, 1, 1⟩, [0, 1, 0, 0,
    2]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (3717, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127945⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 1, 0, 0, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (3720, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 2])]), (⟨[0, 1, 2], 46161896583200776⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨1, 0, 1, 0, 1, 1⟩, [0, 1, 0, 0, 2]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0, 1])]), (⟨[0, 2],
    335544320⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 0, 1])]), (⟨[1,
    2], 335544323⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 0, 1])])]),
    (3776, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899973951499⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108867⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (3777, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242386955⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108867⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])])]

private def Mt3 : List (Me) :=
  [(3780, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0,
    0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692491⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2],
    67108867⟩, [(⟨1, 0, 1, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (3781, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127947⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108867⟩, [(⟨1, 0, 1, 0, 1, 3⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (3784, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544323⟩, [(⟨1, 0, 1, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (3788, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544320⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544323⟩, [(⟨1, 0, 1, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (3844, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692545⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 1, 0, 2,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0,
    0], 10133099228692553⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 1, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0,
    0, 1]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0, 0])]), (⟨[1, 0], 67108873⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0,
    1, 0, 0]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0])]), (⟨[0, 0], 67108864⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0,
    0, 0, 1]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 5⟩, [0, 0,
    0])])]),
    (3856, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0, 1, 0], 10133100369543176⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    1]), (⟨1, 0, 1, 1, 0, 3⟩, [0, 0, 1, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0])]), (⟨[0, 0],
    67108864⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[1, 0],
    67108873⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 1, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[0],
    0⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0])])]),
    (3968, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 1, 1⟩, [0, 1, 1])]), (⟨[1, 2], 67108873⟩,
    [(⟨1, 0, 1, 0, 0, 2⟩, [0, 1, 0, 0]), (⟨2, 0, 1, 0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[1, 0], 67108873⟩,
    [(⟨1, 0, 1, 0, 0, 2⟩, [0, 1, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0,
    0, 0, 0, 3⟩, [0, 0, 0])])]),
    (3972, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692553⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 1, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0],
    67108873⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 1, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0],
    0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (3973, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128009⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 1, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0], 335544329⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0,
    1, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (3976, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 2])]), (⟨[0, 1, 2], 46161897656942664⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨1, 0, 1, 0, 0, 3⟩, [0, 1, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 4⟩, [0, 0, 0, 0, 1])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[0, 1], 402653192⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]),
    (⟨1, 0, 1, 0, 0, 3⟩, [0, 1, 0, 0])]), (⟨[1, 2], 335544331⟩, [(⟨1, 0, 1, 0, 0, 5⟩, [0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 4⟩, [0, 0, 0, 1])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 5⟩, [0, 0, 0])])]),
    (3984, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 67108873⟩, [(⟨1, 0, 1, 0, 0, 1⟩, [0, 1, 0, 0]), (⟨0, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (3988, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326592⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 67108873⟩, [(⟨1, 0, 1, 0, 0, 1⟩, [0, 1, 0, 0]), (⟨0, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])])]

private def Mt4 : List (Me) :=
  [(3992, 1, [0, 0, 0, 1], [(⟨[0, 2], 402653184⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 0])]), (⟨[0, 1], 402653192⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨1, 0,
    1, 0, 0, 1⟩, [0, 1, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (4032, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 1, 1⟩, [0, 1, 1])]), (⟨[1, 2], 67108875⟩,
    [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[1], 3⟩, [(⟨1, 0,
    1, 0, 0, 2⟩, [0, 0, 0])])]),
    (4033, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242387019⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])])]),
    (4036, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692555⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩,
    [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (4037, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128011⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 3⟩, [0, 0, 0])])]),
    (4040, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544331⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (4044, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544320⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544331⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 2⟩, [0, 0, 0])])]),
    (4056, 1, [0, 0, 0, 1], [(⟨[0, 2], 402653184⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 1⟩, [0, 0, 0])])]),
    (4060, 1, [0, 0, 0, 1], [(⟨[0, 2], 469762048⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 3⟩, [(⟨1, 0, 1, 0, 0, 1⟩, [0, 0, 0])])]),
    (4293, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199523176462⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 6⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0,
    1]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (4677, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285318⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (4804, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 9007199321849870⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2],
    6⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 1, 2])])])]

private def Mt5 : List (Me) :=
  [(4805, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0,
    0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285326⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 6⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0,
    1]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (4808, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 268435462⟩, [(⟨1, 0, 2, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 1,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (4812, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544320⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 268435462⟩, [(⟨1, 0, 2, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 1,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (5253, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019084⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 1, 0, 2]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 1, 2], 10133099765563394⟩, [(⟨0, 1, 0, 0,
    1, 4⟩, [0, 0, 0, 0, 1]), (⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 1, 2]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0,
    1, 2])]), (⟨[1, 2], 67108868⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 1, 2]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0,
    1, 2])])]),
    (5313, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900175278094⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108870⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (5316, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583630⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2],
    67108870⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (5317, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019086⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108870⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (5444, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583686⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0],
    6⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 1, 0])])]),
    (5456, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0, 1, 0], 2080374786⟩, [(⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 0, 0, 1]),
    (⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 1⟩, [0, 1, 0, 2, 0])]), (⟨[1, 0], 15⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, [])]),
    (5505, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0,
    2⟩, [0, 1, 2, 3])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 3⟩, [0, 1, 2])]), (⟨[0, 1, 0, 2],
    170005229412114514313794⟩, [(⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0, 0]), (⟨1, 0, 2, 0, 0, 5⟩, [0,
    0, 0, 1, 0, 0]), (⟨0, 1, 0, 0, 1, 6⟩, [0, 1, 0, 0, 0, 2]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2,
    3])]), (⟨[1, 0, 2], 1125900175278156⟩, [(⟨1, 0, 2, 0, 0, 5⟩, [0, 0, 1, 0, 0]), (⟨0, 1, 0, 0, 1,
    7⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2, 3])]), (⟨[1], 4⟩, [(⟨1, 0, 2, 0, 0, 5⟩,
    [0, 0, 1])]), (⟨[0, 1], 603979778⟩, [(⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0]), (⟨1, 0, 2, 0, 0, 5⟩,
    [0, 0, 0, 1])]), (⟨[0, 1, 2], 10133100839305282⟩, [(⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0]), (⟨1,
    0, 2, 0, 0, 5⟩, [0, 0, 0, 1, 0]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108876⟩,
    [(⟨1, 0, 2, 0, 0, 5⟩, [0, 0, 1, 0]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 1, 2])])]),
    (5508, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583692⟩, [(⟨1, 0, 2, 1, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 4⟩,
    [(⟨1, 0, 2, 1, 0, 2⟩, [0, 0, 0])])]),
    (5509, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019148⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 1, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 1], 603979778⟩, [(⟨0, 1, 0, 0, 0, 5⟩, [0,
    0, 0, 0]), (⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 1])]), (⟨[1, 2], 67108876⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0,
    0, 1, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[1], 4⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0,
    1])])])]

private def Mt6 : List (Me) :=
  [(5568, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899906842702⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0,
    2]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0])])]),
    (5569, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900175278158⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])]),
    (⟨[1, 2], 67108878⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1,
    2])])]),
    (5572, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583694⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩,
    [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0])])]),
    (5573, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019150⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])]),
    (⟨[1, 2], 67108878⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1,
    2])])]),
    (5637, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127940⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 1, 2, 3]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 1, 0, 2], 1378931059159833186926594⟩, [(⟨0,
    1, 0, 0, 1, 2⟩, [0, 0, 0, 0, 1, 2]), (⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 1, 2, 3]), (⟨0, 0, 0, 0, 1,
    1⟩, [0, 0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0, 1, 2])])]),
    (5697, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242386950⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (5700, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692486⟩, [(⟨1, 0, 2, 0, 1, 1⟩, [0, 0, 0, 1,
    2]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (5701, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    1, 0, 2⟩, [0, 0, 0, 1])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 1])]), (⟨[1, 2], 67108870⟩,
    [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1])])]),
    (5768, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 2])]), (⟨[0, 1, 2], 46161897052962816⟩, [(⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 0, 1,
    2]), (⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 0, 1])]), (⟨[1, 2],
    335544326⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1])])]),
    (5824, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899973951502⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108870⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (5825, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242386958⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108870⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (5828, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692494⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2],
    67108870⟩, [(⟨1, 0, 2, 0, 1, 2⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])])]

private def Mt7 : List (Me) :=
  [(5829, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0,
    0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127950⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108870⟩, [(⟨1, 0, 2, 0, 1, 3⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (5832, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544326⟩, [(⟨1, 0, 2, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (5836, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544320⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544326⟩, [(⟨1, 0, 2, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (5889, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0,
    2⟩, [0, 1, 2, 3])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 3⟩, [0, 1, 2])]), (⟨[0, 1, 0, 2],
    170005239545212602155522⟩, [(⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0, 1, 0]), (⟨1, 0, 2, 0, 0, 5⟩, [0,
    0, 0, 1, 2, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2,
    3])]), (⟨[1, 0, 2], 1125900242387012⟩, [(⟨1, 0, 2, 0, 0, 5⟩, [0, 0, 1, 2, 0]), (⟨0, 0, 0, 0, 1,
    1⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2, 3])]), (⟨[1, 0], 335544324⟩, [(⟨1, 0,
    2, 0, 0, 5⟩, [0, 0, 1, 2]), (⟨0, 0, 0, 0, 0, 6⟩, [0, 0, 0, 0])]), (⟨[0, 1, 0],
    46161896784527362⟩, [(⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0, 1]), (⟨1, 0, 2, 0, 0, 5⟩, [0, 0, 0, 1,
    2]), (⟨0, 0, 0, 0, 0, 6⟩, [0, 0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (5892, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692548⟩, [(⟨1, 0, 2, 2, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 4⟩,
    [(⟨1, 0, 2, 1, 0, 2⟩, [0, 0, 0])])]),
    (5893, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128004⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 1, 2, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 1, 0], 46161896784527362⟩, [(⟨0, 1, 0, 0,
    0, 4⟩, [0, 0, 0, 0, 1]), (⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0,
    0, 0])]), (⟨[1, 0], 335544324⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 1, 2]), (⟨0, 0, 0, 0, 0, 5⟩, [0,
    0, 0, 0])]), (⟨[], 0⟩, [])]),
    (5904, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 1, 1, 0])]), (⟨[0, 1], 738197504⟩, [(⟨0, 1, 0, 0, 0, 1⟩, [0, 0, 0, 1]), (⟨1, 0,
    0, 0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (5952, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899973951558⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 1, 0]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0], 67108870⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0,
    0, 1]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (5953, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242387014⟩, [(⟨1, 0, 2, 1, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])])]),
    (5956, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692550⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0],
    67108870⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0],
    0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (5957, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128006⟩, [(⟨1, 0, 2, 1, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])])]),
    (6024, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 2])]), (⟨[0, 1, 2], 46161898126704704⟩, [(⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 4⟩, [0, 0, 0, 0, 1])]), (⟨[0, 1],
    872415232⟩, [(⟨0, 1, 0, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[1],
    6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])]), (⟨[1, 2], 335544334⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 4⟩, [0, 0, 0, 1])])])]

private def Mt8 : List (Me) :=
  [(6040, 1, [0, 0, 0, 1], [(⟨[0, 2], 402653184⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 0])]), (⟨[0, 1], 1006632960⟩, [(⟨0, 1, 0, 0, 0, 1⟩, [0, 0, 0, 1]), (⟨1, 0,
    0, 0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (6080, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 1, 1⟩, [0, 1, 1])]), (⟨[1, 2], 67108878⟩,
    [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[1], 6⟩, [(⟨1, 0,
    2, 0, 0, 2⟩, [0, 0, 0])])]),
    (6081, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242387022⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])])]),
    (6084, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692558⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩,
    [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0])])]),
    (6085, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128014⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 3⟩, [0, 0, 0])])]),
    (6088, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544334⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0])])]),
    (6092, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544320⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544334⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1], 6⟩, [(⟨1, 0, 2, 0, 0, 2⟩, [0, 0, 0])])]),
    (6337, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2], 268435471⟩,
    [(⟨1, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 7⟩, [(⟨1, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 0, 0, 2⟩,
    [0, 0, 1, 2])])]),
    (6368, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 81064793292668938⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])]),
    (6369, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870914⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 1])]), (⟨[0, 0, 2],
    81064793561104394⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 2], 603979778⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0,
    0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])])]),
    (6530, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2], 1073741901⟩,
    [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 3⟩, [0, 0, 1, 0, 0]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0], 13⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0,
    3⟩, [0, 0, 1, 0])])]),
    (6562, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    81064794366410824⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 1, 0,
    0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 0], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 1, 0])])])]

private def Mt9 : List (Me) :=
  [(6592, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 1, 1⟩, [0, 1, 1])]), (⟨[1, 2], 15⟩, [(⟨1, 0,
    0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[], 0⟩, [])]),
    (6593, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2], 268435535⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0, 1]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 2], 15⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2,
    1, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (6594, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2], 1073741903⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 1, 0, 0]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 0], 15⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0,
    1, 0, 0, 0, 4⟩, [0, 0, 1, 0])])]),
    (6595, 1, [0, 0, 0, 1], [(⟨[0, 2], 10⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 0, 2], 1342177359⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0, 0]), (⟨0, 1, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨2, 1, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1],
    7⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (6624, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[0, 2], 536870922⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    0, 0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[], 0⟩, [])]),
    (6626, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    81064794366410826⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 1, 0,
    0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[0, 0], 10⟩, [(⟨0, 0, 0, 0, 0,
    3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 1, 0])])]),
    (6627, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870922⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[0, 0, 2], 81064794634846282⟩, [(⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1,
    2])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (6721, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2], 335544327⟩,
    [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])])]),
    (6724, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 9007199321849863⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (6725, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285319⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (6788, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 9007199321849869⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (6789, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    9007199590285325⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])])]

private def Mt10 : List (Me) :=
  [(6816, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 81064793359777800⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 2, 2⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])]),
    (6824, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306368⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 0⟩, [0, 0, 0, 1])])]),
    (6849, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 2, 0,
    2⟩, [0, 0, 0, 1])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 1])]), (⟨[1, 2], 7⟩, [(⟨1, 0, 0,
    0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 1, 0, 2⟩, [0, 0, 0, 1])])]),
    (6857, 2, [0, 0, 0, 0], [(⟨[2], 2⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1])]), (⟨[1, 2], 268435463⟩,
    [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (6888, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306368⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[0, 2], 805306370⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    0, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (6889, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306370⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 0⟩, [0, 0, 0, 1])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (7040, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2], 67108941⟩,
    [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0, 0]), (⟨2, 1, 1, 1, 0,
    1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7042, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 2, 0,
    2⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 2], 13⟩, [(⟨1, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 1, 0, 2⟩, [0, 0, 0, 1])])]),
    (7074, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    81064794433519688⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (7080, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306368⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[0, 2], 805306376⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    0, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7082, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306376⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 0⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (7106, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2], 1140850767⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨2, 1, 1, 1, 0,
    2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, [])])]

private def Mt11 : List (Me) :=
  [(7107, 1, [0, 0, 0, 1], [(⟨[0, 2], 10⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 2, 0,
    2⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, []), (⟨[1, 2], 15⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 1,
    1, 1, 0, 2⟩, [0, 0, 0, 1])])]),
    (7112, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 268435471⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 1,
    1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7113, 2, [0, 0, 0, 0], [(⟨[2], 2⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1])]), (⟨[1, 2], 268435471⟩,
    [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7117, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544322⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[2], 2⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1])]), (⟨[1, 2], 268435471⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 1, 1, 0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7138, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    81064794433519690⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, [])]),
    (7139, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870922⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[0, 0, 2], 81064794701955146⟩, [(⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1,
    2])])]),
    (7144, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306368⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[0, 2], 805306378⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    0, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7145, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306370⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 2], 805306378⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7146, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306376⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 2], 805306378⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7147, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306378⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 0⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (7236, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583623⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (7264, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693199511554⟩, [(⟨0, 0, 0, 0, 2, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0, 0])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])])]

private def Mt12 : List (Me) :=
  [(7300, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1, 0,
    0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583629⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (7301, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019085⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108869⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (7328, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693199511560⟩, [(⟨0, 0, 0, 0, 2, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0, 0])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])]),
    (7360, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899906842639⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0,
    2]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (7364, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583631⟩, [(⟨1, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[2], 0⟩,
    [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])])]),
    (7365, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019087⟩, [(⟨1, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 2], 67108871⟩, [(⟨1, 0, 0, 0, 1, 1⟩, [0, 0,
    0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (7392, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693199511562⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0, 0])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])]),
    (7393, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870914⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 1])]), (⟨[0, 0, 2],
    82190693467947018⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 1])]), (⟨[0, 2], 603979778⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0,
    0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])])]),
    (7472, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 1]), (⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 1, 0])])]),
    (7488, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899906842695⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0,
    2]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7492, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583687⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7504, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0, 1, 0], 2080374794⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]),
    (⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 1⟩, [0, 1, 0, 2, 0])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[], 0⟩, [])])]

private def Mt13 : List (Me) :=
  [(7520, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693199511618⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0, 0])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0])])]),
    (7536, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 2⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7537, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088642⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[2], 5⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0])]), (⟨[0, 0], 268435458⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0,
    0, 0, 0, 4⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (7552, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899906842701⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0,
    2]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7553, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0,
    2⟩, [0, 1, 2, 3])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 3⟩, [0, 1, 2])]), (⟨[0, 1, 0, 2],
    170005229412114648531530⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0, 0]), (⟨1, 0, 0, 0, 0, 5⟩, [0,
    0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 6⟩, [0, 1, 0, 0, 0, 2]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2,
    3])]), (⟨[1, 0, 2], 1125900175278157⟩, [(⟨1, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1,
    7⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2, 3])]), (⟨[], 0⟩, []), (⟨[0], 2⟩, [(⟨0,
    0, 0, 0, 0, 4⟩, [0, 0, 0])]), (⟨[0, 1, 2], 10133100973523018⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0,
    0, 0]), (⟨1, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 0, 1, 2])]), (⟨[1,
    2], 67108877⟩, [(⟨1, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 3⟩, [0, 0, 1, 2])])]),
    (7554, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2],
    1125900980584525⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 3⟩, [0, 0, 1, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[1, 0], 13⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0]), (⟨0, 1, 0, 0, 0, 3⟩, [0, 0, 1, 0])])]),
    (7556, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583693⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7557, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019149⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0])]),
    (⟨[1, 2], 67108877⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])]),
    (⟨[], 0⟩, [])]),
    (7568, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 13⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7584, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693199511624⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0, 0])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0])])]),
    (7586, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    82190694273253448⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 1, 0,
    0]), (⟨2, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 1])]), (⟨[0, 0], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 1, 0])]), (⟨[0, 2], 603979784⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0,
    0, 0]), (⟨2, 0, 0, 0, 0, 4⟩, [0, 0, 0, 1])])]),
    (7600, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 8⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])])]

private def Mt14 : List (Me) :=
  [(7602, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088648⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0], 8⟩, [(⟨0,
    0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 1, 0])])]),
    (7616, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899906842703⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0,
    2]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, [])]),
    (7617, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900175278159⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 2], 67108879⟩, [(⟨1, 0, 0,
    0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (7618, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2],
    1125900980584527⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 1, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 0], 15⟩, [(⟨1, 0, 0, 0, 0,
    3⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 1, 0])])]),
    (7619, 1, [0, 0, 0, 1], [(⟨[0, 2], 10⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 0, 2], 1125901249019983⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0,
    0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]),
    (⟨[1], 7⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (7620, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099161583695⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 1, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩,
    [])]),
    (7621, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099430019151⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 1, 0, 0, 1, 4⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 2], 67108879⟩, [(⟨1, 0, 0,
    0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2])])]),
    (7632, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 15⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, [])]),
    (7633, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217730⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    1, 0, 2⟩, [0, 0, 1, 0])]), (⟨[2], 1⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 0])]), (⟨[1, 0], 268435471⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []),
    (⟨[1], 7⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (7636, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326592⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 15⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, [])]),
    (7637, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326594⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[2], 1⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 0])]), (⟨[1, 0], 268435471⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 1, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []),
    (⟨[1], 7⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (7648, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693199511626⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 1, 0, 2]), (⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0, 0])]), (⟨[], 0⟩,
    []), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0])])])]

private def Mt15 : List (Me) :=
  [(7649, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870914⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 1])]), (⟨[0, 0, 2],
    82190693467947082⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 5⟩, [0, 0, 0, 0,
    1]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 1])]), (⟨[0, 2], 603979778⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0,
    0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, []), (⟨[0, 2], 603979786⟩, [(⟨0, 0,
    0, 0, 0, 4⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])])]),
    (7650, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    82190694273253450⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 1, 0,
    0]), (⟨2, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0, 1])]), (⟨[], 0⟩, []), (⟨[0, 0], 10⟩, [(⟨0, 0, 0, 0, 0,
    3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 1, 0])]), (⟨[0, 2], 603979784⟩, [(⟨0, 0, 0, 0,
    0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 5⟩, [0, 0, 0, 1])])]),
    (7664, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 10⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, [])]),
    (7665, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088642⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[2], 5⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0])]), (⟨[0, 0], 268435466⟩,
    [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0,
    0, 0, 0, 4⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (7666, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088648⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0], 10⟩, [(⟨0,
    0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, [])]),
    (7667, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088650⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, []), (⟨[0, 0], 268435466⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (7684, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692485⟩, [(⟨1, 0, 0, 0, 1, 2⟩, [0, 0, 0, 1,
    2]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0, 0,
    2], 10133099228692480⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (7685, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127941⟩, [(⟨1, 0, 0, 0, 1, 3⟩, [0, 0, 0, 1, 2]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 0, 2], 10133099497127938⟩, [(⟨0, 0, 0, 0,
    1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0,
    1, 2])])]),
    (7712, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 2, 1⟩, [0, 0, 0, 0])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 1⟩, [0, 0, 0])])]),
    (7748, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692487⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0,
    1]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])])]),
    (7749, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127943⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (7776, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[0, 2], 603979778⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    0, 0, 1, 2⟩, [0, 0, 0, 0])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])])]

private def Mt16 : List (Me) :=
  [(7777, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870914⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 1])]), (⟨[0, 0, 2],
    82190693535055874⟩, [(⟨0, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 1])]), (⟨[0, 2], 603979778⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0,
    0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])])]),
    (7808, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899973951501⟩, [(⟨1, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0,
    0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1, 2])])]),
    (7812, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 67108869⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])])]),
    (7813, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497127949⟩, [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (7840, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693266620424⟩, [(⟨0, 0, 0, 0, 2, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 2, 2⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0, 0])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])]),
    (7848, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306368⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[0, 2], 872415232⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 1]), (⟨2, 0,
    0, 0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (7881, 2, [0, 0, 0, 0], [(⟨[2], 2⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1])]), (⟨[1, 2], 335544327⟩,
    [(⟨1, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1])])]),
    (7885, 1, [0, 0, 0, 1], [(⟨[0, 2], 335544322⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[2], 2⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1])]), (⟨[1, 2], 335544327⟩,
    [(⟨1, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1])])]),
    (7904, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693266620426⟩, [(⟨0, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 2, 2⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0, 0, 0])]), (⟨[2], 4⟩,
    [(⟨2, 0, 0, 0, 1, 2⟩, [0, 0, 0])])]),
    (7912, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306368⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 1, 1⟩, [0, 0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (7913, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306370⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 1, 1⟩, [0, 0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (7936, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899973951557⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1, 0]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0, 0], 67108864⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0,
    0, 1]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])])]

private def Mt17 : List (Me) :=
  [(7937, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩,
    [0, 1, 2, 3])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 3⟩, [0, 1, 2])]), (⟨[0, 1, 0, 2],
    170005239545212736373258⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0, 0]), (⟨1, 0, 0, 0, 0, 5⟩, [0,
    0, 0, 0, 1, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2,
    3])]), (⟨[1, 0, 2], 1125900242387013⟩, [(⟨1, 0, 0, 0, 0, 5⟩, [0, 0, 0, 1, 0]), (⟨0, 0, 0, 0, 1,
    1⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 1, 2, 3])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 6⟩,
    [0, 0, 0])]), (⟨[0, 0], 335544322⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 6⟩,
    [0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (7940, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692549⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0, 0],
    67108864⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0],
    0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (7941, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128005⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0, 0], 335544322⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0,
    0, 0, 0]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0])]),
    (⟨[], 0⟩, [])]),
    (7952, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 2, 0])]), (⟨[0, 1, 0], 10133100973522952⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    1]), (⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0])]), (⟨[0, 0],
    67108864⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0],
    0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (7953, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217730⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 1, 2, 0])]), (⟨[2], 1⟩, [(⟨2, 0, 1, 0, 0, 3⟩, [0, 1, 0])]), (⟨[0, 1, 0],
    46161897992486922⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0]), (⟨1, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0, 0])]), (⟨[1, 0], 335544333⟩, [(⟨1, 0, 0, 0, 0, 4⟩, [0,
    0, 0, 0]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0])]),
    (⟨[], 0⟩, [])]),
    (7968, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693266620480⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1,
    0]), (⟨0, 0, 0, 0, 2, 3⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0, 0])]), (⟨[0, 0],
    67108864⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 1]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[2],
    4⟩, [(⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0])])]),
    (7984, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 67108864⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 1]), (⟨0, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8000, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125899973951559⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 2, 0⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8001, 1, [0, 0, 0, 1], [(⟨[0, 2], 2⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    1125900242387015⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0])]),
    (⟨[], 0⟩, [])]),
    (8004, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692551⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8005, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128007⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0])]),
    (⟨[], 0⟩, [])]),
    (8017, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217730⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 1, 2, 0])]), (⟨[2], 1⟩, [(⟨2, 0, 1, 1, 0, 3⟩, [0, 0, 0])]), (⟨[0, 1, 0],
    46161898260922378⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0]), (⟨1, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0, 0, 0])]), (⟨[1], 7⟩, [(⟨1, 0, 0, 0, 0, 5⟩, [0, 0, 0])]),
    (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0])]), (⟨[], 0⟩, [])])]

private def Mt18 : List (Me) :=
  [(8032, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[0, 0, 2], 82190693266620482⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 2, 3⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0, 0, 0])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 3⟩, [0, 0, 0])])]),
    (8033, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870914⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 4⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 1])]), (⟨[0, 0, 2],
    82190693535055938⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 1])]), (⟨[0, 2], 603979778⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0,
    0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 5⟩, [0, 0, 0])]),
    (⟨[], 0⟩, [])]),
    (8048, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 67108866⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8049, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088642⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[2], 5⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0])]), (⟨[0, 0], 335544322⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0,
    0, 0, 0, 4⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8064, 2, [0, 0, 0, 0], [(⟨[2], 0⟩, [(⟨2, 0, 1, 0, 1, 1⟩, [0, 1, 1])]), (⟨[1, 2], 67108877⟩,
    [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[0], 0⟩, [(⟨0, 0,
    0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8066, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2],
    1125901047693389⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (8068, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108864⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 2])]), (⟨[1, 0, 2], 10133099228692557⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0,
    0]), (⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 0, 1]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1, 2])]), (⟨[0], 0⟩,
    [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8069, 1, [0, 0, 0, 1], [(⟨[0, 2], 67108866⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[2], 0⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 2])]), (⟨[1, 0, 2],
    10133099497128013⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0])]),
    (⟨[], 0⟩, [])]),
    (8080, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    2, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 5⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0,
    0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8084, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326592⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 5⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0,
    0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8085, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326594⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[2], 1⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 1, 0])]), (⟨[1, 0], 335544333⟩,
    [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0,
    0, 0, 0, 4⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8088, 1, [0, 0, 0, 1], [(⟨[0, 2], 402653184⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 1, 0, 0])]), (⟨[0, 1], 1006632968⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨1, 0,
    0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[], 0⟩, [])])]

private def Mt19 : List (Me) :=
  [(8096, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870912⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 1, 1⟩, [0, 0, 1, 1])]), (⟨[0, 2], 603979784⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    0, 0, 1, 3⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[2], 4⟩, [(⟨2,
    0, 0, 0, 1, 3⟩, [0, 0, 0])])]),
    (8098, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    82190694340362312⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 1])]), (⟨[0, 2], 603979784⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0,
    0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 1])])]),
    (8106, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306376⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 2], 872415240⟩,
    [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0,
    0, 0, 0, 3⟩, [0, 0, 0])])]),
    (8112, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088640⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[0, 0], 67108872⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8114, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088648⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0], 67108872⟩,
    [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0])])]),
    (8120, 1, [0, 0, 0, 1], [(⟨[0, 2], 939524096⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (8122, 1, [0, 0, 0, 1], [(⟨[0, 2], 939524104⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (8130, 1, [0, 0, 0, 1], [(⟨[0, 2], 8⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[1, 0, 2],
    1125901047693391⟩, [(⟨1, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])]), (⟨[], 0⟩, [])]),
    (8131, 1, [0, 0, 0, 1], [(⟨[0, 2], 10⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 1, 0,
    2⟩, [0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[1, 0, 2], 1125901316128847⟩, [(⟨1, 0, 0, 0, 0, 1⟩, [0,
    0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0, 1, 2])])]),
    (8136, 1, [0, 0, 0, 1], [(⟨[0, 2], 268435456⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 1])]), (⟨[1, 2], 335544335⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0,
    1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (8137, 2, [0, 0, 0, 0], [(⟨[2], 2⟩, [(⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 1])]), (⟨[1, 2], 335544335⟩,
    [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨2, 0, 1, 0, 0, 1⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (8144, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217728⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 67108879⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0,
    0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])])]

private def Mt20 : List (Me) :=
  [(8145, 1, [0, 0, 0, 1], [(⟨[0, 2], 134217730⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    2, 0, 2⟩, [0, 0, 0, 0])]), (⟨[2], 1⟩, [(⟨2, 0, 1, 1, 0, 2⟩, [0, 0, 0])]), (⟨[1], 7⟩, [(⟨1, 0,
    0, 0, 0, 3⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8148, 1, [0, 0, 0, 1], [(⟨[0, 2], 201326592⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    0, 0, 1⟩, [0, 0, 1, 0])]), (⟨[1, 0], 67108879⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0, 0]), (⟨0, 0, 0,
    0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0])])]),
    (8152, 1, [0, 0, 0, 1], [(⟨[0, 2], 402653184⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 1,
    1, 0, 1⟩, [0, 0, 0, 0])]), (⟨[1], 7⟩, [(⟨1, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8157, 1, [0, 0, 0, 1], [(⟨[0, 2], 469762050⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 1,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[2], 3⟩, [(⟨2, 0, 1, 0, 0, 2⟩, [0, 0, 0])]), (⟨[1], 7⟩, [(⟨1, 0,
    0, 0, 0, 3⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8162, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870920⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0, 2],
    82190694340362314⟩, [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0, 1])]), (⟨[], 0⟩, []), (⟨[0, 2], 603979784⟩, [(⟨0, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 4⟩, [0, 0, 0, 1])])]),
    (8163, 1, [0, 0, 0, 1], [(⟨[0, 2], 536870922⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 2])]), (⟨[], 0⟩, []), (⟨[0, 0, 2], 82190694608797770⟩, [(⟨0, 0, 0, 0, 0,
    1⟩, [0, 0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0,
    1])]), (⟨[0, 2], 603979786⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0,
    0, 1])])]),
    (8164, 2, [0, 0, 0, 0], [(⟨[2], 4⟩, [(⟨2, 0, 0, 0, 1, 0⟩, [0, 0, 0])])]),
    (8166, 1, [0, 0, 0, 1], [(⟨[0, 2], 603979784⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 0⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (8167, 1, [0, 0, 0, 1], [(⟨[0, 2], 603979786⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 0⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, [])]),
    (8169, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306370⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 2], 872415242⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8170, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306376⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 2], 872415242⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨2, 0, 0, 0, 0, 4⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []),
    (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 4⟩, [0, 0, 0])])]),
    (8171, 1, [0, 0, 0, 1], [(⟨[0, 2], 805306378⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 1])]), (⟨[], 0⟩, []), (⟨[0, 2], 872415242⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0]), (⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 3⟩, [0, 0, 0])])])]

private def Mt21 : List (Me) :=
  [(8172, 1, [0, 0, 0, 1], [(⟨[0, 2], 872415232⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (8173, 2, [0, 0, 0, 0], [(⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 0⟩, [0, 0, 0])])]),
    (8174, 1, [0, 0, 0, 1], [(⟨[0, 2], 872415240⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[2], 6⟩, [(⟨2, 0,
    0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8175, 1, [0, 0, 0, 1], [(⟨[0, 2], 872415242⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []), (⟨[2], 6⟩, [(⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0])])]),
    (8178, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088648⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0, 0], 67108874⟩,
    [(⟨0, 0, 0, 0, 0, 3⟩, [0, 0, 0, 0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8179, 1, [0, 0, 0, 1], [(⟨[0, 2], 671088650⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 1, 0])]), (⟨[], 0⟩, []), (⟨[0, 0], 335544330⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0,
    0]), (⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0])])]),
    (8180, 1, [0, 0, 0, 1], [(⟨[0, 2], 738197504⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (8182, 2, [0, 0, 0, 0], [(⟨[2], 5⟩, [(⟨2, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0,
    0, 0, 1⟩, [0, 0, 0])])]),
    (8183, 1, [0, 0, 0, 1], [(⟨[0, 2], 738197514⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])]),
    (8184, 1, [0, 0, 0, 1], [(⟨[0, 2], 939524096⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8186, 1, [0, 0, 0, 1], [(⟨[0, 2], 939524104⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[0], 2⟩, [(⟨0, 0,
    0, 0, 0, 3⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8187, 1, [0, 0, 0, 1], [(⟨[0, 2], 939524106⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, []), (⟨[0], 2⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])])])]

private def Mt22 : List (Me) :=
  [(8188, 1, [0, 0, 0, 1], [(⟨[0, 2], 1006632960⟩, [(⟨0, 0, 0, 0, 1, 0⟩, [0, 0, 0, 1]), (⟨2, 0, 0,
    0, 0, 1⟩, [0, 0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8189, 1, [0, 0, 0, 1], [(⟨[0, 2], 1006632962⟩, [(⟨0, 0, 0, 0, 1, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[2], 7⟩, [(⟨2, 0, 0, 0, 0, 2⟩, [0, 0, 0])]), (⟨[], 0⟩, [])]),
    (8190, 1, [0, 0, 0, 1], [(⟨[0, 2], 1006632968⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0, 0]), (⟨2, 0, 0,
    0, 0, 2⟩, [0, 0, 0, 0])]), (⟨[0], 0⟩, [(⟨0, 0, 0, 0, 0, 1⟩, [0, 0, 0])]), (⟨[], 0⟩, [])])]

/-- The machines of the pattern sets that need one. -/
private def Mt : List (Me) :=
  Mt0 ++ Mt1 ++ Mt2 ++ Mt3 ++ Mt4 ++ Mt5 ++ Mt6 ++ Mt7 ++ Mt8 ++ Mt9 ++ Mt10 ++ Mt11 ++ Mt12 ++
    Mt13 ++ Mt14 ++ Mt15 ++ Mt16 ++
    Mt17 ++ Mt18 ++ Mt19 ++ Mt20 ++ Mt21 ++ Mt22

/-- The machine of the pattern set with bitmask `m`. -/
private def mo (m : ℕ) : Me := (Mt.find? fun x => x.1 == m).getD (m, 0, [], [])

private def has (m : ℕ) : Bool := Mt.any fun x => x.1 == m

private theorem Mt_ok : Mt.all Me.ok = true := by
  decide +kernel

private theorem mo_spec {m : ℕ} (h : has m = true) : (mo m).ok = true ∧ (mo m).1 = m := by
  obtain ⟨x, hx, hm⟩ := List.any_eq_true.mp h
  cases hf : Mt.find? fun x => x.1 == m with
  | none => exact absurd hm (List.find?_eq_none.mp hf x hx)
  | some y =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    rw [mo, hf]
    exact ⟨List.all_eq_true.mp Mt_ok y h2, beq_iff_eq.mp h1⟩

private def Ct0 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(2245, 4293, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (2629, 2693, [0, 1, 2, 0, 1, 2], []),
    (2629, 4677, [0, 1, 2, 0, 1, 2], []),
    (2756, 4804, [0, 1, 2, 0, 1, 2], []),
    (2757, 4805, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (2760, 4808, [0, 1, 0, 1], []),
    (2764, 4812, [0, 1, 0, 1], []),
    (3205, 5253, [0, 1, 2, 3, 0, 1, 2, 2, 3], []),
    (3265, 5313, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (3268, 5316, [0, 1, 2, 0, 1, 2], []),
    (3269, 5701, [0, 1, 2, 0, 1, 2], []),
    (3460, 5508, [0, 1, 2, 0, 1, 2], [])]

private def Ct1 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(3461, 5509, [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5], []),
    (3520, 5568, [0, 1, 2, 0, 1, 2], []),
    (3521, 5569, [0, 1, 2, 3, 4, 0, 1, 2, 3, 4], []),
    (3524, 5572, [0, 1, 2, 0, 1, 2], []),
    (3525, 5573, [0, 1, 2, 3, 4, 0, 1, 2, 3, 4], []),
    (3649, 5697, [0, 1, 2, 0, 1, 2], []),
    (3652, 3716, [0, 1, 0, 1], []),
    (3652, 5700, [0, 1, 0, 1], []),
    (3653, 3717, [0, 1, 2, 0, 1, 2], []),
    (3776, 5824, [0, 1, 2, 0, 1, 2], []),
    (3777, 5825, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (3780, 5828, [0, 1, 2, 0, 1, 2], [])]

private def Ct2 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(3781, 5829, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (3784, 5832, [0, 1, 0, 1], []),
    (3788, 5836, [0, 1, 0, 1], []),
    (3972, 5956, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (3988, 3992, [0, 1, 2, 0, 1, 2], []),
    (4032, 6080, [0, 1, 2, 0, 1, 2], []),
    (4033, 6081, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (4036, 6084, [0, 1, 2, 0, 1, 2], []),
    (4037, 6085, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (4040, 6088, [0, 1, 2, 0, 1, 2], []),
    (4044, 6092, [0, 1, 2, 0, 1, 2], []),
    (5904, 7568, [0, 1, 2, 0, 1, 2], [])]

private def Ct3 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(6040, 7636, [0, 1, 2, 0, 1, 2], []),
    (6724, 6788, [0, 1, 0, 1], []),
    (6725, 6789, [0, 1, 2, 0, 1, 2], []),
    (7082, 8166, [0, 1, 0, 1], []),
    (7147, 8167, [0, 1, 0, 1], []),
    (7236, 7300, [0, 1, 0, 1], []),
    (7264, 7328, [0, 1, 2, 0, 1, 2], []),
    (7393, 7777, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (7488, 7552, [0, 1, 2, 0, 1, 2], []),
    (7492, 7556, [0, 1, 2, 0, 1, 2], []),
    (7520, 7584, [0, 1, 2, 3, 0, 1, 2, 3], []),
    (7536, 7600, [0, 1, 2, 0, 1, 2], [])]

private def Ct4 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(7536, 7984, [0, 1, 2, 0, 1, 2], []),
    (7665, 8049, [0, 1, 2, 3, 4, 0, 1, 2, 3, 4], []),
    (7749, 7813, [0, 1, 2, 0, 1, 2], []),
    (8004, 8068, [0, 1, 2, 0, 1, 2], []),
    (8005, 8069, [0, 1, 2, 3, 4, 0, 1, 2, 3, 4], []),
    (8048, 8112, [0, 1, 2, 0, 1, 2], []),
    (8088, 8148, [0, 1, 2, 3, 0, 1, 3, 2], []),
    (8120, 8180, [0, 1, 0, 1], []),
    (8183, 8187, [0, 1, 2, 0, 1, 2], []),
    (6824, 8164, [0, 1], [[(1, ⟨0, true, 0, 1, 1⟩), (-1, ⟨0, true, 0, 0, 0⟩)]]),
    (8122, 8182, [0, 1, 2, 1], [[(1, ⟨0, true, 0, 2, 1⟩), (-1, ⟨0, true, 0, 0, 0⟩)]]),
    (1944, 3476, [0, 1, 2, 3], [[(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 1, 3, 0⟩)], [(1, ⟨0,
    true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)]])]

private def Ct5 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(7666, 8114, [0, 1, 2, 3, 4, 1, 6], [[(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1,
    ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (1, ⟨0, true, 0, 6,
    0⟩), (-2, ⟨0, true, 0, 1, 0⟩)]]),
    (6368, 6816, [0, 1, 2, 3, 4, 2], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0,
    true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0, true, 0, 2, 1⟩), (-1, ⟨0, true, 0, 2, 0⟩),
    (1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)]]),
    (7264, 7712, [0, 1, 2, 3, 2], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0,
    true, 0, 1, 1⟩), (-1, ⟨0, true, 0, 3, 1⟩), (-1, ⟨0, true, 0, 1, 0⟩), (1, ⟨0, true, 0, 3, 0⟩)],
    [(1, ⟨0, true, 0, 2, 2⟩), (-1, ⟨0, true, 0, 1, 0⟩)]]),
    (7520, 7968, [0, 1, 2, 3, 4, 5, 6, 3, 2], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)],
    [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, true, 0, 3, 1⟩), (1, ⟨0, true, 0,
    6, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)]]),
    (7648, 8032, [0, 1, 2, 3, 4, 5, 6, 3], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)],
    [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, true, 0, 3, 1⟩), (1, ⟨0, true, 0,
    6, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)]]),
    (7648, 8096, [0, 1, 2, 3, 4, 5, 6, 3], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)],
    [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 5, 1⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true,
    0, 5, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (1, ⟨0, true, 0, 6, 0⟩)]]),
    (7649, 8033, [0, 1, 2, 3, 4, 5, 6, 1, 8, 3, 10, 4], [[(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true,
    0, 0, 0⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1,
    ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩), (1, ⟨0, true, 0, 10, 0⟩)]]),
    (3268, 3652, [0, 1, 2, 3, 4], [[(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0, false, 0, 1, 0⟩)], [(1, ⟨0,
    true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 1,
    0⟩)], [(1, ⟨1, false, 0, 2, 0⟩), (-1, ⟨1, false, 0, 1, 0⟩), (1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0,
    true, 0, 1, 0⟩)]]),
    (3269, 3653, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0,
    true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, false, 0, 5, 0⟩), (-1, ⟨0, false, 1, 2,
    0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 1, 2, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0,
    true, 1, 2, 0⟩)]]),
    (3536, 3984, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 0, 4,
    0⟩)], [(1, ⟨1, false, 0, 2, 0⟩), (-1, ⟨1, false, 0, 4, 0⟩), (1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0,
    true, 0, 4, 0⟩)]]),
    (3720, 5768, [0, 1, 2, 3, 4, 5, 3], [[(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1,
    ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 0,
    5, 0⟩)], [(1, ⟨1, false, 0, 3, 0⟩), (-1, ⟨1, false, 0, 5, 0⟩), (1, ⟨0, false, 0, 5, 0⟩), (-1,
    ⟨0, true, 0, 5, 0⟩)]]),
    (7236, 7684, [0, 1, 2, 3, 4], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0,
    false, 0, 1, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨1, true, 0, 4, 0⟩), (-1, ⟨1, true, 0, 3, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0,
    true, 0, 3, 0⟩)]])]

private def Ct6 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(7364, 7748, [0, 1, 2, 3, 4], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0,
    false, 0, 1, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 4,
    0⟩)], [(1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨1, true, 0, 4, 0⟩), (1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0,
    true, 0, 4, 0⟩)]]),
    (7504, 7952, [0, 1, 2, 3, 4, 5, 6, 2], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)],
    [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false,
    0, 5, 0⟩)], [(1, ⟨1, true, 0, 3, 0⟩), (-1, ⟨1, true, 0, 2, 0⟩), (1, ⟨0, false, 0, 5, 0⟩), (-1,
    ⟨0, true, 0, 5, 0⟩)]]),
    (7650, 8098, [0, 1, 2, 3, 4, 5, 6, 1, 8, 5], [[(1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 2,
    0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-2, ⟨0,
    true, 0, 1, 0⟩), (1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (1, ⟨0, true, 0, 1, 0⟩),
    (-1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)]]),
    (3269, 5317, [0, 1, 2, 3, 4, 5, 6], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 1, 6, 0⟩)], [(1,
    ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0,
    6, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 1, 6, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1,
    ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, false, 0, 5, 0⟩), (-1, ⟨0, false, 1, 6, 0⟩)]]),
    (6626, 7074, [0, 1, 2, 3, 4, 5, 1, 7], [[(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)],
    [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (1, ⟨0, true, 0,
    5, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (2, ⟨0,
    true, 0, 5, 0⟩), (-2, ⟨0, true, 0, 7, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)]]),
    (7360, 7808, [0, 1, 2, 3, 4], [[(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩)], [(1, ⟨0,
    true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 0, 1⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨0, true, 0, 2, 1⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨1, true, 0, 4, 0⟩), (-1, ⟨1,
    true, 0, 2, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0, true, 0, 3, 0⟩)]]),
    (3205, 5637, [0, 1, 2, 3, 4, 5, 6, 7], [[(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)],
    [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false,
    0, 6, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1,
    ⟨0, true, 0, 6, 0⟩)], [(1, ⟨1, false, 0, 7, 0⟩), (-1, ⟨1, false, 0, 6, 0⟩), (-1, ⟨0, false, 0,
    3, 0⟩), (1, ⟨0, true, 0, 1, 0⟩)]]),
    (3460, 5892, [0, 1, 2, 3, 4, 2], [[(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0,
    true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 1, 2, 0⟩), (1, ⟨0, true, 1, 2, 0⟩), (-1, ⟨0,
    true, 0, 3, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0, false, 1, 2, 0⟩), (1, ⟨0, true, 1, 2,
    0⟩), (-1, ⟨0, true, 0, 3, 0⟩)]]),
    (3521, 5953, [0, 1, 2, 3, 4, 5, 6, 7, 3], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)],
    [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false,
    0, 7, 0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1,
    ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, false, 0,
    3, 0⟩), (1, ⟨0, true, 0, 3, 0⟩)]]),
    (3525, 5957, [0, 1, 2, 3, 4, 5, 6, 7, 3], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)],
    [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false,
    0, 7, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1,
    ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0, true, 0, 3,
    0⟩), (-1, ⟨0, true, 0, 1, 0⟩)]]),
    (6040, 8084, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0,
    true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 5,
    0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨1,
    true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩),
    (-1, ⟨0, true, 0, 5, 0⟩)]]),
    (7301, 7685, [0, 1, 2, 3, 4, 5, 6, 7], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)],
    [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true,
    0, 6, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩),
    (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨1, true, 0, 7, 0⟩), (-1, ⟨1, true, 0, 6, 0⟩), (-1, ⟨0, false,
    0, 3, 0⟩), (1, ⟨0, true, 0, 1, 0⟩)]])]

private def Ct7 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(7364, 7812, [0, 1, 2, 3, 4], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 0,
    0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨1,
    true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨1, true, 0, 0, 0⟩),
    (-1, ⟨0, true, 0, 0, 0⟩)]]),
    (7365, 7749, [0, 1, 2, 3, 4, 5, 6], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1,
    ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0,
    6, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1,
    ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, false, 0, 3, 0⟩), (-1, ⟨1, true, 0, 6, 0⟩), (1, ⟨1, true, 0, 1,
    0⟩), (-1, ⟨0, true, 0, 1, 0⟩)]]),
    (7488, 7936, [0, 1, 2, 3, 4, 5, 2], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 1⟩)], [(1,
    ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 0,
    1⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨0,
    true, 0, 0, 1⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩),
    (-1, ⟨0, true, 0, 0, 1⟩)]]),
    (7492, 7940, [0, 1, 2, 3, 4, 5, 2], [[(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1,
    ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨0,
    true, 0, 3, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩),
    (-1, ⟨0, true, 0, 3, 0⟩)]]),
    (7557, 7941, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 5], [[(1, ⟨0, false, 0, 8, 0⟩), (-1, ⟨0, false,
    0, 2, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 7, 0⟩), (-1,
    ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 6,
    0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (1, ⟨1, true, 0, 3, 0⟩), (-1, ⟨1,
    true, 0, 9, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)]]),
    (7616, 8000, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 1⟩)], [(1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 0,
    1⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨0,
    true, 0, 0, 1⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩),
    (-1, ⟨0, true, 0, 0, 1⟩)]]),
    (7616, 8064, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 0,
    1⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨0,
    true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨1, true, 0, 2, 0⟩),
    (-1, ⟨0, true, 0, 0, 1⟩)]]),
    (7620, 8004, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0,
    true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (-1, ⟨0,
    true, 0, 3, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩),
    (-1, ⟨0, true, 0, 3, 0⟩)]]),
    (7621, 8005, [0, 1, 2, 3, 4, 5, 6, 7, 8, 3], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 1,
    0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0,
    true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 2,
    0⟩), (-1, ⟨0, false, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨1, true, 0, 8, 0⟩), (-1, ⟨0,
    true, 0, 1, 0⟩), (1, ⟨1, true, 0, 3, 0⟩)]]),
    (7637, 8085, [0, 1, 2, 3, 4, 5, 6, 7, 8, 3], [[(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 0,
    0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0,
    true, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0, 7, 0⟩)], [(1, ⟨0, true, 0, 6,
    0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (1, ⟨1, true, 0, 3, 0⟩), (-1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨1, true, 0, 7, 0⟩)]]),
    (3968, 5952, [0, 1, 2, 3, 4, 5, 2, 3], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)],
    [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true,
    0, 4, 1⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩),
    (-1, ⟨0, false, 0, 2, 0⟩), (1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0, false,
    0, 5, 0⟩), (-1, ⟨0, false, 0, 2, 0⟩), (1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 4, 1⟩)]]),
    (5444, 5892, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0,
    true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 1, 5, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1,
    ⟨0, false, 1, 5, 0⟩), (1, ⟨0, true, 1, 5, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, false, 0, 1,
    0⟩), (-1, ⟨0, false, 1, 5, 0⟩), (1, ⟨0, true, 1, 5, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)]])]

private def Ct8 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(7618, 8066, [0, 1, 2, 3, 4, 5, 1, 7], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)],
    [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0, 7, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true,
    0, 7, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩),
    (-1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, false, 0, 7, 0⟩), (1, ⟨0, true, 0, 7, 0⟩)], [(1, ⟨1, true,
    0, 3, 0⟩), (-1, ⟨1, true, 0, 1, 0⟩), (1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)]]),
    (7392, 7776, [0, 1, 2, 3, 4, 2], [[(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0,
    true, 0, 1, 0⟩), (-2, ⟨0, true, 0, 2, 1⟩), (1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 4, 1⟩),
    (-2, ⟨0, true, 0, 2, 1⟩), (1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 3, 1⟩), (-1, ⟨0, true, 0,
    0, 0⟩), (-1, ⟨0, true, 0, 1, 1⟩), (2, ⟨0, true, 0, 2, 1⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0,
    true, 0, 0, 1⟩), (-1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 1, 1⟩), (2, ⟨0, true, 0, 2, 1⟩),
    (-1, ⟨0, true, 0, 2, 0⟩)]]),
    (7392, 7840, [0, 1, 2, 3, 4, 2], [[(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0,
    true, 0, 1, 0⟩), (-2, ⟨0, true, 0, 2, 1⟩), (1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩),
    (-2, ⟨0, true, 0, 2, 1⟩), (1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, true, 0, 3, 1⟩), (-1, ⟨0, true, 0,
    0, 0⟩), (-1, ⟨0, true, 0, 4, 1⟩), (2, ⟨0, true, 0, 2, 1⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0,
    true, 0, 0, 1⟩), (-1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 4, 1⟩), (2, ⟨0, true, 0, 2, 1⟩),
    (-1, ⟨0, true, 0, 2, 0⟩)]]),
    (3520, 3968, [0, 1, 2, 3, 4, 5, 6], [[(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1,
    ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 0, 1⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0,
    0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0,
    false, 0, 5, 0⟩), (1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 1,
    0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 0, 1⟩)], [(1, ⟨1,
    false, 0, 2, 0⟩), (-1, ⟨1, false, 0, 5, 0⟩), (1, ⟨0, false, 0, 5, 0⟩), (-1, ⟨0, true, 0, 6,
    0⟩)]]),
    (3524, 3972, [0, 1, 2, 3, 4, 5, 6], [[(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1,
    ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 3,
    0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 1,
    0⟩), (-1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨1,
    false, 0, 2, 0⟩), (-1, ⟨1, false, 0, 5, 0⟩), (1, ⟨0, false, 0, 5, 0⟩), (-1, ⟨0, true, 0, 5,
    0⟩)]]),
    (3973, 5957, [0, 1, 2, 3, 4, 5, 6, 7, 8], [[(1, ⟨0, true, 0, 7, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)],
    [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true,
    0, 8, 0⟩)], [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1,
    ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0, true, 0, 3,
    0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0,
    true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨1, false, 0, 3, 0⟩), (-1, ⟨1, false, 0, 8,
    0⟩), (-1, ⟨0, false, 0, 8, 0⟩), (1, ⟨0, true, 0, 8, 0⟩)]]),
    (3408, 3856, [0, 1, 2, 3, 4, 5, 6, 7, 2], [[(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 7, 0⟩)],
    [(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true,
    0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, false, 0, 5, 0⟩), (1,
    ⟨0, false, 0, 3, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩), (-2, ⟨0, false, 0, 7, 0⟩), (2, ⟨0, true, 0, 7,
    0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (1, ⟨0, false, 0, 3, 0⟩), (-1, ⟨0,
    true, 0, 3, 0⟩), (-2, ⟨0, false, 0, 7, 0⟩), (2, ⟨0, true, 0, 7, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)],
    [(1, ⟨1, false, 0, 3, 0⟩), (-1, ⟨1, false, 0, 7, 0⟩), (1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, true,
    0, 7, 0⟩)]]),
    (3976, 6024, [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 4], [[(1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 2,
    0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, false, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0,
    true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0, false, 0, 8,
    0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, false, 0, 1, 0⟩), (1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0,
    false, 0, 5, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (1, ⟨0, true, 0, 1,
    0⟩)], [(1, ⟨0, false, 0, 3, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, false, 0, 1, 0⟩), (1, ⟨0,
    true, 0, 1, 0⟩)], [(1, ⟨1, false, 0, 4, 0⟩), (-1, ⟨1, false, 0, 1, 0⟩), (1, ⟨0, false, 0, 1,
    0⟩), (-1, ⟨0, true, 0, 1, 0⟩)]]),
    (3461, 5893, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [[(1, ⟨0, false, 0, 10, 0⟩), (-1, ⟨0,
    false, 0, 3, 0⟩)], [(1, ⟨0, true, 0, 7, 0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 4,
    0⟩), (-1, ⟨0, true, 0, 1, 0⟩)], [(1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0,
    true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 6,
    0⟩)], [(1, ⟨0, true, 0, 11, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0,
    true, 0, 1, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 8,
    0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩)], [(1, ⟨0,
    false, 0, 2, 0⟩), (-1, ⟨0, false, 0, 3, 0⟩), (1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 6,
    0⟩)], [(1, ⟨1, false, 0, 9, 0⟩), (-1, ⟨1, false, 0, 3, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (1, ⟨0,
    true, 0, 5, 0⟩)]]),
    (7633, 7953, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3], [[(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 0,
    0⟩)], [(1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0,
    true, 0, 6, 0⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, true, 0, 4,
    0⟩), (-1, ⟨0, true, 0, 3, 0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨1, true, 0, 7, 0⟩), (-1, ⟨0,
    true, 0, 7, 0⟩), (1, ⟨1, true, 0, 9, 0⟩)], [(1, ⟨0, false, 0, 8, 0⟩), (-1, ⟨1, true, 0, 7, 0⟩),
    (1, ⟨1, true, 0, 9, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨1, true,
    0, 7, 0⟩), (1, ⟨1, true, 0, 9, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, false, 0, 4, 0⟩), (1,
    ⟨1, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨1, true, 0, 9, 0⟩)], [(1, ⟨1, false, 0, 7,
    0⟩), (-1, ⟨1, false, 0, 2, 0⟩), (-1, ⟨1, true, 0, 7, 0⟩), (1, ⟨1, true, 0, 9, 0⟩)]]),
    (7632, 8080, [0, 1, 2, 3, 4, 5], [[(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0,
    true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 2,
    0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩), (1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0,
    true, 0, 5, 0⟩)], [(1, ⟨0, true, 1, 4, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨1, false, 0, 1,
    0⟩), (-1, ⟨1, false, 0, 4, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩), (1, ⟨0, true, 0, 2, 0⟩)], [(1, ⟨0,
    false, 1, 1, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩), (2, ⟨0, true, 0, 2, 0⟩), (-2, ⟨0, true, 0, 5,
    0⟩)], [(1, ⟨1, true, 0, 4, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨0, false, 0, 4, 0⟩), (-1, ⟨0,
    true, 0, 2, 0⟩)], [(1, ⟨0, false, 1, 4, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩), (1, ⟨0, true, 0, 2,
    0⟩), (-1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨1, true, 0, 2, 0⟩), (-1, ⟨1, true, 0, 5, 0⟩), (1, ⟨0,
    false, 0, 4, 0⟩), (-1, ⟨0, true, 0, 2, 0⟩)]]),
    (3457, 5889, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 9, 5, 4], [[(1, ⟨0, true, 0, 3,
    0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 14, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0,
    true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 12, 0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, false, 0, 9,
    0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 12, 0⟩)], [(1, ⟨0, true, 0, 10, 0⟩), (-1, ⟨0,
    true, 0, 4, 0⟩)], [(1, ⟨0, true, 0, 11, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, false, 0, 6,
    0⟩), (-1, ⟨0, true, 0, 12, 0⟩), (-1, ⟨0, false, 0, 9, 0⟩), (1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0,
    false, 0, 3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, false, 0, 9, 0⟩), (1, ⟨0, true, 0, 9,
    0⟩)], [(1, ⟨0, false, 0, 14, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, false, 0, 9, 0⟩), (1, ⟨0,
    true, 0, 9, 0⟩)], [(1, ⟨0, false, 0, 8, 0⟩), (-1, ⟨0, false, 0, 10, 0⟩), (-1, ⟨0, true, 0, 12,
    0⟩), (1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0, false, 0, 13, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (-1, ⟨0,
    true, 0, 0, 0⟩), (1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, false, 0, 5,
    0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨1, false, 0, 5, 0⟩), (-1, ⟨1,
    false, 0, 9, 0⟩), (-1, ⟨0, false, 0, 10, 0⟩), (1, ⟨0, true, 0, 4, 0⟩)]])]

private def Ct9 : List (ℕ × ℕ × List ℕ × List Cb) :=
  [(7553, 7937, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 5, 13, 4], [[(1, ⟨0, false, 0, 2, 0⟩), (-1,
    ⟨0, false, 0, 10, 0⟩)], [(1, ⟨0, true, 0, 11, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0,
    3, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 7, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1,
    ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 0,
    0⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0,
    true, 0, 13, 0⟩)], [(1, ⟨0, false, 0, 11, 0⟩), (-1, ⟨0, false, 0, 10, 0⟩), (-1, ⟨0, true, 0, 5,
    0⟩), (1, ⟨0, true, 0, 13, 0⟩)], [(1, ⟨0, false, 0, 3, 0⟩), (-1, ⟨0, false, 0, 10, 0⟩), (-1, ⟨0,
    true, 0, 5, 0⟩), (1, ⟨0, true, 0, 13, 0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩),
    (-1, ⟨0, true, 0, 9, 0⟩), (1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0, true, 0, 10, 0⟩), (1, ⟨0, true, 0,
    5, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 13, 0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (1,
    ⟨1, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩), (-1, ⟨1, true, 0, 13, 0⟩)], [(1, ⟨0, false, 0,
    6, 0⟩), (1, ⟨1, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩), (-1, ⟨1,
    true, 0, 13, 0⟩), (1, ⟨0, true, 0, 4, 0⟩)]]),
    (3396, 3844, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4], [[(1, ⟨0, true, 0, 5, 0⟩), (-1, ⟨0, true, 0, 0,
    0⟩)], [(1, ⟨0, true, 0, 4, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)], [(1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0,
    true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩)], [(1, ⟨0, true, 0, 7,
    0⟩), (-1, ⟨0, true, 0, 9, 0⟩)], [(1, ⟨0, true, 0, 2, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)], [(1, ⟨0,
    false, 0, 3, 0⟩), (-1, ⟨0, false, 0, 2, 0⟩), (-1, ⟨0, true, 0, 3, 0⟩), (1, ⟨0, true, 0, 8,
    0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, false, 0, 8, 0⟩), (-1, ⟨0, true, 0, 9, 0⟩), (1, ⟨0,
    true, 0, 8, 0⟩)], [(1, ⟨0, false, 0, 6, 0⟩), (-1, ⟨0, false, 0, 8, 0⟩), (-1, ⟨1, true, 0, 3,
    0⟩), (-1, ⟨1, true, 0, 9, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (2, ⟨1, true, 0, 8, 0⟩), (1, ⟨0, true,
    0, 8, 0⟩)], [(1, ⟨0, false, 0, 1, 0⟩), (-1, ⟨0, false, 0, 8, 0⟩), (-1, ⟨1, true, 0, 3, 0⟩),
    (-1, ⟨1, true, 0, 9, 0⟩), (-1, ⟨0, true, 0, 0, 0⟩), (2, ⟨1, true, 0, 8, 0⟩), (1, ⟨0, true, 0,
    8, 0⟩)], [(1, ⟨1, false, 0, 3, 0⟩), (-1, ⟨1, false, 0, 8, 0⟩), (1, ⟨0, false, 0, 8, 0⟩), (-1,
    ⟨0, true, 0, 8, 0⟩)], [(1, ⟨1, false, 0, 2, 0⟩), (-1, ⟨1, false, 0, 8, 0⟩), (1, ⟨0, false, 0,
    8, 0⟩), (1, ⟨1, true, 0, 3, 0⟩), (-1, ⟨1, true, 0, 8, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)]]),
    (5505, 5889, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [[(1, ⟨0, false, 0, 12, 0⟩),
    (-1, ⟨0, false, 0, 5, 0⟩)], [(1, ⟨0, true, 0, 3, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)], [(1, ⟨0, true,
    0, 14, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨0, true, 0, 0, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)],
    [(1, ⟨0, true, 0, 11, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩)], [(1, ⟨0, true, 0, 9, 0⟩), (-1, ⟨0, true,
    0, 6, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 2, 0⟩), (-1,
    ⟨0, false, 0, 13, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0,
    3, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0,
    true, 0, 1, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, true, 0, 4, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)],
    [(1, ⟨0, false, 0, 10, 0⟩), (-1, ⟨0, false, 0, 13, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩), (1, ⟨0, true,
    0, 5, 0⟩)], [(1, ⟨0, false, 0, 11, 0⟩), (-1, ⟨0, true, 0, 8, 0⟩), (-1, ⟨0, false, 0, 5, 0⟩),
    (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 7, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩), (-1, ⟨0, false,
    0, 4, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨0, false, 0, 6, 0⟩), (-1, ⟨0, true, 0, 6, 0⟩), (-1,
    ⟨0, false, 0, 5, 0⟩), (1, ⟨0, true, 0, 5, 0⟩)], [(1, ⟨1, true, 0, 9, 0⟩), (-1, ⟨1, true, 0, 6,
    0⟩), (-1, ⟨1, true, 0, 4, 0⟩), (1, ⟨1, true, 0, 5, 0⟩)], [(1, ⟨1, true, 0, 1, 0⟩), (-1, ⟨1,
    true, 0, 6, 0⟩), (-1, ⟨1, true, 0, 4, 0⟩), (1, ⟨1, true, 0, 5, 0⟩)], [(1, ⟨1, false, 0, 13,
    0⟩), (-1, ⟨1, false, 0, 5, 0⟩), (-1, ⟨0, false, 0, 4, 0⟩), (1, ⟨0, true, 0, 4, 0⟩)], [(1, ⟨1,
    false, 0, 7, 0⟩), (-1, ⟨1, true, 0, 6, 0⟩), (-1, ⟨1, false, 0, 4, 0⟩), (1, ⟨1, true, 0, 5,
    0⟩)], [(1, ⟨1, true, 0, 7, 0⟩), (-1, ⟨1, true, 0, 6, 0⟩), (-1, ⟨1, true, 0, 4, 0⟩), (1, ⟨1,
    true, 0, 5, 0⟩)], [(1, ⟨1, false, 0, 6, 0⟩), (-1, ⟨1, true, 0, 6, 0⟩), (-1, ⟨1, false, 0, 5,
    0⟩), (1, ⟨1, true, 0, 5, 0⟩)]])]

/-- Pairs of pattern sets with certificates that their counts agree. -/
private def Ct : List (ℕ × ℕ × List ℕ × List Cb) :=
  Ct0 ++ Ct1 ++ Ct2 ++ Ct3 ++ Ct4 ++ Ct5 ++ Ct6 ++ Ct7 ++ Ct8 ++ Ct9

private def KRc0 : List Cm :=
  [[(([0, 0, -1], [1]), 0, 0), (([0, 1, 0, -1], [0, 0, 1]), 0, 1)],
    [(([0, 1, 1], [1]), 1, 0)],
    [(([0, 0, -1], [1]), 0, 0), (([0, 1, 1], [1]), 1, 0)],
    [(([0, 1], [1]), 0, 0)],
    [(([0, 1, -1], [0, 0, 1]), 0, 1)],
    [(([0, 1], [1]), 1, 0)],
    [(([0, 1], [1, 0, 0, 1]), 0, 0), (([0, 1, 1], [1, 0, 0, 1]), 0, 2)],
    [(([0, 1], [1, 0, 0, 1]), 3, 0), (([0, 1, 1], [1, 0, 0, 1]), 3, 2)],
    [(([0, 1], []), 3, 0)],
    [(([0, 1], [1]), 3, 0)],
    [(([0, 1, 1], [0, 0, 0, 1]), 0, 0), (([0, 1, 2, 1], [0, 0, 0, 1]), 0, 2)],
    [(([0, 1], []), 0, 0)],
    [(([0, 1], [0, 0, 0, 1]), 3, 0), (([0, 1, 1], [0, 0, 0, 1]), 3, 2)],
    [(([0, 0, -1], [2]), 0, 0), (([0, 1], [0, 0, 1]), 0, 1)],
    [(([0, 1], []), 1, 0)],
    [(([0, 0, -1], [2]), 0, 0), (([0, 1], [1, 1]), 0, 3)],
    [(([0, 1, -2], [2]), 0, 0), (([-1], [1]), 0, 3), (([1, -1], [0, 0, 1]), 0, 1)],
    [(([-1], []), 0, 3), (([1], []), 0, 1), (([0, 1], [1]), 3, 0)],
    [(([0, 1], [1]), 3, 0)],
    [(([-1], []), 0, 3), (([1], []), 0, 1), (([0, 1], []), 3, 0)],
    [(([0, 0, -1], [2]), 0, 0), (([0, 1], [1, 1]), 0, 3)],
    [(([0, 0, -1], [1]), 0, 0), (([0, 1, 1], [0, 1]), 0, 3)],
    [(([0, 1], [0, 1]), 0, 3)],
    [(([0, 1, -4, 7, -5, 2], [5]), 0, 0), (([0, 0, 1, -1, 1], [4]), 0, 4), (([0, 0, 0, 1], [3]), 0,
    5)]]

private def KRc1 : List Cm :=
  [[(([0, 1], [2]), 0, 0), (([0, 0, 1], [2]), 4, 0)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [1]), 4, 0)],
    [(([0, 1], [2]), 0, 0), (([0, 0, -1], [2]), 0, 1), (([0, 0, 1], [3]), 0, 6)],
    [(([0, 1], [2]), 0, 0), (([0, 0, -1], [2]), 0, 1), (([0, 0, 1], [3]), 0, 6), (([0, 0, 1], [2]),
    4, 1)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2]), 4, 0)],
    [(([0, 0, -1], [2]), 0, 0), (([0, 1], [2]), 0, 1)],
    [(([0, 1], [2]), 0, 1)],
    [(([0, 1], [2]), 0, 0)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2]), 0, 6)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2]), 0, 6), (([0, 0, 1], [1]), 4, 1)],
    [(([0, 1, 1], []), 0, 0), (([0, 0, 1, 1], [1]), 0, 6)],
    [(([0, 1, 1], []), 0, 0), (([0, 0, 1, 1], [1]), 0, 6), (([0, 0, 1, 1], []), 4, 1)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], []), 4, 0)],
    [(([0, 0, -1], [1]), 0, 0), (([0, 1, 1], [1]), 0, 1)],
    [(([0, 1, 1], [1]), 0, 1)],
    [(([0, 1, 1], [1]), 0, 0)],
    [(([0, 0, -1, -1], []), 0, 0), (([0, 1, 2, 1], []), 0, 1)],
    [(([0, 1, 2, 1], []), 0, 1)],
    [(([0, 1, 1], []), 0, 0)],
    [(([0, 1], [1, 0, 0, 0, 1]), 0, 0), (([0, 1, -2], [1, 0, 0, 0, 1]), 0, 7)],
    [(([0, 1], [1, 0, 0, 0, 1]), 0, 0), (([0, 1, -2], [1, 0, 0, 0, 1]), 0, 7), (([0, 0, 1], [1]),
    4, 7)],
    [(([0, 1, -4, 5, -1], [1, 0, 2]), 0, 1), (([0, 0, 0, 1], [1, 0, 1]), 0, 6)],
    [(([0, 1], [1]), 0, 1), (([0, 0, 0, 1], [2]), 0, 6)],
    [(([0, 1], []), 0, 1)]]

private def KRc2 : List Cm :=
  [[(([0, 1], [1]), 0, 0), (([0, 0, 1], [2]), 0, 6)],
    [(([0, 1], [1]), 0, 0), (([0, 0, -1], [1]), 0, 1), (([0, 0, 1], [2]), 0, 6), (([0, 0, 1], [1]),
    4, 1)],
    [(([0, 0, -1], [2]), 0, 0), (([0, 1], [0, 0, 1]), 0, 1)],
    [(([0, 1], [1]), 0, 1)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 1), (([0, 0, 1], [1]), 0, 6)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 1), (([0, 0, 1], [1]), 0, 6), (([0, 0, 1], []), 4,
    1)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 1), (([0, 0, 1], [1]), 0, 6)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 6), (([0, 0, 1], []), 4, 1)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 6)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 6), (([0, 0, 1], []), 4, 1)],
    [(([0, 1, 1], []), 0, 0), (([0, 0, 0, 1], [1]), 0, 1), (([0, 0, 1], [1]), 0, 6)],
    [(([0, 0, -1], []), 0, 0), (([0, 1, 1, -1], [1]), 0, 1)],
    [(([0, 1, 1, -1], [1]), 0, 1)],
    [(([0, 0, -1], []), 0, 0), (([0, 1, 2], []), 0, 1)],
    [(([0, 1, 2], []), 0, 1)],
    [(([0, 0, -1], [1]), 0, 0), (([0, 1, 0, -1], [0, 0, 1]), 0, 1)],
    [(([0, 1, 1], []), 0, 1)],
    [(([0, 0, -1], []), 0, 0), (([0, 1, 1, -1], [1]), 0, 1)],
    [(([0, 0, 0, 1], [1]), 0, 0), (([0, 1, 1], []), 0, 1)],
    [(([0, 1, -3, 3], [2, 0, 1]), 0, 0), (([0, 0, 1], [1, 0, 1]), 0, 4)],
    [(([0, 1], [0, 0, 1]), 0, 0)],
    [(([0, 1, -3, 4, -1], [4]), 0, 0), (([0, 0, 1], [3]), 0, 4)],
    [(([0, 1, 1, 1, 1], []), 0, 0), (([0, 0, 1, 3, 3], []), 0, 4)],
    [(([0, 1], []), 0, 0), (([0, 0, 1, 1], []), 0, 4)]]

private def KRc3 : List Cm :=
  [[(([0, 1, 2, 2], []), 0, 0)],
    [(([0, -1], [2]), 0, 0), (([0, 2, -1], [2]), 0, 1), (([0, 0, -1], [2]), 0, 4)],
    [(([0, -1], [2]), 0, 0), (([0, 2, -1], [2]), 0, 1), (([0, 0, -1], [2]), 0, 4), (([0, 0, 1],
    [2]), 4, 0)],
    [(([0, 1, -4, 7, -5, 2], [5]), 0, 0), (([0, 0, 1, -1, 1], [4]), 0, 4), (([0, 0, 0, 1], [3]), 0,
    5)],
    [(([0, 1], [1]), 0, 1), (([0, 0, 0, 1], [2]), 0, 4)],
    [(([0, 0, 1], [2]), 0, 0), (([0, 1], [1]), 0, 1)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2]), 0, 4)],
    [(([0, -1], [1]), 0, 0), (([0, 2], [1]), 0, 1), (([0, 0, -1], [1]), 0, 4)],
    [(([0, -1], [1]), 0, 0), (([0, 2], [1]), 0, 1), (([0, 0, -1], [1]), 0, 4), (([0, 0, 1], [1]),
    4, 0)],
    [(([0, -1, -1], []), 0, 0), (([0, 2, 2], []), 0, 1), (([0, 0, -1, -1], []), 0, 4)],
    [(([0, -1, -1], []), 0, 0), (([0, 2, 2], []), 0, 1), (([0, 0, -1, -1], []), 0, 4), (([0, 0, 1,
    1], []), 4, 0)],
    [(([0, 1, -3, 4, -1], [4]), 0, 0), (([0, 0, 1], [3]), 0, 4), (([0, 0, 0, 1], [2]), 0, 5)],
    [(([0, 1, -3, 4, -2, 1], [4]), 0, 0), (([0, 0, 1, -1, 1], [3]), 0, 4), (([0, 0, 0, 1], [2]), 0,
    5)],
    [(([0, 1], [1]), 0, 1), (([0, 0, 0, 1], [1]), 0, 4)],
    [(([0, 0, 1], [1]), 0, 0), (([0, 1], [1]), 0, 1)],
    [(([0, 1, -2, 2, 1], [3]), 0, 0), (([0, 0, 1, 1], [2]), 0, 4)],
    [(([0, 1, 1, 1, 1], []), 0, 0), (([0, 0, 1, 3, 2], []), 0, 4)],
    [(([0, 1, 2, 1], []), 0, 0)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1, 1], [1]), 0, 4)],
    [(([0, 1, 1], []), 0, 0), (([0, 0, 1, 2, 1], []), 0, 4)],
    [(([0, 0, -1], [1, 0, 1]), 0, 0), (([0, 1, -2, 1], [0, 0, 2]), 0, 1)],
    [(([0, 1, -1], [0, 0, 1]), 0, 1)],
    [(([0, 1], []), 0, 8), (([0, 1], [1]), 0, 9)],
    [(([0, 1], []), 0, 8), (([0, 1], [1]), 0, 9), (([0, 0, 1], [1]), 4, 8), (([0, 0, 1], [1, 1]),
    4, 9)]]

private def KRc4 : List Cm :=
  [[(([0, 1], [1]), 0, 8), (([0, 1, 1], [0, 1]), 0, 9)],
    [(([0, 0, -1], [2]), 0, 0), (([0, 1], [0, 0, 1]), 0, 1)],
    [(([0, 0, -1], [1]), 0, 0), (([0, 1, 1], [1]), 0, 1)],
    [(([0, 1, 1, 1, 1], []), 0, 0), (([0, 0, 1, 3, 3], []), 0, 4), (([0, 0, 0, 1, 1], []), 0, 5)],
    [(([0, 1], []), 0, 0), (([0, 0, 1, 1], []), 0, 4), (([0, 0, 0, 1], []), 0, 5)],
    [(([0, 1, 2, 1], []), 0, 0), (([0, 0, 1], []), 4, 0)],
    [(([0, 0, 1], [1]), 0, 0), (([0, 1], []), 0, 1), (([0, 0, 0, 1], [1]), 0, 4)],
    [(([0, 0, 1], [1]), 0, 0), (([0, 1], []), 0, 1)],
    [(([0, 1, -2, 2, 1], [3]), 0, 0), (([0, 0, 1, 1], [2]), 0, 4)],
    [(([0, 1, 1], [1]), 0, 0)],
    [(([0, 1, -2, 2], [3]), 0, 0), (([0, 0, 1], [2]), 0, 4)],
    [(([0, -1], []), 0, 0), (([0, 2, -1], [1]), 0, 1), (([0, 0, -1], []), 0, 4)],
    [(([0, -1], []), 0, 0), (([0, 2, -1], [1]), 0, 1), (([0, 0, -1], []), 0, 4), (([0, 0, 1], []),
    4, 0)],
    [(([0, -1], []), 0, 0), (([0, 2, 1], []), 0, 1), (([0, 0, -1], []), 0, 4)],
    [(([0, -1], []), 0, 0), (([0, 2, 1], []), 0, 1), (([0, 0, -1], []), 0, 4), (([0, 0, 1], []), 4,
    0)],
    [(([0, -1, 1, -1], [1]), 0, 0), (([0, 2, -3, 1], [0, 0, 1]), 0, 1), (([0, 0, -1], []), 0, 4)],
    [(([0, -1, 1], []), 0, 0), (([0, 2, -1], []), 0, 1), (([0, 0, -1], []), 0, 4), (([0, 0, 1],
    []), 4, 0)],
    [(([0, -1, 1], []), 0, 0), (([0, 2, -1], []), 0, 1), (([0, 0, -1], []), 0, 4)],
    [(([0, 1, -2, 2, 1], [3]), 0, 0), (([0, 0, 1, 1], [2]), 0, 4), (([0, 0, 0, 1], [1]), 0, 5)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], []), 4, 0)],
    [(([0, 1, 1, 1, 1], []), 0, 0), (([0, 0, 1, 3, 2], []), 0, 4), (([0, 0, 0, 1, 1], []), 0, 5)],
    [(([0, 1, -2, 2], [3]), 0, 0), (([0, 0, 1], [2]), 0, 4), (([0, 0, 0, 1], [1]), 0, 5)],
    [(([0, 1, 1, 1], []), 0, 0), (([0, 0, 1, 1, 1], []), 0, 4), (([0, 0, 0, 1, 1], []), 0, 5)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 4), (([0, 0, 0, 1], []), 0, 5)]]

private def KRc5 : List Cm :=
  [[(([0, 1], [1]), 0, 1), (([0, 0, 0, 1], []), 0, 4)],
    [(([0, 0, 1], []), 0, 0), (([0, 1], [1]), 0, 1)],
    [(([0, 1, 1], []), 0, 1), (([0, 0, 0, 1], []), 0, 4)],
    [(([0, 0, 1], []), 0, 0), (([0, 1, 1], []), 0, 1)],
    [(([0, 1], [1]), 0, 1), (([0, 0, 0, 1], []), 0, 4)],
    [(([0, 0, 1], []), 0, 0), (([0, 1], []), 0, 1)],
    [(([0, 0, 1], [1]), 0, 0), (([0, 1], []), 0, 1), (([0, 0, 0, 1], []), 0, 4)],
    [(([0, 0, 1], []), 0, 0), (([0, 1], []), 0, 1), (([0, 0, 0, 1], []), 0, 4)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1, 1, -1], [1]), 0, 4)],
    [(([0, 1, 1, -1], [1]), 0, 0)],
    [(([0, 1, 1], []), 0, 0), (([0, 0, 1, 2], []), 0, 4)],
    [(([0, 1, 2], []), 0, 0)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 4)],
    [(([0, 1, -1, 1, 1], [2]), 0, 0), (([0, 0, 1, 1], [1]), 0, 4)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1, 1], []), 0, 4)],
    [(([0, 1, -1, 1], [2]), 0, 0), (([0, 0, 1], [1]), 0, 4)],
    [(([0, 1, 1, 1], []), 0, 0), (([0, 0, 1, 1], []), 0, 4)],
    [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 4)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], []), 0, 4)]]

private def KRa0 : List (Mv × Cm) :=
  [(⟨2, 1, 1, 0, 0, 1⟩, [(([0, 1], []), 0, 0), (([0, -1, -1], []), 1, 0), (([0, 1, 1], []), 1,
    1)]),
    (⟨1, 0, 1, 0, 0, 1⟩, [(([0, 0, -1], []), 0, 0), (([0, 1, 1], []), 1, 0)]),
    (⟨2, 1, 1, 0, 0, 5⟩, [(([0, 1], []), 0, 0), (([0, -1], []), 1, 0), (([0, 1], []), 1, 1)]),
    (⟨1, 0, 1, 0, 0, 5⟩, [(([0, 1], []), 1, 0)]),
    (⟨2, 1, 1, 1, 0, 7⟩, [(([0, 1], []), 0, 0), (([0, -1, -1], [1, 0, 0, 1]), 3, 0), (([0, 1, 1],
    [1, 0, 0, 1]), 3, 2)]),
    (⟨1, 0, 1, 0, 0, 8⟩, [(([0, 1], []), 3, 0)]),
    (⟨2, 1, 1, 2, 0, 12⟩, [(([0, 1], []), 0, 0), (([0, -1, -2, -1], [0, 0, 0, 1]), 3, 0), (([0, 1,
    2, 1], [0, 0, 0, 1]), 3, 2)]),
    (⟨2, 1, 1, 1, 0, 12⟩, [(([0, 1], []), 0, 0), (([0, -1, -1], [0, 0, 0, 1]), 3, 0), (([0, 1, 1],
    [0, 0, 0, 1]), 3, 2)]),
    (⟨2, 1, 1, 2, 0, 14⟩, [(([0, 1], []), 0, 0), (([0, -1], [1]), 1, 0), (([0, 1], [1]), 1, 1)]),
    (⟨1, 0, 1, 1, 0, 14⟩, [(([0, 1], []), 1, 0)]),
    (⟨2, 1, 1, 0, 0, 9⟩, [(([0, 1], []), 0, 0), (([0, -1], [1]), 3, 0), (([0, 1], [1]), 3, 3)]),
    (⟨2, 1, 1, 0, 0, 17⟩, [(([0, 2], []), 0, 0), (([-1, -1], []), 0, 3), (([1], []), 0, 1), (([0,
    -1], [1]), 3, 0), (([0, 1], [1]), 3, 3)]),
    (⟨1, 0, 1, 0, 0, 18⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1], [1]), 3, 0)]),
    (⟨2, 1, 1, 0, 0, 19⟩, [(([0, 2], []), 0, 0), (([-1, -1], []), 0, 3), (([1], []), 0, 1), (([0,
    -1], []), 3, 0), (([0, 1], []), 3, 3)]),
    (⟨2, 1, 1, 0, 0, 18⟩, [(([0, 1], []), 0, 0), (([0, -1], [1]), 3, 0), (([0, 1], [1]), 3, 3)]),
    (⟨2, 1, 1, 1, 0, 8⟩, [(([0, 1], []), 0, 0), (([0, -1, -1], []), 3, 0), (([0, 1, 1], []), 3,
    3)]),
    (⟨2, 1, 1, 0, 0, 8⟩, [(([0, 1], []), 0, 0), (([0, -1], []), 3, 0), (([0, 1], []), 3, 3)]),
    (⟨2, 1, 1, 0, 0, 24⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [2]), 0, 4), (([0, 0, 0, 1], [2]), 0,
    5), (([0, 0, 0, 1], [2]), 4, 4)]),
    (⟨1, 0, 0, 0, 0, 11⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], []), 4, 0)]),
    (⟨2, 1, 1, 1, 0, 27⟩, [(([0, 1, -1, 1], [2]), 0, 0), (([0, 0, -1], [2]), 0, 1), (([0, 0, 1],
    [3]), 0, 6), (([0, 0, -1], [2]), 4, 0), (([0, 0, 1], [2]), 4, 1)]),
    (⟨1, 0, 0, 0, 0, 3⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 4, 0)]),
    (⟨2, 0, 0, 0, 0, 30⟩, [(([0, 0, -2, 1], [2]), 0, 0), (([0, 1], [2]), 0, 1)]),
    (⟨2, 1, 1, 1, 0, 33⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [2]), 0, 6), (([0, 0, -1], [1]), 4,
    0), (([0, 0, 1], [1]), 4, 1)]),
    (⟨2, 1, 1, 1, 0, 35⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1], [1]), 0, 6), (([0, 0, -1, -1],
    []), 4, 0), (([0, 0, 1, 1], []), 4, 1)])]

private def KRa1 : List (Mv × Cm) :=
  [(⟨2, 0, 0, 0, 0, 38⟩, [(([0, 0, -2], [1]), 0, 0), (([0, 1, 1], [1]), 0, 1)]),
    (⟨2, 0, 0, 0, 0, 41⟩, [(([0, 0, -2, -1], []), 0, 0), (([0, 1, 2, 1], []), 0, 1)]),
    (⟨2, 1, 1, 0, 0, 44⟩, [(([0, 1], [1, 0, 0, 0, 1]), 0, 0), (([0, 1, -2], [1, 0, 0, 0, 1]), 0,
    7), (([0, 0, -1], [1, 0, 0, 0, 1]), 4, 0), (([0, 0, 1], [1, 0, 0, 0, 1]), 4, 7)]),
    (⟨1, 0, 0, 0, 1, 43⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [1, 0, 0, 0, 1]), 4, 0), (([0, 0, 1],
    [1, 0, 0, 0, 1]), 4, 7)]),
    (⟨2, 0, 0, 0, 0, 46⟩, [(([0, 1], []), 0, 1), (([0, 0, 0, 1], [2]), 0, 6)]),
    (⟨2, 0, 0, 0, 0, 47⟩, [(([0, 1], []), 0, 1)]),
    (⟨2, 1, 1, 2, 0, 49⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [2]), 0, 6), (([0, 0, -1], [1]), 4,
    0), (([0, 0, 1], [1]), 4, 1)]),
    (⟨2, 1, 1, 1, 0, 49⟩, [(([0, 1], [1]), 0, 0), (([0, 0, -1], [1]), 0, 1), (([0, 0, 1], [2]), 0,
    6), (([0, 0, -1], [1]), 4, 0), (([0, 0, 1], [1]), 4, 1)]),
    (⟨2, 0, 0, 0, 0, 51⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1], [1]), 0, 1)]),
    (⟨2, 1, 1, 1, 0, 53⟩, [(([0, 1, -2], [1]), 0, 0), (([0, 0, 1], [1]), 0, 1), (([0, 0, 1], [1]),
    0, 6), (([0, 0, -1], []), 4, 0), (([0, 0, 1], []), 4, 1)]),
    (⟨2, 1, 1, 2, 0, 55⟩, [(([0, 1, -1], []), 0, 0), (([0, 0, 1], []), 0, 1), (([0, 0, 1], [1]), 0,
    6), (([0, 0, -1], []), 4, 0), (([0, 0, 1], []), 4, 1)]),
    (⟨2, 1, 1, 1, 0, 55⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 6), (([0, 0, -1], []), 4,
    0), (([0, 0, 1], []), 4, 1)]),
    (⟨2, 1, 1, 0, 0, 57⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 6), (([0, 0, -1], []), 4, 0),
    (([0, 0, 1], []), 4, 1)]),
    (⟨2, 0, 0, 0, 0, 60⟩, [(([0, 0, -2, 1], [1]), 0, 0), (([0, 1, 1, -1], [1]), 0, 1)]),
    (⟨2, 0, 0, 0, 0, 62⟩, [(([0, 0, -2], []), 0, 0), (([0, 1, 2], []), 0, 1)]),
    (⟨2, 0, 0, 0, 0, 64⟩, [(([0, 0, -1], []), 0, 0), (([0, 1, 1], []), 0, 1)]),
    (⟨2, 0, 0, 0, 0, 68⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [0, 0, 1]), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 31⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [2]), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 72⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 2, 2], []), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 42⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1], []), 0, 4)]),
    (⟨2, 1, 1, 1, 0, 74⟩, [(([0, -1, -1, 1], [2]), 0, 0), (([0, 2, -1], [2]), 0, 1), (([0, 0, -1],
    [2]), 0, 4), (([0, 0, 0, 1], [2]), 4, 4)]),
    (⟨2, 1, 1, 1, 0, 28⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [2]), 0, 4), (([0, 0, 0, 1], [2]), 0,
    5), (([0, 0, 0, 1], [2]), 4, 4)]),
    (⟨2, 0, 0, 0, 0, 77⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1], [1]), 0, 1), (([0, 0, 0, 1], [2]),
    0, 4)]),
    (⟨2, 1, 1, 1, 0, 80⟩, [(([0, -1, -1], [1]), 0, 0), (([0, 2], [1]), 0, 1), (([0, 0, -1], [1]),
    0, 4), (([0, 0, 0, 1], [1]), 4, 4)])]

private def KRa2 : List (Mv × Cm) :=
  [(⟨2, 1, 1, 1, 0, 82⟩, [(([0, -1, -2], []), 0, 0), (([0, 2, 2], []), 0, 1), (([0, 0, -1, -1],
    []), 0, 4), (([0, 0, 0, 1, 1], []), 4, 4)]),
    (⟨2, 1, 1, 1, 0, 25⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1], [1]), 0, 4), (([0, 0, 0, 1], [1]),
    0, 5), (([0, 0, 0, 1], [1]), 4, 4)]),
    (⟨2, 1, 1, 0, 0, 25⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 4), (([0, 0, 0, 1], [1]), 0,
    5), (([0, 0, 0, 1], [1]), 4, 4)]),
    (⟨2, 0, 0, 0, 0, 86⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1], [1]), 0, 1), (([0, 0, 0, 1], [1]),
    0, 4)]),
    (⟨2, 0, 0, 0, 0, 39⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1], [1]), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 89⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 2, 1], []), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 93⟩, [(([0, 0, -1], [0, 0, 1]), 0, 0), (([0, 1, -1], [0, 0, 1]), 0, 1)]),
    (⟨2, 1, 1, 0, 0, 95⟩, [(([0, 1], []), 0, 8), (([0, 1], [1]), 0, 9), (([0, 0, 0, 1], [1, 1]), 4,
    9)]),
    (⟨1, 0, 0, 0, 1, 94⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 4, 8), (([0, 0, 1], [1, 1]), 4,
    9)]),
    (⟨2, 0, 0, 0, 1, 47⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1], [1]), 0, 1)]),
    (⟨2, 1, 1, 0, 0, 101⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 2, 1], []), 0, 4), (([0, 0, 0, 1],
    []), 0, 5), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 1, 0, 36⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1], []), 0, 4), (([0, 0, 0, 1], []),
    0, 5), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 0, 0, 0, 0, 103⟩, [(([0, 1], []), 0, 1), (([0, 0, 0, 1], [1]), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 105⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1], [1]), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 3⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], [1]), 0, 4)]),
    (⟨2, 1, 1, 1, 0, 108⟩, [(([0, -1], [1]), 0, 0), (([0, 2, -1], [1]), 0, 1), (([0, 0, -1], []),
    0, 4), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 1, 0, 110⟩, [(([0, -1, -1], []), 0, 0), (([0, 2, 1], []), 0, 1), (([0, 0, -1], []),
    0, 4), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 1, 0, 112⟩, [(([0, -1, 1], []), 0, 0), (([0, 2, -1], []), 0, 1), (([0, 0, -1, 1],
    []), 0, 4), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 0, 0, 112⟩, [(([0, -1, 1], []), 0, 0), (([0, 2, -1], []), 0, 1), (([0, 0, -1], []),
    0, 4), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 1, 0, 115⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1, -1], [1]), 0, 4), (([0, 0, 0, 1],
    []), 0, 5), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 2, 0, 36⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 2], []), 0, 4), (([0, 0, 0, 1], []),
    0, 5), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 1, 1, 0, 0, 36⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 4), (([0, 0, 0, 1], []), 0,
    5), (([0, 0, 0, 1], []), 4, 4)]),
    (⟨2, 0, 0, 0, 0, 121⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1], [1]), 0, 1), (([0, 0, 0, 1], []),
    0, 4)]),
    (⟨2, 0, 0, 0, 0, 123⟩, [(([0, 0, -1], []), 0, 0), (([0, 1, 1], []), 0, 1), (([0, 0, 0, 1], []),
    0, 4)])]

private def KRa3 : List (Mv × Cm) :=
  [(⟨2, 0, 0, 0, 0, 125⟩, [(([0, 1], []), 0, 1), (([0, 0, 0, 1], []), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 129⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 1, -1], [1]), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 131⟩, [(([0, 1], []), 0, 0), (([0, 0, 1, 2], []), 0, 4)]),
    (⟨2, 0, 0, 0, 0, 11⟩, [(([0, 1], []), 0, 0), (([0, 0, 1], []), 0, 4)])]

/-- The generating functions of the machines in `ER`. -/
private def KR : Kd :=
  ⟨[[1, -1], [1, -1, -1], [1, -2], [2, 1], [2]],
  [(([1], []), [(([1], []), 0)]), (([1], []), [(([1], [1]), 1)]), (([1], []), [(([1, 1], [0, 1]),
    2)]), (([1], []), [(([1, 1], []), 3)]), (([], []), [(([1], []), 4), (([1], []), 0)]), (([],
    []), [(([1], []), 5), (([1], []), 4)]), (([], []), [(([1], [1]), 6), (([1], [1]), 1)]), (([1],
    []), [(([1], [0, 0, 1]), 7)]), (([1], []), [(([-1], [0, 1]), 9)]), (([], []), [(([1], []), 8),
    (([2, -1], [0, 1]), 9)])],
  ([0, 1], []),
  KRc0 ++ KRc1 ++ KRc2 ++ KRc3 ++ KRc4 ++ KRc5,
  KRa0 ++ KRa1 ++ KRa2 ++ KRa3⟩

/-- Pairs of pattern sets whose machines have equal generating functions in `KR`. -/
private def ER : List (ℕ × List ℕ × ℕ × List ℕ) :=
  [(1936, [0, 1, 2, 3], 7144, [63, 64, 11]),
    (1936, [0, 1, 2, 3], 8136, [111, 112, 11]),
    (1944, [4, 5], 6857, [43, 44]),
    (1944, [4, 5], 8172, [93, 47]),
    (2498, [6, 3, 7, 8, 9], 4056, [21, 8]),
    (2498, [6, 3, 7, 8, 9], 7881, [94, 95]),
    (2499, [10, 11, 12, 8], 4060, [22, 8]),
    (2499, [10, 11, 12, 8], 7885, [96, 94, 95]),
    (3472, [13, 14], 3976, [16, 17, 3, 18, 19, 8]),
    (3472, [13, 14], 7080, [50, 51, 3]),
    (3472, [13, 14], 7472, [67, 68]),
    (3472, [13, 14], 7912, [97, 47]),
    (3540, [15, 9, 8], 3992, [20, 18, 3]),
    (5456, [23, 24, 25, 11], 7568, [75, 28, 3]),
    (6530, [26, 3, 27, 28], 7636, [84, 25, 11]),
    (6562, [29, 3, 30, 31], 6594, [32, 3, 33, 11, 25]),
    (6562, [29, 3, 30, 31], 6889, [46, 47]),
    (6562, [29, 3, 30, 31], 7042, [48, 3, 49]),
    (6562, [29, 3, 30, 31], 7554, [73, 3, 74, 28]),
    (6562, [29, 3, 30, 31], 8120, [106, 3]),
    (6562, [29, 3, 30, 31], 8152, [117, 36, 11]),
    (6595, [34, 11, 35, 36], 7117, [58, 56, 57, 11]),
    (6626, [37, 3, 38, 11, 39], 7106, [52, 3, 53, 11]),
    (6626, [37, 3, 38, 11, 39], 7113, [56, 57, 11]),
    (6626, [37, 3, 38, 11, 39], 7586, [76, 3, 77, 31, 51]),
    (6626, [37, 3, 38, 11, 39], 7618, [79, 3, 80, 11, 25]),
    (6626, [37, 3, 38, 11, 39], 7913, [98, 47]),
    (6626, [37, 3, 38, 11, 39], 8184, [133, 42, 11]),
    (6627, [40, 11, 41, 42], 7619, [81, 11, 82, 36]),
    (6888, [45, 46, 47], 7848, [92, 93, 47]),
    (7082, [51, 3], 7107, [54, 11, 55]),
    (7082, [51, 3], 7602, [78, 3, 31]),
    (7082, [51, 3], 8173, [47]),
    (7082, [51, 3], 8188, [135, 11]),
    (7138, [59, 3, 60, 11], 7145, [65, 47, 64, 11]),
    (7138, [59, 3, 60, 11], 7650, [85, 3, 86, 11, 39, 51]),
    (7138, [59, 3, 60, 11], 8130, [107, 3, 108, 11]),
    (7138, [59, 3, 60, 11], 8137, [113, 112, 11]),
    (7139, [61, 11, 62], 7146, [66, 3, 64, 11]),
    (7139, [61, 11, 62], 7666, [90, 3, 39, 11]),
    (7139, [61, 11, 62], 8106, [102, 3, 103, 47]),
    (7139, [61, 11, 62], 8131, [109, 11, 110]),
    (7536, [69, 31, 3], 7632, [83, 25, 11]),
    (7537, [70, 71, 72, 42, 11], 8017, [99, 100, 101, 36, 42, 11]),
    (7664, [87, 39, 11], 8112, [104, 105, 3]),
    (7664, [87, 39, 11], 8144, [114, 115, 11, 3]),
    (7665, [88, 71, 89, 42, 11], 8145, [116, 100, 36, 11]),
    (7667, [91, 11, 89, 42], 8157, [118, 119, 36, 11]),
    (8162, [120, 3, 121, 11, 51], 8169, [124, 47, 125, 11]),
    (8163, [122, 11, 123, 64], 8170, [126, 3, 125, 11, 47]),
    (8163, [122, 11, 123, 64], 8178, [128, 3, 129, 11]),
    (8167, [64, 11], 8174, [103, 3, 47]),
    (8167, [64, 11], 8182, [132, 3]),
    (8171, [127, 11, 125, 47], 8186, [134, 3, 42, 11]),
    (8175, [125, 11, 47], 8190, [138, 3, 11]),
    (8179, [130, 11, 131], 8189, [136, 137, 11])]

private def KCc0 : List Cm :=
  [[(([0, 1, 1, -1], [3, 1]), 0, 1), (([0, 0, 0, 1], [3, 1]), 0, 2)],
    [(([0, 1, 2, -1, -1], [3, 1]), 0, 1), (([0, 0, 0, 1], [3, 1]), 0, 2)],
    [(([0, 1], [2]), 0, 1)],
    [(([0, 1], [2]), 0, 0), (([0, 0, 1], [4, 1]), 0, 2)],
    [(([0, 1], [2]), 0, 0), (([0, 0, 1], [4, 1]), 0, 2), (([0, 0, 1], [4]), 3, 1)],
    [(([0, 1], [2]), 0, 0)],
    [(([0, 0, -1], [2, 0, 1]), 0, 0), (([0, 1, 3, 1], [3]), 0, 1)],
    [(([0, 1, 3, 1], [4]), 0, 1)],
    [(([0, 1], [1, 0, 0, 1]), 0, 0), (([0, 1, 3, 1], [3, 0, 0, 1]), 0, 4)],
    [(([0, 1], [1, 0, 0, 1]), 0, 0), (([0, 1], [2, 0, 0, 1]), 0, 4)],
    [(([0, 1], [1, 0, 0, 1]), 0, 0), (([0, 1], [2, 0, 0, 1]), 0, 4), (([0, 0, 1], [3]), 3, 4)],
    [(([0, 1], [0, 0, 1]), 0, 0), (([-1, -1, -1], [2]), 0, 5), (([1, 0, 1], [0, 0, 1]), 0, 1)],
    [(([0, 1], [0, 0, 1]), 0, 0), (([-1], []), 0, 5), (([1, 1, 1, 1], [0, 0, 1]), 0, 1), (([0, 0,
    1], [2, 0, 1]), 3, 5)],
    [(([0, 1], [0, 0, 1]), 0, 0)],
    [(([0, 0, -1], [1, 0, 1]), 0, 0), (([0, 1, 2], [2]), 0, 1)],
    [(([0, 1, 2], [2]), 0, 1)],
    [(([0, 0, -1], [0, 0, 1]), 0, 0), (([0, 1], []), 0, 1)],
    [(([0, 0, -1], [2, 0, 1]), 0, 0), (([0, 1, 3, 1], [3]), 0, 1)],
    [(([0, 1, 3, 1], [3]), 0, 1)],
    [(([0, -1, 0, -1], [2, 0, 1]), 0, 0), (([0, 2, 1, 2], [2, 0, 1]), 0, 1), (([0, 0, -1], [2, 0,
    1]), 0, 3)],
    [(([0, -1, 0, -1], [2, 0, 1]), 0, 0), (([0, 2, 1, 2], [2, 0, 1]), 0, 1), (([0, 0, -1], [2, 0,
    1]), 0, 3), (([0, 0, 1], [2, 0, 1]), 3, 0)]]

private def KCa0 : List (Mv × Cm) :=
  [(⟨2, 0, 0, 0, 0, 1⟩, [(([0, 1], [2]), 0, 1), (([0, 0, 0, 1], [4, 1]), 0, 2)]),
    (⟨2, 0, 0, 0, 1, 2⟩, [(([0, 1], [2]), 0, 1)]),
    (⟨2, 1, 1, 0, 1, 4⟩, [(([0, 1], [2]), 0, 0), (([0, 0, 1], [4, 1]), 0, 2), (([0, 0, -1], [4]),
    3, 0), (([0, 0, 1], [4]), 3, 1)]),
    (⟨1, 0, 0, 0, 0, 5⟩, [(([0, 1], [2]), 0, 0), (([0, 0, 1], [4]), 3, 0)]),
    (⟨2, 0, 0, 0, 1, 7⟩, [(([0, 0, -1], [4]), 0, 0), (([0, 1, 3, 1], [4]), 0, 1)]),
    (⟨2, 1, 1, 2, 0, 10⟩, [(([0, 1, 1, 1], [3, 0, 0, 1]), 0, 0), (([0, 1, 2], [3, 0, 0, 1]), 0, 4),
    (([0, 0, -1], [3, 0, 0, 1]), 3, 0), (([0, 0, 1], [3, 0, 0, 1]), 3, 4)]),
    (⟨2, 1, 1, 1, 0, 10⟩, [(([0, 1], [1, 0, 0, 1]), 0, 0), (([0, 1], [2, 0, 0, 1]), 0, 4), (([0, 0,
    -1], [3, 0, 0, 1]), 3, 0), (([0, 0, 1], [3, 0, 0, 1]), 3, 4)]),
    (⟨1, 0, 0, 0, 1, 9⟩, [(([0, 1], [2]), 0, 0), (([0, 0, 1], [3, 0, 0, 1]), 3, 0), (([0, 0, 1],
    [2, 0, 0, 1]), 3, 4)]),
    (⟨2, 1, 1, 0, 0, 12⟩, [(([0, 1], [0, 0, 1]), 0, 0), (([-1, -1, -1], [2]), 0, 5), (([1, 0, 1],
    [0, 0, 1]), 0, 1), (([0, 0, -1], [2, 0, 1]), 3, 0), (([0, 0, 1], [2, 0, 1]), 3, 5)]),
    (⟨1, 0, 0, 0, 0, 13⟩, [(([0, 1], [2]), 0, 0), (([0, 0, 1], [2, 0, 1]), 3, 0)]),
    (⟨2, 1, 1, 1, 0, 12⟩, [(([0, 1], [2]), 0, 0), (([-1, 0, -1], [0, 0, 1]), 0, 5), (([1, 0, 1],
    [0, 0, 1]), 0, 1), (([0, 0, -1], [2, 0, 1]), 3, 0), (([0, 0, 1], [2, 0, 1]), 3, 5)]),
    (⟨2, 0, 0, 0, 0, 15⟩, [(([0, 0, -1], [3]), 0, 0), (([0, 1, 2], [3]), 0, 1)]),
    (⟨2, 0, 0, 0, 2, 2⟩, [(([0, 0, -1], [2]), 0, 0), (([0, 1], [1]), 0, 1)]),
    (⟨2, 0, 0, 0, 0, 18⟩, [(([0, 0, -1], [4]), 0, 0), (([0, 1, 3, 1], [4]), 0, 1)]),
    (⟨2, 1, 1, 0, 1, 20⟩, [(([0, -1, 0, -1], [2, 0, 1]), 0, 0), (([0, 2, 1, 2], [2, 0, 1]), 0, 1),
    (([0, 0, -1], [2, 0, 1]), 0, 3), (([0, 0, 0, 1], [4, 0, 1]), 3, 3)])]

/-- The generating functions of the machines in `EC`. -/
private def KC : Kd :=
  ⟨[[1, 1], [1, -1], [1, 1, 1], [2, 1]],
  [(([1], []), [(([1], []), 0)]), (([1], []), [(([1, 1], []), 1)]), (([], []), [(([1, 1], []), 2),
    (([1, 1], []), 1)]), (([], []), [(([1], []), 3), (([1], []), 0)]), (([1], []), [(([1, 2, 1],
    []), 4)]), (([1], []), [(([1, 2, 1], [0, 0, 1]), 5)])],
  ([0, 1], [2]),
  KCc0,
  KCa0⟩

/-- Pairs of pattern sets whose machines have equal generating functions in `KC`. -/
private def EC : List (ℕ × List ℕ × ℕ × List ℕ) :=
  [(6368, [0, 1, 2], 6592, [3, 4, 5]),
    (7040, [11, 12, 13], 7712, [16, 2]),
    (7392, [14, 15, 2], 8064, [19, 20, 13]),
    (7904, [17, 18, 2], 6624, [6, 7, 5]),
    (8164, [2], 6849, [8, 9, 10])]

private def KMc0 : List Cm :=
  [[(([0, 1, 1], [1]), 0, 1), (([0, 0, 0, 1], [1, 1]), 0, 2)],
    [(([0, 1], [1]), 0, 1)],
    [(([0, 1, 1, -1], [1, 1]), 0, 1), (([0, 0, 0, 1, 1], [1, 1]), 0, 2)],
    [(([0, 1, 1], [1]), 0, 1)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2, 1]), 0, 1), (([0, 0, 1, 1], [2, 1]), 0, 2)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2, 1]), 0, 2)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2, 1]), 0, 1), (([0, 0, 1, 1], [2, 1]), 0, 2), (([0, 0,
    1, 1], [2]), 3, 1)],
    [(([0, 1], [1]), 0, 0)],
    [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2, 1]), 0, 2), (([0, 0, 1], [2]), 3, 1)],
    [(([0, 0, -1], [1]), 0, 0), (([0, 1, 2], [1]), 0, 1)],
    [(([0, 1, 2, 1], [1]), 0, 1)],
    [(([0, -1, -2, -2, -2, -1], [3]), 0, 0), (([0, 2, 5, 7, 7, 5, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3)],
    [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3)],
    [(([0, -1, -2, -2, -2, -1], [3]), 0, 0), (([0, 2, 5, 7, 7, 5, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3), (([0, 0, 1, 2, 1], [3]), 3, 0)],
    [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3), (([0, 0, 1], [2]), 3, 0)],
    [(([0, -1, -2, -2, -2, -1], [3]), 0, 0), (([0, 2, 5, 7, 7, 5, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3)],
    [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3)],
    [(([0, -1, -2, -2, -2, -1], [3]), 0, 0), (([0, 2, 5, 7, 7, 5, 2], [3]), 0, 1), (([0, 0, -1, -2,
    -1], [3]), 0, 3), (([0, 0, 1, 2, 1], [3]), 3, 0)],
    [(([0, 1, 2, 1], [2]), 0, 0)]]

private def KMa0 : List (Mv × Cm) :=
  [(⟨2, 0, 0, 0, 0, 2⟩, [(([0, 1], [1]), 0, 1), (([0, 0, 0, 1], [1, 1]), 0, 2)]),
    (⟨2, 0, 0, 0, 0, 3⟩, [(([0, 1], [1]), 0, 1)]),
    (⟨2, 1, 1, 1, 0, 6⟩, [(([0, 1, 0, 1], [2]), 0, 0), (([0, 0, 1], [2]), 0, 1), (([0, 0, 1], [2,
    1]), 0, 2), (([0, 0, -1], [2]), 3, 0), (([0, 0, 1], [2]), 3, 1)]),
    (⟨2, 1, 1, 0, 0, 6⟩, [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2, 1]), 0, 2), (([0, 0, -1], [2]),
    3, 0), (([0, 0, 1], [2]), 3, 1)]),
    (⟨1, 0, 0, 0, 0, 7⟩, [(([0, 1], [1]), 0, 0), (([0, 0, 1], [2]), 3, 0)]),
    (⟨2, 0, 0, 0, 0, 10⟩, [(([0, 0, -1], [1]), 0, 0), (([0, 1, 1], [1]), 0, 1)]),
    (⟨2, 1, 1, 1, 0, 13⟩, [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0,
    1), (([0, 0, -1, -2, -2, -2, -1], [4]), 0, 3), (([0, 0, 0, 1, 2, 1], [4]), 3, 3)]),
    (⟨2, 1, 1, 0, 0, 13⟩, [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0,
    1), (([0, 0, -1, -2, -1], [3]), 0, 3), (([0, 0, 0, 1, 2, 1], [4]), 3, 3)]),
    (⟨2, 1, 1, 1, 0, 17⟩, [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0,
    1), (([0, 0, -1, -2, -2, -2, -1], [4]), 0, 3), (([0, 0, 0, 1, 2, 1], [4]), 3, 3)]),
    (⟨2, 1, 1, 0, 0, 17⟩, [(([0, -1, -1, -1, -1, -1], [3]), 0, 0), (([0, 2, 3, 4, 3, 2], [3]), 0,
    1), (([0, 0, -1, -2, -1], [3]), 0, 3), (([0, 0, 0, 1, 2, 1], [4]), 3, 3)]),
    (⟨1, 0, 0, 0, 0, 18⟩, [(([0, 1], [1]), 0, 0), (([0, 0, 1, 2, 1], [3]), 3, 0)])]

/-- The generating functions of the machines in `EM`. -/
private def KM : Kd :=
  ⟨[[1, 1, 1], [1, -1], [1, 1], [1, 0, 1]],
  [(([1], []), [(([1], []), 0)]), (([1], []), [(([1, 1, 1], []), 1)]), (([], []), [(([1, 1, 1],
    []), 2), (([1, 1, 1], []), 1)]), (([], []), [(([1], []), 3), (([1], []), 0)])],
  ([0, 1], [1]),
  KMc0,
  KMa0⟩

/-- Pairs of pattern sets whose machines have equal generating functions in `KM`. -/
private def EM : List (ℕ × List ℕ × ℕ × List ℕ) :=
  [(6369, [0, 1, 2, 3], 6593, [4, 5, 6, 7, 8]),
    (7393, [9, 1, 10, 3], 7617, [11, 12, 13, 7, 14]),
    (7393, [9, 1, 10, 3], 8001, [15, 16, 17, 18, 7])]

private theorem Ct_ok : (Ct.all fun c => has c.1 && has c.2.1 &&
    certOk (mo c.1) (mo c.2.1) c.2.2.1 c.2.2.2) = true := by
  decide +kernel

private theorem Ct_eqv : ∀ c ∈ Ct, Eqv c.1 c.2.1 := by
  intro c hc
  have h := List.all_eq_true.mp Ct_ok c hc
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := cert_eqv (mo_spec h1).1 (mo_spec h2).1 h3
  rwa [(mo_spec h1).2, (mo_spec h2).2] at h4

/-- The claims of `K` give equal counts for two pattern sets; each comes with the map from the
states of its machine to the claims. -/
private def Kd.ed (K : Kd) (c : ℕ × List ℕ × ℕ × List ℕ) : Bool :=
  has c.1 && has c.2.2.1 && K.on (mo c.1) c.2.1 && K.on (mo c.2.2.1) c.2.2.2 &&
    K.same (mo c.1) (mo c.2.2.1) c.2.1 c.2.2.2

private theorem ed_eqv {K : Kd} {τ : ℚ⟦X⟧} {us : List ℚ⟦X⟧} (H : K.Sem τ us X)
    (hK : K.axOk = true) {l : List (ℕ × List ℕ × ℕ × List ℕ)} (hl : l.all K.ed = true) :
    ∀ c ∈ l, Eqv c.1 c.2.2.1 := by
  intro c hc
  have h := List.all_eq_true.mp hl c hc
  simp only [Kd.ed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h6 := claim_eqv H hK (mo_spec h1).1 (mo_spec h2).1 h3 h4 h5
  rwa [(mo_spec h1).2, (mo_spec h2).2] at h6

private theorem ue_nil {R : Type*} [CommRing R] (us : List R) : ue us [] = 1 := by
  cases us <;> rfl

private theorem ER_eqv : ∀ c ∈ ER, Eqv c.1 c.2.2.1 := by
  refine ed_eqv (sem_of KR (τ := X) (by simp) (by decide +kernel) rfl ?_) (by decide +kernel)
    (by decide +kernel)
  rw [show KR.x = ([0, 1], []) from rfl, Fr.v, ue_nil]
  simp [pe]

private theorem EC_eqv : ∀ c ∈ EC, Eqv c.1 c.2.2.1 := by
  obtain ⟨τ, h0, h1⟩ := exists_root 2
  refine ed_eqv (sem_of KC (τ := τ) h0 (by decide +kernel) rfl ?_) (by decide +kernel)
    (by decide +kernel)
  have h2 := PowerSeries.mul_inv_cancel (pe τ [1, 1]) (by simp [pe, h0])
  rw [show KC.x = ([0, 1], [2]) from rfl, Fr.v, Kd.us,
    show KC.ds = [1, 1] :: KC.ds.tail from rfl, List.map_cons, ue_cons, List.tail_cons, ue_nil]
  generalize (pe τ [1, 1])⁻¹ = u at h2 ⊢
  simp only [pe, List.headD_cons, Int.cast_zero, Int.cast_one] at h2 ⊢
  linear_combination u ^ 2 * h1 + X * ((1 + τ) * u + 1) * h2

private theorem EM_eqv : ∀ c ∈ EM, Eqv c.1 c.2.2.1 := by
  obtain ⟨τ, h0, h1⟩ := exists_root 1
  refine ed_eqv (sem_of KM (τ := τ) h0 (by decide +kernel) rfl ?_) (by decide +kernel)
    (by decide +kernel)
  have h2 := PowerSeries.mul_inv_cancel (pe τ [1, 1, 1]) (by simp [pe, h0])
  rw [show KM.x = ([0, 1], [1]) from rfl, Fr.v, Kd.us,
    show KM.ds = [1, 1, 1] :: KM.ds.tail from rfl, List.map_cons, ue_cons, List.tail_cons, ue_nil]
  generalize (pe τ [1, 1, 1])⁻¹ = u at h2 ⊢
  simp only [pe, List.headD_cons, Int.cast_zero, Int.cast_one] at h2 ⊢
  linear_combination u * h1 + X * h2

private theorem eqv_6888_5000 {x : Me} (hx : x.ok = true)
    (h1 : x.1 = 6888 ∧ x.2.1 = 1 ∧ x.2.2.2.tb = tD) : Eqv 6888 5000 := by
  obtain ⟨q, w, hq, hw⟩ := exists_qw
  refine eqv_of_succ fun n => ?_
  have h2 := count_mach hx n
  rw [h1.1, h1.2.1, h1.2.2] at h2
  have h3 := G_tD hq hw n
  rw [← h2, ← count_5000 hq hw n] at h3
  exact_mod_cast h3

/-- All pairs of pattern sets that are proved to have the same counts. -/
private def Ed : List MaskPair :=
  Ct.map (fun c => (c.1, c.2.1)) ++ ((ER ++ (EC ++ EM)).map (fun c => (c.1, c.2.2.1)) ++
    [(1221, 1605), (1928, 7112), (2753, 4801), (6888, 5000), (6337, 6721), (6532, 6792)])

private theorem Ed_eqv : ∀ e ∈ Ed, Eqv e.1 e.2 := by
  have h1 : has 7112 = true ∧ has 6888 = true ∧ has 6337 = true ∧ has 6721 = true := by
    decide +kernel
  intro e he
  rw [Ed, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at he
  rcases he with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | he
  · exact Ct_eqv c hc
  · rw [List.mem_append, List.mem_append] at hc
    exact hc.elim (ER_eqv c) fun h => h.elim (EC_eqv c) (EM_eqv c)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eqv_1221_1605
    · exact eqv_1928_7112 (mo_spec h1.1).1 (by decide +kernel)
    · exact eqv_2753_4801
    · exact eqv_6888_5000 (mo_spec h1.2.1).1 (by decide +kernel)
    · exact eqv_6337_6721 (mo_spec h1.2.2.1).1 (mo_spec h1.2.2.2).1 (by decide +kernel)
        (by decide +kernel)
    · exact eqv_6532_6792

/-- The merges of classes, those further from the representative first. -/
private def MV : List MaskPair :=
  [(8187, 8183), (8189, 8179), (8190, 8175), (8186, 8171), (8178, 8163), (8170, 8163),
    (8169, 8162), (8148, 8088), (8157, 7667), (8145, 7665), (8049, 7665), (8048, 8112),
    (8144, 7664), (8112, 7664), (8033, 7649), (8096, 7648), (8032, 7648), (8085, 7637),
    (7953, 7633), (8069, 8005), (8005, 7621), (8068, 8004), (8004, 7620), (7941, 7557),
    (7937, 7553), (8017, 7537), (8080, 7632), (7632, 7536), (7984, 7536), (7600, 7536),
    (7968, 7520), (7584, 7520), (7952, 7504), (7940, 7492), (7556, 7492), (7936, 7488),
    (7552, 7488), (8001, 7393), (7617, 7393), (7777, 7393), (8000, 7616), (7616, 8064),
    (7840, 7392), (7776, 7392), (8064, 7392), (7813, 7749), (7749, 7365), (7812, 7364),
    (7748, 7364), (7808, 7360), (7685, 7301), (7684, 7236), (7300, 7236), (8122, 8182),
    (8182, 8167), (8174, 8167), (8167, 7147), (8114, 7666), (8131, 7139), (8106, 7139),
    (7666, 7139), (7146, 7139), (8098, 7650), (8137, 7138), (8130, 7138), (7650, 7138),
    (7145, 7138), (8188, 7082), (8173, 7082), (7602, 7082), (7107, 7082), (8166, 7082),
    (7328, 7264), (7264, 7712), (7712, 7040), (6849, 8164), (8164, 6824), (6789, 6725),
    (6788, 6724), (7619, 6627), (8066, 7618), (7074, 6626), (8184, 6626), (7913, 6626),
    (7618, 6626), (7586, 6626), (7113, 6626), (7106, 6626), (7904, 6624), (7117, 6595),
    (8180, 8120), (8152, 6562), (8120, 6562), (7554, 6562), (7042, 6562), (6889, 6562),
    (6594, 6562), (6792, 6532), (6593, 6369), (6816, 6368), (6592, 6368), (6721, 6337),
    (6530, 7636), (8084, 6040), (7636, 6040), (5904, 7568), (7568, 5456), (7848, 6888),
    (6888, 5000), (6092, 4044), (6088, 4040), (6085, 4037), (6084, 4036), (6081, 4033),
    (6080, 4032), (5836, 3788), (5832, 3784), (5829, 3781), (5828, 3780), (5825, 3777),
    (5824, 3776), (5768, 3720), (5697, 3649), (3988, 3992), (3992, 3540), (3984, 3536),
    (3973, 5957), (5957, 3525), (5573, 3525), (5956, 3972), (3972, 3524), (5572, 3524),
    (5953, 3521), (5569, 3521), (5952, 3968), (3968, 3520), (5568, 3520), (6024, 3976),
    (7912, 3472), (7472, 3472), (7080, 3472), (3976, 3472), (5893, 3461), (5509, 3461),
    (5444, 5892), (5892, 3460), (5508, 3460), (5505, 5889), (5889, 3457), (3856, 3408),
    (3844, 3396), (3717, 3653), (5317, 3269), (3653, 3269), (5701, 3269), (5700, 3652),
    (3716, 3652), (3652, 3268), (5316, 3268), (5313, 3265), (5637, 3205), (5253, 3205),
    (4812, 2764), (4808, 2760), (4805, 2757), (4804, 2756), (4801, 2753), (4677, 2629),
    (2693, 2629), (7885, 2499), (4060, 2499), (7881, 2498), (4056, 2498), (4293, 2245),
    (8172, 1944), (6857, 1944), (3476, 1944), (8136, 1936), (7144, 1936), (7112, 1928),
    (1605, 1221)]

private theorem MV_ok : (MV.all fun e => Ed.any fun x => (Nat.beq x.1 e.1 && Nat.beq x.2 e.2) ||
    (Nat.beq x.1 e.2 && Nat.beq x.2 e.1)) = true := by
  decide +kernel

/-- Equivalence-preserving fold over `MV`; for each fixed `d ∈ {5, …, 13}`, two size-`d` masks
have the same label `rep (clo m)` iff they are I-Wilf-equivalent (the label need not have size
`d`). -/
private def rep (m : ℕ) : ℕ := MV.foldl (fun x e => bif Nat.beq x e.1 then e.2 else x) m

private theorem eqv_rep (m : ℕ) : Eqv m (rep m) := by
  have h (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, Eqv e.1 e.2) : ∀ m,
      Eqv m (l.foldl (fun x e => bif Nat.beq x e.1 then e.2 else x) m) := by
    induction l with
    | nil => intro m; rfl
    | cons e l ih =>
      intro m
      have h2 := ih fun e he => hl e (List.mem_cons_of_mem _ he)
      rw [List.foldl_cons]
      cases h1 : Nat.beq m e.1 with
      | false => exact h2 _
      | true =>
        rw [Nat.eq_of_beq_eq_true h1]
        exact (hl e List.mem_cons_self).trans (h2 _)
  refine h MV (fun e he => ?_) m
  obtain ⟨x, hx, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp MV_ok e he)
  have h2 := Ed_eqv x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
  rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rwa [h3, h4] at h2
  · rw [h3, h4] at h2
    exact h2.symm

/-- A class of pattern sets: the bitmasks of its closed members, the representative first; the
counts for the lengths `3, 4, …` that separate it from other classes; the bitmask of the sizes of
the sets in it. -/
private abbrev Cl := List ℕ × List ℕ × ℕ

private def Kc0 : List (Cl) :=
  [([8191], [0], 16352),
    ([8183, 8187], [1, 0], 8160),
    ([8175, 8190], [1, 1], 8160),
    ([8179, 8189], [2, 0], 8160),
    ([7667, 8157], [2, 1, 0], 4064),
    ([8171, 8186], [2, 1, 1], 4064),
    ([7147, 8122, 8167, 8174, 8182], [2, 2], 4064),
    ([8185], [3, 0], 4064),
    ([8153], [3, 1], 2016),
    ([8181], [3, 2, 0], 4064),
    ([8163, 8170, 8178], [3, 2, 2], 2016),
    ([8149], [3, 3, 0], 2016),
    ([7637, 8085], [3, 3, 1], 992),
    ([7573], [3, 3, 2, 1], 480),
    ([7651], [3, 3, 2, 2], 992),
    ([7139, 7146, 7666, 8106, 8114, 8131], [3, 3, 3], 992),
    ([6627, 7619], [3, 4, 4], 480),
    ([7082, 7107, 7602, 8166, 8173, 8188], [3, 4, 5], 4064),
    ([8141], [3, 5, 6], 2016),
    ([6595, 7117], [3, 5, 7], 992),
    ([8156], [3, 5, 8, 12], 2016),
    ([2499, 4060, 7885], [3, 5, 8, 13], 992),
    ([6861], [3, 5, 9], 480),
    ([8177], [4, 2], 2016),
    ([7665, 8049, 8145], [4, 3, 0], 992),
    ([8081], [4, 3, 1], 480),
    ([7537, 8017], [4, 4, 0], 480),
    ([7633, 7953], [4, 4, 1], 480),
    ([7569], [4, 4, 2], 224),
    ([8162, 8169], [4, 4, 5], 2016),
    ([7505], [4, 5, 1], 224),
    ([7441], [4, 5, 2], 96),
    ([7138, 7145, 7650, 8098, 8130, 8137], [4, 5, 6], 992),
    ([6626, 7074, 7106, 7113, 7586, 7618, 7913, 8066, 8184], [4, 6], 2016),
    ([6562, 6594, 6889, 7042, 7554, 8120, 8152, 8180], [4, 7, 11], 2016),
    ([6104], [4, 7, 12, 19], 480),
    ([2498, 4056, 7881], [4, 7, 12, 20], 480),
    ([2008], [4, 7, 13], 224),
    ([8088, 8148], [4, 8, 14, 22], 992),
    ([4052], [4, 8, 14, 23], 480),
    ([6040, 6530, 7636, 8084], [4, 8, 15, 26], 480),
    ([3540, 3988, 3992], [4, 8, 15, 27], 224),
    ([7572], [4, 8, 16, 31], 224),
    ([1944, 3476, 6857, 8172], [4, 8, 16, 32], 2016),
    ([8140], [4, 9, 20, 43], 960),
    ([4044, 6092], [4, 9, 20, 44], 480),
    ([1996], [4, 9, 20, 45], 224),
    ([7116], [4, 9, 21, 49], 480),
    ([5068], [4, 9, 21, 50, 119], 224),
    ([3020], [4, 9, 21, 50, 120], 224),
    ([972], [4, 9, 21, 51, 126], 96),
    ([8165], [4, 9, 21, 51, 127], 2016),
    ([7884], [4, 9, 22, 56], 480),
    ([3788, 5836], [4, 9, 22, 57], 224),
    ([1740], [4, 9, 22, 58], 96),
    ([6860], [4, 9, 23, 64], 224),
    ([2764, 4812], [4, 9, 23, 65], 96),
    ([716], [4, 9, 23, 66], 32),
    ([8133], [4, 10], 512),
    ([1989], [4, 10, 23], 128)]

private def Kc1 : List (Cl) :=
  [([4037, 6085], [4, 10, 23], 256),
    ([7621, 8005, 8069], [4, 10, 24, 60], 256),
    ([3909], [4, 10, 24, 60, 153, 395], 128),
    ([3525, 3973, 5573, 5957], [4, 10, 24, 60, 153, 396], 128),
    ([6021], [4, 10, 24, 60, 153, 397], 128),
    ([1861], [4, 10, 24, 60, 154, 399], 64),
    ([1477], [4, 10, 24, 60, 154, 400], 64),
    ([1925], [4, 10, 24, 60, 154, 401], 64),
    ([965], [4, 10, 24, 61], 64),
    ([7109], [4, 10, 24, 61], 256),
    ([5061], [4, 10, 24, 61, 157, 411], 128),
    ([3013], [4, 10, 24, 61, 157, 412], 128),
    ([7877], [4, 10, 25], 256),
    ([1349], [4, 10, 25, 62], 32),
    ([7493], [4, 10, 25, 62], 128),
    ([3397], [4, 10, 25, 62, 160, 414], 64),
    ([5445], [4, 10, 25, 62, 160, 416], 64),
    ([7557, 7941], [4, 10, 25, 63, 161], 128),
    ([3845], [4, 10, 25, 63, 162, 421], 64),
    ([3461, 5509, 5893], [4, 10, 25, 63, 162, 423], 64),
    ([6981], [4, 10, 25, 63, 163], 128),
    ([1797], [4, 10, 25, 63, 163, 428], 32),
    ([1413], [4, 10, 25, 63, 163, 429], 32),
    ([4933], [4, 10, 25, 63, 164, 430, 1143], 64),
    ([2885], [4, 10, 25, 63, 164, 430, 1145], 64),
    ([837], [4, 10, 25, 63, 165], 32),
    ([901], [4, 10, 25, 64], 32),
    ([7045], [4, 10, 25, 64], 128),
    ([4997], [4, 10, 25, 64, 167, 442, 1182], 64),
    ([2949], [4, 10, 25, 64, 167, 442, 1183], 64),
    ([453], [4, 10, 25, 66], 32),
    ([6597], [4, 10, 25, 66], 128),
    ([4549], [4, 10, 25, 66, 178], 64),
    ([2501], [4, 10, 25, 66, 179], 64),
    ([1733], [4, 10, 25, 68], 64),
    ([3781, 5829], [4, 10, 25, 68], 128),
    ([7429], [4, 10, 26, 66], 64),
    ([3333], [4, 10, 26, 66, 171, 448], 32),
    ([5381], [4, 10, 26, 66, 171, 450], 32),
    ([6917], [4, 10, 26, 67], 64),
    ([2821], [4, 10, 26, 67, 176, 467], 32),
    ([4869], [4, 10, 26, 67, 176, 468], 32),
    ([6469], [4, 10, 26, 68], 64),
    ([4421], [4, 10, 26, 68, 185], 32),
    ([2373], [4, 10, 26, 68, 186], 32),
    ([6533], [4, 10, 26, 70], 64),
    ([4485], [4, 10, 26, 70, 193], 32),
    ([2437], [4, 10, 26, 70, 194], 32),
    ([6853], [4, 10, 26, 73, 211], 128),
    ([2757, 4805], [4, 10, 26, 73, 212], 64),
    ([709], [4, 10, 26, 73, 213], 32),
    ([7365, 7749, 7813], [4, 10, 26, 73, 213], 128),
    ([3269, 3653, 3717, 5317, 5701], [4, 10, 26, 73, 214, 651], 64),
    ([5765], [4, 10, 26, 73, 214, 652], 64),
    ([1221, 1605], [4, 10, 26, 73, 215, 659], 32),
    ([1669], [4, 10, 26, 73, 215, 660], 32),
    ([6405], [4, 10, 27, 73], 32),
    ([7237], [4, 10, 27, 78], 64),
    ([3141], [4, 10, 27, 78, 240, 768], 32),
    ([5189], [4, 10, 27, 78, 240, 769], 32)]

private def Kc2 : List (Cl) :=
  [([6725, 6789], [4, 10, 27, 79, 243], 64),
    ([2629, 2693, 4677], [4, 10, 27, 79, 244, 789], 32),
    ([4741], [4, 10, 27, 79, 244, 790], 32),
    ([7301, 7685], [4, 10, 27, 79, 245], 64),
    ([3589], [4, 10, 27, 79, 246, 804], 32),
    ([3205, 5253, 5637], [4, 10, 27, 79, 246, 805], 32),
    ([2245, 4293], [4, 10, 27, 81], 32),
    ([6341], [4, 10, 27, 81], 64),
    ([7173], [4, 10, 28, 85], 32),
    ([6661], [4, 10, 28, 86], 32),
    ([6213], [4, 10, 28, 87], 32),
    ([6277], [4, 10, 28, 88], 32),
    ([8176], [5, 9, 14], 992),
    ([8161], [5, 9, 21], 960),
    ([7664, 8048, 8112, 8144], [5, 10, 17], 480),
    ([6096], [5, 10, 18, 29], 224),
    ([4048], [5, 10, 18, 30], 224),
    ([2000], [5, 10, 19, 33], 96),
    ([8168], [5, 10, 19, 36], 992),
    ([7649, 8033], [5, 10, 21], 480),
    ([7137], [5, 10, 22], 480),
    ([8016], [5, 11, 20], 224),
    ([5968], [5, 11, 21, 35], 96),
    ([7536, 7600, 7632, 7984, 8080], [5, 11, 21, 36, 57], 224),
    ([3920], [5, 11, 21, 36, 58], 96),
    ([7521], [5, 11, 21, 51], 224),
    ([1872], [5, 11, 22, 39], 32),
    ([5584], [5, 11, 22, 40], 96),
    ([6032], [5, 11, 22, 41, 72], 96),
    ([3536, 3984], [5, 11, 22, 41, 73], 96),
    ([8104], [5, 11, 22, 42], 480),
    ([7009], [5, 11, 22, 52], 224),
    ([1488], [5, 11, 23, 45], 32),
    ([1936, 7144, 8136], [5, 11, 23, 47], 480),
    ([4040, 6088], [5, 11, 24], 224),
    ([1992], [5, 11, 25, 55], 96),
    ([6625], [5, 11, 25, 60], 224),
    ([7905], [5, 11, 26], 480),
    ([1985], [5, 11, 27], 64),
    ([4033, 6081], [5, 11, 27], 128),
    ([8129], [5, 11, 27], 256),
    ([1921], [5, 11, 28], 32),
    ([8065], [5, 11, 28], 128),
    ([3969], [5, 11, 28, 69, 177], 64),
    ([6017], [5, 11, 28, 69, 178], 64),
    ([7504, 7952], [5, 12, 25, 46], 96),
    ([6497], [5, 12, 25, 60], 96),
    ([5456, 5904, 7568], [5, 12, 26, 51, 92], 96),
    ([3408, 3856], [5, 12, 26, 51, 93], 32),
    ([8072], [5, 12, 26, 53], 224),
    ([5520], [5, 12, 27, 57], 32),
    ([3472, 3976, 6024, 7080, 7472, 7912], [5, 12, 27, 58], 480),
    ([1928, 7112], [5, 12, 28], 224),
    ([5064], [5, 12, 29, 69], 96),
    ([3016], [5, 12, 29, 70], 96),
    ([6881], [5, 12, 29, 71], 224),
    ([7393, 7617, 7777, 8001], [5, 12, 29, 72], 224),
    ([3905], [5, 12, 29, 73, 185], 64),
    ([3521, 5569, 5953], [5, 12, 29, 73, 186], 64),
    ([1857], [5, 12, 29, 74, 189], 32)]

private def Kc3 : List (Cl) :=
  [([1473], [5, 12, 29, 74, 190], 32),
    ([7105], [5, 12, 30], 128),
    ([968], [5, 12, 30, 75], 32),
    ([7553, 7937], [5, 12, 30, 75], 64),
    ([3841], [5, 12, 30, 76, 194], 32),
    ([3457, 5505, 5889], [5, 12, 30, 76, 196], 32),
    ([5057], [5, 12, 30, 77, 200], 64),
    ([3009], [5, 12, 30, 77, 201], 64),
    ([961], [5, 12, 30, 78], 32),
    ([7041], [5, 12, 31], 64),
    ([4993], [5, 12, 31, 80, 211, 561], 32),
    ([2945], [5, 12, 31, 80, 211, 562], 32),
    ([7489], [5, 13, 31], 64),
    ([3393], [5, 13, 31, 79, 201], 32),
    ([5441], [5, 13, 31, 79, 203], 32),
    ([7440], [5, 13, 32, 73], 32),
    ([7048], [5, 13, 32, 75], 96),
    ([7265], [5, 13, 32, 81], 96),
    ([6977], [5, 13, 32, 82], 64),
    ([7425], [5, 13, 32, 83, 210], 32),
    ([2881], [5, 13, 32, 83, 216], 32),
    ([5000, 6888, 7848], [5, 13, 33, 81], 224),
    ([2952], [5, 13, 33, 82], 32),
    ([6753], [5, 13, 33, 84], 96),
    ([6913], [5, 13, 33, 86, 223], 32),
    ([4929], [5, 13, 33, 86, 226], 32),
    ([7880], [5, 13, 34], 224),
    ([6369, 6593], [5, 13, 35, 96, 267], 96),
    ([3784, 5832], [5, 13, 35, 96, 268], 96),
    ([4545], [5, 13, 35, 97], 32),
    ([6529], [5, 13, 36, 100], 32),
    ([2497], [5, 13, 36, 103, 303], 32),
    ([1736], [5, 13, 36, 103, 306], 32),
    ([1729], [5, 13, 37], 32),
    ([3777, 5825], [5, 13, 37], 64),
    ([7873], [5, 13, 37], 128),
    ([7809], [5, 13, 38], 64),
    ([3713], [5, 13, 38, 116, 370], 32),
    ([5761], [5, 13, 38, 116, 371], 32),
    ([6465], [5, 14, 37], 32),
    ([6241], [5, 14, 39], 32),
    ([7816], [5, 14, 40], 96),
    ([6856], [5, 14, 41, 122], 96),
    ([3720, 5768], [5, 14, 41, 123], 32),
    ([6824, 6849, 8164], [5, 14, 42, 132], 992),
    ([2753, 4801], [5, 14, 42, 133, 440], 32),
    ([2760, 4808], [5, 14, 42, 133, 441], 32),
    ([7361], [5, 14, 42, 134], 64),
    ([3265, 5313], [5, 14, 42, 135], 32),
    ([6785], [5, 14, 43, 141, 484], 32),
    ([7297], [5, 14, 43, 141, 485], 32),
    ([3649, 5697], [5, 14, 44], 32),
    ([7745], [5, 14, 44], 64),
    ([7681], [5, 14, 45], 32),
    ([8132], [5, 15], 256),
    ([1988], [5, 15, 47], 64),
    ([4036, 6084], [5, 15, 47], 128),
    ([7620, 8004, 8068], [5, 15, 48, 158], 128),
    ([7108], [5, 15, 48, 159], 128),
    ([3908], [5, 15, 48, 159, 537], 64)]

private def Kc4 : List (Cl) :=
  [([3524, 3972, 5572, 5956], [5, 15, 48, 159, 538], 64),
    ([6020], [5, 15, 48, 159, 539], 64),
    ([1860], [5, 15, 48, 160, 545], 32),
    ([1476], [5, 15, 48, 160, 546], 32),
    ([1924], [5, 15, 48, 160, 547], 32),
    ([5060], [5, 15, 48, 160, 547], 64),
    ([3012], [5, 15, 48, 160, 548], 64),
    ([964], [5, 15, 48, 161], 32),
    ([7876], [5, 15, 49], 128),
    ([7492, 7556, 7940], [5, 15, 49, 165, 563], 64),
    ([6980], [5, 15, 49, 165, 565], 64),
    ([7044], [5, 15, 49, 166], 64),
    ([3396, 3844], [5, 15, 49, 166, 571], 32),
    ([3460, 5444, 5508, 5892], [5, 15, 49, 166, 573], 32),
    ([4932], [5, 15, 49, 166, 574, 2013], 32),
    ([2884], [5, 15, 49, 166, 574, 2015], 32),
    ([4996], [5, 15, 49, 167, 583, 2067], 32),
    ([2948], [5, 15, 49, 167, 583, 2068], 32),
    ([6596], [5, 15, 49, 168], 64),
    ([4548], [5, 15, 49, 169, 603], 32),
    ([2500], [5, 15, 49, 169, 605], 32),
    ([3780, 5828], [5, 15, 49, 170], 64),
    ([1732], [5, 15, 49, 171], 32),
    ([7233], [5, 15, 49, 172], 32),
    ([7428], [5, 15, 50, 173, 604], 32),
    ([6916], [5, 15, 50, 173, 606], 32),
    ([6468], [5, 15, 50, 175], 32),
    ([6532, 6792], [5, 15, 50, 176], 32),
    ([6852], [5, 15, 50, 178, 661], 64),
    ([7364, 7748, 7812], [5, 15, 50, 178, 663], 64),
    ([6337, 6721], [5, 15, 50, 179, 673], 32),
    ([3268, 3652, 3716, 5316, 5700], [5, 15, 50, 179, 674], 32),
    ([5764], [5, 15, 50, 179, 675, 2649], 32),
    ([2756, 4804], [5, 15, 50, 179, 675, 2651], 32),
    ([6724, 6788], [5, 15, 51, 188, 731], 32),
    ([7236, 7300, 7684], [5, 15, 51, 188, 733], 32),
    ([6340], [5, 15, 51, 190], 32),
    ([8160], [6, 16], 448),
    ([7648, 8032, 8096], [6, 17, 48], 224),
    ([7136], [6, 17, 49], 224),
    ([7520, 7584, 7968], [6, 18, 52, 152], 96),
    ([7008], [6, 18, 52, 153], 96),
    ([7072], [6, 18, 53], 96),
    ([6624, 7904], [6, 18, 55], 224),
    ([8128], [6, 18, 56], 128),
    ([4032, 6080], [6, 18, 57], 64),
    ([1984], [6, 18, 58], 32),
    ([6944], [6, 19, 57], 32),
    ([7456], [6, 19, 58], 32),
    ([6496], [6, 19, 59], 32),
    ([6560], [6, 19, 60], 32),
    ([6880], [6, 19, 61, 198], 96),
    ([7392, 7616, 7776, 7840, 8000, 8064], [6, 19, 61, 199], 96),
    ([7104], [6, 19, 62], 64),
    ([3904], [6, 19, 62, 205], 32),
    ([3520, 3968, 5568, 5952], [6, 19, 62, 206], 32),
    ([6016], [6, 19, 62, 207], 32),
    ([5056], [6, 19, 63, 214], 32),
    ([3008], [6, 19, 63, 215], 32),
    ([7872], [6, 20], 64)]

private def Kc5 : List (Cl) :=
  [([7488, 7552, 7936], [6, 20, 67, 224], 32),
    ([6976], [6, 20, 67, 226], 32),
    ([6752], [6, 20, 68, 232], 32),
    ([7040, 7264, 7328, 7712], [6, 20, 68, 233], 32),
    ([6368, 6592, 6816], [6, 20, 70], 32),
    ([3776, 5824], [6, 20, 72], 32),
    ([6848], [6, 21, 79, 311], 32),
    ([7360, 7808], [6, 21, 79, 313], 32),
    ([7744], [6, 21, 81], 32)]

/-- All classes. -/
private def Kc : List (Cl) :=
  Kc0 ++ Kc1 ++ Kc2 ++ Kc3 ++ Kc4 ++ Kc5

/-- The representative of a class. -/
private def Cl.r (k : Cl) : ℕ := k.1.headD 0

private theorem Kc_rep : (Kc.all fun k => k.1.tail.all fun x => Nat.beq (rep x) k.r) = true := by
  decide +kernel

private theorem Kc_vec : (Kc.all fun k =>
    decide (k.2.1.length ≤ 7) && vec k.r k.2.1.length == k.2.1) = true := by
  decide +kernel

/-- The lists differ at a common position. -/
private def dif : List ℕ → List ℕ → Bool
  | a :: l, b :: m => a != b || dif l m
  | _, _ => false

private theorem dif_spec : ∀ l m : List ℕ, dif l m = true →
    ∃ j, j < l.length ∧ j < m.length ∧ l.getD j 0 ≠ m.getD j 0
  | [], _, h => by simp [dif] at h
  | _ :: _, [], h => by simp [dif] at h
  | a :: l, b :: m, h => by
    rw [dif, Bool.or_eq_true, bne_iff_ne] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simp, by simpa using h⟩
    · obtain ⟨j, h1, h2, h3⟩ := dif_spec l m h
      exact ⟨j + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩

private def pw : List Cl → Bool
  | [] => true
  | k :: l => l.all (fun x => dif k.2.1 x.2.1) && pw l

private theorem pw_spec : ∀ l : List Cl, pw l = true →
    l.Pairwise fun x y => dif x.2.1 y.2.1 = true
  | [], _ => List.Pairwise.nil
  | k :: l, h => by
    rw [pw, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, pw_spec l h.2⟩

private theorem count_ne {k l : Cl} (hk : k ∈ Kc) (hl : l ∈ Kc) (h : dif k.2.1 l.2.1 = true) :
    invSeqAvoidCount (patSet k.r : Set (Fin 3 → ℕ)) ≠
      invSeqAvoidCount (patSet l.r : Set (Fin 3 → ℕ)) := by
  have key (k : Cl) (hk : k ∈ Kc) (j : ℕ) (hj : j < k.2.1.length) : k.2.1.getD j 0 =
      invSeqAvoidCount (patSet k.r : Set (Fin 3 → ℕ)) (j + 3) := by
    have h1 := List.all_eq_true.mp Kc_vec k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rw [← vec_spec k.r _ j h1.1 hj, h1.2]
  obtain ⟨j, h1, h2, h3⟩ := dif_spec _ _ h
  rw [key k hk j h1, key l hl j h2] at h3
  exact fun h => h3 (congrFun h _)

/-- The set of the elements of a list as a bitmask. -/
private def bs (l : List ℕ) : ℕ := l.foldr (fun x a => a ||| 2 ^ x) 0

private theorem testBit_bs (l : List ℕ) (y : ℕ) : (bs l).testBit y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [bs]
  | cons x l ih =>
    rw [bs, List.foldr_cons, ← bs, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons, or_comm, eq_comm]

/-- The set of the values `clo (a + b)`, where `b < 2 ^ n` has `d` binary digits `1`. -/
private def Vb : ℕ → ℕ → ℕ → ℕ
  | 0, 0, a => 2 ^ clo a
  | 0, _ + 1, _ => 0
  | n + 1, 0, a => Vb n 0 a
  | n + 1, d + 1, a => Vb n (d + 1) a ||| Vb n d (a + 2 ^ n)

private def pn (n b : ℕ) : ℕ := (List.range n).countP fun i => b.testBit i

private theorem pn_lo {n b : ℕ} (h : b < 2 ^ n) : pn (n + 1) b = pn n b := by
  rw [pn, List.range_succ, List.countP_append, List.countP_singleton, Nat.testBit_lt_two_pow h]
  simp [pn]

private theorem pn_hi {n b : ℕ} (h : b < 2 ^ n) : pn (n + 1) (2 ^ n + b) = pn n b + 1 := by
  rw [pn, List.range_succ, List.countP_append, List.countP_singleton, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow h, pn, List.countP_congr fun i hi => by
      rw [Nat.testBit_two_pow_add_gt (List.mem_range.mp hi)]]
  simp

private theorem testBit_Vb (y n : ℕ) : ∀ d a, (Vb n d a).testBit y = true ↔
    ∃ b < 2 ^ n, pn n b = d ∧ clo (a + b) = y := by
  induction n with
  | zero =>
    intro d a
    have h0 (b : ℕ) : b < 2 ^ 0 ↔ b = 0 := by simp
    simp only [h0, exists_eq_left, add_zero]
    cases d with
    | zero => simp [Vb, pn, Nat.testBit_two_pow]
    | succ d => simp [Vb, pn]
  | succ n ih =>
    intro d a
    have h1 : (∃ b < 2 ^ (n + 1), pn (n + 1) b = d ∧ clo (a + b) = y) ↔
        (∃ b < 2 ^ n, pn n b = d ∧ clo (a + b) = y) ∨
          ∃ b < 2 ^ n, pn n b + 1 = d ∧ clo (a + 2 ^ n + b) = y := by
      constructor
      · rintro ⟨b, hb, h2, h3⟩
        by_cases h4 : b < 2 ^ n
        · exact Or.inl ⟨b, h4, by rwa [← pn_lo h4], h3⟩
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h4)
          have h5 : c < 2 ^ n := by rw [pow_succ] at hb; omega
          exact Or.inr ⟨c, h5, by rwa [← pn_hi h5], by rwa [add_assoc]⟩
      · rintro (⟨b, hb, h2, h3⟩ | ⟨b, hb, h2, h3⟩)
        · exact ⟨b, by rw [pow_succ]; omega, by rwa [pn_lo hb], h3⟩
        · exact ⟨2 ^ n + b, by rw [pow_succ]; omega, by rwa [pn_hi hb], by rwa [← add_assoc]⟩
    rw [h1]
    cases d with
    | zero => rw [Vb, ih]; simp
    | succ d =>
      rw [Vb, Nat.testBit_or, Bool.or_eq_true, ih, ih]
      simp only [Nat.add_right_cancel_iff]

/-- The classes that contain a pattern set of size `d`, and all that is computed about them. -/
private def Kc.at (d : ℕ) : List Cl := Kc.filter fun k => k.2.2.testBit d

private def chkD (d w : ℕ) : Bool :=
  (Kc.at d).length == w && Vb 13 d 0 &&& bs ((Kc.at d).flatMap fun k => k.1) == Vb 13 d 0 &&
    (Kc.at d).all (fun k => k.1.any fun x => (Vb 13 d 0).testBit x) && pw (Kc.at d)

private theorem card_classes {d w : ℕ} (h : chkD d w = true) :
    Nat.card ↥((fun B : Finset (Fin 3 → ℕ) => invSeqAvoidCount (B : Set (Fin 3 → ℕ))) ''
      (((Finset.range 13).image pat).powersetCard d : Set (Finset (Fin 3 → ℕ)))) = w := by
  classical
  simp only [chkD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hK (k : Cl) (hk : k ∈ Kc.at d) : k ∈ Kc := (List.mem_filter.mp hk).1
  have hr (k : Cl) (hk : k ∈ Kc.at d) (x : ℕ) (hx : x ∈ k.1) : Eqv x k.r := by
    have h5 := List.all_eq_true.mp Kc_rep k (hK k hk)
    rw [Cl.r] at h5 ⊢
    generalize k.1 = l at h5 hx ⊢
    cases l with
    | nil => cases hx
    | cons a l =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact rfl
      · have h6 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp h5 x hx)
        rw [← h6]
        exact eqv_rep x
  let f (k : Cl) : ℕ → ℕ := invSeqAvoidCount (patSet k.r : Set (Fin 3 → ℕ))
  have hf : ((Kc.at d).map f).Nodup := List.pairwise_map.mpr
    ((pw_spec _ h4).imp_of_mem fun hx hy h => count_ne (hK _ hx) (hK _ hy) h)
  have hS : ((fun B : Finset (Fin 3 → ℕ) => invSeqAvoidCount (B : Set (Fin 3 → ℕ))) ''
      (((Finset.range 13).image pat).powersetCard d : Set (Finset (Fin 3 → ℕ)))) =
        (((Kc.at d).map f).toFinset : Set (ℕ → ℕ)) := by
    ext g
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨hB1, hB2⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB)
      obtain ⟨m, hm, rfl⟩ := exists_mask B hB1
      rw [card_patSet] at hB2
      have h5 : (Vb 13 d 0).testBit (clo m) = true :=
        (testBit_Vb _ _ _ _).mpr ⟨m, hm, hB2, by rw [zero_add]⟩
      rw [← h2, Nat.testBit_and, Bool.and_eq_true, testBit_bs, List.mem_flatMap] at h5
      obtain ⟨-, k, hk, hx⟩ := h5
      exact ⟨k, hk, ((eqv_clo m).trans (hr k hk _ hx)).symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨x, hx, h5⟩ := List.any_eq_true.mp (List.all_eq_true.mp h3 k hk)
      obtain ⟨m, hm, h6, h7⟩ := (testBit_Vb _ _ _ _).mp h5
      rw [zero_add] at h7
      refine ⟨patSet m, ?_, (eqv_clo m).trans (h7 ▸ hr k hk x hx)⟩
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.image_subset_image (Finset.filter_subset _ _), (card_patSet m).trans h6⟩)
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hf,
    List.length_map, h1]

private theorem chk5 : chkD 5 219 = true := by
  decide +kernel

private theorem chk6 : chkD 6 167 = true := by
  decide +kernel

private theorem chk7 : chkD 7 105 = true := by
  decide +kernel

private theorem chk8 : chkD 8 61 = true := by
  decide +kernel

private theorem chk9 : chkD 9 35 = true := by
  decide +kernel

private theorem chk10 : chkD 10 21 = true := by
  decide +kernel

private theorem chk11 : chkD 11 10 = true := by
  decide +kernel

private theorem chk12 : chkD 12 4 = true := by
  decide +kernel

private theorem chk13 : chkD 13 1 = true := by
  decide +kernel

@[expose] public section

/-- **Number of I-Wilf classes of sets of length-3 patterns.** Let $P$ be the set of the thirteen
length-3 patterns $000, 001, 010, 011, 012, 021, 100, 101, 102, 110, 120, 201, 210$, each written
as the word of its values. For $B \subseteq P$ let $|I_n(B)|$ be the number of inversion sequences
of length $n$ that avoid every pattern in $B$, and let $w_d$ be the number of distinct sequences
$(|I_n(B)|)_{n \ge 0}$ as $B$ ranges over the $d$-element subsets of $P$ (the number of
I-Wilf-equivalence classes of such sets). Then $w_5 = 219$, $w_6 = 167$, $w_7 = 105$, $w_8 = 61$,
$w_9 = 35$, $w_{10} = 21$, $w_{11} = 10$, $w_{12} = 4$ and $w_{13} = 1$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 1 (`integers-2024-A76-thm-1`). -/
public theorem invSeq_wilfClassCount :
    let P : Finset (Fin 3 → ℕ) := {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2],
      ![0, 2, 1], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1],
      ![2, 1, 0]}
    let w : ℕ → ℕ := fun d =>
      Nat.card ↥((fun B : Finset (Fin 3 → ℕ) => invSeqAvoidCount (B : Set (Fin 3 → ℕ))) ''
        (P.powersetCard d : Set (Finset (Fin 3 → ℕ))))
    w 5 = 219 ∧ w 6 = 167 ∧ w 7 = 105 ∧ w 8 = 61 ∧ w 9 = 35 ∧ w 10 = 21 ∧ w 11 = 10 ∧
      w 12 = 4 ∧ w 13 = 1 := by
  have hP : ({![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![0, 2, 1], ![1, 0, 0],
      ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} :
      Finset (Fin 3 → ℕ)) = (Finset.range 13).image pat := by
    decide +kernel
  intro P w
  have h (d c : ℕ) (hd : chkD d c = true) : w d = c := by
    simp only [w, P, hP]
    exact card_classes hd
  exact ⟨h 5 219 chk5, h 6 167 chk6, h 7 105 chk7, h 8 61 chk8, h 9 35 chk9, h 10 21 chk10,
    h 11 10 chk11, h 12 4 chk12, h 13 1 chk13⟩

end

end MetaMathlibExt
