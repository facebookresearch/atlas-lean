/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to weighted earliness–tardiness about a common due date

The reduction from binary PARTITION makes two jobs for each entry. A separate job has
weight greater than the entire cost bound, so it must finish at the due date. Placing
one job of each pair on either side encodes a sign for each entry. The cost includes
the square of their signed sum. Its coefficient exceeds the total allowed contribution
of the suffix sums, so a schedule meets the bound exactly when a partition exists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

open Finset

-- Compare schedules by the contribution of every pair of jobs on the same side.
private def separated {ι : Type*} (p s : ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i

private theorem sum_lengths_le {ι : Type*} (p s : ι → ℕ) (hd : separated p s)
    (A : Finset ι) (l r : ℕ)
    (h : ∀ i ∈ A, l ≤ s i ∧ s i + p i ≤ r) :
    ∑ i ∈ A, p i ≤ r - l := by
  let slots (i : ι) := Ico (s i) (s i + p i)
  have hdis : (A : Set ι).PairwiseDisjoint slots := by
    intro i _ j _ hij
    change Disjoint (slots i) (slots j)
    rw [disjoint_left]
    intro t hi hj
    have hi' := mem_Ico.mp hi
    have hj' := mem_Ico.mp hj
    rcases hd i j hij with hh | hh <;> omega
  have hsub : A.biUnion slots ⊆ Ico l r := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    obtain ⟨hl, hr⟩ := h i hi
    obtain ⟨hta, htb⟩ := mem_Ico.mp ht
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  simpa only [card_biUnion hdis, slots, Nat.card_Ico, Nat.add_sub_cancel_left]
    using card_le_card hsub

/-- Cost lower bound from each job's own deviation and each same-side pair. -/
private def halfLineCost {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p w : ι → ℕ) (e : ι → Bool) (m : ℕ) : ℕ :=
  (∑ i, w i * (if e i then m else p i)) +
    ∑ i, ∑ j ∈ univ.filter (fun j => j < i ∧ e j = e i),
      min (w i * p j) (w j * p i)

private theorem pair_sum_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p w : ι → ℕ) (e : ι → Bool) (r : ι → ℕ) (hr : Function.Injective r) :
    (∑ i, ∑ j ∈ univ.filter (fun j => j < i ∧ e j = e i),
        min (w i * p j) (w j * p i)) ≤
      ∑ i, ∑ j ∈ univ.filter (fun j => r j < r i ∧ e j = e i), w i * p j := by
  have swap (f : ι → ι → ℕ) :
      (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := sum_comm
  simp only [sum_filter]
  let a (i j : ι) := if j < i ∧ r j < r i ∧ e j = e i then
    min (w i * p j) (w j * p i) else 0
  let b (i j : ι) := if j < i ∧ r i < r j ∧ e j = e i then
    min (w i * p j) (w j * p i) else 0
  have hs (i j : ι) :
      (if j < i ∧ e j = e i then min (w i * p j) (w j * p i) else 0) =
      a i j + b i j := by
    by_cases h : j < i ∧ e j = e i
    · rcases lt_or_gt_of_ne (fun h' => h.1.ne (hr h')) with h' | h'
      · simp [a, b, h.1, h.2, h', h'.not_gt]
      · simp [a, b, h.1, h.2, h', h'.not_gt]
    · simp [a, b, h, show ¬ (j < i ∧ r j < r i ∧ e j = e i) from
        fun hh => h ⟨hh.1, hh.2.2⟩, show ¬ (j < i ∧ r i < r j ∧ e j = e i) from
        fun hh => h ⟨hh.1, hh.2.2⟩]
  simp_rw [hs, sum_add_distrib]
  rw [swap b, ← sum_add_distrib]
  apply sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  apply sum_le_sum fun j _ => ?_
  by_cases h : r j < r i ∧ e j = e i
  · rcases lt_or_gt_of_ne (fun h' : j = i => h.1.ne (congrArg r h')) with h' | h'
    · simp [a, b, h.1, h.2, h', h'.not_gt]
    · simp [a, b, h.1, h.2, h', h'.not_gt]
  · have hb : ¬ (i < j ∧ r j < r i ∧ e i = e j) := fun hh =>
      h ⟨hh.2.1, hh.2.2.symm⟩
    simp [a, b, h, hb]

private theorem halfLineCost_le_schedule {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p w s : ι → ℕ) (m u d : ℕ) (hp : ∀ i, 0 < p i) (hm : u + m = d)
    (hd : separated p s)
    (ha : ∀ i, s i + p i ≤ u ∨ d ≤ s i) :
    let e (i : ι) := decide (s i + p i ≤ u)
    halfLineCost p w e m ≤
      ∑ i, w i * (((s i + p i : ℕ) : ℤ) - d).natAbs := by
  let e (i : ι) : Bool := decide (s i + p i ≤ u)
  let r (i : ι) := if e i then d - s i else d + s i + 1
  have early (i : ι) (hi : e i = true) : s i + p i ≤ u := of_decide_eq_true hi
  have late (i : ι) (hi : e i = false) : d ≤ s i :=
    (ha i).resolve_left (of_decide_eq_false hi)
  have hstart : Function.Injective s := by
    intro i j h
    by_contra hn
    rcases hd i j hn with h' | h' <;> have := hp i <;> have := hp j <;> omega
  have hr : Function.Injective r := by
    intro i j h
    cases hi : e i <;> cases hj : e j <;> simp [r, hi, hj] at h
    · exact hstart (by omega)
    · have := early j hj
      omega
    · have := early i hi
      omega
    · have := early i hi
      have := early j hj
      exact hstart (by omega)
  change halfLineCost p w e m ≤ _
  unfold halfLineCost
  apply (add_le_add (le_refl _) (pair_sum_le p w e r hr)).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let A := univ.filter (fun j => r j < r i ∧ e j = e i)
  rw [← mul_sum, ← mul_add]
  apply Nat.mul_le_mul_left
  change (if e i then m else p i) + ∑ j ∈ A, p j ≤ _
  cases hi : e i
  · have hsi := late i hi
    have hlen := sum_lengths_le p s hd A d (s i) (by
      intro j hj
      have ⟨hji, he⟩ := (mem_filter.mp hj).2
      have hj' := he.trans hi
      have hs : s j < s i := by simpa [r, hi, hj'] using hji
      refine ⟨late j hj', ?_⟩
      have hne : j ≠ i := fun heq => hs.ne (congrArg s heq)
      rcases hd j i hne with h | h
      · exact h
      · omega)
    simp only [Bool.false_eq_true, ite_false]
    have eqn : ((↑(s i + p i) : ℤ) - d).natAbs = s i + p i - d := by
      zify
      rw [abs_of_nonneg (by omega)]
      omega
    rw [eqn]
    omega
  · have hsi := early i hi
    have hlen := sum_lengths_le p s hd A (s i + p i) u (by
      intro j hj
      have ⟨hji, he⟩ := (mem_filter.mp hj).2
      have hj' := he.trans hi
      have hsj := early j hj'
      have hs : s i < s j := by simp [r, hi, hj'] at hji; omega
      refine ⟨?_, hsj⟩
      have hne : i ≠ j := fun heq => hs.ne (congrArg s heq)
      rcases hd i j hne with h | h
      · exact h
      · omega)
    simp only [ite_true]
    have eqn : ((↑(s i + p i) : ℤ) - d).natAbs = d - (s i + p i) := by
      zify
      rw [abs_of_nonpos (by omega)]
      omega
    rw [eqn]
    omega

private def innerLength {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι → ℕ) (e : ι → Bool) (i : ι) : ℕ :=
  ∑ j ∈ univ.filter (fun j => j < i ∧ e j = e i), p j

private theorem innerLength_add_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι → ℕ) (e : ι → Bool) {i j : ι} (h : i < j) (he : e i = e j) :
    innerLength p e i + p i ≤ innerLength p e j := by
  let A := univ.filter (fun k => k < i ∧ e k = e i)
  have hn : i ∉ A := by simp [A]
  have hsub : insert i A ⊆ univ.filter (fun k => k < j ∧ e k = e j) := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp [h, he]
    · obtain ⟨hk, hk'⟩ := (mem_filter.mp hk).2
      simp [hk.trans h, hk'.trans he]
  simpa [innerLength, A, sum_insert hn, Nat.add_comm] using
    (sum_le_sum_of_subset hsub : ∑ k ∈ insert i A, p k ≤ _)

private theorem innerLength_add_le_total {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p : ι → ℕ) (e : ι → Bool) (i : ι) :
    innerLength p e i + p i ≤ ∑ j, p j := by
  let A := univ.filter (fun k => k < i ∧ e k = e i)
  have hn : i ∉ A := by simp [A]
  simpa [innerLength, A, sum_insert hn, Nat.add_comm] using
    (sum_le_sum_of_subset (subset_univ (insert i A)) : ∑ k ∈ insert i A, p k ≤ _)

private theorem schedule_of_sides {ι : Type*} [Fintype ι] [LinearOrder ι]
    (p w : ι → ℕ) (e : ι → Bool) (m d : ℕ) (hd : m + ∑ j, p j ≤ d)
    (hr : ∀ i j, j < i → e j = e i → w i * p j ≤ w j * p i) :
    ∃ s : ι → ℕ, separated p s ∧
      (∀ i, s i + p i ≤ d - m ∨ d ≤ s i) ∧
      ∑ i, w i * (((s i + p i : ℕ) : ℤ) - d).natAbs = halfLineCost p w e m := by
  let t := innerLength p e
  let s (i : ι) := if e i then d - (m + t i + p i) else d + t i
  have hb (i : ι) : m + t i + p i ≤ d := by
    have : t i + p i ≤ ∑ j, p j := innerLength_add_le_total p e i
    omega
  have interval (i : ι) : s i + p i ≤ d - m ∨ d ≤ s i := by
    have := hb i
    cases hi : e i <;> simp [s, hi]
    omega
  have ordered (i j : ι) (h : i < j) :
      s i + p i ≤ s j ∨ s j + p j ≤ s i := by
    cases hi : e i <;> cases hj : e j <;> simp only [s, hi, hj, Bool.false_eq_true,
      ite_false, ite_true] <;> have hi' := hb i <;> have hj' := hb j
    · have : t i + p i ≤ t j := innerLength_add_le p e h (hi.trans hj.symm)
      omega
    · omega
    · omega
    · have : t i + p i ≤ t j := innerLength_add_le p e h (hi.trans hj.symm)
      omega
  refine ⟨s, ?_, interval, ?_⟩
  · intro i j h
    exact (lt_or_gt_of_ne h).elim (ordered i j) (fun hj => (ordered j i hj).symm)
  · unfold halfLineCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hmin : (∑ j ∈ univ.filter (fun j => j < i ∧ e j = e i),
        min (w i * p j) (w j * p i)) = w i * t i := by
      dsimp only [t, innerLength]
      rw [mul_sum]
      exact sum_congr rfl fun j hj => min_eq_left (hr i j (mem_filter.mp hj).2.1
        (mem_filter.mp hj).2.2)
    rw [hmin, ← mul_add]
    congr 1
    have hi' := hb i
    cases hi : e i
    · simp only [s, hi, Bool.false_eq_true, ite_false]
      zify
      rw [abs_of_nonneg (by omega)]
      omega
    · simp only [s, hi, ite_true]
      rw [← Int.natAbs_neg, neg_sub]
      zify
      rw [abs_of_nonneg (by omega)]
      omega

-- A row records an entry and the sides occupied by its two jobs.
private abbrev Row := ℕ × Bool × Bool

-- For entry a, the lengths are 2b ± a and the weights are r(b ± a).
private def proc (b a : ℤ) (plus : Bool) : ℤ :=
  2 * b + if plus then a else -a

private def weight (b a r : ℤ) (plus : Bool) : ℤ :=
  r * (b + if plus then a else -a)

private def sideLoad (b : ℤ) (rows : List Row) (side : Bool) : ℤ :=
  (rows.map fun (a, e, f) =>
    (if e = side then proc b a true else 0) +
    (if f = side then proc b a false else 0)).sum

private def score (b r : ℤ) : List Row → ℤ
  | [] => 0
  | (a, e, f) :: rows =>
    let p := proc b a true
    let q := proc b a false
    let w := weight b a r true
    let v := weight b a r false
    score b (r + 1) rows +
      w * (sideLoad b rows e + if e then 3 * b else p) +
      v * (sideLoad b rows f + if f then 3 * b else q) +
      if e = f then min (w * q) (v * p) else 0

private def base (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => base (r + 1) n + r * (5 + 4 * n)

private def countDiff (row : Row) : ℤ :=
  (if row.2.1 then 1 else 0) + (if row.2.2 then 1 else 0) - 1

private def signedEntry (row : Row) : ℤ :=
  if row.2.1 then row.1 else -(row.1 : ℤ)

private def suffixCost (F : ℤ → ℤ) : List ℤ → ℤ
  | [] => 0
  | _ :: xs => F xs.sum + suffixCost F xs

private def baseline (rows : List Row) : List Row := rows.map fun (_, e, f) => (0, e, f)

private theorem sideLoad_baseline (b : ℤ) (rows : List Row) (side : Bool) :
    sideLoad b (baseline rows) side =
      2 * b * (rows.length + if side then (rows.map countDiff).sum
        else -(rows.map countDiff).sum) := by
  induction rows with
  | nil => simp [sideLoad, baseline]
  | cons row rows ih =>
    obtain ⟨a, e, f⟩ := row
    cases e <;> cases f <;> cases side <;>
      simp only [sideLoad, baseline, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, countDiff, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
        proc, Int.natCast_zero, neg_zero, add_zero, zero_add] at ih ⊢ <;>
      rw [ih] <;> ring

private theorem sideLoad_split (b : ℤ) (rows : List Row)
    (hs : ∀ row ∈ rows, row.2.1 ≠ row.2.2) (side : Bool) :
    sideLoad b rows side =
      2 * b * rows.length + if side then (rows.map signedEntry).sum
        else -(rows.map signedEntry).sum := by
  induction rows with
  | nil => simp [sideLoad]
  | cons row rows ih =>
    obtain ⟨a, e, f⟩ := row
    have h := hs (a, e, f) (by simp)
    specialize ih (fun row hm => hs row (List.mem_cons_of_mem _ hm))
    cases e <;> cases f <;> cases side <;>
      simp only [ne_eq, not_true_eq_false] at h
    all_goals
      simp only [sideLoad, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, signedEntry, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
        proc, add_zero, zero_add] at ih ⊢
      rw [ih]
      ring

-- Setting every entry to zero isolates the penalty for putting both jobs on one side.
private theorem score_baseline (b : ℤ) (r : ℕ) (rows : List Row) :
    let F := fun z : ℤ => 2 * z ^ 2 + z
    let xs := rows.map countDiff
    score b r (baseline rows) =
      b ^ 2 * ((base r rows.length : ℤ) + (r : ℤ) * F xs.sum + suffixCost F xs) := by
  induction rows generalizing r with
  | nil => simp [baseline, score, base, suffixCost]
  | cons row rows ih =>
    obtain ⟨a, e, f⟩ := row
    have he := sideLoad_baseline b rows e
    have hf := sideLoad_baseline b rows f
    have hi := ih (r + 1)
    change score b ((r : ℤ) + 1) (baseline rows) = _ at hi
    rw [show baseline ((a, e, f) :: rows) = (0, e, f) :: baseline rows from rfl, score,
      he, hf, hi]
    cases e <;> cases f <;>
      simp only [List.length_cons, base, List.map_cons, List.sum_cons, suffixCost, countDiff,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, proc, weight, Int.natCast_zero,
        ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, neg_zero, add_zero,
        min_self] <;> ring

-- For split pairs the cross terms telescope into squares of signed suffix sums.
private theorem score_split (b : ℤ) (r : ℕ) (rows : List Row)
    (hs : ∀ x ∈ rows, x.2.1 ≠ x.2.2) :
    let xs := rows.map signedEntry
    score b r rows = b ^ 2 * base r rows.length + (r : ℤ) * xs.sum ^ 2 +
      suffixCost (· ^ 2) xs := by
  induction rows generalizing r with
  | nil => simp [score, base, suffixCost]
  | cons row rows ih =>
    obtain ⟨a, e, f⟩ := row
    have h := hs (a, e, f) (by simp)
    have ht : ∀ x ∈ rows, x.2.1 ≠ x.2.2 := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have he := sideLoad_split b rows ht e
    have hf := sideLoad_split b rows ht f
    have hi := ih (r + 1) ht
    change score b ((r : ℤ) + 1) rows = _ at hi
    rw [score, he, hf, hi]
    cases e <;> cases f <;>
      simp only [ne_eq, not_true_eq_false] at h
    all_goals
      simp only [base, List.length_cons, List.map_cons, List.sum_cons, suffixCost, signedEntry,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, proc, weight, ite_true,
        ite_false, Bool.false_eq_true, Bool.true_eq_false]
      ring

private theorem countEnergy_nonneg (z : ℤ) : 0 ≤ 2 * z ^ 2 + z := by
  by_cases h : 0 ≤ z
  · positivity
  · have hn : z ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z - 1 by omega)]

private theorem countEnergy_eq_zero (z : ℤ) (h : 2 * z ^ 2 + z = 0) : z = 0 := by
  rcases mul_eq_zero.mp (show z * (2 * z + 1) = 0 by nlinarith) with h' | h'
  · exact h'
  · omega

private theorem suffixCost_nonneg (F : ℤ → ℤ) (hF : ∀ x, 0 ≤ F x) (xs : List ℤ) :
    0 ≤ suffixCost F xs := by
  induction xs with
  | nil => simp [suffixCost]
  | cons x xs ih => exact add_nonneg (hF _) ih

private theorem all_zero_of_suffixCost (F : ℤ → ℤ) (hF : ∀ x, 0 ≤ F x)
    (hz : ∀ x, F x = 0 → x = 0) (xs : List ℤ)
    (h : F xs.sum + suffixCost F xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₀ : F (x :: xs).sum = 0 := by
      have := suffixCost_nonneg F hF (x :: xs)
      have := hF (x :: xs).sum
      omega
    have h₁ : F xs.sum + suffixCost F xs = 0 := by
      rw [h₀, zero_add] at h
      exact h
    have hx := hz _ h₀
    have hxs := hz xs.sum (by
      have := suffixCost_nonneg F hF xs
      have := hF xs.sum
      omega)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simp only [List.sum_cons, hxs, add_zero] at hx
      exact hx
    · exact ih h₁ y hy

private theorem score_baseline_gap (b : ℤ) (r : ℕ) (hr : 0 < r) (rows : List Row)
    (h : ∃ x ∈ rows, x.2.1 = x.2.2) :
    b ^ 2 * ((base r rows.length : ℤ) + 1) ≤ score b r (baseline rows) := by
  let F (z : ℤ) := 2 * z ^ 2 + z
  let xs := rows.map countDiff
  have h₀ : 0 ≤ (r : ℤ) * F xs.sum := mul_nonneg (by positivity) (countEnergy_nonneg _)
  have h₁ := suffixCost_nonneg F countEnergy_nonneg xs
  have hgap : 1 ≤ (r : ℤ) * F xs.sum + suffixCost F xs := by
    by_contra hn
    have hzero : (r : ℤ) * F xs.sum = 0 := by omega
    have hh := (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hr.ne')
    have hall := all_zero_of_suffixCost F countEnergy_nonneg countEnergy_eq_zero xs (by omega)
    obtain ⟨⟨a, e, f⟩, hp, he⟩ := h
    have hz := hall _ (List.mem_map.mpr ⟨(a, e, f), hp, rfl⟩)
    change e = f at he
    subst f
    cases e <;> norm_num [countDiff] at hz
  rw [score_baseline]
  exact mul_le_mul_of_nonneg_left (by
    change _ ≤ (base r rows.length : ℤ) + (r : ℤ) * F xs.sum + suffixCost F xs
    omega)
    (sq_nonneg b)

private theorem proc_lower (b t : ℤ) {a : ℕ} (ha : (a : ℤ) ≤ t) (e : Bool) :
    2 * (b - t) ≤ proc b a e := by
  cases e <;> simp [proc] <;> omega

private theorem weight_lower (b t : ℤ) (r : ℕ) {a : ℕ} (ha : (a : ℤ) ≤ t) (e : Bool) :
    (r : ℤ) * (b - t) ≤ weight b a r e := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
  cases e <;> simp <;> omega

private theorem load_lower (b t : ℤ) (rows : List Row) (e : Bool)
    (ht : ∀ x ∈ rows, (x.1 : ℤ) ≤ t) :
    sideLoad (b - t) (baseline rows) e ≤ sideLoad b rows e := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨a, u, v⟩ := row
    have ha : (a : ℤ) ≤ t := ht _ List.mem_cons_self
    specialize ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    change _ + sideLoad (b - t) (baseline rows) e ≤ _ + sideLoad b rows e
    apply add_le_add _ ih
    dsimp only [proc]
    split_ifs <;> simp_all <;> omega

private theorem load_nonneg (b : ℤ) (rows : List Row) (hb : 0 ≤ b) (e : Bool) :
    0 ≤ sideLoad b (baseline rows) e := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨a, u, v⟩ := row
    change 0 ≤ _ + sideLoad b (baseline rows) e
    apply add_nonneg _ ih
    dsimp [proc]
    split_ifs <;> omega

-- Uniformly shrinking the baseline lengths and weights bounds every assignment from below.
private theorem score_lower (b t : ℤ) (r : ℕ) (rows : List Row)
    (hb : t ≤ b) (ha : ∀ x ∈ rows, (x.1 : ℤ) ≤ t) :
    score (b - t) r (baseline rows) ≤ score b r rows := by
  induction rows generalizing r with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨a, e, f⟩ := row
    have ht' : ∀ x ∈ rows, (x.1 : ℤ) ≤ t :=
      fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have h : (a : ℤ) ≤ t := ha _ List.mem_cons_self
    have hshift : 0 ≤ b - t := by omega
    have hp (v : Bool) := proc_lower b t h v
    have hw (v : Bool) := weight_lower b t r h v
    have hwp : 0 ≤ (r : ℤ) * (b - t) := mul_nonneg (Nat.cast_nonneg _) hshift
    have term (v u : Bool) :
        ((r : ℤ) * (b - t)) * (sideLoad (b - t) (baseline rows) u +
          (if u then 3 * (b - t) else 2 * (b - t))) ≤
        weight b a r v * (sideLoad b rows u + (if u then 3 * b else proc b a v)) := by
      apply mul_le_mul (hw v) (add_le_add (load_lower b t rows u ht') _)
        (add_nonneg (load_nonneg _ _ hshift u) _) (hwp.trans (hw v))
      · cases u
        · exact hp v
        · change 3 * (b - t) ≤ 3 * b
          omega
      · cases u <;> simp <;> omega
    have pair (u v : Bool) :
        ((r : ℤ) * (b - t)) * (2 * (b - t)) ≤ weight b a r u * proc b a v :=
      mul_le_mul (hw u) (hp v) (by omega) (hwp.trans (hw u))
    change score (b - t) r ((0, e, f) :: baseline rows) ≤ _
    simp only [score, proc, weight, Int.natCast_zero, neg_zero, ite_self,
      add_zero, min_self]
    refine add_le_add (add_le_add (add_le_add (ih (r + 1) ht') (term true e)) (term false f)) ?_
    by_cases he : e = f
    · simpa [he, proc, weight] using le_min (pair true false) (pair false true)
    · simp [he]

private def radius (n total : ℕ) := n * total ^ 2 + 1

private def margin (n total : ℕ) :=
  10 * (base (radius n total) n + radius n total + n + 1) * (total + 1)

private def scale (n total : ℕ) := margin n total + total

private theorem gap (n total : ℕ) :
    (scale n total : ℤ) ^ 2 * base (radius n total) n + (radius n total - 1 : ℕ) <
      (margin n total : ℤ) ^ 2 * ((base (radius n total) n : ℤ) + 1) := by
  let c : ℤ := base (radius n total) n
  let k : ℤ := radius n total
  let d : ℤ := margin n total
  let a : ℤ := total
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hd : d = 10 * (c + k + n + 1) * (a + 1) := by simp [d, c, k, a, margin]
  have hbig : 2 * c * a + k + a + 1 ≤ d := by
    rw [hd]
    nlinarith [mul_nonneg hc ha, mul_nonneg hk ha, mul_nonneg (Nat.cast_nonneg n) ha]
  have hsize : a ≤ d := by linarith [mul_nonneg hc ha]
  have hmargin : 3 * c * a + k + 1 ≤ d := by
    rw [hd]
    nlinarith [mul_nonneg hc ha, mul_nonneg hk ha, mul_nonneg (Nat.cast_nonneg n) ha]
  have hle : ((radius n total - 1 : ℕ) : ℤ) ≤ k := Int.ofNat_le.mpr (Nat.sub_le _ _)
  change ((↑(margin n total + total) : ℤ) ^ 2 * c + _) < d ^ 2 * (c + 1)
  rw [Nat.cast_add]
  change (d + a) ^ 2 * c + _ < _
  nlinarith [mul_nonneg (show 0 ≤ d - (3 * c * a + k + 1) by linarith)
    (show 0 ≤ d by linarith), mul_nonneg (mul_nonneg hc ha) (sub_nonneg.mpr hsize),
    mul_nonneg hk (show 0 ≤ d - 1 by nlinarith [mul_nonneg hc ha])]

private def entries (rows : List Row) := rows.map Prod.fst

private def splitRows (rows : List Row) : Prop := ∀ x ∈ rows, x.2.1 ≠ x.2.2

private theorem signed_choices (xs : List ℕ) (z : ℤ) :
    (∃ rows : List Row, entries rows = xs ∧ splitRows rows ∧ (rows.map signedEntry).sum = z) ↔
      ∃ l : List ℕ, l.Sublist xs ∧ (2 : ℤ) * l.sum = z + xs.sum := by
  induction xs generalizing z with
  | nil =>
    constructor
    · rintro ⟨rows, h, _, rfl⟩
      have : rows = [] := by simpa [entries] using h
      subst rows
      exact ⟨[], .slnil, by simp⟩
    · rintro ⟨l, hl, he⟩
      cases hl
      exact ⟨[], rfl, by simp [splitRows], by simpa using he⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨rows, h, hs, rfl⟩
      cases rows with
      | nil => simp [entries] at h
      | cons row rows =>
        obtain ⟨b, e, f⟩ := row
        obtain ⟨rfl, htail⟩ : b = a ∧ entries rows = xs := List.cons.inj h
        have ⟨l, hl, he⟩ := (ih _).mp ⟨rows, htail,
          fun x hx => hs x (List.mem_cons_of_mem _ hx), rfl⟩
        cases e
        · refine ⟨l, hl.cons _, ?_⟩
          simp only [List.map_cons, List.sum_cons, signedEntry, Bool.false_eq_true, ite_false,
            Nat.cast_add]
          omega
        · refine ⟨b :: l, hl.cons_cons _, ?_⟩
          simp only [List.map_cons, List.sum_cons, signedEntry, ite_true, Nat.cast_add]
          omega
    · rintro ⟨l, hl, he⟩
      cases hl with
      | cons _ h =>
        have ⟨rows, ht, hs, hh⟩ := (ih (z + a)).mpr ⟨_, h, by simpa [add_assoc] using he⟩
        refine ⟨(a, false, true) :: rows, congrArg (a :: ·) ht, ?_, ?_⟩
        · simpa [splitRows] using hs
        · simp [signedEntry, hh]
      | cons_cons _ h =>
        have ⟨rows, ht, hs, hh⟩ := (ih (z - a)).mpr ⟨_, h, by
          simp only [List.sum_cons, Nat.cast_add] at he; omega⟩
        refine ⟨(a, true, false) :: rows, congrArg (a :: ·) ht, ?_, ?_⟩
        · simpa [splitRows] using hs
        · simp [signedEntry, hh]

private theorem signed_size (rows : List Row) :
    |(rows.map signedEntry).sum| ≤ (entries rows).sum := by
  induction rows with
  | nil => simp [entries]
  | cons row rows ih =>
    rw [List.map_cons, List.sum_cons]
    apply (abs_add_le ..).trans
    obtain ⟨a, e, f⟩ := row
    cases e <;> simpa [entries, signedEntry] using ih

private theorem suffix_bound (rows : List Row) (t : ℕ) (ht : (entries rows).sum ≤ t) :
    suffixCost (· ^ 2) (rows.map signedEntry) ≤ (rows.length : ℤ) * t ^ 2 := by
  induction rows with
  | nil => simp [suffixCost]
  | cons row rows ih =>
    have ht' : (entries rows).sum ≤ t := by
      change row.1 + (entries rows).sum ≤ t at ht
      omega
    have habs := (signed_size rows).trans (Int.ofNat_le.mpr ht')
    have hsq := mul_nonneg (sub_nonneg.mpr (abs_le.mp habs).2)
      (show 0 ≤ (t : ℤ) + (rows.map signedEntry).sum by linarith [(abs_le.mp habs).1])
    simp only [List.map_cons, suffixCost, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [ih ht']

private def budget (n t : ℕ) := scale n t ^ 2 * base (radius n t) n + n * t ^ 2

private theorem score_accepts (xs : List ℕ) :
    (∃ rows : List Row, entries rows = xs ∧
      score (scale xs.length xs.sum) (radius xs.length xs.sum) rows ≤
        budget xs.length xs.sum) ↔ ∃ l : List ℕ, l.Sublist xs ∧ 2 * l.sum = xs.sum := by
  let n := xs.length
  let t := xs.sum
  let r := radius n t
  let b := scale n t
  have hr : 0 < r := Nat.succ_pos _
  constructor
  · rintro ⟨rows, hx, hcost⟩
    have hn : rows.length = n := by simpa [n, entries] using congrArg List.length hx
    have ha (x : Row) (h : x ∈ rows) : (x.1 : ℤ) ≤ t := by
      have hm : x.1 ∈ entries rows := List.mem_map.mpr ⟨x, h, rfl⟩
      rw [hx] at hm
      exact_mod_cast List.le_sum_of_mem hm
    have hs : splitRows rows := by
      by_contra h
      have hex : ∃ x ∈ rows, x.2.1 = x.2.2 := by
        by_contra hh
        exact h (fun x hx he => hh ⟨x, hx, he⟩)
      have hlow := score_lower b t r rows (by
        simp [b, scale]) ha
      have hg := score_baseline_gap ((b : ℤ) - t) r hr rows hex
      rw [hn] at hg
      have hbt : (b : ℤ) - t = margin n t := by simp [b, scale]
      rw [hbt] at hg hlow
      have hcontr := hg.trans hlow
      have hgap := gap n t
      have htol : radius n t - 1 = n * t ^ 2 := by simp [radius]
      rw [htol] at hgap
      change score b r rows ≤ (budget n t : ℕ) at hcost
      simp only [budget, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcost hgap
      exact (not_lt_of_ge (hcontr.trans hcost)) hgap
    have hscore := score_split (b : ℤ) r rows hs
    change score b r rows ≤ (budget n t : ℕ) at hcost
    rw [hscore, hn] at hcost
    simp only [budget, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcost
    have hnneg := suffixCost_nonneg (· ^ 2) (fun x => sq_nonneg x) (rows.map signedEntry)
    have hz : (rows.map signedEntry).sum = 0 := by
      by_contra h
      have hge : 1 ≤ (rows.map signedEntry).sum ^ 2 := by
        have := sq_pos_of_ne_zero h
        omega
      have hk := mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg r)
      have he : (r : ℤ) = (n : ℤ) * t ^ 2 + 1 := by simp [r, radius]
      change _ ≤ (b : ℤ) ^ 2 * (base r n : ℤ) + (n : ℤ) * t ^ 2 at hcost
      linarith
    have ⟨l, hl, he⟩ := (signed_choices xs 0).mp ⟨rows, hx, hs, hz⟩
    exact ⟨l, hl, by exact_mod_cast (zero_add (xs.sum : ℤ)) ▸ he⟩
  · rintro ⟨l, hl, he⟩
    obtain ⟨rows, hx, hs, hzero⟩ := (signed_choices xs 0).mpr
      ⟨l, hl, by simpa using (show (2 : ℤ) * l.sum = xs.sum by exact_mod_cast he)⟩
    refine ⟨rows, hx, ?_⟩
    have hn : rows.length = n := by simpa [n, entries] using congrArg List.length hx
    have ht := suffix_bound rows t (by rw [hx])
    change score b r rows ≤ (budget n t : ℕ)
    rw [score_split (b : ℤ) r rows hs, hzero, hn]
    simp only [budget, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    change (b : ℤ) ^ 2 * base r n + _ ≤ (b : ℤ) ^ 2 * base r n + _
    exact add_le_add (le_refl _) (by simpa [hn] using ht)

private abbrev Job := ℕ × ℕ

private def before (u v : Job) : Prop := u.2 * v.1 ≤ v.2 * u.1

private def load : (js : List Job) → (Fin js.length → Bool) → Bool → ℕ
  | [], _, _ => 0
  | j :: js, e, v => (if e 0 = v then j.1 else 0) + load js (e ∘ Fin.succ) v

private def packedCost (m : ℕ) : (js : List Job) → (Fin js.length → Bool) → ℕ
  | [], _ => 0
  | j :: js, e => j.2 * ((if e 0 then m else j.1) + load js (e ∘ Fin.succ) (e 0)) +
      packedCost m js (e ∘ Fin.succ)

private theorem load_eq (js : List Job) (e : Fin js.length → Bool) (v : Bool) :
    load js e v = ∑ i, if e i = v then (js.get i).1 else 0 := by
  induction js with
  | nil => simp [load]
  | cons j js ih => simp only [load, List.length_cons, Fin.sum_univ_succ, ih]; rfl

private theorem packed_eq (m : ℕ) (js : List Job) (e : Fin js.length → Bool) :
    packedCost m js e =
      ∑ i, (js.get i).2 * ((if e i then m else (js.get i).1) +
        ∑ j, if i < j ∧ e j = e i then (js.get j).1 else 0) := by
  induction js with
  | nil => simp [packedCost]
  | cons u js ih =>
    rw [packedCost, ih, load_eq]
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp

private theorem halfLine_eq (m : ℕ) (js : List Job) (e : Fin js.length → Bool)
    (horder : js.Pairwise before) :
    halfLineCost (ι := (Fin js.length)ᵒᵈ) (fun i => (js.get i).1)
      (fun i => (js.get i).2) e m = packedCost m js e := by
  rw [packed_eq]
  unfold halfLineCost
  rw [← sum_add_distrib]
  change (∑ i : Fin js.length, _) = _
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add, sum_filter, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  change (if i < j ∧ e j = e i then _ else _) = _
  split_ifs with h
  · exact min_eq_left (List.pairwise_iff_get.mp horder i j h.1)
  · simp

private def anchored (m k : ℕ) (js : List Job) : WeightedEarlinessTardinessCommonDueDateInstance :=
  ((m, k + 1) :: js, m + (js.map Prod.fst).sum, k)

private theorem anchor_correct (m k : ℕ) (js : List Job) (hm : 0 < m)
    (hp : ∀ j ∈ js, 0 < j.1) (hord : js.Pairwise before) :
    (WellFormed (anchored m k js) ∧ WeightedEarlinessTardinessCommonDueDateFeasible
      (anchored m k js)) ↔ ∃ e, packedCost m js e ≤ k := by
  let d := m + (js.map Prod.fst).sum
  let p (i : Fin js.length) := (js.get i).1
  let w (i : Fin js.length) := (js.get i).2
  have hlen : (∑ i, p i) = (js.map Prod.fst).sum := by
    rw [← List.sum_ofFn]
    simp [p]
  constructor
  · rintro ⟨_, S, hsep, hc⟩
    change Fin (js.length + 1) → ℕ at S
    change ∀ i j : Fin (js.length + 1), i ≠ j → _ at hsep
    let s (i : Fin js.length) := S i.succ
    change (∑ i : Fin (js.length + 1), _) ≤ k at hc
    rw [Fin.sum_univ_succ] at hc
    change (k + 1) * (((S 0 + m : ℕ) : ℤ) - d).natAbs +
      (∑ i, w i * (((s i + p i : ℕ) : ℤ) - d).natAbs) ≤ k at hc
    have hz : (((S 0 + m : ℕ) : ℤ) - d).natAbs = 0 := by
      by_contra hn
      have ht := Nat.mul_le_mul_left (k+1) (show 1 ≤ _ by omega :
        1 ≤ (((S 0 + m : ℕ) : ℤ) - d).natAbs)
      omega
    have hd : S 0 + m = d := by
      have := Int.natAbs_eq_zero.mp hz
      omega
    have hdis : separated p s := fun i j hn =>
      hsep i.succ j.succ (fun heq => hn (Fin.succ_inj.mp heq))
    have ha (i : Fin js.length) : s i + p i ≤ S 0 ∨ d ≤ s i := by
      have hh := hsep i.succ 0 i.succ_ne_zero
      change s i + p i ≤ S 0 ∨ S 0 + m ≤ s i at hh
      rwa [hd] at hh
    let e (i : Fin js.length) := decide (s i + p i ≤ S 0)
    refine ⟨e, ?_⟩
    rw [← halfLine_eq m js e hord]
    exact (halfLineCost_le_schedule (ι := (Fin js.length)ᵒᵈ) p w s m (S 0) d
      (fun i => hp _ (List.get_mem ..)) hd hdis ha).trans
      (show (∑ i : Fin js.length, w i * (((s i + p i : ℕ) : ℤ) - d).natAbs) ≤ k by omega)
  · rintro ⟨e, he⟩
    obtain ⟨s, hdis, hside, hcost⟩ := schedule_of_sides (ι := (Fin js.length)ᵒᵈ) p w e m d
      (show m + ∑ i : Fin js.length, p i ≤ d by rw [hlen])
      (fun i j h _ => List.pairwise_iff_get.mp hord i j h)
    refine ⟨⟨?_, by simp [anchored]⟩, Fin.cons (d - m) s, ?_, ?_⟩
    · simpa [anchored] using And.intro hm hp
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases (fun hn => (hn rfl).elim) (fun b _ => ?_) j
        obtain hb | hb := hside b
        · exact Or.inr hb
        · exact Or.inl (by change d - m + m ≤ s b; omega)
      · refine Fin.cases (fun _ => ?_) (fun b hn => ?_) j
        · obtain ha | ha := hside a
          · exact Or.inl ha
          · exact Or.inr (by change d - m + m ≤ s a; omega)
        · exact hdis a b (fun hh => hn (congrArg Fin.succ hh))
    · change (∑ i : Fin (js.length + 1), _) ≤ k
      rw [Fin.sum_univ_succ]
      have hd : d - m + m = d := by dsimp [d]; omega
      change (k + 1) * ((((d - m + m : ℕ) : ℤ) - d).natAbs) +
        ∑ i, w i * (((s i + p i : ℕ) : ℤ) - d).natAbs ≤ k
      simp only [hd, sub_self, Int.natAbs_zero, mul_zero, zero_add]
      exact hcost.le.trans ((halfLine_eq m js e hord).le.trans he)

private def job (b r a : ℕ) (e : Bool) : Job :=
  ((proc b a e).toNat, (weight b a r e).toNat)

private def jobs (b r : ℕ) : List ℕ → List Job
  | [] => []
  | a :: xs => job b r a false :: job b r a true :: jobs b (r + 1) xs

private theorem job_cast (b r a : ℕ) (h : a ≤ b) (e : Bool) :
    ((job b r a e).1 : ℤ) = proc b a e ∧ ((job b r a e).2 : ℤ) = weight b a r e := by
  have hp := proc_lower (b : ℤ) a (a := a) le_rfl e
  have hw := weight_lower (b : ℤ) a r (a := a) le_rfl e
  have ha : (a : ℤ) ≤ b := by exact_mod_cast h
  simp [job, Int.toNat_of_nonneg (show 0 ≤ proc b a e by omega),
    Int.toNat_of_nonneg ((mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr ha)).trans hw)]

private theorem within_pair (b r a : ℕ) (h : a ≤ b) :
    before (job b r a false) (job b r a true) := by
  unfold before
  zify
  rw [(job_cast b r a h false).1, (job_cast b r a h true).1,
    (job_cast b r a h false).2, (job_cast b r a h true).2]
  simp only [weight, proc, ite_false, ite_true, Bool.false_eq_true]
  have hrb := mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg b)
  nlinarith [mul_nonneg hrb (Int.natCast_nonneg a)]

private theorem cross_pair (b t r s a c : ℕ) (ha : a ≤ t) (hc : c ≤ t)
    (hrs : r < s) (hb : 10 * (r + 1) * (t + 1) ≤ b) (u v : Bool) :
    before (job b r a u) (job b s c v) := by
  have hbig : 10 * ((r : ℤ) + 1) * ((t : ℤ) + 1) ≤ b := by exact_mod_cast hb
  have hrt := mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg t)
  have hbt : (t : ℤ) ≤ b := by nlinarith
  have hbt' : t ≤ b := by exact_mod_cast hbt
  have hupper (x : ℕ) (hx : x ≤ t) (j : Bool) :
      proc b x j ≤ 2 * b + (t : ℤ) ∧ weight b x r j ≤ (r : ℤ) * (b + t) := by
    constructor
    · cases j <;> simp [proc]
      omega
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      cases j <;> simp
      omega
  have hfactor : (r : ℤ) + 1 ≤ s := by omega
  have hgap : (r : ℤ) * (b + t) * (2 * b + (t : ℤ)) ≤
      ((r : ℤ) + 1) * (b - (t : ℤ)) * (2 * b - (t : ℤ)) := by
    have hd : 0 ≤ 2 * (b : ℤ) - (6 * r + 3) * t := by nlinarith
    nlinarith [mul_nonneg hd (Nat.cast_nonneg b), sq_nonneg (t : ℤ)]
  have hpmin (x : ℕ) (hx : x ≤ t) (j : Bool) : 2 * b - (t : ℤ) ≤ proc b x j := by
    cases j <;> simp [proc] <;> omega
  unfold before
  zify
  rw [(job_cast b r a (ha.trans hbt') u).1, (job_cast b s c (hc.trans hbt') v).1,
    (job_cast b r a (ha.trans hbt') u).2, (job_cast b s c (hc.trans hbt') v).2]
  calc
    _ ≤ (r : ℤ) * (b + t) * (2 * b + (t : ℤ)) := mul_le_mul (hupper a ha u).2
      (hupper c hc v).1 (by have := hpmin c hc v; omega) (by positivity)
    _ ≤ _ := hgap
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr hbt)).trans
      (weight_lower b t s (a := c) (by exact_mod_cast hc) v)) (hpmin a ha u) (by omega)
      (by have := weight_lower b t s (a := c) (by exact_mod_cast hc) v
          exact (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hbt)).trans this)

private theorem mem_jobs {b r : ℕ} {xs : List ℕ} {j : Job} (h : j ∈ jobs b r xs) :
    ∃ s a u, r ≤ s ∧ s < r + xs.length ∧ a ∈ xs ∧ j = job b s a u := by
  induction xs generalizing r with
  | nil => simp [jobs] at h
  | cons a xs ih =>
    simp only [jobs, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨r, a, false, le_rfl, by simp, List.mem_cons_self, h⟩
    · exact ⟨r, a, true, le_rfl, by simp, List.mem_cons_self, h⟩
    · obtain ⟨s, c, u, hlo, hhi, hc, hh⟩ := ih h
      exact ⟨s, c, u, by omega, by simp only [List.length_cons]; omega,
        List.mem_cons_of_mem _ hc, hh⟩

private theorem ordered_jobs (b t r : ℕ) (xs : List ℕ) (ht : ∀ a ∈ xs, a ≤ t)
    (hb : 10 * (r + xs.length + 1) * (t + 1) ≤ b) :
    (jobs b r xs).Pairwise before := by
  induction xs generalizing r with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    have hmain : 10 * (r + 1) * (t + 1) ≤ b := le_trans (by gcongr; omega) hb
    have hab : a ≤ b := (ht _ List.mem_cons_self).trans (by nlinarith)
    have compare (u : Bool) (j : Job) (hj : j ∈ jobs b (r + 1) xs) :
        before (job b r a u) j := by
      obtain ⟨s, c, v, hlo, _, hc, rfl⟩ := mem_jobs hj
      exact cross_pair b t r s a c (ht _ List.mem_cons_self)
        (ht _ (List.mem_cons_of_mem _ hc)) (by omega) hmain u v
    rw [jobs, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun j hj => ?_, compare true, ih (r + 1)
      (fun c hc => ht c (List.mem_cons_of_mem _ hc)) (by
        rwa [show r + 1 + xs.length = r + (a :: xs).length by simp; omega])⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact within_pair _ _ _ hab
    · exact compare false j hj

private def choices (b r : ℕ) : (xs : List ℕ) → (Fin (jobs b r xs).length → Bool) → List Row
  | [], _ => []
  | a :: xs, e => (a, e ⟨1, by simp [jobs]⟩, e ⟨0, by simp [jobs]⟩) ::
      choices b (r + 1) xs (fun i => e i.succ.succ)

private theorem choices_entries (b r : ℕ) (xs : List ℕ)
    (e : Fin (jobs b r xs).length → Bool) : entries (choices b r xs e) = xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) (ih _ _)

private theorem all_choices (b r : ℕ) (rows : List Row) :
    ∃ e, choices b r (entries rows) e = rows := by
  induction rows generalizing r with
  | nil => exact ⟨fun _ => false, rfl⟩
  | cons row rows ih =>
    obtain ⟨a, e, f⟩ := row
    obtain ⟨tail, h⟩ := ih (r + 1)
    exact ⟨Fin.cons f (Fin.cons e tail), congrArg ((a, e, f) :: ·) h⟩

private theorem load_choices (b r : ℕ) (xs : List ℕ) (ht : ∀ x ∈ xs, x ≤ b)
    (e : Fin (jobs b r xs).length → Bool) (u : Bool) :
    (load (jobs b r xs) e u : ℤ) = sideLoad b (choices b r xs e) u := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    change Fin ((jobs b (r + 1) xs).length + 1 + 1) → Bool at e
    let t (i : Fin (jobs b (r + 1) xs).length) := e i.succ.succ
    have h := ih (r + 1) (fun x hx => ht x (List.mem_cons_of_mem _ hx)) t
    have ha := ht a List.mem_cons_self
    change (↑((if e 0 = u then (job b r a false).1 else 0) +
      ((if e 1 = u then (job b r a true).1 else 0) + load _ t u)) : ℤ) =
      ((if e 1 = u then proc b a true else 0) + (if e 0 = u then proc b a false else 0)) +
        sideLoad b (choices b (r + 1) xs t) u
    push_cast
    rw [h, (job_cast b r a ha false).1, (job_cast b r a ha true).1]
    abel

private theorem cost_choices (b r : ℕ) (xs : List ℕ) (ht : ∀ x ∈ xs, x ≤ b)
    (e : Fin (jobs b r xs).length → Bool) :
    (packedCost (3 * b) (jobs b r xs) e : ℤ) = score b r (choices b r xs e) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    change Fin ((jobs b (r + 1) xs).length + 1 + 1) → Bool at e
    let t (i : Fin (jobs b (r + 1) xs).length) := e i.succ.succ
    have htail (x : ℕ) (hx : x ∈ xs) := ht x (List.mem_cons_of_mem _ hx)
    have h := ih (r + 1) htail t
    have ha := ht a List.mem_cons_self
    have hload := load_choices b (r + 1) xs htail t
    have hmin : weight b a r false * proc b a true ≤ weight b a r true * proc b a false := by
      have hh := within_pair b r a ha
      unfold before at hh
      zify at hh
      simpa only [(job_cast b r a ha false).1, (job_cast b r a ha false).2,
        (job_cast b r a ha true).1, (job_cast b r a ha true).2] using hh
    change (↑((job b r a false).2 * ((if e 0 then 3 * b else (job b r a false).1) +
      ((if e 1 = e 0 then (job b r a true).1 else 0) + load _ t (e 0))) +
      ((job b r a true).2 * ((if e 1 then 3 * b else (job b r a true).1) +
        load _ t (e 1)) + packedCost _ _ t)) : ℤ) =
      score b r ((a, e 1, e 0) :: choices b (r + 1) xs t)
    rw [score, min_eq_right hmin]
    push_cast
    rw [h, hload, hload]
    simp only [(job_cast b r a ha false).1, (job_cast b r a ha false).2,
      (job_cast b r a ha true).1, (job_cast b r a ha true).2, Nat.cast_add,
      Nat.cast_one]
    split_ifs <;> ring

private def instanceOf (xs : List ℕ) : WeightedEarlinessTardinessCommonDueDateInstance :=
  let n := xs.length
  let t := xs.sum
  let b := scale n t
  anchored (3 * b) (budget n t) (jobs b (radius n t) xs)

private theorem instance_correct (xs : List ℕ) :
    (WellFormed (instanceOf xs) ∧ WeightedEarlinessTardinessCommonDueDateFeasible
      (instanceOf xs)) ↔ ∃ l : List ℕ, l.Sublist xs ∧ 2 * l.sum = xs.sum := by
  let n := xs.length
  let t := xs.sum
  let r := radius n t
  let b := scale n t
  have ht (x : ℕ) (hx : x ∈ xs) : x ≤ t := List.le_sum_of_mem hx
  have hbig : 10 * (r + n + 1) * (t + 1) ≤ b := by
    dsimp only [b, scale, margin, r]
    nlinarith [Nat.zero_le (base (radius n t) n * t)]
  have hb : t < b := by nlinarith
  have hpos (j : Job) (hj : j ∈ jobs b r xs) : 0 < j.1 := by
    obtain ⟨s, a, u, _, _, ha, rfl⟩ := mem_jobs hj
    have h := proc_lower (b : ℤ) t (a := a) (by exact_mod_cast ht a ha) u
    rw [← (job_cast b s a ((ht a ha).trans hb.le) u).1] at h
    omega
  have hbound (a : ℕ) (ha : a ∈ xs) := (ht a ha).trans hb.le
  rw [instanceOf, anchor_correct _ _ _ (by change 0 < 3 * b; omega) hpos
    (ordered_jobs b t r xs ht hbig), ← score_accepts]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨choices b r xs e, choices_entries .., ?_⟩
    rw [← cost_choices b r xs hbound]
    exact_mod_cast he
  · rintro ⟨rows, hr, hscore⟩
    obtain ⟨e, he⟩ := all_choices b r rows
    subst xs
    refine ⟨e, ?_⟩
    have hc := cost_choices b r (entries rows) hbound e
    rw [he] at hc
    exact_mod_cast hc.le.trans hscore

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop Partition Cslib.Complexity.DenseSAT.Converter
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool
private def frames (ps : List Bits) := (ps.map delimit).flatten

-- A traversal can use both the processed prefix and the remaining suffix at each frame.
private def visit (g : Bits → Bits) (x pre : Bits) : List Bits → Bits
  | [] => []
  | p :: ps =>
    g (delimit x ++ (delimit pre ++ (delimit p ++ frames ps))) ++
      visit g x (pre ++ delimit p) ps

private def cursor (rest pre x acc : Bits) :=
  delimit rest ++ (delimit pre ++ (delimit x ++ acc))

private def advanceCursor (g : Bits → Bits) (s : Bits) :=
  let rest := firstFrame s
  let pre := firstFrame (afterFrame s)
  let x := firstFrame (afterFrame (afterFrame s))
  let acc := afterFrame (afterFrame (afterFrame s))
  if rest.isEmpty then s else
    cursor (afterFrame rest) (pre ++ delimit (firstFrame rest)) x
      (acc ++ g (delimit x ++ (delimit pre ++ rest)))

private def advanceWithin (g : Bits → Bits) (z : Bits) :=
  (delimit (advanceCursor g (firstFrame z)) ++ z).take z.length

private theorem poly_advanceWithin {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (advanceWithin g) := by
  have hpre := polyAfterFrame.comp polyFirstFrame
  have hx := polyAfterFrame.comp hpre
  have hacc := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hemit := (polyPack hx (polyPack hpre polyFirstFrame)).comp hg
  have ha : IsPolyTime (advanceCursor g) := polyIte (polyFirstFrame.comp polyIsEmpty)
    isPolyTime_id (polyPack (polyFirstFrame.comp polyAfterFrame)
      (polyPack (polyAppend hpre ((polyFirstFrame.comp polyFirstFrame).comp polyDelimit))
        (polyPack hx (polyAppend hacc hemit))))
  have hz : IsPolyTime (fun z : Bits => List.replicate z.length false) := by
    simpa using polySize Polynomial.X
  have hw := (polyPair hz (polyPack (polyFirstFrame.comp ha) isPolyTime_id)).comp
    ZipXor.isPolyTime_zipWith_xor
  convert hw using 1
  funext z
  apply List.ext_getElem <;> simp [advanceWithin, List.getElem_zipWith]

private theorem visit_size {q : Polynomial ℕ} {g : Bits → Bits}
    (hq : ∀ s, (g s).length ≤ q.eval s.length) (x pre : Bits) (ps : List Bits)
    (h : pre.length + (frames ps).length ≤ x.length) :
    (visit g x pre ps).length ≤ ps.length * q.eval (4 * x.length + 2) := by
  induction ps generalizing pre with
  | nil => simp [visit]
  | cons p ps ih =>
    have h' : (pre ++ delimit p).length + (frames ps).length ≤ x.length := by
      simpa [frames, Nat.add_assoc] using h
    have harg : (delimit x ++ (delimit pre ++ (delimit p ++ frames ps))).length ≤
        4 * x.length + 2 := by
      simp only [List.length_append, length_delimit] at h' ⊢
      omega
    have hb := (hq _).trans (TM2Composition.eval_mono q harg)
    simpa [visit, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hb (ih _ h')

private theorem cursor_run (g : Bits → Bits) (k : ℕ) (x pre acc z : Bits) (ps : List Bits)
    (hz : firstFrame z = cursor (frames ps) pre x acc) (hk : ps.length ≤ k)
    (hw : (delimit (cursor (frames ps) pre x acc)).length +
      2 * (visit g x pre ps).length ≤ z.length) :
    afterFrame (afterFrame (afterFrame (firstFrame ((advanceWithin g)^[k] z)))) =
      acc ++ visit g x pre ps := by
  have first {z : Bits} (payload : Bits) (ha : advanceCursor g (firstFrame z) = payload)
      (hsize : (delimit payload).length ≤ z.length) :
      firstFrame (advanceWithin g z) = payload := by
    rw [advanceWithin, ha, List.take_append, List.take_of_length_le hsize, firstFrame_delimit]
  have len (z : Bits) : (advanceWithin g z).length = z.length := by simp [advanceWithin]
  induction k generalizing pre acc ps z with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    simp [hz, cursor, visit]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      have hfix : advanceCursor g (firstFrame z) = cursor (frames []) pre x acc := by
        simp [hz, cursor, frames, advanceCursor]
      exact ih pre acc (advanceWithin g z) [] (first _ hfix (by simpa [visit] using hw))
        (Nat.zero_le _) (by simpa only [len] using hw)
    | cons p ps =>
      let rest := frames ps
      let out := g (delimit x ++ (delimit pre ++ (delimit p ++ rest)))
      have ha : advanceCursor g (firstFrame z) =
          cursor rest (pre ++ delimit p) x (acc ++ out) := by
        have hn : delimit p ≠ [] := by
          intro hh
          have := length_delimit p
          rw [hh] at this
          simp at this
        simp [hz, advanceCursor, cursor, frames, rest, out, hn]
      have hspace : (delimit (cursor rest (pre ++ delimit p) x (acc ++ out))).length +
          2 * (visit g x (pre ++ delimit p) ps).length ≤ z.length := by
        simp only [frames, List.map_cons, List.flatten_cons, visit, cursor, out, rest,
          List.length_append, length_delimit] at hw ⊢
        omega
      have hnext := first _ ha (by omega)
      simpa [visit, List.append_assoc, out, rest] using
        ih (pre ++ delimit p) (acc ++ out) (advanceWithin g z) ps hnext
          (by simpa using hk) (by simpa only [len] using hspace)

private theorem traverse {g : Bits → Bits} (hg : IsPolyTime g) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ ps, f (frames ps) = visit g (frames ps) [] ps := by
  obtain ⟨q, hq⟩ := hg.length_bound
  let p : Polynomial ℕ := 2 * Polynomial.X * q.comp (4 * Polynomial.X + 2)
  let initial (x : Bits) := delimit (cursor x [] x []) ++ List.replicate (p.eval x.length) false
  have hi : IsPolyTime initial := polyPack
    (polyPack isPolyTime_id (polyPack (polyConst []) (polyPack isPolyTime_id (polyConst []))))
    (polySize p)
  have hs := (poly_advanceWithin hg).iterate 0 (fun z => by
    simp [advanceWithin, length_bitEncode_bits])
  have h := (((hi.comp hs).comp polyFirstFrame).comp polyAfterFrame).comp
    (polyAfterFrame.comp polyAfterFrame)
  refine ⟨_, h, fun ps => ?_⟩
  let x := frames ps
  have hn : ps.length ≤ x.length := length_le_length_flatten_delimit ps
  have hz : firstFrame (initial x) = cursor (frames ps) [] x [] := by simp [initial, x]
  have hk : ps.length ≤ (bitEncode (initial x)).length + 1 := by
    simp [initial, cursor, length_bitEncode_bits]
    omega
  have hw := visit_size hq x [] ps (by simp [x])
  have hsize : 2 * (visit g x [] ps).length ≤ p.eval x.length := by
    simp only [p, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add]
    nlinarith [Nat.mul_le_mul_right (q.eval (4 * x.length + 2)) hn]
  exact (cursor_run g _ x [] [] (initial x) ps hz hk (by
    change (delimit (cursor x [] x [])).length + 2 * (visit g x [] ps).length ≤ _
    simp only [initial, List.length_append, List.length_replicate]
    omega)).trans
    (List.nil_append _)

private def Realizes {A : Type} (v f : A → Bits) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ a, g (v a) = f a

private abbrev Numbers {A : Type} (v : A → Bits) (f : A → ℕ) :=
  Realizes v (fun a => encodeNat (f a))

private theorem Realizes.thenMap {A : Type} {v f : A → Bits} (h : Realizes v f)
    {g : Bits → Bits} (hg : IsPolyTime g) : Realizes v (g ∘ f) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨g ∘ r, hr.comp hg, fun a => congrArg g (he a)⟩

private theorem Realizes.liftFrom {A B : Type} {v : A → Bits} {w f : B → Bits}
    (q : A → B) (h : Realizes v (w ∘ q)) (hf : Realizes w f) : Realizes v (f ∘ q) := by
  obtain ⟨r, hr, he⟩ := hf
  simpa only [Function.comp_def, he] using h.thenMap hr

private theorem Realizes.pack {A : Type} {v f g : A → Bits} (h : Realizes v f)
    (k : Realizes v g) : Realizes v (fun a => delimit (f a) ++ g a) := by
  obtain ⟨f', hf, ef⟩ := h
  obtain ⟨g', hg, eg⟩ := k
  exact ⟨_, polyPack hf hg, by simp [ef, eg]⟩

private theorem Realizes.append {A : Type} {v f g : A → Bits} (h : Realizes v f)
    (k : Realizes v g) : Realizes v (fun a => f a ++ g a) := by
  obtain ⟨f', hf, ef⟩ := h
  obtain ⟨g', hg, eg⟩ := k
  exact ⟨_, polyAppend hf hg, by simp [ef, eg]⟩

private theorem Numbers.const {A : Type} (v : A → Bits) (n : ℕ) : Numbers v (fun _ => n) :=
  ⟨_, polyConst _, fun _ => rfl⟩

private theorem Numbers.add {A : Type} {v : A → Bits} {f g : A → ℕ} (h : Numbers v f)
    (k : Numbers v g) : Numbers v (fun a => f a + g a) := by
  obtain ⟨f', hf, ef⟩ := h
  obtain ⟨g', hg, eg⟩ := k
  exact ⟨_, polyEncodeAdd hf hg, by simp [ef, eg]⟩

private theorem Numbers.mul {A : Type} {v : A → Bits} {f g : A → ℕ} (h : Numbers v f)
    (k : Numbers v g) : Numbers v (fun a => f a * g a) := by
  obtain ⟨f', hf, ef⟩ := h
  obtain ⟨g', hg, eg⟩ := k
  exact ⟨_, polyEncodeMul hf hg, by simp [ef, eg]⟩

private abbrev Payloads := List Bits
private abbrev Point := Payloads × Bits × Payloads
private def whole (u : Point) := u.1 ++ u.2.1 :: u.2.2

private def viewPoint (u : Point) :=
  delimit (frames (whole u)) ++ (delimit (frames u.1) ++ (delimit u.2.1 ++ frames u.2.2))

private def collect {A : Type} (f : Point → A) (pre : Payloads) : Payloads → List A
  | [] => []
  | a :: ps => f (pre, a, ps) :: collect f (pre ++ [a]) ps

private theorem poly_collect {f : Point → Bits} (h : Realizes viewPoint f) :
    Realizes frames (fun ps => (collect f [] ps).flatten) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨k, hk, hs⟩ := traverse hg
  refine ⟨k, hk, fun ps => (hs ps).trans ?_⟩
  have eqv (pre ps : Payloads) :
      visit g (frames (pre ++ ps)) (frames pre) ps = (collect f pre ps).flatten := by
    induction ps generalizing pre with
    | nil => rfl
    | cons a ps ih =>
      have hval := he (pre, a, ps)
      simp only [visit, collect, List.flatten_cons]
      dsimp only [viewPoint, whole] at hval
      rw [hval]
      simpa [frames, List.append_assoc] using
        congrArg (f (pre, a, ps) ++ ·) (ih (pre ++ [a]))
  simpa [frames] using eqv [] ps

private def total (ps : Payloads) := (ps.map decodeNat).sum

private theorem parse_frames (ps : Payloads) : bitDecode (α := List ℕ) (frames ps) =
    some (ps.map decodeNat) := by
  rw [decode_list_nat, frames, undelimitBlocks_flatten_delimit]
  rfl

private theorem total_number : Numbers frames total := by
  refine ⟨_, MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, fun ps => ?_⟩
  simp [Function.comp_def, reduceToSubsetSum, parse_frames, Karp.encodeSS, total]

private theorem count_number : Numbers frames List.length := by
  obtain ⟨s, hs, he⟩ := total_number
  let one := encodeNat 1
  have hm : IsPolyTime (marks (delimit one)) := polyBlocks _ _ _
  refine ⟨_, hm.comp hs, fun ps => ?_⟩
  change s (marks (delimit one) (frames ps)) = _
  rw [frames, marks_frames, ← List.map_replicate (f := delimit)]
  change s (frames (List.replicate ps.length one)) = _
  rw [he]
  simp [total, one]

private theorem point_whole : Realizes viewPoint (frames ∘ whole) :=
  ⟨_, polyFirstFrame, by simp [viewPoint]⟩

private theorem point_pre : Realizes viewPoint (fun u => frames u.1) :=
  ⟨_, polyAfterFrame.comp polyFirstFrame, by simp [viewPoint]⟩

private theorem point_tail : Realizes viewPoint (fun u => frames u.2.2) :=
  ⟨_, (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame, by
    simp [viewPoint, Function.comp_def]⟩

private theorem point_value : Numbers viewPoint (fun u => decodeNat u.2.1) := by
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  refine ⟨_, polyEncodeAdd hp (polyConst (encodeNat 0)), ?_⟩
  simp [viewPoint, Function.comp_def]

private def rankOf (ps : Payloads) := radius ps.length (total ps)

private theorem rank_number : Numbers frames rankOf := by
  change Numbers frames (fun ps => ps.length * (total ps) ^ 2 + 1)
  simpa only [pow_two] using
    (count_number.mul (total_number.mul total_number)).add (Numbers.const frames 1)

private theorem sum_collect (f : Point → ℕ) (h : Numbers viewPoint f) :
    Numbers frames (fun ps => (collect f [] ps).sum) := by
  have hc := poly_collect (h.thenMap polyDelimit)
  have he (pre ps : Payloads) : (collect (delimit ∘ (fun u => encodeNat (f u))) pre ps).flatten =
      frames ((collect f pre ps).map encodeNat) := by
    induction ps generalizing pre with
    | nil => rfl
    | cons p ps ih => exact congrArg (delimit (encodeNat (f (pre, p, ps))) ++ ·) (ih _)
  obtain ⟨k, hk, hval⟩ := hc
  obtain ⟨s, hs, hsum⟩ := total_number
  refine ⟨_, hk.comp hs, fun ps => ?_⟩
  simp only [Function.comp_apply, hval, he, hsum, total, List.map_map]
  congr 2
  simp [Function.comp_def]

private def coefficient (u : Point) := (rankOf (whole u) + u.1.length) * (5 + 4 * u.2.2.length)

private theorem coeff_sum (pre ps : Payloads) :
    (collect coefficient pre ps).sum = base (rankOf (pre ++ ps) + pre.length) ps.length := by
  induction ps generalizing pre with
  | nil => rfl
  | cons a ps ih =>
    simp only [collect, List.sum_cons, ih, List.length_cons, base, coefficient, whole,
      List.length_append, List.append_assoc, List.singleton_append]
    simp only [List.length_nil, Nat.zero_add, Nat.add_assoc]
    exact Nat.add_comm ..

private theorem base_number : Numbers frames (fun ps => base (rankOf ps) ps.length) := by
  have hi := Realizes.liftFrom whole point_whole rank_number
  have hp := Realizes.liftFrom Prod.fst point_pre count_number
  have ht := Realizes.liftFrom (fun u : Point => u.2.2) point_tail count_number
  have hc : Numbers viewPoint coefficient :=
    Numbers.mul (Numbers.add hi hp)
      (Numbers.add (Numbers.const _ 5) (Numbers.mul (Numbers.const _ 4) ht))
  simpa [coeff_sum] using sum_collect coefficient hc

private theorem margin_number : Numbers frames (fun ps => margin ps.length (total ps)) :=
  ((Numbers.const frames 10).mul (((base_number.add rank_number).add count_number).add
    (Numbers.const _ 1))).mul (total_number.add (Numbers.const _ 1))

private theorem scale_number : Numbers frames (fun ps => scale ps.length (total ps)) :=
  margin_number.add total_number

private theorem budget_number : Numbers frames (fun ps => budget ps.length (total ps)) := by
  simpa [budget, rankOf, pow_two] using
    (((scale_number.mul scale_number).mul base_number).add
      (count_number.mul (total_number.mul total_number)))

private def rowBytes (u : Point) : Bits :=
  let ps := whole u
  let b := scale ps.length (total ps)
  let r := rankOf ps + u.1.length
  let a := decodeNat u.2.1
  delimit (bitEncode (job b r a false)) ++ delimit (bitEncode (job b r a true))

private theorem row_realized : Realizes viewPoint rowBytes := by
  let B (u : Point) := scale (whole u).length (total (whole u))
  let R (u : Point) := rankOf (whole u) + u.1.length
  let A (u : Point) := decodeNat u.2.1
  let Lo (u : Point) := margin (whole u).length (total (whole u)) + total u.1 + total u.2.2
  have hb : Numbers viewPoint B := Realizes.liftFrom whole point_whole scale_number
  have hr : Numbers viewPoint R := Numbers.add (Realizes.liftFrom whole point_whole rank_number)
    (Realizes.liftFrom Prod.fst point_pre count_number)
  have hlo : Numbers viewPoint Lo := Numbers.add
    (Numbers.add (Realizes.liftFrom whole point_whole margin_number)
      (Realizes.liftFrom Prod.fst point_pre total_number))
    (Realizes.liftFrom (fun u : Point => u.2.2) point_tail total_number)
  have hhi : Numbers viewPoint (fun u => B u + A u) := hb.add point_value
  have h := (((hb.add hlo).pack (hr.mul hlo)).thenMap polyDelimit).append
    (((hb.add hhi).pack (hr.mul hhi)).thenMap polyDelimit)
  convert h using 1
  funext u
  have he : Lo u + A u = B u := by
    dsimp [Lo, B, A, whole, scale, total]
    simp [List.map_append, List.sum_append]
    omega
  have hp (s : Bool) :
      job (B u) (R u) (A u) s =
        (B u + (if s then B u + A u else Lo u),
          R u * (if s then B u + A u else Lo u)) := by
    have hcast := job_cast (B u) (R u) (A u) (by omega) s
    apply Prod.ext
    · apply Int.ofNat_inj.mp
      rw [hcast.1]
      cases s <;> simp [proc] <;> omega
    · apply Int.ofNat_inj.mp
      rw [hcast.2, Nat.cast_mul]
      cases s <;> simp [weight]
      omega
  change delimit (bitEncode (job (B u) (R u) (A u) false)) ++
    delimit (bitEncode (job (B u) (R u) (A u) true)) = _
  rw [hp, hp]
  rfl

private theorem collect_jobs (pre ps : Payloads) :
    (collect rowBytes pre ps).flatten =
      bitEncode (jobs (scale (pre ++ ps).length (total (pre ++ ps)))
        (rankOf (pre ++ ps) + pre.length) (ps.map decodeNat)) := by
  induction ps generalizing pre with
  | nil => rfl
  | cons p ps ih =>
    simp only [collect, List.flatten_cons, rowBytes, whole, ih, List.map_cons, jobs,
      List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons, bitEncode_cons, Nat.add_assoc]
    ac_rfl

private theorem jobs_number : Realizes frames (fun ps =>
    bitEncode (jobs (scale ps.length (total ps)) (rankOf ps) (ps.map decodeNat))) := by
  simpa [collect_jobs] using poly_collect row_realized

private theorem processing_sum (b r : ℕ) (xs : List ℕ) (ha : ∀ x ∈ xs, x ≤ b) :
    ((jobs b r xs).map Prod.fst).sum = 4 * b * xs.length := by
  induction xs generalizing r with
  | nil => simp [jobs]
  | cons a xs ih =>
    simp only [jobs, List.map_cons, List.sum_cons, List.length_cons,
      ih (r + 1) (fun x hx => ha x (List.mem_cons_of_mem _ hx)), Nat.mul_add, Nat.mul_one]
    have h := ha a List.mem_cons_self
    have h₁ := (job_cast b r a h true).1
    have h₂ := (job_cast b r a h false).1
    simp [proc] at h₁ h₂
    omega

private theorem encoded_instance : Realizes frames (fun ps => bitEncode (instanceOf
    (ps.map decodeNat))) := by
  let m := (Numbers.const frames 3).mul scale_number
  have hd := m.add (((Numbers.const frames 4).mul scale_number).mul count_number)
  have hj := (m.pack (budget_number.add (Numbers.const frames 1))).pack jobs_number
  have h := hj.pack (hd.pack budget_number)
  convert h using 1
  funext ps
  let xs := ps.map decodeNat
  have hb (x : ℕ) (hx : x ∈ xs) : x ≤ scale ps.length (total ps) :=
    (List.le_sum_of_mem hx).trans (by change total ps ≤ _; simp [scale])
  have hsum := processing_sum (scale ps.length (total ps)) (rankOf ps) xs hb
  simp only [xs, List.length_map, rankOf, total] at hsum
  simp only [instanceOf, anchored, List.length_map, hsum]
  rfl

private theorem fromPartition : PolyManyOneRed partitionDec
    weightedEarlinessTardinessCommonDueDateDec := by
  classical
  obtain ⟨f, hf, he⟩ := encoded_instance
  let reduce (x : Bits) := if (bitDecode (α := List ℕ) x).isSome then f x else []
  refine ⟨reduce, polyIte (polyDecodable_list polyDecodable_nat id isPolyTime_id) hf
    (polyConst []), fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp only [partitionDec, hx, reduce, Option.isSome_none, Bool.false_eq_true,
      ite_false]; rfl
  | some xs =>
    have h' := hx
    rw [decode_list_nat] at h'
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h'
    have hframe : x = frames ps := blocks_decode_sound hps
    subst x
    simp only [partitionDec, hx, reduce, Option.isSome_some, ite_true, he,
      weightedEarlinessTardinessCommonDueDateDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    simpa [PartitionFeasible, Nat.mul_comm] using (instance_correct (ps.map decodeNat)).symm

/-- **SAT reduces to WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Hall and Posner (1991). -/
public theorem satDec_polyManyOneRed_weightedEarlinessTardinessCommonDueDate :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weightedEarlinessTardinessCommonDueDateDec
    := PolyManyOneRed.trans
      (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
      fromPartition

end MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate
