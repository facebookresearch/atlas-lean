/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.WLOG
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Threshold layers and correlated sampling

Two finite tools for rounding: the layer-cake decomposition of a finite set of nonnegative
thresholds, and a finite form of correlated sampling (choosing the first element of a random
order drawn proportionally to positive weights hits a subset `D` of `C` first with probability
`w(D) / w(C)`), stated as the existence of a good order.

## References

* [I. Dinur and D. Steurer, *Analytical approach to parallel repetition* (§4.1.2, Lemma
  4.3)][dinur2014analytical]: the threshold-rounding step.
* [I. Dinur and D. Steurer, *Analytical approach to parallel repetition* (§4.1.3, Lemma
  4.4)][dinur2014analytical]: correlated sampling.
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case* (§5, the proof
  of Lemma 5.2, pp. 152–153)][holenstein2009parallel]: the first accepted sample falls in a
  subregion with probability equal to its share of the weight.
-/

@[expose] public section

open Finset

namespace Cslib.Complexity.Hastad.ParallelRepetition

/-- **Predecessor threshold.** `predIn T t = max (0, max {s ∈ T | s < t})`. -/
noncomputable def predIn (T : Finset ℝ) (t : ℝ) : ℝ := (T.filter (· < t)).fold max 0 id

/-- For `t ≥ 0`, `predIn T t ≤ t`. -/
lemma predIn_le (T : Finset ℝ) {t : ℝ} (ht : 0 ≤ t) : predIn T t ≤ t := by
  unfold predIn
  rw [Finset.fold_max_le]
  exact ⟨ht, fun x hx => (mem_filter.1 hx).2.le⟩

/-- `predIn T t ≥ 0`. -/
lemma predIn_nonneg (T : Finset ℝ) (t : ℝ) : 0 ≤ predIn T t := by
  unfold predIn
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

/-- **Layer-cake decomposition.** For a finite set `T` of nonnegative reals and `c ∈ T`,
`∑ t ∈ T with t ≤ c, (t - predIn T t) = c`. -/
theorem layer_sum (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t) {c : ℝ} (hc : c ∈ T) :
    ∑ t ∈ T, (if t ≤ c then t - predIn T t else 0) = c := by
  induction T using Finset.induction_on_max generalizing c with
  | empty => simp at hc
  | insert M T hlt ih =>
    have hMT : M ∉ T := fun h => lt_irrefl _ (hlt M h)
    have hT' : ∀ t ∈ T, 0 ≤ t := fun t ht => hT t (mem_insert_of_mem ht)
    have hpred : ∀ t ∈ T, predIn (insert M T) t = predIn T t := by
      intro t ht
      unfold predIn
      rw [filter_insert, ite_eq_right (not_lt.2 (hlt t ht).le)]
    have hpredM : predIn (insert M T) M = T.fold max 0 id := by
      unfold predIn
      rw [filter_insert, ite_eq_right (lt_irrefl M)]
      congr 1
      exact filter_true_of_mem fun t ht => hlt t ht
    rw [sum_insert hMT]
    have hrest : ∀ c', ∑ t ∈ T, (if t ≤ c' then t - predIn (insert M T) t else 0) =
        ∑ t ∈ T, (if t ≤ c' then t - predIn T t else 0) := fun c' =>
      sum_congr rfl fun t ht => by rw [hpred t ht]
    rw [hrest]
    rcases mem_insert.1 hc with rfl | hcT
    · rw [ite_eq_left le_rfl, hpredM]
      rcases T.eq_empty_or_nonempty with hE | hne
      · subst hE; simp
      · set m := T.max' hne
        have hm : m ∈ T := max'_mem T hne
        have hall : ∀ t ∈ T, t ≤ m := fun t ht => le_max' T t ht
        have h1 : ∑ t ∈ T, (if t ≤ c then t - predIn T t else 0) =
            ∑ t ∈ T, (if t ≤ m then t - predIn T t else 0) :=
          sum_congr rfl fun t ht => by
            rw [ite_eq_left (hlt t ht).le, ite_eq_left (hall t ht)]
        have hfold : T.fold max 0 id = m := by
          apply le_antisymm
          · rw [Finset.fold_max_le]; exact ⟨hT' m hm, fun t ht => hall t ht⟩
          · rw [Finset.le_fold_max]; exact Or.inr ⟨m, hm, le_rfl⟩
        rw [h1, ih hT' hm, hfold]
        ring
    · rw [ite_eq_right (not_le.2 (hlt c hcT)), zero_add, ih hT' hcT]

end Cslib.Complexity.Hastad.ParallelRepetition

open Finset

namespace Cslib.Complexity.Hastad.ParallelRepetition

variable {ι : Type*}

/-- **First-hit indicator.** `hit C D l = 1` if the first element of `l` satisfying `C` exists and
satisfies `D`, and `0` otherwise. -/
def hit (C D : ι → Prop) [DecidablePred C] [DecidablePred D] : List ι → ℝ
  | [] => 0
  | b :: l => if C b then (if D b then 1 else 0) else hit C D l

/-- **Weight of a predicate.** `wsum wt S P = ∑ i ∈ S with P i, wt i`. -/
noncomputable def wsum (wt : ι → ℝ) (S : Finset ι) (P : ι → Prop) [DecidablePred P] : ℝ :=
  ∑ i ∈ S, if P i then wt i else 0

/-- Weight sums over positive weights are nonnegative. -/
lemma wsum_nonneg (wt : ι → ℝ) (S : Finset ι) (hw : ∀ i ∈ S, 0 < wt i) (P : ι → Prop)
    [DecidablePred P] : 0 ≤ wsum wt S P :=
  sum_nonneg fun i hi => by split_ifs <;> first | exact (hw i hi).le | rfl

/-- Weight sums are monotone in the predicate. -/
lemma wsum_mono (wt : ι → ℝ) (S : Finset ι) (hw : ∀ i ∈ S, 0 < wt i) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i, P i → Q i) :
    wsum wt S P ≤ wsum wt S Q :=
  sum_le_sum fun i hi => by
    by_cases hP : P i
    · simp [hP, hPQ i hP]
    · by_cases hQ : Q i
      · simp [hP, hQ, (hw i hi).le]
      · simp [hP, hQ]

variable [DecidableEq ι]

/-- Averaging identity behind correlated sampling: picking the first element `b` with
probability proportional to `wt b` and recursing gives first-hit probability `w(D)/w(C)`. -/
lemma pick_first_identity (wt : ι → ℝ) (S : Finset ι) (hw : ∀ i ∈ S, 0 < wt i)
    (C D : ι → Prop) [DecidablePred C] [DecidablePred D] (hDC : ∀ i, D i → C i) :
    ∑ b ∈ S, wt b * (if C b then (if D b then 1 else 0) else
        wsum wt (S.erase b) D / wsum wt (S.erase b) C) =
      (∑ b ∈ S, wt b) * (wsum wt S D / wsum wt S C) := by
  set d := wsum wt S D
  set c := wsum wt S C
  have hdc : d ≤ c := wsum_mono wt S hw D C hDC
  have hd0 : 0 ≤ d := wsum_nonneg wt S hw D
  have herase : ∀ b ∈ S, ¬ C b → wsum wt (S.erase b) D = d ∧ wsum wt (S.erase b) C = c := by
    intro b _ hb
    have hDb : ¬ D b := fun h => hb (hDC b h)
    exact ⟨sum_erase S (by simp [hDb]), sum_erase S (by simp [hb])⟩
  have h1 : ∀ b ∈ S, wt b * (if C b then (if D b then 1 else 0) else
        wsum wt (S.erase b) D / wsum wt (S.erase b) C) =
      (if D b then wt b else 0) + (if C b then 0 else wt b) * (d / c) := by
    intro b hb
    by_cases hC : C b
    · by_cases hD : D b <;> simp [hC, hD]
    · have hDb : ¬ D b := fun h => hC (hDC b h)
      obtain ⟨e1, e2⟩ := herase b hb hC
      simp [hC, hDb, e1, e2]
  rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul]
  have hsplit : ∑ b ∈ S, (if C b then 0 else wt b) = (∑ b ∈ S, wt b) - c := by
    have : ∀ b ∈ S, (if C b then 0 else wt b) = wt b - (if C b then wt b else 0) := by
      intro b _; split_ifs <;> ring
    rw [sum_congr rfl this, sum_sub_distrib]
    rfl
  rw [hsplit]
  change d + _ = _
  rcases hd0.eq_or_lt with h | h
  · rw [← h]; simp
  · have hc : c ≠ 0 := (lt_of_lt_of_le h hdc).ne'
    field_simp
    ring

omit [DecidableEq ι] in
/-- **Correlated sampling, finite form.** Let `S` be a finite set with positive weights `wt`, and
for each `j` in a finite index set let `D j ⊆ C j` and `c j ≥ 0`. Write `w(P)` for the total weight
of the elements of `S` satisfying `P`, and call `j` hit by a list `l` when the first entry of `l`
that satisfies `C j` exists and satisfies `D j`. Then some list `l` satisfies
`∑_j c j · w(D j) / w(C j) ≤ ∑_j c j · [j is hit by l]`, a ratio with `w(C j) = 0` read as `0`. -/
theorem exists_list_hit {J : Type*} [Fintype J] (wt : ι → ℝ) (C D : J → ι → Prop)
    [∀ j, DecidablePred (C j)] [∀ j, DecidablePred (D j)] (hDC : ∀ j i, D j i → C j i) :
    ∀ S : Finset ι, (∀ i ∈ S, 0 < wt i) → ∀ c : J → ℝ, (∀ j, 0 ≤ c j) →
      ∃ l : List ι, ∑ j, c j * (wsum wt S (D j) / wsum wt S (C j)) ≤
        ∑ j, c j * hit (C j) (D j) l := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hw c hc
  rcases S.eq_empty_or_nonempty with hE | hne
  · subst hE
    exact ⟨[], by simp [wsum, hit]⟩
  -- recursive choices
  have hsub : ∀ b ∈ S, ∃ l : List ι,
      ∑ j, (if C j b then 0 else c j) *
          (wsum wt (S.erase b) (D j) / wsum wt (S.erase b) (C j)) ≤
        ∑ j, (if C j b then 0 else c j) * hit (C j) (D j) l := by
    intro b hb
    exact ih (S.erase b) (erase_ssubset hb) (fun i hi => hw i (mem_of_mem_erase hi))
      (fun j => if C j b then 0 else c j) (fun j => by split_ifs <;> first | rfl | exact hc j)
  choose! L hL using hsub
  set Wt := ∑ b ∈ S, wt b
  have hWt : 0 < Wt := sum_pos (fun b hb => hw b hb) hne
  set target := ∑ j, c j * (wsum wt S (D j) / wsum wt S (C j))
  set V : ι → ℝ := fun b => ∑ j, c j * (if C j b then (if D j b then 1 else 0) else
        wsum wt (S.erase b) (D j) / wsum wt (S.erase b) (C j))
  have havg : ∑ b ∈ S, wt b * V b = Wt * target := by
    simp only [V, mul_sum, target]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have := pick_first_identity wt S hw (C j) (D j) (hDC j)
    calc ∑ b ∈ S, wt b * (c j * _) = c j * ∑ b ∈ S, wt b * (if C j b then
          (if D j b then 1 else 0) else
          wsum wt (S.erase b) (D j) / wsum wt (S.erase b) (C j)) := by
          rw [mul_sum]; refine sum_congr rfl fun b _ => by ring
      _ = _ := by rw [this]; ring
  have hle : ∑ b ∈ S, wt b * target ≤ ∑ b ∈ S, wt b * V b := by
    rw [havg, ← sum_mul]
  obtain ⟨b, hb, hbV⟩ := exists_le_of_sum_le hne hle
  have htV : target ≤ V b := le_of_mul_le_mul_left hbV (hw b hb)
  refine ⟨b :: L b, htV.trans ?_⟩
  have hLb := hL b hb
  simp only [V, hit]
  have : ∀ j, c j * (if C j b then (if D j b then 1 else 0) else
        wsum wt (S.erase b) (D j) / wsum wt (S.erase b) (C j)) =
      c j * (if C j b then (if D j b then 1 else 0) else 0) +
        (if C j b then 0 else c j) * (wsum wt (S.erase b) (D j) / wsum wt (S.erase b) (C j)) := by
    intro j; split_ifs <;> ring
  have h2 : ∀ j, c j * (if C j b then (if D j b then 1 else 0) else hit (C j) (D j) (L b)) =
      c j * (if C j b then (if D j b then 1 else 0) else 0) +
        (if C j b then 0 else c j) * hit (C j) (D j) (L b) := by
    intro j; split_ifs <;> ring
  rw [sum_congr rfl fun j _ => this j, sum_congr rfl fun j _ => h2 j, sum_add_distrib,
    sum_add_distrib]
  exact add_le_add_right hLb _

end Cslib.Complexity.Hastad.ParallelRepetition
