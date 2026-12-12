/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.DarbouxIntegral
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rearranging a Riemann integrable step by an involution -/

public section

open Set Function

namespace MathlibExt.Analysis.Integration

private noncomputable def stepHalf (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

private lemma step_low {x : ℝ} (hx : x < 1 / 2) : stepHalf x = 0 := by
  simp only [stepHalf, hx, ite_true]

private lemma step_high {x : ℝ} (hx : 1 / 2 ≤ x) : stepHalf x = 1 := by
  simp only [stepHalf, not_lt.mpr hx, ite_false]

private lemma step_range (x : ℝ) : stepHalf x ∈ ({0, 1} : Set ℝ) := by
  unfold stepHalf
  split <;> simp

-- The only cell where the step oscillates has width `1 / 2 - u`.
private noncomputable def narrowPartition (u : ℝ) (hu : 0 < u) (hu' : u < 1 / 2) :
    Partition 0 1 where
  n := 3
  points := ![0, u, 1 / 2, 1]
  ordered := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hu
    · exact hu'
    · exact (by norm_num : (1 / 2 : ℝ) < 1)
  first := rfl
  last := rfl

private lemma step_integrable : RiemannIntegrable stepHalf 0 1 := by
  have h01 (x : ℝ) : 0 ≤ stepHalf x ∧ stepHalf x ≤ 1 := by unfold stepHalf; split <;> norm_num
  apply riemannIntegrable_of_forall_exists_sub_lt
  · exact ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (h01 x).1⟩
  · exact ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (h01 x).2⟩
  intro ε hε
  let d := min (ε / 2) (1 / 4)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  let u := 1 / 2 - d
  have hu : 0 < u := by dsimp [u, d]; linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
  have hu' : u < 1 / 2 := by dsimp [u]; linarith
  have low : stepHalf '' Icc 0 u = {0} := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact step_low (hx.2.trans_lt hu')
    · simpa only [singleton_subset_iff] using
        (show (0 : ℝ) ∈ stepHalf '' Icc 0 u from ⟨0, ⟨le_rfl, hu.le⟩, by norm_num [stepHalf]⟩)
  have high : stepHalf '' Icc (1 / 2) 1 = {1} := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact step_high hx.1
    · rw [singleton_subset_iff]
      exact ⟨1, by norm_num [mem_Icc], by norm_num [stepHalf]⟩
  have middle : stepHalf '' Icc u (1 / 2) = {0, 1} := by
    apply Subset.antisymm
    · rintro _ ⟨x, _, rfl⟩; exact step_range x
    · rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨u, ⟨le_rfl, hu'.le⟩, step_low hu'⟩,
        ⟨1 / 2, ⟨hu'.le, le_rfl⟩, step_high le_rfl⟩⟩
  refine ⟨narrowPartition u hu hu', ?_⟩
  unfold upperDarbouxSum lowerDarbouxSum
  dsimp only [narrowPartition]
  erw [Fin.sum_univ_three, Fin.sum_univ_three]
  change sSup (stepHalf '' Icc 0 u) * (u - 0) + sSup (stepHalf '' Icc u (1 / 2)) * (1 / 2 - u) +
      sSup (stepHalf '' Icc (1 / 2) 1) * (1 - 1 / 2) -
      (sInf (stepHalf '' Icc 0 u) * (u - 0) + sInf (stepHalf '' Icc u (1 / 2)) * (1 / 2 - u) +
      sInf (stepHalf '' Icc (1 / 2) 1) * (1 - 1 / 2)) < ε
  rw [low, high, middle, csSup_pair, csInf_pair]
  norm_num [u]
  linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]

private noncomputable def rearrange (x : ℝ) : ℝ := open Classical in
  if Irrational x then x else 1 - x

private lemma rearrange_rat (q : ℚ) : rearrange q = 1 - (q : ℝ) := by
  simp [rearrange, q.not_irrational]

private lemma rearrange_involutive : Involutive rearrange := by
  intro x
  by_cases hx : Irrational x
  · simp [rearrange, hx]
  · obtain ⟨q, rfl⟩ := not_not.mp (show ¬¬x ∈ range ((↑) : ℚ → ℝ) from hx)
    rw [rearrange_rat, ← Rat.cast_one, ← Rat.cast_sub, rearrange_rat]
    push_cast
    ring

-- In either half of any open cell, rationals and irrationals land on opposite sides.
private lemma both_values {a b : ℝ} (hab : a < b) :
    (stepHalf ∘ rearrange) '' Icc a b = {0, 1} := by
  apply Subset.antisymm
  · rintro _ ⟨x, _, rfl⟩; exact step_range _
  rw [insert_subset_iff, singleton_subset_iff]
  by_cases ha : a < 1 / 2
  · have h := lt_min hab ha
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    obtain ⟨x, hx, hax, hxb⟩ := exists_irrational_btwn h
    have h₁ := lt_min_iff.mp hq'
    have h₂ := lt_min_iff.mp hxb
    refine ⟨⟨x, ⟨hax.le, h₂.1.le⟩, ?_⟩, ⟨q, ⟨hq.le, h₁.1.le⟩, ?_⟩⟩
    · simpa only [comp_apply, rearrange, hx, ite_true] using (step_low h₂.2)
    · rw [comp_apply, rearrange_rat]
      exact step_high (by linarith [h₁.2])
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
    obtain ⟨x, hx, hax, hxb⟩ := exists_irrational_btwn hab
    refine ⟨⟨q, ⟨hq.le, hq'.le⟩, ?_⟩, ⟨x, ⟨hax.le, hxb.le⟩, ?_⟩⟩
    · rw [comp_apply, rearrange_rat]
      exact step_low (by linarith)
    · simp only [comp_apply, rearrange, hx, ite_true]
      exact step_high (by linarith)

/-- **A bijective rearrangement can destroy Riemann integrability.** On $[0,1]$ let $f$ be zero
below $1/2$ and one from $1/2$ onward. This step is Riemann integrable. There is an involution
of the real line fixing all irrational numbers and restricting to a bijection of $[0,1]$ with
itself for which the lower and upper Darboux integrals of $f\circ g$ on $[0,1]$ are $0$ and $1$,
respectively.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.1, Exercise 5.1.14, p. 190, for an integrable function and an interval bijection
with nonintegrable composition. The step, the stated properties of the involution, and the
Darboux values are derived here. -/
theorem exists_involution_separating_darboux_integrals :
    let f := fun x : ℝ => if x < 1 / 2 then (0 : ℝ) else 1
    RiemannIntegrable f 0 1 ∧ ∃ g : ℝ → ℝ, Involutive g ∧ BijOn g (Icc 0 1) (Icc 0 1) ∧
      (∀ x, Irrational x → g x = x) ∧ lowerDarbouxIntegral (f ∘ g) 0 1 = 0 ∧
      upperDarbouxIntegral (f ∘ g) 0 1 = 1 := by
  have hm : MapsTo rearrange (Icc 0 1) (Icc 0 1) := by
    intro x hx; unfold rearrange; split
    · exact hx
    · constructor <;> linarith [hx.1, hx.2]
  refine ⟨step_integrable, rearrange, rearrange_involutive,
    ⟨hm, rearrange_involutive.injective.injOn, fun x hx => ⟨_, hm hx, rearrange_involutive x⟩⟩,
    fun x hx => by simp [rearrange, hx], ?_⟩
  let : Nonempty (Partition 0 1) := ⟨narrowPartition (1 / 4) (by norm_num) (by norm_num)⟩
  have cells (P : Partition 0 1) (i : Fin P.n) :=
    both_values (P.ordered (Fin.castSucc_lt_succ (i := i)))
  change lowerDarbouxIntegral (stepHalf ∘ rearrange) 0 1 = _ ∧
    upperDarbouxIntegral (stepHalf ∘ rearrange) 0 1 = _
  constructor
  · simp only [lowerDarbouxIntegral, lowerDarbouxSum, cells, csInf_pair]
    simp
  · simp only [upperDarbouxIntegral, upperDarbouxSum, cells, csSup_pair]
    simp only [sup_eq_right.mpr zero_le_one, one_mul, Partition.sum_sub_eq, sub_zero, ciInf_const]

end MathlibExt.Analysis.Integration
