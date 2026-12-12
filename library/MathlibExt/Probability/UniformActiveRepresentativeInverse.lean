/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Independent activations with a single representative

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, p. 24; §2.3.3, selecting among multiple witnesses, pp. 29–30. Vadhan uses
finite sampling and tagged witnesses. The uniform active representative protocol and its
quantitative identifiability are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UniformActiveRepresentativeInverse
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Representative odds relative to silence.** If the active set is nonempty,
announce one uniformly chosen member. Under independent positive activation odds $z_i$,
the probability of a particular set divided by the silence probability is the product
of its members' odds. Share that set mass equally across all announced members.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, p. 24; §2.3.3, selecting among multiple witnesses, pp. 29–30. Vadhan
considers ordinary finite sampling and multiple witnesses. The single active representative
readout is defined here. -/
noncomputable def share (z : I → ℝ) (i : I) :=
  ∑ S : Finset I,if i∈S then (∏ j ∈ S,z j)/(S.card:ℝ) else 0

/-- **One representative and silence identify all independent activation odds.**
Compare two strictly positive odds tables on the same finite label set. Pair each change
in a normalized announcement mass with the corresponding log-odds change. This sum is
bounded below by the sum of the single-label products of odds changes and log-odds changes. It is
strictly positive unless the odds agree everywhere. Thus the representative distribution
with the silence probability suffices; neither active sets nor their sizes are observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, p. 24; §2.3.3, selecting among multiple witnesses, pp. 29–30. Vadhan
describes finite sampling and tagged occurrences. The logarithmic separation bound for the
active-set observation is proved here. -/
theorem recover (x y : I → ℝ) (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    let l := fun i ↦ Real.log (x i)-Real.log (y i)
    let E := ∑ i,(share x i-share y i)*l i
    (∑ i,(x i-y i)*l i) ≤ E ∧ (E=0 ↔ x=y) ∧ (share x=share y ↔ x=y) := by
  classical
  intro l E
  let v := fun (S : Finset I) ↦ ∏ i ∈ S,x i
  let w := fun (S : Finset I) ↦ ∏ i ∈ S,y i
  let loss := fun S : Finset I ↦ (v S-w S)*(Real.log (v S)-Real.log (w S))/(S.card:ℝ)
  have mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 ≤ (a-b)*(Real.log a-Real.log b) := by
    rcases le_total b a with e|e
    · exact mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (Real.log_le_log hb e))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e)
        (sub_nonpos.mpr (Real.log_le_log ha e))
  have nn S : 0 ≤ loss S := div_nonneg (mono _ _ (prod_pos (fun i _ ↦ px i))
    (prod_pos (fun i _ ↦ py i))) (Nat.cast_nonneg _)
  have expand : E=∑ S : Finset I,loss S := by
    dsimp only [E,share]; simp_rw [← sum_sub_distrib,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    have cell i : ((if i∈S then v S/(S.card:ℝ) else 0)-(if i∈S then w S/(S.card:ℝ) else 0))*l i=
        if i∈S then ((v S-w S)/(S.card:ℝ))*l i else 0 := by by_cases h : i∈S <;> simp [h,sub_div]
    simp_rw [show ∀ i,((if i∈S then (∏ j ∈ S,x j)/(S.card:ℝ) else 0)-
      (if i∈S then (∏ j ∈ S,y j)/(S.card:ℝ) else 0))*l i=_ from cell]
    rw [sum_ite_mem,univ_inter,← mul_sum]
    dsimp only [loss,l]; rw [sum_sub_distrib,← Real.log_prod (fun i _ ↦ (px i).ne'),
      ← Real.log_prod (fun i _ ↦ (py i).ne')]; dsimp only [v,w]; ring
  have single i : loss {i}=(x i-y i)*l i := by simp [loss,v,w,l]
  have low : (∑ i,(x i-y i)*l i) ≤ E := by
    rw [expand,← sum_congr rfl (fun i _ ↦ single i)]
    let T := (univ : Finset I).image (fun i ↦ ({i} : Finset I))
    have eq : (∑ S ∈ T,loss S)=∑ i,loss {i} := sum_image (fun i _ j _ e ↦ singleton_injective e)
    rw [← eq]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ ↦ nn S)
  have zero : E=0 ↔ x=y := by
    constructor
    · intro eq; rw [eq] at low; funext i
      have le := single_le_sum (s := univ) (fun j _ ↦ mono _ _ (px j) (py j)) (mem_univ i)
      have z := le_antisymm (le.trans low) (mono _ _ (px i) (py i))
      rcases mul_eq_zero.mp z with e|e
      · exact sub_eq_zero.mp e
      · exact Real.log_injOn_pos (px i) (py i) (sub_eq_zero.mp e)
    · rintro rfl; simp [E]
  refine ⟨low,zero,⟨?_,?_⟩⟩
  · intro eq; apply zero.mp; simp [E,eq]
  · rintro rfl; rfl

end MathlibExt.Probability.UniformActiveRepresentativeInverse
