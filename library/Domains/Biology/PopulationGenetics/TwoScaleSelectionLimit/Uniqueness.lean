/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.FiniteLaws
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Separation

/-!
# Uniqueness in law

Induct over finite sets of observation times in increasing order. To insert a new final
time start the moment equations at the previous maximum. Multiplying by a further moment
there just concatenates two lists, and for an empty history the initial law supplies it.
-/

open MeasureTheory Set Filter
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {w θ σ ρ : ℝ} {ν : State} {P Q : ProbabilityMeasure CPath}

private lemma timeProduct_bound (S : Finset ℝ≥0) (l : ℝ≥0 → List ℕ) (p : CPath) :
    ‖timeProduct S l p‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [timeProduct]
  | insert t S ht ih =>
    rw [timeProduct, Finset.prod_insert ht, norm_mul, Real.norm_eq_abs (word _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (word_bound _ _)).trans ih

private lemma timeProduct_past (S : Finset ℝ≥0) (l : ℝ≥0 → List ℕ)
    (ℱ : Filtration ℝ≥0 (borel CPath)) (ha : StronglyAdapted ℱ (fun u (p : CPath) => p u)) :
    Measurable[ℱ (S.sup id)] (timeProduct S l) := by
  have hm (u) (hu : u ∈ S) : Measurable[ℱ (S.sup id)] (fun p : CPath => word (l u) (p u)) :=
    ((continuous_word _).comp_stronglyMeasurable
      (ha.stronglyMeasurable_le (Finset.le_sup (f := id) hu))).measurable
  exact Finset.measurable_fun_prod S hm

private lemma last_time (S : Finset ℝ≥0) (l : ℝ≥0 → List ℕ) (a : List ℕ)
    (hp : ∀ᵐ p ∂(P : Measure CPath), p 0 = ν) (hq : ∀ᵐ p ∂(Q : Measure CPath), p 0 = ν)
    (ih : ∀ g, (∫ p, timeProduct S g p ∂(P : Measure CPath)) =
      ∫ p, timeProduct S g p ∂(Q : Measure CPath)) :
    (∫ p, timeProduct S l p * word a (p (S.sup id)) ∂(P : Measure CPath)) =
      ∫ p, timeProduct S l p * word a (p (S.sup id)) ∂(Q : Measure CPath) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have he {M : ProbabilityMeasure CPath} (h : ∀ᵐ p ∂(M : Measure CPath), p 0 = ν) :
        (∫ p, word a (p 0) ∂(M : Measure CPath)) = word a ν :=
      integral_eq_const (h.mono fun p hp => congrArg (word a) hp)
    simpa [timeProduct] using (he hp).trans (he hq).symm
  let s := S.sup id
  have hs : s ∈ S := by simpa [s] using Finset.sup_mem_of_nonempty (f := id) hS
  let g := Function.update l s (l s ++ a)
  have he (p : CPath) : timeProduct S l p * word a (p (S.sup id)) = timeProduct S g p := by
    have hprod : (∏ u ∈ S.erase s, word (g u) (p u)) = ∏ u ∈ S.erase s, word (l u) (p u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [show g u = l u from Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _]
    unfold timeProduct
    rw [← S.mul_prod_erase _ hs, ← S.mul_prod_erase (fun u => word (g u) (p u)) hs, hprod]
    rw [show g s = l s ++ a from Function.update_self _ _ _, word_append]
    change word (l s) (p s) * _ * word a (p s) = _
    ring
  simp_rw [he]
  exact ih g

/-- For nonnegative `w, θ, σ, ρ`, any two continuous Fleming–Viot path laws with the same
initial state `ν` coincide. Their witnessing filtrations need not be the same. -/
public theorem law_unique (hw : 0 ≤ w) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (hP : IsFlemingViotLaw w θ σ ρ ν P) (hQ : IsFlemingViotLaw w θ σ ρ ν Q) : P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_timeProduct
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro l; simp [timeProduct]
  | insert t S ht ih =>
    intro l
    have hnot : t ∉ S := fun h => (ht t h).false
    have hst : S.sup id ≤ t := Finset.sup_le_iff.mpr fun u hu => (ht u hu).le
    have he := propagate hP hQ hw hθ hσ hρ hst (timeProduct_past S l)
      (timeProduct_bound S l) (fun a => last_time S l a hP.1 hQ.1 ih) (l t)
    have heq (p) : timeProduct (insert t S) l p = timeProduct S l p * word (l t) (p t) := by
      rw [timeProduct, Finset.prod_insert hnot, mul_comm]
      rfl
    simp_rw [heq]
    exact he

end Domains.Biology.PopulationGenetics.TwoScaleSelection
