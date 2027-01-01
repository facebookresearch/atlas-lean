/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Products

/-!
# Propagation of weighted moment identities

Fix the weight at the initial time. The right derivatives of the weighted expectations
satisfy the same moment hierarchy as the generator on states. Bounded uniqueness then
propagates agreement of all moments to every later time.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- A product of positive moments has absolute value at most one on each state. -/
public lemma word_bound (l : List ℕ) (x : State) : |word l x| ≤ 1 := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [word, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (powerMoment_bound a x)).trans ih

variable {w θ σ ρ : ℝ} {ν : State} {P Q : ProbabilityMeasure CPath}
    {W : CPath → ℝ} (hw : Measurable W) (hb : ∀ p, ‖W p‖ ≤ 1)

private def discrepancy (P Q : ProbabilityMeasure CPath) (W : CPath → ℝ) (t : ℝ) (F : State → ℝ) :=
  (∫ p, W p * F (p t.toNNReal) ∂(P : Measure CPath)) -
    ∫ p, W p * F (p t.toNNReal) ∂(Q : Measure CPath)

include hw hb in
private lemma row_discrepancy (P Q : ProbabilityMeasure CPath) (t : ℝ) (l : List ℕ)
    (σ γ β : ℝ) : discrepancy P Q W t (fun x => momentRow σ γ β l (fun u => word u x)) =
      momentRow σ γ β l (fun u => discrepancy P Q W t (word u)) := by
  let val := fun (A : (List ℕ → ℝ) → ℝ) (x : State) => A (fun u => word u x)
  let d := fun u => discrepancy P Q W t (word u)
  let R := fun A => Continuous (val A) ∧ discrepancy P Q W t (val A) = A d
  have hi (S : ProbabilityMeasure CPath) (A) (hA : Continuous (val A)) :
      Integrable (fun p => W p * val A (p t.toNNReal)) (S : Measure CPath) :=
    (state_integrable hA _).bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hb)
  suffices h : R (momentRow σ γ β l) from h.2
  refine (row_induction R (fun u => ⟨continuous_word u, rfl⟩) ?_ ?_ ?_ σ γ β).2 l
  · rintro A B ⟨hA, ha⟩ ⟨hB, hb'⟩
    refine ⟨hA.add hB, ?_⟩
    change discrepancy P Q W t (fun x => val A x + val B x) = A d + B d
    rw [← ha, ← hb']
    simp only [discrepancy, mul_add, integral_add (hi P A hA) (hi P B hB),
      integral_add (hi Q A hA) (hi Q B hB)]
    ring
  · rintro A B ⟨hA, ha⟩ ⟨hB, hb'⟩
    refine ⟨hA.sub hB, ?_⟩
    change discrepancy P Q W t (fun x => val A x - val B x) = A d - B d
    rw [← ha, ← hb']
    simp only [discrepancy, mul_sub, integral_sub (hi P A hA) (hi P B hB),
      integral_sub (hi Q A hA) (hi Q B hB)]
    ring
  · rintro c A ⟨hA, ha⟩
    refine ⟨continuous_const.mul hA, ?_⟩
    change discrepancy P Q W t (fun x => c * val A x) = c * A d
    rw [← ha]
    simp only [discrepancy, mul_left_comm (W _) c, integral_const_mul, mul_sub]

private lemma word_deriv {ℱ : Filtration ℝ≥0 (borel CPath)}
    (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t))
    (h : ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc 0 1) →
      Scalar (P : Measure CPath) ℱ (pairing f) (drift w θ σ ρ f) (varianceRate w θ f))
    {t : ℝ} (ht : 0 ≤ t) (hW : Measurable[ℱ t.toNNReal] W) (hB : ∀ p, ‖W p‖ ≤ 1)
    (l : List ℕ) :
    HasDerivWithinAt (fun v : ℝ => ∫ p, W p * word l (p v.toNNReal) ∂(P : Measure CPath))
      (∫ p, W p * momentRow σ (w * θ * ρ) (2 * w * θ) l (fun u => word u (p t.toNNReal))
        ∂(P : Measure CPath)) (Ici t) t := by
  have hd := (word_rule ha h l).diff t ht W hW 1 hB
  have hi (v : ℝ) := (state_integrable (μ := (P : Measure CPath)) (continuous_word l)
    v.toNNReal).bdd_mul (hW.mono (ℱ.le _) le_rfl).aestronglyMeasurable (Eventually.of_forall hB)
  have heq (v : ℝ) : (∫ p, W p * (word l (p v.toNNReal) - word l (p t.toNNReal))
      ∂(P : Measure CPath)) = (∫ p, W p * word l (p v.toNNReal) ∂(P : Measure CPath)) -
        ∫ p, W p * word l (p t.toNNReal) ∂(P : Measure CPath) := by
    simp only [mul_sub, integral_sub (hi v) (hi t)]
  simpa only [heq, sub_add_cancel] using
    hd.add_const (∫ p, W p * word l (p t.toNNReal) ∂(P : Measure CPath))

include hb in
private lemma expectation_bound (P : ProbabilityMeasure CPath) (t : ℝ) (l : List ℕ) :
    |∫ p, W p * word l (p t.toNNReal) ∂(P : Measure CPath)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun p => ?_)).trans_eq
    (by simp)
  rw [norm_mul, Real.norm_eq_abs (word _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb p)).trans (word_bound _ _)

/-- For two solutions with the same parameters, `w, θ, σ, ρ ≥ 0`, a common past weight
at time `s` bounded in norm by one preserves agreement of all moment product expectations
from `s` to each later time `t`. The weight must be measurable for every filtration adapting
the coordinate process at the indicated times. -/
public theorem propagate (hP : IsFlemingViotLaw w θ σ ρ ν P) (hQ : IsFlemingViotLaw w θ σ ρ ν Q)
    (hw₀ : 0 ≤ w) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) {s t : ℝ≥0} (hst : s ≤ t)
    (hW : ∀ ℱ : Filtration ℝ≥0 (borel CPath), StronglyAdapted ℱ (fun u (p : CPath) => p u) →
      Measurable[ℱ s] W) (hB : ∀ p, ‖W p‖ ≤ 1)
    (hi : ∀ l, (∫ p, W p * word l (p s) ∂(P : Measure CPath)) =
      ∫ p, W p * word l (p s) ∂(Q : Measure CPath)) (l : List ℕ) :
    (∫ p, W p * word l (p t) ∂(P : Measure CPath)) =
      ∫ p, W p * word l (p t) ∂(Q : Measure CPath) := by
  obtain ⟨ℱ, ha, h⟩ := scalar_of_law hP
  obtain ⟨ℱ', ha', h'⟩ := scalar_of_law hQ
  have hm := (hW ℱ ha).mono (ℱ.le s) le_rfl
  let f := fun (v : ℝ) l => discrepancy P Q W v (word l)
  suffices hz : f t l = 0 by simpa only [f, discrepancy, Real.toNNReal_coe, sub_eq_zero] using hz
  refine momentRow_zero (f := f) (B := 2) (s := (s : ℝ)) hσ
    (by positivity : 0 ≤ w * θ * ρ) (by positivity : 0 ≤ 2 * w * θ) (by norm_num)
    (fun u => (weighted_continuous _ (continuous_word u) hm hB).sub
      (weighted_continuous _ (continuous_word u) hm hB)) ?_ ?_ ?_ (NNReal.coe_le_coe.mpr hst) l
  · intro u
    simp only [f, discrepancy, Real.toNNReal_coe, hi, sub_self]
  · intro u v hv
    have hv' : s ≤ v.toNNReal := by simpa using Real.toNNReal_mono hv
    have hv₀ := s.property.trans hv
    have h₁ := word_deriv ha h hv₀ ((hW ℱ ha).mono (ℱ.mono hv') le_rfl) hB u
    have h₂ := word_deriv ha' h' hv₀ ((hW ℱ' ha').mono (ℱ'.mono hv') le_rfl) hB u
    exact (h₁.fun_sub h₂).congr_deriv (row_discrepancy hm hB P Q v u _ _ _)
  · intro u v _
    exact (abs_sub _ _).trans ((add_le_add (expectation_bound hB P v u)
      (expectation_bound hB Q v u)).trans (by norm_num))

end Domains.Biology.PopulationGenetics.TwoScaleSelection
