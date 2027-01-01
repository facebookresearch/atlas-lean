/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.HiCBeadsOnStringModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Topology.MetricSpace.SimilarityTransformation

/-!
# Properties of the Poisson beads-on-a-string model of Hi-C contact counts

For consecutive genomic loci of one size, with natural restriction-end counts and distinct bead
positions, `poissonBeadsOnString_model` collects what the model of
`Domains.Biology.Omics.HiCBeadsOnStringModel` gives: the counts of distinct pairs are independent
Poisson variables, their joint mass is the likelihood, a constant structure prior leaves the
likelihood times the coefficient prior, and a similarity of the beads together with the matching
change of the intercept leaves rates and likelihood unchanged.

The definitions here are those of the model, written for one pair of loci at a time.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonBeadsOnStringWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics
open scoped BigOperators NNReal

abbrev Bead := EuclideanSpace ℝ (Fin 3)

abbrev Configuration (n : ℕ) := HiCBeadsOnString.Configuration n

/-- One observation for each distinct unordered pair of loci. -/
abbrev LocusPair (n : ℕ) := HiCBeadsOnString.LocusPair n

abbrev ContactCounts (n : ℕ) := LocusPair n → ℕ

/-- Boundaries of consecutive genomic loci of common size `size`. -/
def genomicBoundary (start size : ℝ) (i : ℕ) : ℝ := start + i * size

def genomicLocus {n : ℕ} (start size : ℝ) (i : Fin n) : Set ℝ :=
  Set.Ico (genomicBoundary start size i.val) (genomicBoundary start size (i.val + 1))

structure Covariates (n : ℕ) where
  ends : Fin n → ℕ
  gc : Fin n → ℝ
  mappability : Fin n → ℝ

-- The covariates as features of the loci, with the restriction-end counts read as real numbers.
def Covariates.features {n : ℕ} (z : Covariates n) : HiCBeadsOnString.LocusFeatures n where
  fragmentEnds i := z.ends i
  gcContent := z.gc
  mappability := z.mappability

abbrev Coefficients := HiCBeadsOnString.Coefficients

noncomputable def beadDistance {n : ℕ} (X : Configuration n) (p : LocusPair n) : ℝ :=
  ‖X p.val.1 - X p.val.2‖

noncomputable def logRate {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (p : LocusPair n) : ℝ :=
  HiCBeadsOnString.logRate z.features β p.val.1 p.val.2 (beadDistance X p)

noncomputable def rate {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (p : LocusPair n) : ℝ≥0 :=
  (HiCBeadsOnString.contactRate z.features β X p.val.1 p.val.2).toNNReal

noncomputable def contactLaw {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) : Measure (ContactCounts n) :=
  HiCBeadsOnString.contactCountLaw z.features β X

noncomputable def likelihood {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (U : ContactCounts n) : ℝ :=
  HiCBeadsOnString.likelihood z.features β X U

/-- Unnormalized posterior weight; the structure prior may be an improper constant weight. -/
noncomputable def posteriorWeight {n : ℕ} (X : Configuration n) (z : Covariates n)
    (β : Coefficients) (U : ContactCounts n) (structurePrior : Configuration n → ℝ≥0)
    (coefficientPrior : Coefficients → ℝ≥0) : ℝ :=
  likelihood X z β U * (structurePrior X : ℝ) * (coefficientPrior β : ℝ)

noncomputable def similarity {n : ℕ} (X : Configuration n) (c : ℝ)
    (Q : Bead ≃ₗᵢ[ℝ] Bead) (t : Bead) : Configuration n :=
  fun i => c • Q (X i) + t

noncomputable def scaledCoefficients (β : Coefficients) (c : ℝ) : Coefficients :=
  β.rescale c

private theorem beadDistance_pos {n : ℕ} {X : Configuration n} (hX : Function.Injective X)
    (p : LocusPair n) : 0 < beadDistance X p :=
  norm_pos_iff.2 (sub_ne_zero.2 (hX.ne p.2.ne))

private theorem coe_rate {n : ℕ} (X : Configuration n) (z : Covariates n) (β : Coefficients)
    (p : LocusPair n) :
    (rate X z β p : ℝ) = HiCBeadsOnString.contactRate z.features β X p.val.1 p.val.2 :=
  Real.coe_toNNReal _ (HiCBeadsOnString.contactRate_pos _ _ _ _ _).le

private theorem dist_similarity {n : ℕ} (X : Configuration n) {c : ℝ} (hc : 0 < c)
    (Q : Bead ≃ₗᵢ[ℝ] Bead) (t : Bead) (i j : Fin n) :
    dist (similarity X c Q t i) (similarity X c Q t j) = c * dist (X i) (X j) :=
  (dist_smul_linearIsometry_add c Q.toLinearIsometry t (X i) (X j)).trans (by rw [abs_of_pos hc])

set_option linter.unusedVariables false in
/-- The Poisson beads-on-a-string model for Hi-C counts on finitely many consecutive genomic
loci of equal positive size. Beads lie in Euclidean three-space, restriction-end counts are
natural numbers, and GC content and mappability are mean fractions. Distinct bead positions
and positive covariates specify the ordinary domain of the logarithmic regression; GC content
and mappability are at most one. Definitions outside that domain retain Lean's totalized log.

Counts for distinct unordered pairs are mutually independent Poisson variables with the
five-term log-rate regression and a negative distance coefficient. Their joint mass is the
likelihood product. A constant positive structure-prior weight gives posterior weight
proportional to the likelihood times the coefficient-prior weight. This does not assert that
an improper prior yields a normalizable posterior.

Every positive scale, orthogonal transformation (including reflections), and translation
preserves rates and likelihood when the intercept is adjusted by minus the distance coefficient
times the log scale. Distances scale by the same factor, and a nonunit scale changes each
positive distance. This is a similarity ambiguity: absolute scale requires information outside
this likelihood; uniqueness modulo similarities and posterior invariance are not asserted.

The assumptions on the locus size, the covariates, the sign of the distance coefficient and the
sign of the constant structure weight are the source's; the formulas hold without them.

Source: M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu,
"Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9
(2013), e1002893, Methods, "The BACH algorithm", https://doi.org/10.1371/journal.pcbi.1002893. -/
theorem poissonBeadsOnString_model (n : ℕ) (start size : ℝ) (hsize : 0 < size)
    (X : Configuration n) (hX : Function.Injective X) (z : Covariates n)
    (hends : ∀ i, 0 < z.ends i) (hgc : ∀ i, 0 < z.gc i ∧ z.gc i ≤ 1)
    (hmap : ∀ i, 0 < z.mappability i ∧ z.mappability i ≤ 1)
    (β : Coefficients) (hβ : β.β₁ < 0) (U : ContactCounts n)
    (structurePrior : Configuration n → ℝ≥0) (coefficientPrior : Coefficients → ℝ≥0)
    (k : ℝ≥0) (hk : 0 < k) (hflat : ∀ Y, structurePrior Y = k) :
    (∀ i : Fin n, genomicBoundary start size (i.val + 1) -
      genomicBoundary start size i.val = size) ∧
    (∀ p : LocusPair n, 0 < beadDistance X p ∧
      0 < (rate X z β p : ℝ) ∧ Real.log (rate X z β p : ℝ) = logRate X z β p) ∧
    IsProbabilityMeasure (contactLaw X z β) ∧
    iIndepFun (fun p : LocusPair n => fun V : ContactCounts n => V p) (contactLaw X z β) ∧
    (∀ p : LocusPair n, HasLaw (fun V : ContactCounts n => V p)
      (poissonMeasure (rate X z β p)) (contactLaw X z β)) ∧
    (contactLaw X z β).real {U} = likelihood X z β U ∧
    (∀ (Y : Configuration n) (γ : Coefficients),
      posteriorWeight Y z γ U structurePrior coefficientPrior =
        (k : ℝ) * (likelihood Y z γ U * (coefficientPrior γ : ℝ))) ∧
    (∀ (c : ℝ), 0 < c → ∀ (Q : Bead ≃ₗᵢ[ℝ] Bead) (t : Bead),
      (∀ p : LocusPair n, beadDistance (similarity X c Q t) p = c * beadDistance X p) ∧
      (∀ p : LocusPair n,
        rate (similarity X c Q t) z (scaledCoefficients β c) p = rate X z β p) ∧
      likelihood (similarity X c Q t) z (scaledCoefficients β c) U = likelihood X z β U ∧
      (c ≠ 1 → ∀ p : LocusPair n,
        beadDistance (similarity X c Q t) p ≠ beadDistance X p)) := by
  have hdist : ∀ c : ℝ, 0 < c → ∀ (Q : Bead ≃ₗᵢ[ℝ] Bead) (t : Bead) (p : LocusPair n),
      beadDistance (similarity X c Q t) p = c * beadDistance X p := fun c hc Q t p => by
    simpa only [beadDistance, dist_eq_norm] using dist_similarity X hc Q t p.val.1 p.val.2
  refine ⟨fun i => ?_, fun p => ⟨beadDistance_pos hX p, ?_, ?_⟩, ?_, ?_, fun p => ?_, ?_,
    fun Y γ => ?_, fun c hc Q t => ⟨hdist c hc Q t, fun p => ?_, ?_, fun hc1 p => ?_⟩⟩
  · simp only [genomicBoundary, Nat.cast_add, Nat.cast_one]
    ring
  · rw [coe_rate]
    exact HiCBeadsOnString.contactRate_pos _ _ _ _ _
  · rw [coe_rate, HiCBeadsOnString.contactRate, Real.log_exp, dist_eq_norm]
    rfl
  · unfold contactLaw
    infer_instance
  · exact iIndepFun_pi (X := fun (_ : LocusPair n) (m : ℕ) => m) fun _ => aemeasurable_id
  · exact ⟨(measurable_pi_apply p).aemeasurable,
      (measurePreserving_eval (fun q : LocusPair n => poissonMeasure (rate X z β q)) p).map_eq⟩
  · exact HiCBeadsOnString.contactCountLaw_real_singleton z.features β X U
  · rw [posteriorWeight, hflat]
    ring
  · apply NNReal.eq
    rw [coe_rate, coe_rate]
    exact HiCBeadsOnString.contactRate_of_dist_eq_mul z.features β hc
      (dist_similarity X hc Q t) (hX.ne p.2.ne)
  · exact HiCBeadsOnString.likelihood_of_dist_eq_mul z.features β hc hX
      (dist_similarity X hc Q t) U
  · rw [hdist c hc Q t p]
    exact fun h => hc1 (mul_right_cancel₀ (beadDistance_pos hX p).ne' (h.trans (one_mul _).symm))

end WantedExt.Biology.PoissonBeadsOnStringWanted
