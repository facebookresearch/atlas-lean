/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Sion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invasion rates on the extinction boundary

The environmental coordinate is retained in the measure. The rate integral therefore includes
both the integration over population densities and the sum over the finite environmental states.
The separation argument concerns a compact convex set of *rate vectors*: compactness is not
inferred from pointwise positivity on an arbitrary family of measures.
-/

@[expose] public section

namespace PopulationDynamics.Invasion

open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal

/-- A state consists of `n` nonnegative densities and one of `m` environments.
A single environment models an unswitched system.

Sources: Hening and Li, *Stationary distributions of persistent ecological systems*,
arXiv:2003.04398v2, Sections 2–4. -/
abbrev State (n m : ℕ) := (Fin n → ℝ≥0) × Fin m

/-- A boundary law is a probability invariant at every nonnegative time under `K`, assigning
zero mass to states at which all `n` species have positive density. No ergodicity is required.

Sources: Hening and Li, arXiv:2003.04398v2, Sections 2, 3.1 and 4.1 (the set `Conv M`). -/
def IsBoundaryLaw {n m : ℕ} (K : ℝ≥0 → Kernel (State n m) (State n m))
    (μ : Measure (State n m)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ t, (K t).Invariant μ) ∧ μ {z | ∀ i, 0 < z.1 i} = 0

/-- A binary convex mixture of boundary laws for the same transition family remains a boundary
law. The weights are nonnegative reals with sum one; either may be zero.

Sources: Hening and Li, arXiv:2003.04398v2, Sections 2–4; convex closure derived here. -/
theorem IsBoundaryLaw.mix {n m : ℕ} {K : ℝ≥0 → Kernel (State n m) (State n m)}
    {μ ν : Measure (State n m)} (hμ : IsBoundaryLaw K μ) (hν : IsBoundaryLaw K ν)
    (a b : ℝ≥0) (hab : a + b = 1) :
    IsBoundaryLaw K ((a : ℝ≥0∞) • μ + (b : ℝ≥0∞) • ν) := by
  obtain ⟨hμp, hμi, hμb⟩ := hμ
  obtain ⟨hνp, hνi, hνb⟩ := hν
  refine ⟨⟨?_⟩, fun t => ?_, ?_⟩
  · simpa [add_apply, smul_apply, ← ENNReal.coe_add] using
      congrArg (fun u : ℝ≥0 => (u : ℝ≥0∞)) hab
  · change (K t) ∘ₘ _ = _
    rw [Measure.comp_add, Measure.comp_smul, Measure.comp_smul, (hμi t).def, (hνi t).def]
  · simp [add_apply, smul_apply, hμb, hνb]

/-- A boundary probability gives positive mass to at least one individual extinction face.
No one species need be absent almost surely under a mixed boundary law. Invariance is not
needed: it suffices that the joint law is a probability giving zero mass to the interior.

Sources: Hening and Li, arXiv:2003.04398v2, Sections 2–4 (extinction boundary);
finite-union consequence derived here. -/
theorem exists_absent_species_of_boundary_mass {n m : ℕ} (μ : Measure (State n m))
    [IsProbabilityMeasure μ] (hzero : μ {z | ∀ i, 0 < z.1 i} = 0) :
    ∃ i, 0 < μ {z | z.1 i = 0} := by
  by_contra! h
  have hcover : (univ : Set (State n m)) ⊆ {z | ∀ i, 0 < z.1 i} ∪ ⋃ i, {z | z.1 i = 0} := by
    intro z _
    by_cases hz : ∀ i, 0 < z.1 i
    · exact Or.inl hz
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      exact Or.inr (mem_iUnion.mpr ⟨i, le_antisymm hi bot_le⟩)
  have hall := measure_mono_null hcover
    (measure_union_null hzero (measure_iUnion_null fun i => le_antisymm (h i) bot_le))
  simp at hall

/-- For per-capita drift `f`, noise amplitude `g`, and environmental covariance `σ`, the
logarithmic drift of species `i` at state `z` is `fᵢ(z) − σᵢᵢ gᵢ(z)² / 2`. A PDMP has `g = 0`.

Sources: Hening and Li, arXiv:2003.04398v2, equations (2.3), (3.3), (4.3). -/
noncomputable def logGrowth {n m : ℕ} (f g : Fin n → State n m → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (z : State n m) : ℝ :=
  f i z - σ i i * g i z ^ 2 / 2

/-- For a joint law `μ` of densities and environment and corrected per-capita drifts `hᵢ`,
`λᵢ(μ) = ∫ hᵢ dμ`. On a boundary probability law this integrates over extinction states.
The integral is zero by convention if `hᵢ` is not integrable.

Sources: Hening and Li, arXiv:2003.04398v2, equations (2.3), (3.3) and (4.3). -/
noncomputable def invasionRate {n m : ℕ} (h : Fin n → State n m → ℝ)
    (μ : Measure (State n m)) (i : Fin n) : ℝ := ∫ z, h i z ∂μ

/-- In a finite mixture of measures the invasion rate is the same weighted sum of the component
rates, provided the species' corrected drift is integrable under each component. The nonnegative
weights need not sum to one for this identity; with unit sum they give a convex mixture.

Sources: Hening and Li, arXiv:2003.04398v2, (2.3), (3.3), (4.3); linearity derived here. -/
theorem invasionRate_mixture {n m k : ℕ} (h : Fin n → State n m → ℝ)
    (μ : Fin k → Measure (State n m)) (w : Fin k → ℝ≥0) (i : Fin n)
    (hint : ∀ j, Integrable (h i) (μ j)) :
    invasionRate h (∑ j, (w j : ℝ≥0∞) • μ j) i = ∑ j, (w j : ℝ) * invasionRate h (μ j) i := by
  unfold invasionRate
  rw [integral_finsetSum_measure (fun j _ => (hint j).smul_measure (by simp))]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

/-- If the rate functions `hᵢ` are integrable under `μ`, then for any real weights `pᵢ` the
integral of `−∑ᵢ pᵢ hᵢ` is `−∑ᵢ pᵢ λᵢ(μ)`, where `λᵢ(μ) = ∫ hᵢ dμ`. This identity applies in
particular to Itô-corrected per-capita rates; it does not require any process with those rates.

Sources: Hening and Li, arXiv:2003.04398v2, introduction and (2.3), (3.3), (4.3);
weighted identity derived here. -/
theorem integral_neg_weighted_logGrowth {n m : ℕ} (h : Fin n → State n m → ℝ)
    (μ : Measure (State n m)) (p : Fin n → ℝ) (hint : ∀ i, Integrable (h i) μ) :
    (∫ z, -(∑ i, p i * h i z) ∂μ) = -(p ⬝ᵥ invasionRate h μ) := by
  rw [integral_neg, integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
  simp only [integral_const_mul, invasionRate, dotProduct]

/-- On a state with all densities strictly positive, applying the drift and diagonal diffusion
terms of the population generator to the separable potential `−∑ᵢ pᵢ log xᵢ` gives minus the
weighted corrected growth. Mixed second derivatives and the switching term vanish for this
potential. Weights, drift, amplitude, and the entries of the covariance are real; the algebraic
identity itself needs no definiteness assumption. It does not evaluate logarithms on the boundary.

Sources: Hening and Li, arXiv:2003.04398v2, (2.1), (3.1), (4.1), (4.3);
Benaïm, *Stochastic persistence*, arXiv:1806.08450, proofs of Theorems 5.1 and 6.1. -/
theorem generator_neg_weighted_log {n m : ℕ} (f g : Fin n → State n m → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (z : State n m)
    (hz : ∀ i, 0 < z.1 i) :
    (∑ i, (-p i) * (deriv Real.log (z.1 i) * (z.1 i : ℝ) * f i z +
      deriv (deriv Real.log) (z.1 i) * (z.1 i : ℝ) ^ 2 * σ i i * g i z ^ 2 / 2)) =
      -(p ⬝ᵥ fun i => logGrowth f g σ i z) := by
  rw [dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : (z.1 i : ℝ) ≠ 0 := by exact_mod_cast (hz i).ne'
  rw [Real.deriv_log, Real.deriv_log']
  change -p i * (_ + deriv (fun x : ℝ => x⁻¹) _ * _ * _ * _ / 2) = _
  rw [deriv_inv]
  unfold logGrowth
  field_simp
  ring

private theorem continuous_dotProduct_right {n : ℕ} (r : Fin n → ℝ) :
    Continuous (dotProductBilin ℝ ℝ r) := by
  change Continuous fun p : Fin n → ℝ => ∑ i, r i * p i
  fun_prop

/-- For a nonempty compact convex set `C` of invasion-rate vectors in finitely many species,
each vector has a positive component if and only if one strictly positive weight per species
makes **every** weighted rate at least one. The unit margin is a normalization by positive
rescaling, not a lower bound on the growth rate of any particular species.

Sources: Hening and Li, arXiv:2003.04398v2, introduction and Theorems 2.1, 3.1, 4.1
(boundary criterion); compact convex minimax equivalence derived here using Sion's theorem. -/
theorem invasion_criterion_iff_weighted {n : ℕ} {C : Set (Fin n → ℝ)}
    (hne : C.Nonempty) (hcompact : IsCompact C) (hconv : Convex ℝ C) :
    (∀ r ∈ C, ∃ i, 0 < r i) ↔
      ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ ∀ r ∈ C, 1 ≤ p ⬝ᵥ r := by
  classical
  constructor
  · intro hinv
    let W : Set (Fin n → ℝ) := Icc 0 1
    have hW : Convex ℝ W := convex_Icc _ _
    have swap (q : Fin n → ℝ) :
        (fun x : Fin n → ℝ => x ⬝ᵥ q) = (dotProductBilin ℝ ℝ q : _ → ℝ) :=
      funext fun x => dotProduct_comm x q
    obtain ⟨r, hr, p, hp, hs⟩ := Sion.exists_isSaddlePointOn
      (f := fun r p : Fin n → ℝ => r ⬝ᵥ p) hne hconv hcompact
      (fun q _ => (swap q).symm ▸
        (continuous_dotProduct_right q).continuousOn.lowerSemicontinuousOn)
      (fun q _ => (swap q).symm ▸ ((dotProductBilin ℝ ℝ q).convexOn hconv).quasiconvexOn)
      hW (show W.Nonempty from ⟨0, le_rfl, zero_le_one⟩) isCompact_Icc
      (fun v _ => (continuous_dotProduct_right v).continuousOn.upperSemicontinuousOn)
      (fun v _ => ((dotProductBilin ℝ ℝ v).concaveOn hW).quasiconcaveOn)
    obtain ⟨i, hi⟩ := hinv r hr
    have he : Pi.single i (1 : ℝ) ∈ W := by
      constructor <;> intro j <;> by_cases hij : j = i <;> simp [hij]
    have hmin (v) (hv : v ∈ C) : r i ≤ v ⬝ᵥ p := by
      simpa only [dotProduct_single_one] using hs v hv _ he
    obtain ⟨u, _, hu⟩ := hcompact.exists_isMinOn hne
      (continuous_dotProduct_right (1 : Fin n → ℝ)).continuousOn
    let a := (|(1 : Fin n → ℝ) ⬝ᵥ u| + 1) / r i
    have ha : 0 < a := div_pos (by positivity) hi
    refine ⟨fun j => a * p j + 1, fun j => by linarith [mul_nonneg ha.le (hp.1 j)],
      fun v hv => ?_⟩
    have hscale := mul_le_mul_of_nonneg_left (hmin v hv) ha.le
    have heq : a * r i = |(1 : Fin n → ℝ) ⬝ᵥ u| + 1 := div_mul_cancel₀ _ hi.ne'
    rw [heq, dotProduct_comm v p] at hscale
    change 1 ≤ (a • p + 1) ⬝ᵥ v
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hsum : (1 : Fin n → ℝ) ⬝ᵥ u ≤ (1 : Fin n → ℝ) ⬝ᵥ v := hu hv
    linarith [neg_abs_le ((1 : Fin n → ℝ) ⬝ᵥ u)]
  · rintro ⟨p, hp, h⟩ r hr
    by_contra! hn
    have hnon : p ⬝ᵥ r ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (hn i)
    linarith [h r hr]

/-- If each corrected drift is integrable under every invariant boundary probability of a
transition family `K`, their invasion-rate vectors form a convex set. No finiteness assumption
on the number of invariant laws and no compactness hypothesis are needed.

Sources: Hening and Li, arXiv:2003.04398v2, (2.3), (3.3), (4.3); convexity derived here. -/
theorem convex_boundary_rates {n m : ℕ} (K : ℝ≥0 → Kernel (State n m) (State n m))
    (h : Fin n → State n m → ℝ) (hint : ∀ μ, IsBoundaryLaw K μ → ∀ i, Integrable (h i) μ) :
    Convex ℝ (invasionRate h '' {μ | IsBoundaryLaw K μ}) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
  let A : ℝ≥0 := ⟨a, ha⟩
  let B : ℝ≥0 := ⟨b, hb⟩
  refine ⟨_, IsBoundaryLaw.mix hμ hν A B (NNReal.eq hab), ?_⟩
  funext i
  change (∫ z, h i z ∂((A : ℝ≥0∞) • μ + (B : ℝ≥0∞) • ν)) =
    a * (∫ z, h i z ∂μ) + b * (∫ z, h i z ∂ν)
  rw [integral_add_measure ((hint μ hμ i).smul_measure (by simp))
    ((hint ν hν i).smul_measure (by simp))]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  rfl

/-- Suppose `K` has an invariant boundary probability, each real rate function `hᵢ` is
integrable under every such probability, and the set of their integrated rate vectors is compact.
If for each boundary law `μ` at least one `∫ hᵢ dμ` is positive, then there are common positive
weights `pᵢ` such that `∫ (−∑ᵢ pᵢ hᵢ) dμ ≤ −1` for every such `μ`. This bounds an integral of
the specified functions: `K` selects the boundary laws but is not assumed to have `h` as a drift.

Sources: Hening and Li, arXiv:2003.04398v2, introduction and (2.3), (3.3), (4.3);
uniform bound on the integrated rates derived here. -/
theorem exists_uniform_boundary_drift {n m : ℕ} (K : ℝ≥0 → Kernel (State n m) (State n m))
    (h : Fin n → State n m → ℝ) (hne : ∃ μ, IsBoundaryLaw K μ)
    (hcompact : IsCompact (invasionRate h '' {μ | IsBoundaryLaw K μ}))
    (hint : ∀ μ, IsBoundaryLaw K μ → ∀ i, Integrable (h i) μ)
    (hpos : ∀ μ, IsBoundaryLaw K μ → ∃ i, 0 < invasionRate h μ i) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ ∀ μ, IsBoundaryLaw K μ →
      (∫ z, -(∑ i, p i * h i z) ∂μ) ≤ -1 := by
  have hn : ({μ | IsBoundaryLaw K μ} : Set _).Nonempty := hne
  obtain ⟨p, hp, hbound⟩ := (invasion_criterion_iff_weighted (hn.image _) hcompact
    (convex_boundary_rates K h hint)).1
    (by rintro _ ⟨μ, hμ, rfl⟩; exact hpos μ hμ)
  exact ⟨p, hp, fun μ hμ => by
    rw [integral_neg_weighted_logGrowth h μ p (hint μ hμ)]
    exact neg_le_neg (hbound _ ⟨μ, hμ, rfl⟩)⟩

/-- In the two-competitor boundary rate diagram, suppose both rates at the empty community are
positive. On each single-species axis suppose the resident rate is zero and the other species'
rate is positive. Then every vector in the convex hull of these three rate vectors has a positive
coordinate. The sum of the two rates is a separating functional even on the edges and vertices.

Sources: Hening and Li, arXiv:2003.04398v2, Section 6.3, Theorem 6.1; convex-hull calculation
derived here. -/
theorem two_species_mutual_invasion {o a b : Fin 2 → ℝ}
    (ho : ∀ i, 0 < o i) (ha : a 0 = 0 ∧ 0 < a 1) (hb : 0 < b 0 ∧ b 1 = 0) :
    ∀ v ∈ convexHull ℝ ({o, a, b} : Set (Fin 2 → ℝ)), ∃ i, 0 < v i := by
  let L := dotProductBilin ℝ ℝ (1 : Fin 2 → ℝ)
  have hL (v : Fin 2 → ℝ) : L v = v 0 + v 1 := by
    change (∑ i : Fin 2, 1 * v i) = _
    simp [Fin.sum_univ_two]
  have hsub : ({o, a, b} : Set (Fin 2 → ℝ)) ⊆ L ⁻¹' Ioi 0 := by
    intro v hv
    change 0 < L v
    rw [hL]
    rcases hv with (rfl | rfl | hv)
    · exact add_pos (ho _) (ho _)
    · simpa [ha.1] using ha.2
    · obtain rfl : v = b := hv
      simpa [hb.2] using hb.1
  intro v hv
  have hh : 0 < L v := convexHull_min hsub ((convex_Ioi (0 : ℝ)).linear_preimage L) hv
  rw [hL] at hh
  by_contra! h
  linarith [h 0, h 1]

end PopulationDynamics.Invasion
