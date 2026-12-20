/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StationaryPath
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting

/-!
# Steady-state substrate mean under randomly fluctuating catalytic rate

An enzyme switches between finitely many conformations as a stationary continuous-time Markov
chain `X` with irreducible rate matrix `Q` and stationary probability vector `π`; in state `i` it
converts substrate at rate `γ i > 0`, and substrate flows in at rate `k_in ≥ 0`. Run at speed
`c ≥ 0`, the pathwise substrate solves `S' = k_in - γ(X(c t)) S`. The mean substrate converges to
`k_in * πᵀ (diag γ - c Q)⁻¹ 1`, which has a spectral form and lies between its fast-switching
limit `k_in / E_π[γ]` and its slow-switching limit `k_in * E_π[1/γ]`.

The declarations below keep the full names they had in `WantedExt`, so their pages stay linked.

## Main results

* `WantedExt.Biology.FluctuatingCatalyticRateWanted.accumulatedRate`: the integrated rate
  `∫₀ᵗ γ(X(c u)) du`.
* `WantedExt.Biology.FluctuatingCatalyticRateWanted.substrate`: the variation-of-constants
  solution of the substrate equation.
* `WantedExt.Biology.FluctuatingCatalyticRateWanted.expectedSubstrate`: its mean.
* `WantedExt.Biology.FluctuatingCatalyticRateWanted.steady_state_substrate_mean`: the limit of
  the mean, its spectral formula, the fast and slow limits and the two-sided bounds.

## Proof outline

Write `D = diag γ`, `v = (D - c Q)⁻¹ 1` and `⟨x, Q x⟩_π = ∑ i, π i * x i * (Q x) i`; for a rate
matrix with `π Q = 0` this equals `-½ ∑ i j, π i * Q i j * (x i - x j)²`, hence is `≤ 0`.

* Gershgorin's theorem makes `D - c Q` invertible. Since `π D v = 1`, the vector
  `x = v - 1 / E_π[γ]` gives `π v - 1 / E_π[γ] = ∑ π_i γ_i x_i² - c ⟨x, Q x⟩_π ≥ 0`, and
  `x = v - D⁻¹ 1` gives `π v - E_π[1/γ] = c ⟨v, Q v⟩_π - ∑ π_i γ_i x_i² ≤ 0`.
* A maximum principle gives `0 < v_j ≤ ∑ 1/γ`. For irreducible `Q` the kernel of `Q` is the
  constants, so `Z = -Q + 1 (π D)ᵀ` is invertible and `Z v = 1 - Q v`; as `Q v = (D v - 1) / c`
  tends to `0`, `v` tends to `Z⁻¹ 1 = 1 / E_π[γ]`. The slow limit is continuity of the inverse.
* Over `ℂ`, `D - c Q = D U (1 - c Λ) U⁻¹`, so `(D - c Q)⁻¹ = U (1 - c Λ)⁻¹ U⁻¹ D⁻¹`.
* Feynman–Kac. The finite-dimensional distributions of the stationary chain at the times
  `c (s + k h)` give `E[∏ₖ exp(-h γ(X(c (s + k h))))] = πᵀ (exp(-h D) exp(h c Q))ᴺ 1`. Since
  `E|γ(X a) - γ(X b)|` is a continuous function of `b - a` vanishing at `0`, these Riemann
  products approximate `exp(-∫ₛ^{s+τ} γ(X(c u)) du)` in `L¹`, and the Lie–Trotter product
  formula gives `E[exp(-∫ₛ^{s+τ} γ(X(c u)) du)] = πᵀ exp(τ (c Q - D)) 1`, where
  `‖exp(τ (c Q - D))‖ ≤ exp(-τ min γ)` in the `L∞` operator norm.
* Fubini's theorem and the fundamental theorem of calculus turn the mean of the inflow term
  into `k_in * πᵀ (D - c Q)⁻¹ (1 - exp(t (c Q - D)) 1)`, and the initial-substrate term is at
  most `E[S₀] exp(-t min γ)`.

This argument is written for this formalization; it does not follow the proofs in the source.

## References

* A. Gupta, A. Milias-Argeitis and M. Khammash, "Dynamic disorder in simple enzymatic reactions
  induces stochastic amplification of substrate", *Journal of the Royal Society Interface* 14
  (2017), 20170311, https://doi.org/10.1098/rsif.2017.0311; arXiv:1704.08933,
  https://doi.org/10.48550/arXiv.1704.08933, Proposition 2.1 and Theorem 2.2, proved in the
  Supplementary Material, Sections S2 and S3.
-/

@[expose] public section

namespace WantedExt.Biology.FluctuatingCatalyticRateWanted

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- Integrated catalytic rate along the speed-`c` trajectory `X`, from time `0` to `t`.
Nonnegative time is supplied by `Real.toNNReal`; on the substrate time domain `t ≥ 0`,
the integrand evaluates the enzyme at time `c * u`. -/
noncomputable def accumulatedRate {ι Ω : Type*} (γ : ι → ℝ)
    (X : ℝ≥0 → Ω → ι) (c : ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, γ (X (Real.toNNReal ((c : ℝ) * u)) ω)

/-- Variation-of-constants solution of `S' = k_in - γ(X(c*t)) * S`, with initial
substrate `S₀ ω`. -/
noncomputable def substrate {ι Ω : Type*} (γ : ι → ℝ)
    (X : ℝ≥0 → Ω → ι) (k_in : ℝ) (S₀ : Ω → ℝ) (c : ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  S₀ ω * Real.exp (-accumulatedRate γ X c t ω) +
    k_in * ∫ s in (0 : ℝ)..t,
      Real.exp (-(accumulatedRate γ X c t ω - accumulatedRate γ X c s ω))

/-- The expected substrate at time `t` for enzyme speed `c`: the integral over `ω` with respect to
`P` of `substrate γ X k_in S₀ c t ω`, the pathwise substrate with rate `γ`, enzyme path `X`, inflow
`k_in` and initial substrate `S₀`; the integral is `0` when this function is not `P`-integrable. -/
noncomputable def expectedSubstrate {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ι → ℝ) (X : ℝ≥0 → Ω → ι) (k_in : ℝ)
    (S₀ : Ω → ℝ) (c : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ ω, substrate γ X k_in S₀ c t ω ∂P

section MatrixPart

open Finset

variable {ι : Type*} [Fintype ι]

private theorem det_ne_zero_aux [DecidableEq ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {c : ℝ} (hc : 0 ≤ c) : (diagonal γ - c • Q).det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  have hoff : ∑ j ∈ univ.erase k, ‖(diagonal γ - c • Q) k j‖ = c * -Q k k := by
    rw [hQ.diag_eq k, neg_neg, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : k ≠ j := (ne_of_mem_erase hj).symm
    rw [Matrix.sub_apply, diagonal_apply_ne _ hjk, Matrix.smul_apply, smul_eq_mul, zero_sub,
      norm_neg,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hQ.nonneg_of_ne hjk))]
  have hdiag : ‖(diagonal γ - c • Q) k k‖ = γ k + c * -Q k k := by
    rw [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [hQ.diag_nonpos k, hγ k])]
    ring
  rw [hoff, hdiag]
  linarith [hγ k]

private theorem dirichlet_nonpos {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0) (x : ι → ℝ) :
    ∑ i, π i * x i * (Q *ᵥ x) i ≤ 0 := by
  have hcol (j : ι) : ∑ i, π i * Q i j = 0 := by
    simpa [vecMul, dotProduct] using congrFun hstat j
  have hA : ∑ i, ∑ j, π i * Q i j * x i ^ 2 = 0 := by
    have (i : ι) : ∑ j, π i * Q i j * x i ^ 2 = π i * x i ^ 2 * ∑ j, Q i j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [this, hQ.sum_row]
  have hB : ∑ i, ∑ j, π i * Q i j * x j ^ 2 = 0 := by
    rw [sum_comm]
    have (j : ι) : ∑ i, π i * Q i j * x j ^ 2 = x j ^ 2 * ∑ i, π i * Q i j := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp [this, hcol]
  have hC : 0 ≤ ∑ i, ∑ j, π i * Q i j * (x i - x j) ^ 2 := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · exact mul_nonneg (mul_nonneg (hπ i) (hQ.nonneg_of_ne h)) (sq_nonneg _)
  have hD : ∑ i, π i * x i * (Q *ᵥ x) i = ∑ i, ∑ j, π i * Q i j * x i * x j := by
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hE : ∑ i, ∑ j, π i * Q i j * (x i - x j) ^ 2 =
      ∑ i, ∑ j, π i * Q i j * x i ^ 2 + ∑ i, ∑ j, π i * Q i j * x j ^ 2 -
        2 * ∑ i, ∑ j, π i * Q i j * x i * x j := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith

/-- The resolvent equations, entrywise. -/
private theorem sum_pi_gamma_v {γ : ι → ℝ} {Q : Matrix ι ι ℝ} {π : ι → ℝ}
    (hπsum : ∑ i, π i = 1) (hstat : π ᵥ* Q = 0) {c : ℝ} {v : ι → ℝ}
    (hv : ∀ i, γ i * v i - c * (Q *ᵥ v) i = 1) : ∑ i, π i * γ i * v i = 1 := by
  have h1 : ∑ i, π i * (γ i * v i - c * (Q *ᵥ v) i) = 1 := by simp [hv, hπsum]
  have h2 : ∑ i, π i * (Q *ᵥ v) i = 0 := by
    have := dotProduct_mulVec π Q v
    rw [hstat, zero_dotProduct] at this
    simpa [dotProduct] using this
  have h3 : ∑ i, π i * (γ i * v i - c * (Q *ᵥ v) i) =
      ∑ i, π i * γ i * v i - c * ∑ i, π i * (Q *ᵥ v) i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h3, h2] at h1
  linarith

private theorem mulVec_sub_self {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (x : ι → ℝ) (i : ι) :
    (Q *ᵥ x) i = ∑ j, Q i j * (x j - x i) := by
  have : ∑ j, Q i j * (x j - x i) = ∑ j, Q i j * x j - (∑ j, Q i j) * x i := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [this, hQ.sum_row i, zero_mul, sub_zero]
  rfl

private theorem lower_bound {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hstat : π ᵥ* Q = 0) {c : ℝ} (hc : 0 ≤ c) {v : ι → ℝ}
    (hv : ∀ i, γ i * v i - c * (Q *ᵥ v) i = 1) :
    1 / ∑ i, π i * γ i ≤ ∑ i, π i * v i := by
  set S := ∑ i, π i * γ i
  have hS : 0 < S := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < π i := by
      by_contra h
      have : ∑ i, π i ≤ 0 := sum_nonpos fun i _ => not_lt.mp fun hi => h ⟨i, hi⟩
      linarith
    exact lt_of_lt_of_le (mul_pos hi (hγ i))
      (single_le_sum (f := fun i => π i * γ i) (fun j _ => mul_nonneg (hπ j) (hγ j).le)
        (mem_univ i))
  set α := 1 / S
  have hαS : α * S = 1 := by simp [α, hS.ne']
  set x : ι → ℝ := fun i => v i - α
  have hQx (i : ι) : (Q *ᵥ x) i = (Q *ᵥ v) i := by
    rw [mulVec_sub_self hQ, mulVec_sub_self hQ]
    exact sum_congr rfl fun j _ => by simp only [x]; ring
  have hγv := sum_pi_gamma_v hπsum hstat hv
  have hterm (i : ι) : π i * x i * (γ i * x i - c * (Q *ᵥ x) i) =
      π i * v i - α * π i - α * (π i * γ i * v i) + α ^ 2 * (π i * γ i) := by
    rw [hQx]
    simp only [x]
    linear_combination (π i * (v i - α)) * hv i
  have hsum : ∑ i, π i * x i * (γ i * x i - c * (Q *ᵥ x) i) = ∑ i, π i * v i - α := by
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hπsum, hγv]
    change _ - α * 1 - α * 1 + α ^ 2 * S = _
    linear_combination α * hαS
  have hsplit : ∑ i, π i * x i * (γ i * x i - c * (Q *ᵥ x) i) =
      ∑ i, π i * γ i * x i ^ 2 - c * ∑ i, π i * x i * (Q *ᵥ x) i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h1 : 0 ≤ ∑ i, π i * γ i * x i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hπ i) (hγ i).le) (sq_nonneg _)
  have h2 := dirichlet_nonpos hQ hπ hstat x
  have h3 : 0 ≤ ∑ i, π i * v i - α := by
    rw [← hsum, hsplit]; nlinarith
  linarith

private theorem upper_bound {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hstat : π ᵥ* Q = 0) {c : ℝ} (hc : 0 ≤ c) {v : ι → ℝ}
    (hv : ∀ i, γ i * v i - c * (Q *ᵥ v) i = 1) :
    ∑ i, π i * v i ≤ ∑ i, π i / γ i := by
  have hterm (i : ι) : π i * γ i * (v i - 1 / γ i) ^ 2 =
      -(π i * v i) + π i / γ i + c * (π i * v i * (Q *ᵥ v) i) := by
    have hγi := (hγ i).ne'
    have : π i * γ i * (v i - 1 / γ i) ^ 2 = π i * γ i * v i ^ 2 - 2 * (π i * v i) +
        π i / γ i := by
      field_simp; ring
    rw [this]
    linear_combination (π i * v i) * hv i
  have hsum : ∑ i, π i * γ i * (v i - 1 / γ i) ^ 2 =
      -∑ i, π i * v i + ∑ i, π i / γ i + c * ∑ i, π i * v i * (Q *ᵥ v) i := by
    simp only [hterm, sum_add_distrib, sum_neg_distrib, ← mul_sum]
  have h1 : 0 ≤ ∑ i, π i * γ i * (v i - 1 / γ i) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hπ i) (hγ i).le) (sq_nonneg _)
  have h2 := dirichlet_nonpos hQ hπ hstat v
  nlinarith

/-- Maximum principle: `0 < v j ≤ ∑ 1/γ`. -/
private theorem v_bounds [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {c : ℝ} (hc : 0 ≤ c) {v : ι → ℝ}
    (hv : ∀ i, γ i * v i - c * (Q *ᵥ v) i = 1) (j : ι) :
    0 < v j ∧ v j ≤ ∑ i, 1 / γ i := by
  obtain ⟨i0, -, hi0⟩ := exists_max_image univ v univ_nonempty
  obtain ⟨i1, -, hi1⟩ := exists_min_image univ v univ_nonempty
  have hQ0 : (Q *ᵥ v) i0 ≤ 0 := by
    rw [mulVec_sub_self hQ]
    refine sum_nonpos fun k _ => ?_
    by_cases h : i0 = k
    · subst h; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hQ.nonneg_of_ne h)
        (sub_nonpos.mpr (hi0 k (mem_univ k)))
  have hQ1 : 0 ≤ (Q *ᵥ v) i1 := by
    rw [mulVec_sub_self hQ]
    refine sum_nonneg fun k _ => ?_
    by_cases h : i1 = k
    · subst h; simp
    · exact mul_nonneg (hQ.nonneg_of_ne h) (sub_nonneg.mpr (hi1 k (mem_univ k)))
  have h0 : v i0 ≤ 1 / γ i0 := by
    rw [le_div_iff₀ (hγ i0)]; nlinarith [hv i0]
  have h1 : 1 / γ i1 ≤ v i1 := by
    rw [div_le_iff₀ (hγ i1)]; nlinarith [hv i1]
  refine ⟨lt_of_lt_of_le (by have := hγ i1; positivity) (h1.trans (hi1 j (mem_univ j))),
    (hi0 j (mem_univ j)).trans (h0.trans ?_)⟩
  exact single_le_sum (f := fun i => 1 / γ i) (fun i _ => (one_div_pos.mpr (hγ i)).le)
    (mem_univ i0)


private theorem mulVec_resolvent_apply [DecidableEq ι] (γ : ι → ℝ) (Q : Matrix ι ι ℝ) (c : ℝ)
    (w : ι → ℝ) (i : ι) : ((diagonal γ - c • Q) *ᵥ w) i = γ i * w i - c * (Q *ᵥ w) i := by
  simp [sub_mulVec, smul_mulVec, mulVec_diagonal]

private theorem inv_mulVec_of_mulVec_eq [DecidableEq ι] {R : Type*} [CommRing R]
    {A : Matrix ι ι R} (hA : IsUnit A.det) {w b : ι → R} (h : A *ᵥ w = b) : A⁻¹ *ᵥ b = w := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]

/-- Kernel of an irreducible rate matrix: constants. -/
private theorem eq_of_mulVec_eq_zero [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) (hirr : Q.IsIndecomposable) {x : ι → ℝ} (hx : Q *ᵥ x = 0) :
    ∃ a, ∀ j, x j = a := by
  obtain ⟨i0, -, hi0⟩ := exists_max_image univ x univ_nonempty
  have key (i j : ι) (hi : x i = x i0) (hij : Q i j ≠ 0) : x j = x i0 := by
    have hterm (k : ι) : Q i k * (x k - x i) ≤ 0 := by
      by_cases h : i = k
      · subst h; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hQ.nonneg_of_ne h)
          (by rw [hi]; exact sub_nonpos.mpr (hi0 k (mem_univ k)))
    have h0 : ∑ k, Q i k * (x k - x i) = 0 := by
      rw [← mulVec_sub_self hQ, hx, Pi.zero_apply]
    have := (sum_eq_zero_iff_of_nonpos fun k _ => hterm k).mp h0 j (mem_univ j)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hij
    · linarith
  refine ⟨x i0, fun j => ?_⟩
  induction (isIndecomposable_iff_reflTransGen Q).mp hirr i0 j with
  | refl => rfl
  | tail _ hbc ih => exact key _ _ ih hbc

/-- The matrix `-Q + 1 ⊗ (π γ)` is invertible. -/
private theorem isUnit_det_Z [DecidableEq ι] [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) (hirr : Q.IsIndecomposable) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) (hstat : π ᵥ* Q = 0) :
    IsUnit (-Q + vecMulVec 1 (fun j => π j * γ j)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have happ (i : ι) : (Q *ᵥ x) i = ∑ j, π j * γ j * x j := by
    have := congrFun hx i
    simp only [add_mulVec, neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
    have h2 : (vecMulVec 1 (fun j => π j * γ j) *ᵥ x) i = ∑ j, π j * γ j * x j := by
      simp [vecMulVec, mulVec, dotProduct]
    linarith
  have hs : ∑ j, π j * γ j * x j = 0 := by
    have h1 : π ⬝ᵥ (Q *ᵥ x) = 0 := by rw [dotProduct_mulVec, hstat, zero_dotProduct]
    simp only [dotProduct, happ, ← sum_mul, hπsum, one_mul] at h1
    exact h1
  have hQx : Q *ᵥ x = 0 := funext fun i => by rw [happ, hs]; rfl
  obtain ⟨a, ha⟩ := eq_of_mulVec_eq_zero hQ hirr hQx
  have hS : 0 < ∑ j, π j * γ j := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < π i := by
      by_contra h
      have : ∑ i, π i ≤ 0 := sum_nonpos fun i _ => not_lt.mp fun hi => h ⟨i, hi⟩
      linarith
    exact lt_of_lt_of_le (mul_pos hi (hγ i))
      (single_le_sum (f := fun i => π i * γ i) (fun j _ => mul_nonneg (hπ j) (hγ j).le)
        (mem_univ i))
  simp only [ha, ← sum_mul] at hs
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · linarith
    · exact h
  exact hx0 (funext fun j => by rw [ha, ha0]; rfl)


private theorem resolvent_eq [DecidableEq ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {c : ℝ} (hc : 0 ≤ c) (i : ι) :
    γ i * ((diagonal γ - c • Q)⁻¹ *ᵥ 1) i - c * (Q *ᵥ ((diagonal γ - c • Q)⁻¹ *ᵥ 1)) i = 1 := by
  rw [← mulVec_resolvent_apply, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne_zero_aux hγ hQ hc)), one_mulVec]
  rfl

private theorem tendsto_atTop_aux [DecidableEq ι] [Nonempty ι] {γ : ι → ℝ}
    (hγ : ∀ i, 0 < γ i) {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (hirr : Q.IsIndecomposable)
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1) (hstat : π ᵥ* Q = 0) :
    Tendsto (fun c : ℝ≥0 => π ⬝ᵥ ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ 1)) atTop
      (nhds (1 / ∑ i, π i * γ i)) := by
  set v : ℝ≥0 → ι → ℝ := fun c => (diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ 1
  set Z := -Q + vecMulVec 1 (fun j => π j * γ j)
  have hZ := isUnit_det_Z hγ hQ hirr hπ hπsum hstat
  have hv (c : ℝ≥0) : ∀ i, γ i * v c i - c * (Q *ᵥ v c) i = 1 := resolvent_eq hγ hQ c.2
  have hZv (c : ℝ≥0) : Z⁻¹ *ᵥ (1 - Q *ᵥ v c) = v c := by
    refine inv_mulVec_of_mulVec_eq hZ (funext fun i => ?_)
    have h1 := sum_pi_gamma_v hπsum hstat (hv c)
    simp only [add_mulVec, neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    have h2 : (vecMulVec 1 (fun j => π j * γ j) *ᵥ v c) i = ∑ j, π j * γ j * v c j := by
      simp [vecMulVec, mulVec, dotProduct]
    rw [h2, h1, Pi.one_apply]
    ring
  set C := ∑ i, 1 / γ i
  have hQv : Tendsto (fun c => Q *ᵥ v c) atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hlim : Tendsto (fun c : ℝ≥0 => (γ i * C + 1) / (c : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with c hc
    have hc' : (0 : ℝ) < c := hc
    have hb := v_bounds hγ hQ c.2 (hv c) i
    have heq : (Q *ᵥ v c) i = (γ i * v c i - 1) / c := by
      rw [eq_div_iff hc'.ne']; linarith [hv c i]
    rw [heq, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc']
    refine div_le_div_of_nonneg_right ?_ hc'.le
    rw [abs_le]
    constructor <;> nlinarith [hγ i, hb.1, hb.2]
  have hlimv : Tendsto v atTop (nhds (Z⁻¹ *ᵥ (1 - 0))) := by
    have hcont : Continuous fun y : ι → ℝ => Z⁻¹ *ᵥ (1 - y) :=
      continuous_const.matrix_mulVec (continuous_const.sub continuous_id)
    have := (hcont.tendsto 0).comp hQv
    refine this.congr fun c => ?_
    simp only [Function.comp_apply, hZv]
  set S := ∑ i, π i * γ i
  have hS : 0 < S := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < π i := by
      by_contra h
      have : ∑ i, π i ≤ 0 := sum_nonpos fun i _ => not_lt.mp fun hi => h ⟨i, hi⟩
      linarith
    exact lt_of_lt_of_le (mul_pos hi (hγ i))
      (single_le_sum (f := fun i => π i * γ i) (fun j _ => mul_nonneg (hπ j) (hγ j).le)
        (mem_univ i))
  have hconst : Z⁻¹ *ᵥ (1 - 0) = fun _ => 1 / S := by
    rw [sub_zero]
    refine inv_mulVec_of_mulVec_eq hZ (funext fun i => ?_)
    have h0 : (Q *ᵥ fun _ => 1 / S) i = 0 := by
      rw [mulVec_sub_self hQ]; simp
    simp only [add_mulVec, neg_mulVec, Pi.add_apply, Pi.neg_apply, h0]
    simp [vecMulVec, mulVec, dotProduct, ← sum_mul, S, hS.ne']
  rw [hconst] at hlimv
  have := (((continuous_const (y := π)).dotProduct continuous_id).tendsto _).comp hlimv
  convert this using 2
  · rfl
  · simp [dotProduct, ← sum_mul, hπsum]

private theorem tendsto_zero_aux [DecidableEq ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {Q : Matrix ι ι ℝ} (π : ι → ℝ) :
    Tendsto (fun c : ℝ≥0 => π ⬝ᵥ ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ 1)) (nhds 0)
      (nhds (∑ i, π i / γ i)) := by
  have hM : Continuous fun c : ℝ≥0 => diagonal γ - (c : ℝ) • Q :=
    continuous_const.sub (NNReal.continuous_coe.smul continuous_const)
  have hdet : (diagonal γ - ((0 : ℝ≥0) : ℝ) • Q).det ≠ 0 := by
    simp [det_diagonal, prod_ne_zero_iff, fun i => (hγ i).ne']
  have hinv : ContinuousAt (fun c : ℝ≥0 => (diagonal γ - (c : ℝ) • Q)⁻¹) 0 :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp
      hM.continuousAt
  have hm : ContinuousAt (fun c : ℝ≥0 => π ⬝ᵥ ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ 1)) 0 :=
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).continuousAt.comp
      hinv
  convert hm.tendsto using 2
  have h1 : (diagonal γ - ((0 : ℝ≥0) : ℝ) • Q)⁻¹ *ᵥ 1 = fun i => 1 / γ i :=
    inv_mulVec_of_mulVec_eq (isUnit_iff_ne_zero.mpr hdet)
      (funext fun i => by simp [mulVec_diagonal, (hγ i).ne'])
  rw [h1]
  simp [dotProduct, div_eq_mul_inv]


private theorem spectral_aux [DecidableEq ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (π : ι → ℝ) (U : Matrix ι ι ℂ) (eigenvalues : ι → ℂ)
    (hU : IsUnit U)
    (hdiag : diagonal (fun i => (γ i : ℂ)⁻¹) * Q.map Complex.ofReal =
      U * diagonal eigenvalues * U⁻¹) {c : ℝ} (hc : 0 ≤ c) :
    ((π ⬝ᵥ ((diagonal γ - c • Q)⁻¹ *ᵥ 1) : ℝ) : ℂ) = ∑ i,
      (dotProduct (fun j => (π j : ℂ)) (fun j => U j i) *
        dotProduct (fun j => U⁻¹ i j) (fun j => (γ j : ℂ)⁻¹)) / (1 - (c : ℂ) * eigenvalues i) := by
  set M := diagonal γ - c • Q
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ne_zero_aux hγ hQ hc)
  set v := M⁻¹ *ᵥ 1
  have hMv : M *ᵥ v = 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  set f := Complex.ofRealHom
  set Mc := M.map f
  have hMc : Mc = diagonal (fun i => (γ i : ℂ)) - (c : ℂ) • Q.map Complex.ofReal := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Mc, M, f]
    · simp [Mc, M, f, diagonal_apply_ne _ h]
  have hMcv : Mc *ᵥ (f ∘ v) = 1 := by
    funext i
    rw [← RingHom.map_mulVec, hMv]
    simp [f]
  have hdetc : IsUnit Mc.det := by
    change IsUnit (M.map f).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hM.map f
  have hUd : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  set Dc := diagonal (fun i => (γ i : ℂ))
  set Dinv := diagonal (fun i => (γ i : ℂ)⁻¹)
  have hDD : Dc * Dinv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hγ i).ne')
  set L := diagonal (fun i => 1 - (c : ℂ) * eigenvalues i)
  have hfact : Mc = Dc * U * L * U⁻¹ := by
    have hL : L = 1 - (c : ℂ) • diagonal eigenvalues := by
      ext i j
      by_cases h : i = j
      · subst h; simp [L]
      · simp [L, diagonal_apply_ne _ h, one_apply_ne h]
    have hDQ : Dc * (U * diagonal eigenvalues * U⁻¹) = Q.map Complex.ofReal := by
      rw [← hdiag, ← mul_assoc, hDD, one_mul]
    calc Mc = Dc * (U * U⁻¹) - (c : ℂ) • (Dc * (U * diagonal eigenvalues * U⁻¹)) := by
          rw [hMc, hDQ, mul_nonsing_inv _ hUd, mul_one]
      _ = Dc * U * L * U⁻¹ := by
          rw [hL]
          simp only [mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have hLne (i : ι) : 1 - (c : ℂ) * eigenvalues i ≠ 0 := by
    intro h0
    have hdetL : L.det = 0 := by
      rw [det_diagonal]
      exact prod_eq_zero (mem_univ i) h0
    have : Mc.det = 0 := by rw [hfact]; simp [det_mul, hdetL]
    exact hdetc.ne_zero this
  set Linv := diagonal (fun i => (1 - (c : ℂ) * eigenvalues i)⁻¹)
  have hLL : L * Linv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (hLne i)
  set y := U *ᵥ (Linv *ᵥ (U⁻¹ *ᵥ (Dinv *ᵥ 1)))
  have hy : Mc *ᵥ y = 1 := by
    simp only [y, mulVec_mulVec, hfact]
    have : Dc * U * L * U⁻¹ * (U * Linv * (U⁻¹ * Dinv)) = 1 := by
      calc Dc * U * L * U⁻¹ * (U * Linv * (U⁻¹ * Dinv))
          = Dc * U * L * (U⁻¹ * U) * Linv * U⁻¹ * Dinv := by simp only [mul_assoc]
        _ = Dc * U * (L * Linv) * U⁻¹ * Dinv := by
            rw [nonsing_inv_mul _ hUd]; simp only [mul_one, mul_assoc]
        _ = Dc * (U * U⁻¹) * Dinv := by rw [hLL]; simp only [mul_one, mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv _ hUd, mul_one, hDD]
    rw [this, one_mulVec]
  have hvy : f ∘ v = y := by
    rw [← inv_mulVec_of_mulVec_eq hdetc hMcv, ← inv_mulVec_of_mulVec_eq hdetc hy]
  have hcast : ((π ⬝ᵥ v : ℝ) : ℂ) = (f ∘ π) ⬝ᵥ (f ∘ v) := RingHom.map_dotProduct f π v
  change ((π ⬝ᵥ v : ℝ) : ℂ) = _
  rw [hcast, hvy]
  have hg : Dinv *ᵥ 1 = fun j => (γ j : ℂ)⁻¹ := by
    funext j; simp [Dinv, mulVec_diagonal]
  rw [dotProduct_mulVec, hg]
  simp only [Linv, mulVec_diagonal, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [vecMul, mulVec, dotProduct, f, Function.comp_apply, Complex.ofRealHom_eq_coe]
  rw [div_eq_mul_inv]
  ring

end MatrixPart

section ProbabilityPart

open Finset

private theorem prefix_eq {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (k : Fin (n + 1)) :
    ∑ l ∈ Iic k, (Fin.cons (t 0) (fun j => t j.succ - t j.castSucc) : Fin (n + 1) → ℝ≥0) l =
      t k := by
  induction k using Fin.induction with
  | zero =>
    have hzero : Iic (0 : Fin (n + 1)) = {0} := by ext l; simp
    simp [hzero]
  | succ j ih =>
    have herase : (Iic j.succ).erase j.succ = Iic j.castSucc := by
      ext l
      simp only [mem_erase, mem_Iic]
      change (l ≠ j.succ ∧ l.val ≤ j.val + 1) ↔ l.val ≤ j.val
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ]
      omega
    rw [← add_sum_erase _ _ (mem_Iic.mpr le_rfl), herase, ih, Fin.cons_succ]
    rw [tsub_add_cancel_of_le (ht (Fin.castSucc_le_succ j))]

/-- For a finite state space, summing the initial weight times the product of `n` successive
matrix entries over all paths gives the pairing of the initial weights with the row sums of
`A ^ n`. -/
theorem sum_paths {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (n : ℕ)
    (w : ι → ℝ) :
    ∑ j : Fin (n + 1) → ι, w (j 0) * ∏ k : Fin n, A (j k.castSucc) (j k.succ) =
      w ⬝ᵥ (A ^ n *ᵥ 1) := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero, one_mulVec, dotProduct, Pi.one_apply, mul_one, univ_eq_empty,
      prod_empty]
    exact (Equiv.funUnique (Fin 1) ι).sum_comp w
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    have h (a : ι) : ∑ j : Fin (n + 1) → ι, w a * ∏ k : Fin (n + 1),
        A ((Fin.cons a j : Fin (n + 2) → ι) k.castSucc) ((Fin.cons a j : Fin (n + 2) → ι) k.succ) =
        w a * (A a ⬝ᵥ (A ^ n *ᵥ 1)) := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      congr 2
    simp only [h]
    rw [pow_succ', ← mulVec_mulVec]
    simp [dotProduct, mulVec]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_path [Finite ι] {Q : Matrix ι ι ℝ} (i : ι) :
    Measurable (fun ω => ctmcPath Q i ω : (ℕ → (ι → ι) × ℝ) → ℝ≥0 → ι) :=
  Measurable.of_eval fun t => measurable_ctmcPath i t

/-- Finite-dimensional distributions of the stationary chain at nondecreasing times. -/
private theorem pathMeasure_real_fdd_mono {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0) {n : ℕ}
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (j : Fin (n + 1) → ι) :
    (ctmcPathMeasure hQ π).real {x | ∀ k, x (t k) = j k} =
      π (j 0) * ∏ k : Fin n,
        ctmcTransition Q ((t k.succ - t k.castSucc : ℝ≥0) : ℝ) (j k.castSucc) (j k.succ) := by
  set s : Fin (n + 1) → ℝ≥0 := Fin.cons (t 0) (fun k => t k.succ - t k.castSucc)
  have hst (k : Fin (n + 1)) : ∑ l ∈ Iic k, s l = t k := prefix_eq t ht k
  let S : Set (ℝ≥0 → ι) := {x | ∀ k, x (t k) = j k}
  have hS : MeasurableSet S := by
    dsimp [S]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun (measurable_pi_apply _)
      measurable_const
  have happly : (ctmcPathMeasure hQ π).real S =
      ∑ i, π i * (ctmcInputMeasure hQ).real ((fun ω => ctmcPath Q i ω) ⁻¹' S) := by
    rw [measureReal_def, ctmcPathMeasure, Measure.sum_apply _ hS, tsum_fintype]
    simp_rw [smul_apply, Measure.map_apply (measurable_path _) hS, smul_eq_mul]
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (ctmcInputMeasure hQ) _))]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ _), measureReal_def]
  have hsplit (i : ι) :
      (ctmcInputMeasure hQ).real ((fun ω => ctmcPath Q i ω) ⁻¹' S) =
        ctmcTransition Q (t 0) i (j 0) *
          ∏ k : Fin n, ctmcTransition Q ((t k.succ - t k.castSucc : ℝ≥0) : ℝ)
            (j k.castSucc) (j k.succ) := by
    have hset : (fun ω => ctmcPath Q i ω) ⁻¹' S =
        {ω | ∀ k, ctmcPath Q i ω (∑ l ∈ Iic k, s l) = j k} := by
      ext ω; simp only [hst]; rfl
    rw [hset, hQ.ctmcInputMeasure_real_ctmcPath_fdd, Fin.prod_univ_succ]
    congr 1
  have hfirst : ∑ i, π i * ctmcTransition Q (t 0) i (j 0) = π (j 0) :=
    congrFun ((vecMul_eq_zero_iff_forall_vecMul_ctmcTransition π Q).mp hstat (t 0)) (j 0)
  change (ctmcPathMeasure hQ π).real S = _
  rw [happly]
  simp_rw [hsplit, ← mul_assoc]
  rw [← sum_mul, hfirst]

/-- Expectation of a function of finitely many observations of `X`. -/
private theorem integral_fdd {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0)
    {X : ℝ≥0 → Ω → ι} (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) {n : ℕ}
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (g : (Fin (n + 1) → ι) → ℝ) :
    ∫ ω, g (fun k => X (t k) ω) ∂P = ∑ j, g j * (π (j 0) * ∏ k : Fin n,
        ctmcTransition Q ((t k.succ - t k.castSucc : ℝ≥0) : ℝ) (j k.castSucc) (j k.succ)) := by
  have hXt (u : ℝ≥0) : Measurable (X u) := hX.comp (measurable_const.prodMk measurable_id)
  have hpath : Measurable (fun ω => fun t => X t ω) := Measurable.of_eval hXt
  have hY : Measurable (fun ω => fun k => X (t k) ω) := Measurable.of_eval fun k => hXt _
  rw [← integral_map hY.aemeasurable (Measurable.of_discrete.aestronglyMeasurable),
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm, map_measureReal_apply hY (measurableSet_singleton j)]
  congr 1
  rw [← pathMeasure_real_fdd_mono hQ hπ hstat t ht j, ← hXlaw,
    map_measureReal_apply hpath]
  · congr 1
    ext ω
    simp [funext_iff]
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun (measurable_pi_apply _)
      measurable_const


omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- Fubini for a bounded jointly measurable integrand on an interval. -/
private theorem integral_intervalIntegral_comm {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℝ → Ω → ℝ} (hf : Measurable (Function.uncurry f)) {K : ℝ} {a b : ℝ}
    (hK : ∀ u ∈ Set.Icc a b, ∀ ω, |f u ω| ≤ K) (hab : a ≤ b) :
    ∫ ω, (∫ u in a..b, f u ω) ∂P = ∫ u in a..b, ∫ ω, f u ω ∂P := by
  simp only [intervalIntegral.integral_of_le hab]
  refine integral_integral_swap ?_
  refine Integrable.of_bound ?_ K ?_
  · exact (hf.comp measurable_swap).aestronglyMeasurable
  · have hmem : ∀ᵐ u ∂(volume.restrict (Set.Ioc a b)), u ∈ Set.Ioc a b :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae hmem] with p hp
    rw [Real.norm_eq_abs]
    exact hK p.2 ⟨hp.1.le, hp.2⟩ p.1

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem measurable_intervalIntegral {f : ℝ → Ω → ℝ}
    (hf : Measurable (Function.uncurry f)) (a b : ℝ) :
    Measurable fun ω => ∫ u in a..b, f u ω := by
  have h (s : Set ℝ) : Measurable fun ω => ∫ u in s, f u ω :=
    (hf.stronglyMeasurable.integral_prod_left (μ := volume.restrict s)).measurable
  simp only [intervalIntegral]
  exact (h _).sub (h _)

/-- The enzyme rate at substrate time `u`. -/
private noncomputable def catalyticRateAt (γ : ι → ℝ) (X : ℝ≥0 → Ω → ι) (c : ℝ≥0) (u : ℝ) (ω : Ω) :
    ℝ :=
  γ (X (Real.toNNReal ((c : ℝ) * u)) ω)

omit [Fintype ι] [DecidableEq ι] [DiscreteMeasurableSpace ι] in
private theorem measurable_catalyticRateAt {γ : ι → ℝ} (hγm : Measurable γ) {X : ℝ≥0 → Ω → ι}
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2)) (c : ℝ≥0) :
    Measurable (Function.uncurry (catalyticRateAt γ X c)) := by
  have : Measurable fun p : ℝ × Ω => (Real.toNNReal ((c : ℝ) * p.1), p.2) :=
    (measurable_real_toNNReal.comp (measurable_const.mul measurable_fst)).prodMk measurable_snd
  exact hγm.comp (hX.comp this)

/-- Two-point observation function. -/
private noncomputable def jumpCost (Q : Matrix ι ι ℝ) (π γ : ι → ℝ) (δ : ℝ) : ℝ :=
  ∑ i, ∑ j, π i * ctmcTransition Q δ i j * |γ i - γ j|

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem continuous_jumpCost (Q : Matrix ι ι ℝ) (π γ : ι → ℝ) :
    Continuous (jumpCost Q π γ) := by
  have hT (i j : ι) : Continuous fun s => ctmcTransition Q s i j := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := hasDerivAt_ctmcTransition_backward Q t
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j).continuousAt
  unfold jumpCost
  fun_prop

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem jumpCost_zero (Q : Matrix ι ι ℝ) (π γ : ι → ℝ) : jumpCost Q π γ 0 = 0 := by
  unfold jumpCost
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [one_apply_ne h]

private theorem integral_abs_sub {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0)
    {X : ℝ≥0 → Ω → ι} (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) (γ : ι → ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, |γ (X a ω) - γ (X b ω)| ∂P = jumpCost Q π γ ((b - a : ℝ≥0) : ℝ) := by
  have hmono : Monotone ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := integral_fdd hQ hπ hstat hX hXlaw ![a, b] hmono
    (fun j => |γ (j 0) - γ (j 1)|)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, jumpCost, ← (piFinTwoEquiv fun _ => ι).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp
  ring


private theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ u, |f u| ≤ K) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound ?_ hf.aestronglyMeasurable K
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hK u)
  rw [Set.uIoc]
  exact measure_Ioc_lt_top

omit [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Ω] in
private theorem abs_catalyticRateAt_le (γ : ι → ℝ) (X : ℝ≥0 → Ω → ι) (c : ℝ≥0) (u : ℝ) (ω : Ω) :
    |catalyticRateAt γ X c u ω| ≤ ∑ i, |γ i| :=
  single_le_sum (f := fun i => |γ i|) (fun _ _ => abs_nonneg _) (mem_univ _)

/-- **Riemann approximation in `L¹`.** -/
private theorem riemann_error {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0)
    {X : ℝ≥0 → Ω → ι} (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) (γ : ι → ℝ)
    (c : ℝ≥0) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∫ ω, |(∫ u in s..s + τ, catalyticRateAt γ X c u ω) -
      ∑ k ∈ range N, τ / N * catalyticRateAt γ X c (s + k * (τ / N)) ω| ∂P ≤ τ * ε := by
  set Y := catalyticRateAt γ X c
  set Γ := ∑ i, |γ i|
  have hYm : Measurable (Function.uncurry Y) :=
    measurable_catalyticRateAt Measurable.of_discrete hX c
  have hYu (u : ℝ) : Measurable (Y u) := hYm.comp (measurable_const.prodMk measurable_id)
  have hYω (ω : Ω) : Measurable fun u => Y u ω := hYm.comp (measurable_id.prodMk measurable_const)
  have hYb (u : ℝ) (ω : Ω) : |Y u ω| ≤ Γ := abs_catalyticRateAt_le γ X c u ω
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.mp
    ((continuous_jumpCost Q π γ).continuousAt (x := 0)) ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((c : ℝ) * τ / η)
  filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hNpos : (0 : ℝ) < N := by linarith
  set h := τ / N
  have hh : 0 ≤ h := div_nonneg hτ hNpos.le
  have hch : (c : ℝ) * h < η := by
    have h1 : (c : ℝ) * τ / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast le_of_max_le_left hN)
    rw [div_lt_iff₀ hη] at h1
    have : (c : ℝ) * h = (c : ℝ) * τ / N := by simp only [h]; ring
    rw [this, div_lt_iff₀ hNpos]
    linarith
  set a : ℕ → ℝ := fun k => s + k * h
  have ha (k : ℕ) : 0 ≤ a k := by positivity
  have haN : a N = s + τ := by simp only [a, h]; field_simp
  have hint (ω : Ω) (k : ℕ) : IntervalIntegrable (fun u => Y u ω) volume (a k) (a (k + 1)) :=
    intervalIntegrable_of_bound (hYω ω) (fun u => hYb u ω) _ _
  have hstep (k : ℕ) : a (k + 1) - a k = h := by simp only [a]; push_cast; ring
  -- pointwise decomposition
  have hdec (ω : Ω) : (∫ u in s..s + τ, Y u ω) - ∑ k ∈ range N, h * Y (s + k * h) ω =
      ∑ k ∈ range N, ∫ u in a k..a (k + 1), (Y u ω - Y (a k) ω) := by
    have h1 : ∫ u in s..s + τ, Y u ω = ∑ k ∈ range N, ∫ u in a k..a (k + 1), Y u ω := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint ω k), haN]
      simp [a]
    rw [h1, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_sub (hint ω k) intervalIntegrable_const,
      intervalIntegral.integral_const, hstep, smul_eq_mul]
  set G : Ω → ℝ := fun ω => ∑ k ∈ range N, ∫ u in a k..a (k + 1), |Y u ω - Y (a k) ω|
  have hle (ω : Ω) : |(∫ u in s..s + τ, Y u ω) - ∑ k ∈ range N, h * Y (s + k * h) ω| ≤ G ω := by
    rw [hdec]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith [hstep k, hh])
  have hdiff (k : ℕ) : Measurable (Function.uncurry fun u ω => |Y u ω - Y (a k) ω|) :=
    continuous_abs.measurable.comp (hYm.sub ((hYu (a k)).comp measurable_snd))
  have hdiffb (k : ℕ) (u : ℝ) (ω : Ω) : |(fun u ω => |Y u ω - Y (a k) ω|) u ω| ≤ 2 * Γ := by
    simp only [abs_abs]
    have := hYb u ω; have := hYb (a k) ω
    rw [abs_le] at *
    constructor <;> linarith
  have hGint : Integrable G P := by
    refine integrable_finsetSum _ fun k _ => ?_
    refine Integrable.of_bound (measurable_intervalIntegral (hdiff k) _ _).aestronglyMeasurable
      (2 * Γ * |a (k + 1) - a k|) (Eventually.of_forall fun ω => ?_)
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    rw [Real.norm_eq_abs]; exact hdiffb k u ω
  -- expectation of each piece
  have hpiece (k : ℕ) : ∫ ω, (∫ u in a k..a (k + 1), |Y u ω - Y (a k) ω|) ∂P ≤ h * ε := by
    rw [integral_intervalIntegral_comm (hdiff k) (fun u _ => hdiffb k u)
      (by linarith [hstep k])]
    have hb : ∀ u ∈ Set.Icc (a k) (a (k + 1)), ∫ ω, |Y u ω - Y (a k) ω| ∂P ≤ ε := by
      intro u hu
      have hau : Real.toNNReal ((c : ℝ) * a k) ≤ Real.toNNReal ((c : ℝ) * u) :=
        Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hu.1 c.2)
      have heq : ∫ ω, |Y u ω - Y (a k) ω| ∂P = jumpCost Q π γ
          ((Real.toNNReal ((c : ℝ) * u) - Real.toNNReal ((c : ℝ) * a k) : ℝ≥0) : ℝ) := by
        rw [← integral_abs_sub hQ hπ hstat hX hXlaw γ hau]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [Y, catalyticRateAt]
        exact abs_sub_comm _ _
      rw [heq]
      have hval : ((Real.toNNReal ((c : ℝ) * u) - Real.toNNReal ((c : ℝ) * a k) : ℝ≥0) : ℝ) =
          (c : ℝ) * (u - a k) := by
        have hu0 : 0 ≤ u := (ha k).trans hu.1
        rw [NNReal.coe_sub hau, Real.coe_toNNReal ((c : ℝ) * u) (mul_nonneg c.2 hu0),
          Real.coe_toNNReal ((c : ℝ) * a k) (mul_nonneg c.2 (ha k))]
        ring
      rw [hval]
      have hd : dist ((c : ℝ) * (u - a k)) 0 < η := by
        have hu1 : 0 ≤ u - a k := by linarith [hu.1]
        simp only [Real.dist_eq, sub_zero]
        rw [abs_of_nonneg (mul_nonneg c.coe_nonneg hu1)]
        have : u - a k ≤ h := by linarith [hu.2, hstep k]
        exact (mul_le_mul_of_nonneg_left this c.coe_nonneg).trans_lt hch
      have := hηε hd
      rw [Real.dist_eq, jumpCost_zero, sub_zero] at this
      exact (le_abs_self _).trans this.le
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith [hstep k]) ?_
      intervalIntegrable_const hb
    · rw [intervalIntegral.integral_const, hstep, smul_eq_mul] at this
      exact this
    · refine intervalIntegrable_of_bound ?_ (K := 2 * Γ) (fun u => ?_) _ _
      · exact ((hdiff k).stronglyMeasurable.integral_prod_right (ν := P)).measurable
      · have := norm_integral_le_of_norm_le_const (μ := P) (C := 2 * Γ)
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hdiffb k u ω)
        simpa [Real.norm_eq_abs] using this
  calc ∫ ω, |(∫ u in s..s + τ, Y u ω) - ∑ k ∈ range N, h * Y (s + k * h) ω| ∂P
      ≤ ∫ ω, G ω ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) hGint
          (Eventually.of_forall hle)
    _ = ∑ k ∈ range N, ∫ ω, (∫ u in a k..a (k + 1), |Y u ω - Y (a k) ω|) ∂P := by
        refine integral_finsetSum _ fun k _ => ?_
        refine Integrable.of_bound
          (measurable_intervalIntegral (hdiff k) _ _).aestronglyMeasurable
          (2 * Γ * |a (k + 1) - a k|) (Eventually.of_forall fun ω => ?_)
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
        rw [Real.norm_eq_abs]; exact hdiffb k u ω
    _ ≤ ∑ k ∈ range N, h * ε := sum_le_sum fun k _ => hpiece k
    _ = τ * ε := by
        rw [sum_const, card_range, nsmul_eq_mul]
        simp only [h]
        field_simp


/-- **Discrete product along equally spaced observations.** -/
private theorem integral_prod_obs {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0)
    {X : ℝ≥0 → Ω → ι} (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) (e : ι → ℝ) (n : ℕ)
    (a δ : ℝ≥0) :
    ∫ ω, ∏ k : Fin (n + 1), e (X (a + (k : ℕ) * δ) ω) ∂P =
      π ⬝ᵥ ((diagonal e * ctmcTransition Q δ) ^ (n + 1) *ᵥ 1) := by
  have ht : Monotone (fun k : Fin (n + 1) => a + (k : ℕ) * δ) := by
    intro i j hij
    have : ((i : ℕ) : ℝ≥0) ≤ (j : ℕ) := by exact_mod_cast hij
    dsimp only
    gcongr
  rw [integral_fdd hQ hπ hstat hX hXlaw _ ht (fun j => ∏ k, e (j k))]
  have hinc (k : Fin n) : (a + ((k.succ : Fin (n + 1)) : ℕ) * δ -
      (a + ((k.castSucc : Fin (n + 1)) : ℕ) * δ) : ℝ≥0) = δ := by
    rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      add_tsub_cancel_left]
  simp only [hinc]
  set T := ctmcTransition Q δ
  have hpath : ∀ j : Fin (n + 1) → ι, (∏ k, e (j k)) * (π (j 0) * ∏ k : Fin n,
      T (j k.castSucc) (j k.succ)) =
      (π (j 0) * e (j 0)) * ∏ k : Fin n, (T * diagonal e) (j k.castSucc) (j k.succ) := by
    intro j
    simp only [mul_diagonal, prod_mul_distrib, Fin.prod_univ_succ (fun k => e (j k))]
    ring
  rw [sum_congr rfl fun j _ => hpath j]
  refine (sum_paths (T * diagonal e) n (fun i => π i * e i)).trans ?_
  have h1 : (fun i => π i * e i) ⬝ᵥ ((T * diagonal e) ^ n *ᵥ 1) =
      π ⬝ᵥ (diagonal e *ᵥ ((T * diagonal e) ^ n *ᵥ 1)) := by
    simp only [dotProduct, mulVec_diagonal, mul_assoc]
  have hsemi : SemiconjBy (diagonal e) (T * diagonal e) (diagonal e * T) := by
    simp only [SemiconjBy, mul_assoc]
  have hT1 : T *ᵥ 1 = 1 := ctmcTransition_mulVec_one hQ.mulVec_one _
  have h2 : (diagonal e * T) ^ (n + 1) *ᵥ 1 = ((diagonal e * T) ^ n * diagonal e) *ᵥ 1 := by
    rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, hT1, mulVec_mulVec]
  rw [h1, mulVec_mulVec, (hsemi.pow_right n).eq, h2]

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- **Trotter limit** for the diagonal killing and the speed-`c` generator. -/
private theorem tendsto_trotter (γ : ι → ℝ) (Q : Matrix ι ι ℝ) (c τ : ℝ) :
    Tendsto (fun n : ℕ => (diagonal (fun i => Real.exp (-(τ / n * γ i))) *
      ctmcTransition Q (c * (τ / n))) ^ n) atTop
      (nhds (ctmcTransition (c • Q - diagonal γ) τ)) := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact tendsto_const_nhds.congr fun n => Subsingleton.elim _ _
  have := MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting.tendsto_pow_exp_smul_mul_exp_smul
    (τ • -diagonal γ) (τ • (c • Q))
  have hE (n : ℕ) : diagonal (fun i => Real.exp (-(τ / n * γ i))) =
      NormedSpace.exp ((n : ℝ)⁻¹ • (τ • -diagonal γ)) := by
    rw [smul_smul, diagonal_neg, ← diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  have hT (n : ℕ) : ctmcTransition Q (c * (τ / n)) =
      NormedSpace.exp ((n : ℝ)⁻¹ • (τ • (c • Q))) := by
    unfold ctmcTransition
    rw [smul_smul, smul_smul]
    congr 2
    ring
  have hlim : NormedSpace.exp (τ • -diagonal γ + τ • (c • Q)) =
      ctmcTransition (c • Q - diagonal γ) τ := by
    unfold ctmcTransition
    rw [← smul_add, sub_eq_add_neg, add_comm]
  simp only [hE, hT]
  rw [← hlim]
  exact this


omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- **Exponential decay of the killed semigroup.** -/
private theorem tendsto_killed_mulVec [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) (c : ℝ≥0) (w : ι → ℝ) :
    Tendsto (fun t => ctmcTransition ((c : ℝ) • Q - diagonal γ) t *ᵥ w) atTop (nhds 0) := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  set g := univ.inf' univ_nonempty γ
  have hg0 : 0 < g := (lt_inf'_iff _).mpr fun i _ => hγ i
  have hgle (i : ι) : g ≤ γ i := inf'_le _ (mem_univ i)
  have hrows (A : Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ∑ j, |A i j| ≤ r) :
      ‖A‖ ≤ r := by
    rw [linfty_opNorm_def, ← Real.coe_toNNReal r hr, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal r hr]
    simpa [Real.norm_eq_abs] using h i
  have hbound (τ : ℝ) (hτ : 0 ≤ τ) :
      ‖ctmcTransition ((c : ℝ) • Q - diagonal γ) τ‖ ≤ Real.exp (-(g * τ)) := by
    refine le_of_tendsto ((continuous_norm.tendsto _).comp
      (tendsto_trotter γ Q c τ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hh : 0 ≤ τ / n := div_nonneg hτ hn'.le
    have hE : ‖diagonal (fun i => Real.exp (-(τ / n * γ i)))‖ ≤ Real.exp (-(τ / n * g)) := by
      rw [linfty_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hgle i) hh))
    have hT : ‖ctmcTransition Q ((c : ℝ) * (τ / n))‖ ≤ 1 := by
      refine hrows _ zero_le_one fun i => le_of_eq ?_
      rw [← hQ.sum_ctmcTransition ((c : ℝ) * (τ / n)) i]
      exact sum_congr rfl fun j _ =>
        abs_of_nonneg (hQ.ctmcTransition_nonneg (mul_nonneg c.coe_nonneg hh) i j)
    have hM : ‖diagonal (fun i => Real.exp (-(τ / n * γ i))) *
        ctmcTransition Q ((c : ℝ) * (τ / n))‖ ≤ Real.exp (-(τ / n * g)) :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (diagonal (fun i =>
        Real.exp (-(τ / n * γ i)))), norm_nonneg (ctmcTransition Q ((c : ℝ) * (τ / n)))])
    refine (norm_pow_le _ n).trans ?_
    calc _ ≤ Real.exp (-(τ / n * g)) ^ n := pow_le_pow_left₀ (norm_nonneg _) hM n
      _ = Real.exp (-(g * τ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-(g * t)) * ‖w‖) atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg0)
    simpa using this.mul_const ‖w‖
  refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))


private theorem abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    have h1 := Real.add_one_le_exp (-(b - a))
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [abs_of_nonneg (sub_nonneg.mpr h4), abs_of_nonpos (by linarith)]
    nlinarith
  rcases le_total x y with h | h
  · exact key hx h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key hy h

/-- **Feynman–Kac formula** for the killed stationary chain. -/
private theorem feynmanKac {P : Measure Ω} [IsProbabilityMeasure P] {Q : Matrix ι ι ℝ}
    (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (hstat : π ᵥ* Q = 0)
    {X : ℝ≥0 → Ω → ι} (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) {γ : ι → ℝ}
    (hγ : ∀ i, 0 < γ i) (c : ℝ≥0) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    ∫ ω, Real.exp (-(∫ u in s..s + τ, catalyticRateAt γ X c u ω)) ∂P =
      π ⬝ᵥ (ctmcTransition ((c : ℝ) • Q - diagonal γ) τ *ᵥ 1) := by
  set Y := catalyticRateAt γ X c
  set Γ := ∑ i, |γ i|
  have hYm : Measurable (Function.uncurry Y) :=
    measurable_catalyticRateAt Measurable.of_discrete hX c
  have hYu (u : ℝ) : Measurable (Y u) := hYm.comp (measurable_const.prodMk measurable_id)
  have hYb (u : ℝ) (ω : Ω) : |Y u ω| ≤ Γ := abs_catalyticRateAt_le γ X c u ω
  have hYpos (u : ℝ) (ω : Ω) : 0 < Y u ω := hγ _
  set I : Ω → ℝ := fun ω => ∫ u in s..s + τ, Y u ω
  set R : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ range n, τ / n * Y (s + k * (τ / n)) ω
  have hI0 (ω : Ω) : 0 ≤ I ω :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => (hYpos u ω).le
  have hR0 (n : ℕ) (ω : Ω) : 0 ≤ R n ω :=
    sum_nonneg fun k _ => mul_nonneg (div_nonneg hτ (Nat.cast_nonneg n)) (hYpos _ ω).le
  have hIm : Measurable I := measurable_intervalIntegral hYm _ _
  have hRm (n : ℕ) : Measurable (R n) :=
    Finset.measurable_sum _ fun k _ => (hYu _).const_mul _
  have hexpI : Integrable (fun ω => Real.exp (-I ω)) P := by
    refine Integrable.of_bound (Real.measurable_exp.comp hIm.neg).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hI0 ω])
  have hexpR (n : ℕ) : Integrable (fun ω => Real.exp (-R n ω)) P := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hRm n).neg).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hR0 n ω])
  -- discrete products
  set M : ℕ → Matrix ι ι ℝ := fun n => diagonal (fun i => Real.exp (-(τ / n * γ i))) *
    ctmcTransition Q ((c : ℝ) * (τ / n))
  have hdisc (n : ℕ) (hn : 1 ≤ n) : ∫ ω, Real.exp (-R n ω) ∂P = π ⬝ᵥ (M n ^ n *ᵥ 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set N : ℝ := ((m + 1 : ℕ) : ℝ)
    have hN : 0 ≤ τ / N := div_nonneg hτ (Nat.cast_nonneg _)
    set a := Real.toNNReal ((c : ℝ) * s)
    set δ := Real.toNNReal ((c : ℝ) * (τ / N))
    have htime (k : ℕ) : Real.toNNReal ((c : ℝ) * (s + k * (τ / N))) = a + (k : ℝ≥0) * δ := by
      rw [show (c : ℝ) * (s + k * (τ / N)) = c * s + k * (c * (τ / N)) by ring,
        Real.toNNReal_add (mul_nonneg c.coe_nonneg hs)
          (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg c.coe_nonneg hN)),
        Real.toNNReal_mul (Nat.cast_nonneg k), Real.toNNReal_natCast]
    have hpt (ω : Ω) : Real.exp (-R (m + 1) ω) =
        ∏ k : Fin (m + 1), (fun i => Real.exp (-(τ / N * γ i))) (X (a + (k : ℕ) * δ) ω) := by
      simp only [R, ← sum_neg_distrib, Real.exp_sum]
      rw [← Fin.prod_univ_eq_prod_range]
      refine prod_congr rfl fun k _ => ?_
      simp only [Y, catalyticRateAt]
      rw [htime]
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    refine (integral_prod_obs hQ hπ hstat hX hXlaw (fun i => Real.exp (-(τ / N * γ i))) m a
      δ).trans ?_
    simp only [M, δ, Real.coe_toNNReal _ (mul_nonneg c.coe_nonneg hN)]
    rfl
  -- convergence of the expectations
  have herr : Tendsto (fun n => ∫ ω, |I ω - R n ω| ∂P) atTop (nhds 0) := by
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
      lt_of_lt_of_le hb (integral_nonneg fun ω => abs_nonneg _), fun ε hε => ?_⟩
    have hε' : 0 < ε / (τ + 1) := div_pos hε (by linarith)
    filter_upwards [riemann_error hQ hπ hstat hX hXlaw γ c hs hτ hε'] with n hn
    refine lt_of_le_of_lt hn ?_
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have hconv : Tendsto (fun n => ∫ ω, Real.exp (-R n ω) ∂P) atTop
      (nhds (∫ ω, Real.exp (-I ω) ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) herr
    have hRb (ω : Ω) : |R n ω| ≤ ∑ k ∈ range n, τ / n * Γ := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg hτ (Nat.cast_nonneg n))]
      exact mul_le_mul_of_nonneg_left (hYb _ ω) (div_nonneg hτ (Nat.cast_nonneg n))
    have hIb (ω : Ω) : |I ω| ≤ Γ * |s + τ - s| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + τ)
        (f := fun u => Y u ω) (C := Γ) fun u _ => by rw [Real.norm_eq_abs]; exact hYb u ω
      simpa [Real.norm_eq_abs] using this
    have hdint : Integrable (fun ω => |I ω - R n ω|) P := by
      refine Integrable.of_bound
        (continuous_abs.measurable.comp (hIm.sub (hRm n))).aestronglyMeasurable
        (Γ * |s + τ - s| + ∑ k ∈ range n, τ / n * Γ) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hIb ω) (hRb ω))
    rw [Real.norm_eq_abs, ← integral_sub (hexpR n) hexpI]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) hdint
      (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [abs_sub_comm (I ω)]
    exact abs_exp_neg_sub_le (hR0 n ω) (hI0 ω)
  have htrot : Tendsto (fun n => π ⬝ᵥ (M n ^ n *ᵥ 1)) atTop
      (nhds (π ⬝ᵥ (ctmcTransition ((c : ℝ) • Q - diagonal γ) τ *ᵥ 1))) :=
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto
      _).comp (tendsto_trotter γ Q c τ)
  refine tendsto_nhds_unique (hconv.congr' ?_) htrot
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hdisc n hn


/-- **Substrate integrability and the limit of its mean.** -/
private theorem substrate_facts {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hstat : π ᵥ* Q = 0) {X : ℝ≥0 → Ω → ι} (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π) {γ : ι → ℝ}
    (hγ : ∀ i, 0 < γ i) {k_in : ℝ} {S₀ : Ω → ℝ} (hS₀ : Integrable S₀ P)
    (hS₀nonneg : ∀ᵐ ω ∂P, 0 ≤ S₀ ω) (c : ℝ≥0) :
    (∀ t : ℝ, 0 ≤ t → Integrable (substrate γ X k_in S₀ c t) P) ∧
    Tendsto (expectedSubstrate P γ X k_in S₀ c) atTop
      (nhds (k_in * π ⬝ᵥ ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ (1 : ι → ℝ)))) := by
  set Y := catalyticRateAt γ X c
  set A : ℝ → Ω → ℝ := fun t ω => accumulatedRate γ X c t ω
  set Γ := ∑ i, |γ i|
  have hAY (t : ℝ) (ω : Ω) : A t ω = ∫ u in (0 : ℝ)..t, Y u ω := rfl
  have hYm : Measurable (Function.uncurry Y) :=
    measurable_catalyticRateAt Measurable.of_discrete hX c
  have hYω (ω : Ω) : Measurable fun u => Y u ω := hYm.comp (measurable_id.prodMk measurable_const)
  have hYb (u : ℝ) (ω : Ω) : |Y u ω| ≤ Γ := abs_catalyticRateAt_le γ X c u ω
  have hYpos (u : ℝ) (ω : Ω) : 0 < Y u ω := hγ _
  have hint (ω : Ω) (a b : ℝ) : IntervalIntegrable (fun u => Y u ω) volume a b :=
    intervalIntegrable_of_bound (hYω ω) (fun u => hYb u ω) a b
  have hAcont (ω : Ω) : Continuous fun s => A s ω :=
    intervalIntegral.continuous_primitive (fun a b => hint ω a b) 0
  have hAm (s : ℝ) : Measurable (A s) := measurable_intervalIntegral hYm 0 s
  have hAjoint : Measurable (Function.uncurry A) :=
    measurable_uncurry_of_continuous_of_measurable hAcont hAm
  have hdiffA (ω : Ω) (s t : ℝ) : A t ω - A s ω = ∫ u in s..t, Y u ω := by
    rw [hAY, hAY]
    exact intervalIntegral.integral_interval_sub_left (hint ω 0 t) (hint ω 0 s)
  have hAmono (ω : Ω) {s t : ℝ} (hst : s ≤ t) : 0 ≤ A t ω - A s ω := by
    rw [hdiffA]
    exact intervalIntegral.integral_nonneg hst fun u _ => (hYpos u ω).le
  have hA0 (ω : Ω) : A 0 ω = 0 := by rw [hAY, intervalIntegral.integral_same]
  set g := Finset.univ.inf' Finset.univ_nonempty γ
  have hg0 : 0 < g := (Finset.lt_inf'_iff _).mpr fun i _ => hγ i
  have hgle (i : ι) : g ≤ γ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hAlow (ω : Ω) {t : ℝ} (ht : 0 ≤ t) : g * t ≤ A t ω := by
    have := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hint ω 0 t)
      fun u _ => hgle (X (Real.toNNReal ((c : ℝ) * u)) ω)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    rw [hAY]
    linarith
  -- the source integrand
  set K : ℝ → ℝ → Ω → ℝ := fun t s ω => Real.exp (-(A t ω - A s ω))
  have hKm (t : ℝ) : Measurable (Function.uncurry (K t)) :=
    Real.measurable_exp.comp (((hAm t).comp measurable_snd).sub hAjoint).neg
  have hKb (t : ℝ) : ∀ s ∈ Set.Icc 0 t, ∀ ω, |K t s ω| ≤ 1 := by
    intro s hs ω
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hAmono ω hs.2])
  set J : ℝ → Ω → ℝ := fun t ω => ∫ s in (0 : ℝ)..t, K t s ω
  have hJm (t : ℝ) : Measurable (J t) := measurable_intervalIntegral (hKm t) 0 t
  have hJb {t : ℝ} (ht : 0 ≤ t) (ω : Ω) : ‖J t ω‖ ≤ 1 * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht] at hs
    rw [Real.norm_eq_abs]
    exact hKb t s ⟨hs.1.le, hs.2⟩ ω
  have hE1 {t : ℝ} (ht : 0 ≤ t) :
      Integrable (fun ω => S₀ ω * Real.exp (-A t ω)) P := by
    refine hS₀.mul_bdd (c := 1) (Real.measurable_exp.comp (hAm t).neg).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := hAmono ω ht
    rw [hA0, sub_zero] at this
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hE2 {t : ℝ} (ht : 0 ≤ t) : Integrable (J t) P :=
    Integrable.of_bound (hJm t).aestronglyMeasurable _ (Eventually.of_forall (hJb ht))
  have hsub {t : ℝ} (ht : 0 ≤ t) : Integrable (substrate γ X k_in S₀ c t) P :=
    (hE1 ht).add ((hE2 ht).const_mul k_in)
  refine ⟨fun t ht => hsub ht, ?_⟩
  -- the semigroup
  set M := diagonal γ - (c : ℝ) • Q
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ne_zero_aux hγ hQ c.2)
  set B := (c : ℝ) • Q - diagonal γ
  have hBM : B = -M := by simp only [B, M, neg_sub]
  set E : ℝ → Matrix ι ι ℝ := ctmcTransition B
  set F : ℝ → ℝ := fun τ => π ⬝ᵥ (E τ *ᵥ 1)
  set G : ℝ → ℝ := fun τ => π ⬝ᵥ (-(M⁻¹) *ᵥ (E τ *ᵥ 1))
  have hEcont : Continuous E := continuous_matrix fun k l =>
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_ctmcTransition_backward B t) k) l).continuousAt
  have hFcont : Continuous F :=
    continuous_const.dotProduct (hEcont.matrix_mulVec continuous_const)
  have hGderiv (τ : ℝ) : HasDerivAt G (F τ) τ := by
    set w := π ᵥ* (-(M⁻¹))
    have hG : G = fun τ => ∑ k, w k * ∑ l, E τ k l := by
      funext τ
      simp only [G]
      rw [dotProduct_mulVec]
      simp only [dotProduct, mulVec, Pi.one_apply, mul_one, w]
    have hentry (k l : ι) : HasDerivAt (fun s => E s k l) ((B * E τ) k l) τ :=
      hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_ctmcTransition_backward B τ) k) l
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hentry k l).const_mul (w k)
    rw [hG]
    convert h using 1
    have hMinv : -(M⁻¹) * B = 1 := by rw [hBM, neg_mul_neg, nonsing_inv_mul _ hM]
    have : F τ = w ⬝ᵥ ((B * E τ) *ᵥ 1) := by
      simp only [F, w, dotProduct_mulVec, vecMul_vecMul]
      rw [← Matrix.mul_assoc, hMinv, Matrix.one_mul]
    rw [this]
    simp only [dotProduct, mulVec, Pi.one_apply, mul_one]
  have hFK {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ∫ ω, K t s ω ∂P = F (t - s) := by
    have := feynmanKac hQ hπ hstat hX hXlaw hγ c hs (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at this
    refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans this
    simp only [K, hdiffA]
    rfl
  have hmean {t : ℝ} (ht : 0 ≤ t) : expectedSubstrate P γ X k_in S₀ c t =
      ∫ ω, S₀ ω * Real.exp (-A t ω) ∂P + k_in * (G t - G 0) := by
    have h1 : expectedSubstrate P γ X k_in S₀ c t =
        ∫ ω, S₀ ω * Real.exp (-A t ω) ∂P + k_in * ∫ ω, J t ω ∂P := by
      rw [expectedSubstrate, ← integral_const_mul, ← integral_add (hE1 ht)
        ((hE2 ht).const_mul k_in)]
      rfl
    rw [h1]
    congr 2
    rw [integral_intervalIntegral_comm (hKm t) (hKb t) ht]
    have h2 : ∫ s in (0 : ℝ)..t, ∫ ω, K t s ω ∂P = ∫ s in (0 : ℝ)..t, F (t - s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      exact hFK hs.1 hs.2
    rw [h2, intervalIntegral.integral_comp_sub_left (fun τ => F τ) t, sub_self, sub_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hGderiv τ)
        (hFcont.intervalIntegrable _ _)]
  -- the limits
  have hGlim : Tendsto G atTop (nhds 0) := by
    have hc : Continuous fun v : ι → ℝ => π ⬝ᵥ (-(M⁻¹) *ᵥ v) :=
      continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have := (hc.tendsto 0).comp (tendsto_killed_mulVec hγ hQ c 1)
    simp only [mulVec_zero, dotProduct_zero] at this
    exact this
  have hG0 : -G 0 = π ⬝ᵥ (M⁻¹ *ᵥ 1) := by
    simp only [G, E, ctmcTransition_zero, one_mulVec, neg_mulVec, dotProduct_neg, neg_neg]
  have hfirst : Tendsto (fun t => ∫ ω, S₀ ω * Real.exp (-A t ω) ∂P) atTop (nhds 0) := by
    have hdecay : Tendsto (fun t : ℝ => (∫ ω, S₀ ω ∂P) * Real.exp (-(g * t))) atTop
        (nhds 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg0)
      simpa using this.const_mul (∫ ω, S₀ ω ∂P)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      refine integral_nonneg_of_ae ?_
      filter_upwards [hS₀nonneg] with ω hω
      exact mul_nonneg hω (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [← integral_mul_const]
      refine integral_mono_ae (hE1 ht) (hS₀.mul_const _) ?_
      filter_upwards [hS₀nonneg] with ω hω
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hAlow ω ht])) hω
  have hlim := hfirst.add ((hGlim.sub_const (G 0)).const_mul k_in)
  rw [zero_add, zero_sub, hG0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (hmean ht).symm

end ProbabilityPart

/-- **Steady-state substrate mean under randomly fluctuating catalytic rate.**
On a finite nonempty state space, let `Q` be an irreducible rate matrix, `π` its
stationary probability vector, and `γ` strictly positive. The jointly measurable process
`X` has the stationary CTMC path law with transition semigroup `exp(t • Q)`.
For nonnegative inflow and an integrable nonnegative initial substrate, the expectation of
the pathwise ODE solution converges, for every speed `c ≥ 0`, to
`k_in * πᵀ (diag γ - c Q)⁻¹ 1`; the matrix in this expression is invertible.
Complex diagonalization of `diag(γ⁻¹) Q` gives the spectral formula, using columns of
one invertible `U` and rows of its inverse. The mean tends to `k_in / E_π[γ]` at infinite
speed and to `k_in * E_π[1/γ]` at zero speed, and lies between these values at every speed.

`Matrix.IsIndecomposable` expresses irreducibility: every pair of states is connected
by a directed path of nonzero entries, equivalently positive off-diagonal jump rates.
Joint measurability and integrability make the stochastic ODE and its expectation precise.
Speeds use `ℝ≥0`, whose neighbourhood filter at `0` gives the one-sided slow limit.

Source: Ankit Gupta, Andreas Milias-Argeitis and Mustafa Khammash,
"Dynamic disorder in simple enzymatic reactions induces stochastic amplification of
substrate", Journal of the Royal Society Interface 14 (2017), 20170311,
https://doi.org/10.1098/rsif.2017.0311; arXiv:1704.08933, Proposition 2.1 and Theorem 2.2,
https://doi.org/10.48550/arXiv.1704.08933. -/
theorem steady_state_substrate_mean {ι Ω : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (Q : Matrix ι ι ℝ) (hQ : IsRateMatrix Q) (hirreducible : Q.IsIndecomposable)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1) (hπstationary : π ᵥ* Q = 0)
    (X : ℝ≥0 → Ω → ι) (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hXlaw : P.map (fun ω => fun t => X t ω) = ctmcPathMeasure hQ π)
    (k_in : ℝ) (hk_in : 0 ≤ k_in) (S₀ : Ω → ℝ)
    (hS₀ : Integrable S₀ P) (hS₀nonneg : ∀ᵐ ω ∂P, 0 ≤ S₀ ω) :
    ∃ m_eq : ℝ≥0 → ℝ,
      (∀ c : ℝ≥0,
        IsUnit (diagonal γ - (c : ℝ) • Q) ∧
        (∀ t : ℝ, 0 ≤ t → Integrable (substrate γ X k_in S₀ c t) P) ∧
        Tendsto (expectedSubstrate P γ X k_in S₀ c) atTop (nhds (m_eq c)) ∧
        m_eq c = k_in * dotProduct π ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ (1 : ι → ℝ))) ∧
      (∀ (U : Matrix ι ι ℂ) (eigenvalues : ι → ℂ), IsUnit U →
        diagonal (fun i => (γ i : ℂ)⁻¹) * Q.map Complex.ofReal =
          U * diagonal eigenvalues * U⁻¹ →
        ∀ c : ℝ≥0,
          (m_eq c : ℂ) = (k_in : ℂ) * ∑ i,
            (dotProduct (fun j => (π j : ℂ)) (fun j => U j i) *
              dotProduct (fun j => U⁻¹ i j) (fun j => (γ j : ℂ)⁻¹)) /
                (1 - ((c : ℝ) : ℂ) * eigenvalues i)) ∧
      Tendsto m_eq atTop (nhds (k_in / ∑ i, π i * γ i)) ∧
      Tendsto m_eq (nhds (0 : ℝ≥0)) (nhds (k_in * ∑ i, π i / γ i)) ∧
      (∀ c : ℝ≥0,
        k_in / (∑ i, π i * γ i) ≤ m_eq c ∧ m_eq c ≤ k_in * ∑ i, π i / γ i) := by
  refine ⟨fun c => k_in * dotProduct π ((diagonal γ - (c : ℝ) • Q)⁻¹ *ᵥ (1 : ι → ℝ)),
    fun c => ?_, ?_, ?_, ?_, fun c => ?_⟩
  · obtain ⟨hint, hlim⟩ := substrate_facts hQ hπ hπstationary hX hXlaw hγ hS₀ hS₀nonneg c
    exact ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_ne_zero_aux hγ hQ c.2)),
      hint, hlim, rfl⟩
  · intro U eigenvalues hU hdiag c
    rw [Complex.ofReal_mul]
    congr 1
    exact spectral_aux hγ hQ π U eigenvalues hU hdiag c.2
  · have := (tendsto_atTop_aux hγ hQ hirreducible hπ hπsum hπstationary).const_mul k_in
    rwa [mul_one_div] at this
  · exact (tendsto_zero_aux hγ π).const_mul k_in
  · have hv := resolvent_eq hγ hQ c.2
    refine ⟨?_, mul_le_mul_of_nonneg_left (upper_bound hγ hQ hπ hπstationary c.2 hv) hk_in⟩
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (lower_bound hγ hQ hπ hπsum hπstationary c.2 hv) hk_in

end WantedExt.Biology.FluctuatingCatalyticRateWanted
