/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronSimplex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Perron projection of a primitive nonnegative matrix

Diagonal scaling by a positive right Perron vector gives a primitive stochastic matrix.
Its power limit transfers back to the original matrix and excludes any other peripheral
eigenvalue, without assuming diagonalizability.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Probability.FiniteMarkovChainConvergence

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}

omit [DecidableEq ι] in
private lemma normalized_vectors (h : A.IsIrreducible) :
    ∃ (r : ℝ) (u v : ι → ℝ), 0 < r ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      A *ᵥ u = r • u ∧ v ᵥ* A = r • v ∧ ∑ i, u i = 1 ∧ v ⬝ᵥ u = 1 := by
  classical
  obtain ⟨r, x, hr, hx, hAx, -⟩ := h.perron_frobenius
  obtain ⟨s, y, -, hy, hAy, -⟩ := h.transpose.perron_frobenius
  have hyA : y ᵥ* A = s • y := by simpa only [mulVec_transpose] using hAy
  have hxy : 0 < y ⬝ᵥ x := Finset.sum_pos (fun i _ ↦ mul_pos (hy i) (hx i)) Finset.univ_nonempty
  obtain rfl := MetaMathlibExt.Matrix.eigenvalue_eq_of_dotProduct_ne_zero hxy.ne' hAx hyA
  let a := ∑ i, x i
  have ha : 0 < a := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  let u := a⁻¹ • x
  have hu (i : ι) : 0 < u i := mul_pos (inv_pos.mpr ha) (hx i)
  let b := y ⬝ᵥ u
  have hb : 0 < b := Finset.sum_pos (fun i _ ↦ mul_pos (hy i) (hu i)) Finset.univ_nonempty
  refine ⟨_, u, b⁻¹ • y, hr, hu, fun i ↦ mul_pos (inv_pos.mpr hb) (hy i), ?_, ?_, ?_, ?_⟩
  · simp only [u, mulVec_smul, hAx, smul_comm r]
  · rw [smul_vecMul, hyA, smul_comm]
  · simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ ha.ne'
  · rw [smul_dotProduct]; exact inv_mul_cancel₀ hb.ne'

omit [Nonempty ι] in
private lemma primitive_limit (h : A.IsPrimitive) {r : ℝ} {u v : ι → ℝ}
    (hr : 0 < r) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hAu : A *ᵥ u = r • u)
    (hvA : v ᵥ* A = r • v) (hvu : v ⬝ᵥ u = 1) :
    Tendsto (fun k : ℕ ↦ r⁻¹ ^ k • A ^ k) atTop (𝓝 (vecMulVec u v)) := by
  let D := diagonal u
  let E := diagonal fun i ↦ (u i)⁻¹
  let P := r⁻¹ • (E * A * D)
  let π := fun i ↦ v i * u i
  have hDE : D * E = 1 := by simp [D, E, (hu _).ne']
  have hED : E * D = 1 := by simp [D, E, (hu _).ne']
  -- Powers of the conjugate retain the same diagonal change of coordinates.
  have hpow (k : ℕ) : P ^ k = r⁻¹ ^ k • (E * A ^ k * D) := by
    induction k with
    | zero => simp [hED]
    | succ k ih =>
      rw [pow_succ, ih, show P = r⁻¹ • (E * A * D) from rfl, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_succ, pow_succ]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D E, hDE, Matrix.one_mul]
  have hp (k : ℕ) (i j : ι) : (P ^ k) i j = r⁻¹ ^ k * ((u i)⁻¹ * (A ^ k) i j * u j) := by
    simp [hpow, D, E]
  have hp1 (i j : ι) : P i j = r⁻¹ * ((u i)⁻¹ * A i j * u j) := by simpa using hp 1 i j
  have hP : P ∈ rowStochastic ℝ ι := by
    apply mem_rowStochastic_iff_sum.mpr
    refine ⟨fun i j ↦ hp1 i j ▸ mul_nonneg (inv_nonneg.mpr hr.le)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) (h.nonneg i j)) (hu j).le), fun i ↦ ?_⟩
    simp_rw [hp1, mul_assoc, ← Finset.mul_sum]
    change r⁻¹ * ((u i)⁻¹ * (A *ᵥ u) i) = 1
    rw [hAu, Pi.smul_apply, smul_eq_mul]; field_simp [(hu i).ne', hr.ne']
  have hprim : P.IsPrimitive := by
    obtain ⟨k, hk, hpos⟩ := h.exists_pos_pow
    exact ⟨hP.1, k, hk, fun i j ↦ hp k i j ▸ mul_pos (pow_pos (inv_pos.mpr hr) _)
      (mul_pos (mul_pos (inv_pos.mpr (hu i)) (hpos i j)) (hu j))⟩
  have hstat : π ᵥ* P = π := by
    funext j
    change ∑ i, π i * P i j = π j
    calc
      _ = ∑ i, (r⁻¹ * u j) * (v i * A i j) := Finset.sum_congr rfl fun i _ ↦ by
        rw [hp1]; dsimp [π]; field_simp [(hu i).ne']
      _ = (r⁻¹ * u j) * (v ᵥ* A) j := by rw [← Finset.mul_sum]; rfl
      _ = π j := by rw [hvA]; dsimp [π]; field_simp [hr.ne']
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := tendsto_pow_apply hP hprim (fun i ↦ (mul_pos (hv i) (hu i)).le) hvu hstat i j
  have heq (k : ℕ) : (r⁻¹ ^ k • A ^ k) i j = (u i / u j) * (P ^ k) i j := by
    rw [hp, Matrix.smul_apply, smul_eq_mul]; field_simp [(hu i).ne', (hu j).ne']
  simp_rw [heq]
  convert ht.const_mul (u i / u j) using 1
  simp [vecMulVec_apply]; field_simp [(hu j).ne']

-- A convergent sequence of powers not tending to zero can only come from the scalar one.
private lemma norm_lt_one_of_convergent_powers {q c : ℂ} (hq : q ≠ 1)
    (ht : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 c)) : ‖q‖ < 1 := by
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr ht
  have hmul := ht.mul_const q
  have hc : c * q = c := tendsto_nhds_unique hmul (by simpa only [pow_succ] using hshift)
  have hzero : c = 0 := by
    by_contra hn
    exact hq (mul_left_cancel₀ hn (hc.trans (mul_one c).symm))
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp (hzero ▸ ht)

omit [Nonempty ι] in
private lemma gap_of_tendsto_normalized {r : ℝ} (hr : 0 < r) {L : Matrix ι ι ℝ}
    (ht : Tendsto (fun k : ℕ ↦ r⁻¹ ^ k • A ^ k) atTop (𝓝 L))
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hne : z ≠ r) : ‖z‖ < r := by
  let B := A.map (algebraMap ℝ ℂ)
  change z ∈ spectrum ℂ B at hz
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx, hx0⟩ := hz.exists_hasEigenvector
  have hBx : B *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx0
  have hpow (k : ℕ) : B ^ k *ᵥ x = z ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, hBx, mulVec_smul, ih, smul_smul, pow_succ', mul_comm]
  -- Evaluation on a nonzero eigenvector coordinate recovers powers of the eigenvalue ratio.
  let f (M : Matrix ι ι ℝ) : ℂ := (∑ j, (M i j : ℂ) * x j) / x i
  have hf : Continuous f := by unfold f; fun_prop
  have he (k : ℕ) : f (r⁻¹ ^ k • A ^ k) = (z / (r : ℂ)) ^ k := by
    have hmap : (A ^ k).map (algebraMap ℝ ℂ) = B ^ k :=
      map_pow (algebraMap ℝ ℂ).mapMatrix A k
    have hsum : ∑ j, ((A ^ k) i j : ℂ) * x j = z ^ k * x i := by
      change ((A ^ k).map (algebraMap ℝ ℂ) *ᵥ x) i = _
      rw [hmap, hpow]; rfl
    dsimp only [f]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, mul_assoc, ← Finset.mul_sum, hsum, div_pow]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hi, inv_pow]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hq := norm_lt_one_of_convergent_powers (q := z / (r : ℂ))
    (fun heq ↦ hne ((div_eq_one_iff_eq (by exact_mod_cast hr.ne')).mp heq))
    (by simpa only [Function.comp_def, he] using hf.continuousAt.tendsto.comp ht)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr] at hq
  exact hq

/-- **Perron projection for primitive nonnegative matrices.** Let $A$ be a nonnegative real
square matrix of positive order with a strictly positive power $A^k$, $k\ge 1$. Its spectral
radius $r$ is positive. There are strictly positive real vectors $u,v$ with $Au=ru$,
$v^{\mathsf T}A=rv^{\mathsf T}$, $\sum_i u_i=1$ and $v^{\mathsf T}u=1$. The root $r$ of the
complex characteristic polynomial has multiplicity one, every other complex eigenvalue has
modulus less than $r$, and $r^{-j}A^j$ converges to $uv^{\mathsf T}$ as $j$ tends to infinity.

Source: H. Cheriyath and N. Agarwal, *On the Perron root and eigenvectors associated with a
subshift of finite type*, Linear Algebra and its Applications 633 (2022), 42–70, §1,
Perron–Frobenius theorem, p. 1 of arXiv:2005.03282v6 (https://arxiv.org/pdf/2005.03282v6),
for the positive eigenvectors, spectral gap, simplicity and limit with $v^{\mathsf T}u=1$.
The additional normalization $\sum_i u_i=1$ is derived here. -/
theorem IsPrimitive.exists_perron_projection (h : A.IsPrimitive) :
    ∃ (r : ℝ) (u v : ι → ℝ), 0 < r ∧
      ENNReal.ofReal r = spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ∧ (∀ i, 0 < u i) ∧
      (∀ i, 0 < v i) ∧ A *ᵥ u = r • u ∧ v ᵥ* A = r • v ∧ ∑ i, u i = 1 ∧ v ⬝ᵥ u = 1 ∧
      (A.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (r : ℂ) = 1 ∧
      (∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z ≠ r → ‖z‖ < r) ∧
      Tendsto (fun k : ℕ ↦ r⁻¹ ^ k • A ^ k) atTop (𝓝 (vecMulVec u v)) := by
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, hsum, hdot⟩ := normalized_vectors h.isIrreducible
  have ht := primitive_limit h hr hu hv hAu hvA hdot
  obtain ⟨hrmem, hbound⟩ := MetaMathlibExt.Matrix.norm_le_of_mem_spectrum_of_vecMul_eq_smul
    h.isIrreducible hv hvA
  refine ⟨r, u, v, hr, ?_, hu, hv, hAu, hvA, hsum, hdot, ?_,
    fun _ hz hne ↦ gap_of_tendsto_normalized hr ht hz hne, ht⟩
  · rw [spectralRadius_eq_of_unital]
    have heq : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
      apply ENNReal.coe_inj.mpr
      apply NNReal.eq
      change ‖(r : ℂ)‖ = (r.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hr.le, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine le_antisymm (heq ▸ le_iSup₂_of_le (r : ℂ) hrmem le_rfl) ?_
    refine iSup₂_le fun z hz ↦ ?_
    apply ENNReal.coe_le_coe.mpr
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.le]
    exact hbound z hz
  -- Algebraic simplicity survives extension of scalars from the reals to the complexes.
  · rw [charpoly_map]
    change (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity ((algebraMap ℝ ℂ) r) = 1
    rw [← Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective]
    exact h.isIrreducible.isSupportIrreducible.rootMultiplicity_charpoly_eq_one
      (fun i j _ ↦ h.nonneg i j) hv hu hAu hvA

end Matrix
