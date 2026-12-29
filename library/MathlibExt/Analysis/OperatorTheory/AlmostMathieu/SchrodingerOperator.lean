/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Analysis.InnerProductSpace.BilateralShift

/-!
# Discrete Schrödinger operators on `ℓ²(ℤ)`

For a bounded real potential `V : ℤ → ℝ` the operator
`(H u) n = u (n + 1) + u (n - 1) + V n * u n` is bounded and self-adjoint on `ℓ²(ℤ)`. This file
also contains the characterisation of its spectrum by approximate eigenvectors and the bound of
the resolvent by the inverse distance to the spectrum.
-/

@[expose] public section

open Filter Topology Complex Set

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

-- The Hilbert space `ℓ²(ℤ)` of square-summable complex sequences.
/-- The Hilbert space `ℓ²(ℤ)` of square-summable families of complex numbers indexed by `ℤ`. -/
abbrev L2Z : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- The squares `‖f n‖ ^ 2` of the moduli of the terms of `f ∈ ℓ²(ℤ)` have the sum `‖f‖ ^ 2`. -/
theorem hasSum_norm_sq (f : L2Z) : HasSum (fun n ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa using h

/-- The squares `‖f n‖ ^ 2` of the moduli of the terms of `f ∈ ℓ²(ℤ)` are summable. -/
theorem summable_norm_sq (f : L2Z) : Summable fun n ↦ ‖f n‖ ^ 2 := (hasSum_norm_sq f).summable

/-- Every term of `f ∈ ℓ²(ℤ)` has modulus at most `‖f‖`. -/
theorem norm_apply_le (f : L2Z) (n : ℤ) : ‖f n‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by norm_num) f n

/-- A square-summable sequence as an element of `ℓ²(ℤ)`. -/
def mkL2Z (f : ℤ → ℂ) (hf : Summable fun n ↦ ‖f n‖ ^ 2) : L2Z :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

/-- The terms of the element `mkL2Z f hf` of `ℓ²(ℤ)` are those of the sequence `f`. -/
@[simp]
theorem mkL2Z_apply (f : ℤ → ℂ) (hf : Summable fun n ↦ ‖f n‖ ^ 2) (n : ℤ) : mkL2Z f hf n = f n :=
  rfl

/-- Let `f, g ∈ ℓ²(ℤ)` and let `C` be real. If `‖f n‖ ^ 2 ≤ C * ‖g n‖ ^ 2` for every `n`, then
`‖f‖ ^ 2 ≤ C * ‖g‖ ^ 2`. -/
theorem norm_sq_mono {f g : L2Z} {C : ℝ} (h : ∀ n, ‖f n‖ ^ 2 ≤ C * ‖g n‖ ^ 2) :
    ‖f‖ ^ 2 ≤ C * ‖g‖ ^ 2 :=
  hasSum_le h (hasSum_norm_sq f) ((hasSum_norm_sq g).mul_left C)

/-- Multiplication by a real sequence bounded by `B`, as a linear map of `ℓ²(ℤ)`. -/
def mulLin (V : ℤ → ℝ) (B : ℝ) (hB : ∀ n, |V n| ≤ B) : L2Z →ₗ[ℂ] L2Z where
  toFun u := mkL2Z (fun n ↦ (V n : ℂ) * u n) (by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_norm_sq u).mul_left (B ^ 2))
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hB n)
  map_add' u w := by
    apply lp.ext
    funext n
    simp [mul_add]
  map_smul' c u := by
    apply lp.ext
    funext n
    simp
    ring

private theorem mulLin_apply (V : ℤ → ℝ) (B : ℝ) (hB : ∀ n, |V n| ≤ B) (u : L2Z) (n : ℤ) :
    mulLin V B hB u n = (V n : ℂ) * u n := rfl

/-- If the real sequence `V` is bounded by `B` in absolute value, then multiplication by `V` maps
`u ∈ ℓ²(ℤ)` to an element of norm at most `B * ‖u‖`. -/
theorem norm_mulLin_le (V : ℤ → ℝ) (B : ℝ) (hB : ∀ n, |V n| ≤ B) (u : L2Z) :
    ‖mulLin V B hB u‖ ≤ B * ‖u‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h : ‖mulLin V B hB u‖ ^ 2 ≤ B ^ 2 * ‖u‖ ^ 2 := by
    refine norm_sq_mono fun n ↦ ?_
    rw [mulLin_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hB n
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- Multiplication by a bounded real sequence, as a bounded operator of `ℓ²(ℤ)`; it is zero if the
sequence is unbounded. -/
noncomputable def mulOp (V : ℤ → ℝ) : L2Z →L[ℂ] L2Z :=
  open Classical in
  if h : ∃ B, ∀ n, |V n| ≤ B then
    (mulLin V h.choose h.choose_spec).mkContinuous h.choose (norm_mulLin_le V _ h.choose_spec)
  else 0

private theorem mulOp_apply {V : ℤ → ℝ} {B : ℝ} (hB : ∀ n, |V n| ≤ B) (u : L2Z) (n : ℤ) :
    mulOp V u n = (V n : ℂ) * u n := by
  have h : ∃ B, ∀ n, |V n| ≤ B := ⟨B, hB⟩
  rw [mulOp, dite_eq_left h]
  rfl

private theorem isSelfAdjoint_mulOp {V : ℤ → ℝ} {B : ℝ} (hB : ∀ n, |V n| ≤ B) :
    IsSelfAdjoint (mulOp V) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  change inner ℂ (mulOp V u) w = inner ℂ u (mulOp V w)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [mulOp_apply hB, mulOp_apply hB]
  simp
  ring

/-- The discrete Schrödinger operator `(H u) n = u (n + 1) + u (n - 1) + V n * u n` on `ℓ²(ℤ)` with
a bounded real potential `V`. -/
noncomputable def schrOp (V : ℤ → ℝ) : L2Z →L[ℂ] L2Z :=
  lp.bilateralShift + star lp.bilateralShift + mulOp V

/-- If the real potential `V` is bounded, then `schrOp V` acts on `u ∈ ℓ²(ℤ)` by
`(H u) n = u (n + 1) + u (n - 1) + V n * u n`. -/
theorem schrOp_apply {V : ℤ → ℝ} {B : ℝ} (hB : ∀ n, |V n| ≤ B) (u : L2Z) (n : ℤ) :
    schrOp V u n = u (n + 1) + u (n - 1) + (V n : ℂ) * u n := by
  rw [schrOp, add_apply, add_apply, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
    lp.bilateralShift_apply, lp.adjoint_bilateralShift_apply, mulOp_apply hB]
  ring

/-- The discrete Schrödinger operator `schrOp V` with a bounded real potential `V` is
self-adjoint. -/
theorem isSelfAdjoint_schrOp {V : ℤ → ℝ} {B : ℝ} (hB : ∀ n, |V n| ≤ B) :
    IsSelfAdjoint (schrOp V) := by
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_mulOp hB)
  rw [ContinuousLinearMap.isSelfAdjoint_iff', schrOp, ContinuousLinearMap.star_eq_adjoint, map_add,
    map_add, ContinuousLinearMap.adjoint_adjoint, h1, add_comm (ContinuousLinearMap.adjoint _)]

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem isSelfAdjoint_sub_real {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (e : ℝ) :
    IsSelfAdjoint (A - (e : ℂ) • (1 : E →L[ℂ] E)) := by
  refine hA.sub ?_
  rw [IsSelfAdjoint, star_smul, star_one]
  simp

/- A self-adjoint operator which is bounded below is invertible. -/
private theorem isUnit_of_bounded_below {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {c : ℝ} (hc : 0 < c)
    (h : ∀ u, c * ‖u‖ ≤ ‖A u‖) : IsUnit A := by
  have h1 : IsUnit (A * A) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (A * A)
      (c := ⟨c ^ 2, by positivity⟩) (by exact_mod_cast (by positivity : (0 : ℝ) < c ^ 2))
      fun u ↦ ?_
    have h2 : inner ℂ ((A * A) u) u = ((‖A u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_apply_eq_comp]
      have h3 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA) (A u) u
      change inner ℂ (A (A u)) u = inner ℂ (A u) (A u) at h3
      rw [h3, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change ‖u‖ ^ 2 * c ^ 2 ≤ ‖A u‖ ^ 2
    rw [← mul_pow, mul_comm]
    have := h u
    gcongr
  exact (Commute.refl A).isUnit_mul_iff.mp h1 |>.1

/-- Let `A` be a bounded self-adjoint operator on a complex Hilbert space, let `e` be real and let
`c > 0`. If `c * ‖u‖ ≤ ‖A u - e u‖` for every `u`, then `e` is not in the spectrum of `A`. -/
theorem notMem_spectrum_of_bounded_below {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {e c : ℝ}
    (hc : 0 < c) (h : ∀ u, c * ‖u‖ ≤ ‖A u - (e : ℂ) • u‖) : (e : ℂ) ∉ spectrum ℂ A := by
  rw [spectrum.mem_iff, not_not]
  have h1 := isUnit_of_bounded_below (isSelfAdjoint_sub_real hA e) hc
    (fun u ↦ by simpa using h u)
  have h2 : algebraMap ℂ (E →L[ℂ] E) (e : ℂ) - A = -(A - (e : ℂ) • (1 : E →L[ℂ] E)) := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  rw [h2]
  exact h1.neg

/-- Let `A` be a bounded self-adjoint operator on a complex Hilbert space, let `e` be real and let
`d > 0`. If no real `s` with `|s - e| < d` is in the spectrum of `A`, then `A - e` has a two-sided
inverse `R` with `‖R‖ ≤ 1 / d`. -/
theorem exists_resolvent {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {e d : ℝ} (hd : 0 < d)
    (h : ∀ s : ℝ, |s - e| < d → (s : ℂ) ∉ spectrum ℂ A) :
    ∃ R : E →L[ℂ] E, ‖R‖ ≤ 1 / d ∧ (∀ u, A (R u) - (e : ℂ) • R u = u) ∧
      ∀ u, R (A u - (e : ℂ) • u) = u := by
  have he : (e : ℂ) ∉ spectrum ℂ A := h e (by simpa using hd)
  rw [spectrum.mem_iff, not_not] at he
  have h2 : algebraMap ℂ (E →L[ℂ] E) (e : ℂ) - A = -(A - (e : ℂ) • (1 : E →L[ℂ] E)) := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  rw [h2] at he
  have hunit : IsUnit (A - (e : ℂ) • (1 : E →L[ℂ] E)) := by simpa using he.neg
  obtain ⟨U, hU⟩ := hunit
  set R : E →L[ℂ] E := ((U⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) with hR
  have hRl : R * (A - (e : ℂ) • (1 : E →L[ℂ] E)) = 1 := by rw [hR, ← hU]; exact U.inv_mul
  have hRr : (A - (e : ℂ) • (1 : E →L[ℂ] E)) * R = 1 := by rw [hR, ← hU]; exact U.mul_inv
  have hsa : IsSelfAdjoint R := by
    have h3 := isSelfAdjoint_sub_real hA e
    rw [← hU] at h3
    have h4 : star R * (A - (e : ℂ) • (1 : E →L[ℂ] E)) = 1 := by
      have := congrArg star hRr
      rwa [star_mul, star_one, (isSelfAdjoint_sub_real hA e).star_eq] at this
    calc star R = star R * ((A - (e : ℂ) • (1 : E →L[ℂ] E)) * R) := by rw [hRr, mul_one]
      _ = R := by rw [← mul_assoc, h4, one_mul]
  refine ⟨R, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases subsingleton_or_nontrivial E with hE | hE
    · have : R = 0 := ContinuousLinearMap.ext fun u ↦ Subsingleton.elim _ _
      rw [this, norm_zero]
      positivity
    · obtain ⟨k, hk, hk'⟩ := spectrum.exists_nnNorm_eq_spectralRadius R
      rw [hsa.spectralRadius_eq_nnNorm] at hk'
      have hk2 : ‖k‖ = ‖R‖ := by
        have := ENNReal.coe_injective hk'
        exact congrArg NNReal.toReal this
      rw [← hk2]
      have hk0 : k ≠ 0 := by
        rintro rfl
        have : (0 : ℂ) ∉ spectrum ℂ R := by
          rw [spectrum.zero_notMem_iff]
          exact ⟨U⁻¹, rfl⟩
        exact this hk
      have hkinv : k⁻¹ ∈ spectrum ℂ (A - (e : ℂ) • (1 : E →L[ℂ] E)) := by
        rw [← hU]
        have h5 : ((Units.mk0 k hk0 : ℂˣ) : ℂ) ∈ spectrum ℂ ((U⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) := hk
        have h6 := (spectrum.inv_mem_iff (r := Units.mk0 k hk0) (a := U⁻¹)).mp h5
        simpa using h6
      have h7 : k⁻¹ + e ∈ spectrum ℂ A := by
        rw [spectrum.add_mem_iff, Algebra.algebraMap_eq_smul_one, neg_add_eq_sub]
        exact hkinv
      have hreal := hA.mem_spectrum_eq_re h7
      have h9 : ¬ |(k⁻¹ + e).re - e| < d := fun hlt ↦ h _ hlt (hreal ▸ h7)
      push Not at h9
      have h10 : ‖k⁻¹‖ = |(k⁻¹ + e).re - e| := by
        have : k⁻¹ = (((k⁻¹ + e).re - e : ℝ) : ℂ) := by
          push_cast
          rw [← hreal]
          ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        congr 1
        simp
      rw [← h10, norm_inv] at h9
      rw [one_div]
      exact (le_inv_comm₀ hd (norm_pos_iff.mpr hk0)).mp h9
  · have := congrArg (fun T : E →L[ℂ] E ↦ T u) hRr
    simpa using this
  · have := congrArg (fun T : E →L[ℂ] E ↦ T u) hRl
    simpa using this

end Spectrum

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
