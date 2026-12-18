/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import MathlibExt.Analysis.Matrix.TraceEigenvalues

/-!
# Euclidean congruence of quadratic equations

Quadratic polynomials, their centres and kernel components, and equation congruence under
orthogonal maps, translations, and nonzero real equation multipliers.

Sources: Batildo Requejo Fernández, *Geometría*, chapter X, Lemma 1.4 and §§2.1, 2.4, 2.6,
https://matematicas.unex.es/~brequejo/GEOMETRIA%20PROYECTIVA%2C%20AFIN%20Y%20EUCLIDEA/CAPITULO%2010.pdf#page=10;
Frédéric Paulin, *Cours d'agrégation : algèbre et géométrie euclidienne et hermitienne*,
Definition 3.11, p. 99, and Theorem 3.15, pp. 108–109,
https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=108.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.mathlibStandardSet true

namespace MathlibExt.Geometry.EuclideanCongruenceQuadraticEquationsWanted

open scoped RealInnerProductSpace
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

/-- The real quadratic polynomial `⟪A x, x⟫ + 2 * ⟪b, x⟫ + c` on Euclidean space. -/
noncomputable def quadraticPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadForm A (WithLp.ofLp x) + 2 * ⟪b, x⟫ + c

/-- The predicate `Aa = −b`; for symmetric `A`, this says that `a` is a centre of the quadratic
polynomial. -/
def IsCentre {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b a : EuclideanSpace ℝ (Fin n)) : Prop :=
  Matrix.toEuclideanLin A a = -b

/-- The orthogonal projection of the linear coefficient onto the kernel of `A`. -/
noncomputable def kernelComponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  let K := LinearMap.ker (Matrix.toEuclideanLin A)
  letI := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact K.starProjection b

/-- Equation congruence allows a Euclidean motion and a nonzero equation multiplier. -/
def EquationsCongruent {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
    ∃ t : EuclideanSpace ℝ (Fin n), ∀ x : EuclideanSpace ℝ (Fin n),
      g x = r * f (U x + t)

private lemma quadForm_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm A (WithLp.ofLp x) = ⟪Matrix.toEuclideanLin A x, x⟫ := by
  simp [quadForm, EuclideanSpace.inner_eq_star_dotProduct]

private lemma centre_iff_kernelComponent_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) :
    (∃ a, IsCentre A b a) ↔ kernelComponent A b = 0 := by
  let T := Matrix.toEuclideanLin A
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hr : (LinearMap.ker T)ᗮ = LinearMap.range T := by
    rw [← hT.orthogonal_range, Submodule.orthogonal_orthogonal]
  change (∃ a, T a = -b) ↔ (LinearMap.ker T).starProjection b = 0
  rw [Submodule.starProjection_apply_eq_zero_iff, hr, LinearMap.mem_range]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨-a, ?_⟩ <;> simpa using congrArg Neg.neg ha

private lemma centre_value_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (a a' : EuclideanSpace ℝ (Fin n)) (ha : IsCentre A b a)
    (ha' : IsCentre A b a') : quadraticPolynomial A b c a = quadraticPolynomial A b c a' := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hA)
  have h := hT a a'
  change Matrix.toEuclideanLin A a = -b at ha
  change Matrix.toEuclideanLin A a' = -b at ha'
  rw [ha, ha', inner_neg_left, inner_neg_right, real_inner_comm b a] at h
  simp only [quadraticPolynomial, quadForm_eq_inner, ha, ha', inner_neg_left]
  linarith

private lemma centre_translation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (ha : IsCentre A b a)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticPolynomial A b c (x + a) =
      quadForm A (WithLp.ofLp x) + quadraticPolynomial A b c a := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hA)
  change Matrix.toEuclideanLin A a = -b at ha
  have hcross : ⟪Matrix.toEuclideanLin A x, a⟫ = -⟪b, x⟫ := by
    rw [hT, ha, inner_neg_right, real_inner_comm b x]
  simp only [quadraticPolynomial, quadForm_eq_inner, map_add, inner_add_left,
    inner_add_right, ha, inner_neg_left, hcross]
  ring

private lemma polynomial_translation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (t x : EuclideanSpace ℝ (Fin n)) :
    quadraticPolynomial A b c (x + t) = quadForm A (WithLp.ofLp x) +
      2 * ⟪Matrix.toEuclideanLin A t + b, x⟫ + quadraticPolynomial A b c t := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hA)
  simp only [quadraticPolynomial, quadForm_eq_inner, map_add, inner_add_left,
    inner_add_right]
  rw [hT x t, real_inner_comm (Matrix.toEuclideanLin A t) x]
  ring

private lemma quadForm_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    quadForm A (WithLp.ofLp (x + y)) = quadForm A (WithLp.ofLp x) +
      quadForm A (WithLp.ofLp y) + 2 * ⟪Matrix.toEuclideanLin A x, y⟫ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hA)
  simp only [quadForm_eq_inner, map_add, inner_add_left, inner_add_right]
  rw [hT y x, real_inner_comm (Matrix.toEuclideanLin A x) y]
  ring

private lemma bilinear_of_quadratic {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (r : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hq : ∀ x, quadForm B (WithLp.ofLp x) = r * quadForm A (WithLp.ofLp (U x))) :
    ∀ x y, ⟪Matrix.toEuclideanLin B x, y⟫ =
      r * ⟪Matrix.toEuclideanLin A (U x), U y⟫ := by
  intro x y
  have hp := hq (x + y)
  rw [map_add, quadForm_add B hB, quadForm_add A hA, hq x, hq y] at hp
  nlinarith

private lemma kernel_transport {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (hr : r ≠ 0)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hq : ∀ x y, ⟪Matrix.toEuclideanLin B x, y⟫ =
      r * ⟪Matrix.toEuclideanLin A (U x), U y⟫)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin B x = 0 ↔ Matrix.toEuclideanLin A (U x) = 0 := by
  constructor
  · intro hx
    apply ext_inner_right ℝ
    intro y
    have hh := hq x (U.symm y)
    rw [hx, inner_zero_left, U.apply_symm_apply] at hh
    rw [inner_zero_left]
    exact (mul_eq_zero.mp hh.symm).resolve_left hr
  · intro hx
    apply ext_inner_right ℝ
    intro y
    rw [hq, hx, inner_zero_left, mul_zero, inner_zero_left]

private lemma kernelComponent_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin A (kernelComponent A b) = 0 := by
  apply LinearMap.mem_ker.mp
  exact Submodule.starProjection_apply_mem (LinearMap.ker (Matrix.toEuclideanLin A)) b

private lemma kernelComponent_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b k : EuclideanSpace ℝ (Fin n)) (hk : Matrix.toEuclideanLin A k = 0) :
    ⟪kernelComponent A b, k⟫ = ⟪b, k⟫ := by
  change ⟪(LinearMap.ker (Matrix.toEuclideanLin A)).starProjection b, k⟫ = _
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hk]

private lemma motion_kernelComponent {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (b d : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : r ≠ 0)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n))
    (hl : ∀ x, ⟪d, x⟫ = r * ⟪Matrix.toEuclideanLin A t + b, U x⟫)
    (hq : ∀ x y, ⟪Matrix.toEuclideanLin B x, y⟫ =
      r * ⟪Matrix.toEuclideanLin A (U x), U y⟫) :
    kernelComponent B d = r • U.symm (kernelComponent A b) := by
  let K := LinearMap.ker (Matrix.toEuclideanLin B)
  have hz : K.starProjection (U.symm (kernelComponent A b)) =
      U.symm (kernelComponent A b) := by
    apply Submodule.starProjection_eq_self_iff.mpr
    apply (kernel_transport A B r hr U hq _).mpr
    simpa using kernelComponent_mem A b
  apply ext_inner_right ℝ
  intro x
  let k := K.starProjection x
  have hk : Matrix.toEuclideanLin B k = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K x)
  have hUk := (kernel_transport A B r hr U hq k).mp hk
  have hAt : ⟪Matrix.toEuclideanLin A t, U k⟫ = 0 := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hA), hUk, inner_zero_right]
  have hv : ⟪kernelComponent B d, x⟫ = ⟪d, k⟫ :=
    Submodule.inner_starProjection_left_eq_right K d x
  have hu := U.inner_map_map (U.symm (kernelComponent A b)) k
  simp only [U.apply_symm_apply] at hu
  have hp := Submodule.inner_starProjection_left_eq_right K
    (U.symm (kernelComponent A b)) x
  rw [hz] at hp
  rw [hv, hl k, inner_add_left, hAt, zero_add, ← kernelComponent_inner A b (U k) hUk,
    hu, ← hp, inner_smul_left, conj_trivial]

private lemma motion_coefficients {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (b d : EuclideanSpace ℝ (Fin n))
    (c e r : ℝ) (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n))
    (h : ∀ x, quadraticPolynomial B d e x = r * quadraticPolynomial A b c (U x + t)) :
    (∀ x, quadForm B (WithLp.ofLp x) = r * quadForm A (WithLp.ofLp (U x))) ∧
    (∀ x, ⟪d, x⟫ = r * ⟪Matrix.toEuclideanLin A t + b, U x⟫) ∧
    (∀ x y, ⟪Matrix.toEuclideanLin B x, y⟫ =
      r * ⟪Matrix.toEuclideanLin A (U x), U y⟫) := by
  have hz := h 0
  simp only [map_zero, zero_add] at hz
  have hz0 : quadraticPolynomial B d e 0 = e := by simp [quadraticPolynomial, quadForm]
  rw [hz0] at hz
  simp only [quadraticPolynomial, quadForm_eq_inner] at hz
  have hq (x : EuclideanSpace ℝ (Fin n)) :
      quadForm B (WithLp.ofLp x) = r * quadForm A (WithLp.ofLp (U x)) := by
    have hp := h x
    have hm := h (-x)
    rw [polynomial_translation A hA] at hp hm
    simp only [quadraticPolynomial, quadForm_eq_inner, map_neg, inner_neg_left,
      inner_neg_right, neg_neg] at hp hm ⊢
    nlinarith [hz]
  refine ⟨hq, ?_, ?_⟩
  · intro x
    have hp := h x
    rw [polynomial_translation A hA, quadraticPolynomial, hq x] at hp
    simp only [quadraticPolynomial, quadForm_eq_inner] at hp
    nlinarith [hz]
  · exact bilinear_of_quadratic A B hA hB r U hq

private lemma motion_centre {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (b d : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (t a : EuclideanSpace ℝ (Fin n)) (ha : IsCentre A b a)
    (hl : ∀ x, ⟪d, x⟫ = r * ⟪Matrix.toEuclideanLin A t + b, U x⟫)
    (hq : ∀ x y, ⟪Matrix.toEuclideanLin B x, y⟫ =
      r * ⟪Matrix.toEuclideanLin A (U x), U y⟫) :
    IsCentre B d (U.symm (a - t)) := by
  change Matrix.toEuclideanLin B (U.symm (a - t)) = -d
  apply ext_inner_right ℝ
  intro y
  rw [hq, U.apply_symm_apply, map_sub, inner_sub_left, inner_neg_left]
  change Matrix.toEuclideanLin A a = -b at ha
  rw [ha, inner_neg_left]
  have hh := hl y
  simp only [inner_add_left] at hh
  nlinarith

private lemma spectral_isometry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (r : ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, r * (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i =
      (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues (σ i)) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x, quadForm B (WithLp.ofLp x) = r * quadForm A (WithLp.ofLp (U x)) := by
  let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
  let hBH := Matrix.isHermitian_iff_isSymm.mpr hB
  let U := hBH.eigenvectorBasis.equiv hAH.eigenvectorBasis σ.symm
  refine ⟨U, fun x => ?_⟩
  have hinner (i : Fin n) :
      ⟪hAH.eigenvectorBasis i, U x⟫ = ⟪hBH.eigenvectorBasis (σ i), x⟫ := by
    have hu : U (hBH.eigenvectorBasis (σ i)) = hAH.eigenvectorBasis i := by
      simp [U, OrthonormalBasis.equiv_apply_basis]
    rw [← hu, U.inner_map_map]
  rw [quadForm_eq_inner, quadForm_eq_inner, real_inner_comm,
    MetaMathlibExt.inner_toEuclideanLin_self_eq_sum hBH,
    real_inner_comm, MetaMathlibExt.inner_toEuclideanLin_self_eq_sum hAH,
    Finset.mul_sum]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinner, ← hσ i]
  ring

private lemma spectral_permutation {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (r : ℝ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hq : ∀ x y, ⟪Matrix.toEuclideanLin B x, y⟫ =
      r * ⟪Matrix.toEuclideanLin A (U x), U y⟫) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      r * (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i =
        (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues (σ i) := by
  let hAH := Matrix.isHermitian_iff_isSymm.mpr hA
  let hBH := Matrix.isHermitian_iff_isSymm.mpr hB
  let bA := hAH.eigenvectorBasis
  let bB := hBH.eigenvectorBasis
  let bU := bA.map U.symm
  let P : Matrix (Fin n) (Fin n) ℝ := fun i j => ⟪bB j, bU i⟫ ^ 2
  have hP := MetaMathlibExt.overlap_mem_doublyStochastic bU bB
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hAH
  have hAeig (i : Fin n) : Matrix.toEuclideanLin A (bA i) = hAH.eigenvalues i • bA i := by
    apply WithLp.ofLp_injective
    simpa [bA] using hAH.mulVec_eigenvectorBasis i
  have hBeig (j : Fin n) : Matrix.toEuclideanLin B (bB j) = hBH.eigenvalues j • bB j := by
    apply WithLp.ofLp_injective
    simpa [bB] using hBH.mulVec_eigenvectorBasis j
  have hzero (i j : Fin n) :
      (r * hAH.eigenvalues i - hBH.eigenvalues j) ^ 2 * P i j = 0 := by
    have hh := hq (bB j) (U.symm (bA i))
    rw [hBeig, inner_smul_left, conj_trivial, U.apply_symm_apply,
      hsym (U (bB j)) (bA i), hAeig, inner_smul_right] at hh
    have hi := U.inner_map_map (bB j) (U.symm (bA i))
    simp only [U.apply_symm_apply] at hi
    rw [hi] at hh
    change (r * hAH.eigenvalues i - hBH.eigenvalues j) ^ 2 *
      ⟪bB j, U.symm (bA i)⟫ ^ 2 = 0
    have he : (r * hAH.eigenvalues i - hBH.eigenvalues j) *
        ⟪bB j, U.symm (bA i)⟫ = 0 := by nlinarith [hh]
    nlinarith [sq_nonneg ((r * hAH.eigenvalues i - hBH.eigenvalues j) *
      ⟪bB j, U.symm (bA i)⟫)]
  obtain ⟨σ, hσ⟩ := MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic hP
    (fun i j => (r * hAH.eigenvalues i - hBH.eigenvalues j) ^ 2)
  have hsum : ∑ i, ∑ j, (r * hAH.eigenvalues i - hBH.eigenvalues j) ^ 2 * P i j = 0 := by
    simp only [hzero, Finset.sum_const_zero]
  change (∑ i, (r * hAH.eigenvalues i - hBH.eigenvalues (σ i)) ^ 2) ≤
    ∑ i, ∑ j, (r * hAH.eigenvalues i - hBH.eigenvalues j) ^ 2 * P i j at hσ
  rw [hsum] at hσ
  refine ⟨σ, fun i => ?_⟩
  have hi : (r * hAH.eigenvalues i - hBH.eigenvalues (σ i)) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ =>
      sq_nonneg (r * hAH.eigenvalues j - hBH.eigenvalues (σ j))) (Finset.mem_univ i)).trans hσ
  nlinarith [hi]

private lemma centred_congruence {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (b d : EuclideanSpace ℝ (Fin n))
    (c e : ℝ) (a a' : EuclideanSpace ℝ (Fin n)) (ha : IsCentre A b a)
    (ha' : IsCentre B d a') (r : ℝ) (hr : r ≠ 0)
    (hc : quadraticPolynomial B d e a' = r * quadraticPolynomial A b c a)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, r * (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i =
      (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues (σ i)) :
    EquationsCongruent (quadraticPolynomial A b c) (quadraticPolynomial B d e) := by
  obtain ⟨U, hU⟩ := spectral_isometry A B hA hB r σ hσ
  refine ⟨r, hr, U, a - U a', fun x => ?_⟩
  have hg := centre_translation B hB d e a' ha' (x - a')
  have hf := centre_translation A hA b c a ha (U (x - a'))
  rw [sub_add_cancel] at hg
  have ht : U (x - a') + a = U x + (a - U a') := by
    rw [map_sub]
    abel
  rw [ht] at hf
  rw [hg, hf, hU, hc]
  ring

private lemma uncentred_translation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hu : kernelComponent A b ≠ 0) :
    ∃ a : EuclideanSpace ℝ (Fin n), ∀ x,
      quadraticPolynomial A b c (x + a) =
        quadForm A (WithLp.ofLp x) + 2 * ⟪kernelComponent A b, x⟫ := by
  let u := kernelComponent A b
  let K := LinearMap.ker (Matrix.toEuclideanLin A)
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hrange : Kᗮ = LinearMap.range (Matrix.toEuclideanLin A) := by
    change (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ = _
    rw [← hsym.orthogonal_range, Submodule.orthogonal_orthogonal]
  have hb : b - u ∈ LinearMap.range (Matrix.toEuclideanLin A) := by
    rw [← hrange]
    exact Submodule.sub_starProjection_mem_orthogonal b
  obtain ⟨s, hs⟩ := hb
  let a := -s
  have ha : Matrix.toEuclideanLin A a + b = u := by
    simp only [a, map_neg, hs]
    abel
  let k := (-quadraticPolynomial A b c a / (2 * ‖u‖ ^ 2)) • u
  have huK : Matrix.toEuclideanLin A u = 0 := kernelComponent_mem A b
  have hk : Matrix.toEuclideanLin A k = 0 := by
    rw [map_smul, huK, smul_zero]
  have hqk : quadForm A (WithLp.ofLp k) = 0 := by
    rw [quadForm_eq_inner, hk, inner_zero_left]
  have hzero : quadraticPolynomial A b c (k + a) = 0 := by
    rw [polynomial_translation A hA, ha, hqk, zero_add]
    simp only [k, inner_smul_right, real_inner_self_eq_norm_sq]
    have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    field_simp [hu0]
    ring
  refine ⟨k + a, fun x => ?_⟩
  rw [polynomial_translation A hA, hzero, add_zero]
  have ht : Matrix.toEuclideanLin A (k + a) + b = u := by
    rw [map_add, hk, zero_add, ha]
  rw [ht]

private lemma reflection_preserves_quadratic {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (w x : EuclideanSpace ℝ (Fin n)) (hw : Matrix.toEuclideanLin A w = 0) :
    quadForm A (WithLp.ofLp ((ℝ ∙ w)ᗮ.reflection x)) =
      quadForm A (WithLp.ofLp x) := by
  have hi : ⟪Matrix.toEuclideanLin A x, w⟫ = 0 := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr hA), hw, inner_zero_right]
  rw [quadForm_eq_inner, quadForm_eq_inner]
  simp [Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, two_smul, map_add, map_smul, hw, hi,
    inner_sub_right, inner_add_right, inner_smul_right]

private lemma uncentred_congruence {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (b d : EuclideanSpace ℝ (Fin n))
    (c e : ℝ) (hu : kernelComponent A b ≠ 0) (hv : kernelComponent B d ≠ 0)
    (r : ℝ) (hr : r ≠ 0) (hnorm : ‖kernelComponent B d‖ = |r| * ‖kernelComponent A b‖)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, r * (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i =
      (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues (σ i)) :
    EquationsCongruent (quadraticPolynomial A b c) (quadraticPolynomial B d e) := by
  let u := kernelComponent A b
  let v := kernelComponent B d
  obtain ⟨U, hU⟩ := spectral_isometry A B hA hB r σ hσ
  have hbilin := bilinear_of_quadratic A B hA hB r U hU
  have hUv : Matrix.toEuclideanLin A (U v) = 0 :=
    (kernel_transport A B r hr U hbilin v).mp (kernelComponent_mem B d)
  have huK : Matrix.toEuclideanLin A u = 0 := kernelComponent_mem A b
  have hru : Matrix.toEuclideanLin A (r • u) = 0 := by
    rw [map_smul, huK, smul_zero]
  let w := U v - r • u
  let R := (ℝ ∙ w)ᗮ.reflection
  have hw : Matrix.toEuclideanLin A w = 0 := by rw [map_sub, hUv, hru, sub_self]
  have hn : ‖U v‖ = ‖r • u‖ := by
    rw [U.norm_map, norm_smul, Real.norm_eq_abs]
    exact hnorm
  have hvmap : R (U v) = r • u := Submodule.reflection_sub hn
  let W := U.trans R
  have hW (x : EuclideanSpace ℝ (Fin n)) :
      quadForm B (WithLp.ofLp x) = r * quadForm A (WithLp.ofLp (W x)) := by
    change quadForm B (WithLp.ofLp x) =
      r * quadForm A (WithLp.ofLp ((ℝ ∙ w)ᗮ.reflection (U x)))
    rw [hU, reflection_preserves_quadratic A hA w (U x) hw]
  have hlin (x : EuclideanSpace ℝ (Fin n)) : ⟪v, x⟫ = r * ⟪u, W x⟫ := by
    have hh := W.inner_map_map v x
    change ⟪R (U v), W x⟫ = ⟪v, x⟫ at hh
    rw [hvmap, inner_smul_left, conj_trivial] at hh
    exact hh.symm
  obtain ⟨a, ha⟩ := uncentred_translation A hA b c hu
  obtain ⟨a', ha'⟩ := uncentred_translation B hB d e hv
  refine ⟨r, hr, W, a - W a', fun x => ?_⟩
  have hg := ha' (x - a')
  have hf := ha (W (x - a'))
  rw [sub_add_cancel] at hg
  have ht : W (x - a') + a = W x + (a - W a') := by rw [map_sub]; abel
  rw [ht] at hf
  rw [hg, hf, hW, hlin]
  ring

/-- **Euclidean congruence of quadratic equations.** In any dimension `n`, let
`f(x) = ⟪A x, x⟫ + 2 * ⟪b, x⟫ + c` and `g(x) = ⟪B x, x⟫ + 2 * ⟪d, x⟫ + e`, with real
symmetric matrices `A` and `B`, either of which may be zero. Write `u`, `v` for the respective projections of the
linear coefficients onto the kernels. Each polynomial has a centre exactly when its projection
vanishes, and its value is independent of the centre chosen.

The equations are congruent exactly in one of these three cases: both have centres of nonzero
value and their spectra divided by those values agree; both have centres of zero value and
their spectra agree after one common nonzero real scaling; or neither has a centre and their
spectra divided by `‖u‖`, `‖v‖` agree up to one common sign. Spectral agreement is expressed by a
permutation of all `n` eigenvalues, including zeros and multiplicities. Orthogonal maps may
reverse orientation; the space is not dilated. The equation multiplier may have either sign.

Sources: Batildo Requejo Fernández, *Geometría*, chapter X, Lemma 1.4 and §§2.1, 2.4, 2.6,
https://matematicas.unex.es/~brequejo/GEOMETRIA%20PROYECTIVA%2C%20AFIN%20Y%20EUCLIDEA/CAPITULO%2010.pdf#page=10;
Frédéric Paulin, *Cours d'agrégation : algèbre et géométrie euclidienne et hermitienne*,
Definition 3.11, p. 99, and Theorem 3.15, pp. 108–109,
https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=108.
The sources treat `n ≥ 1` and nonzero matrices; the remaining cases are derived here.
Requejo's nonzero-centre row normalizes the centre value to `-1`, giving `-A/c₀`; his
no-centre row uses a linear coefficient of magnitude one, giving half our normalized
quadratic coefficients, up to the same common sign. -/
public theorem euclidean_congruence_quadratic_equations
    (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm)
    (b d : EuclideanSpace ℝ (Fin n)) (c e : ℝ) :
    let f := quadraticPolynomial A b c
    let g := quadraticPolynomial B d e
    let u := kernelComponent A b
    let v := kernelComponent B d
    let α := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
    let β := (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues
    ((∃ a : EuclideanSpace ℝ (Fin n), IsCentre A b a) ↔ u = 0) ∧
    ((∃ a : EuclideanSpace ℝ (Fin n), IsCentre B d a) ↔ v = 0) ∧
    (∀ a a' : EuclideanSpace ℝ (Fin n), IsCentre A b a → IsCentre A b a' →
      f a = f a') ∧
    (∀ a a' : EuclideanSpace ℝ (Fin n), IsCentre B d a → IsCentre B d a' →
      g a = g a') ∧
    (EquationsCongruent f g ↔
      (∃ a a' : EuclideanSpace ℝ (Fin n),
        IsCentre A b a ∧ IsCentre B d a' ∧ f a ≠ 0 ∧ g a' ≠ 0 ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, α i / f a = β (σ i) / g a') ∨
      (∃ a a' : EuclideanSpace ℝ (Fin n),
        IsCentre A b a ∧ IsCentre B d a' ∧ f a = 0 ∧ g a' = 0 ∧
        ∃ r : ℝ, r ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
          r * α i = β (σ i)) ∨
      (u ≠ 0 ∧ v ≠ 0 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
          ε * (α i / ‖u‖) = β (σ i) / ‖v‖))
    := by
  refine ⟨centre_iff_kernelComponent_eq_zero A hA b,
    centre_iff_kernelComponent_eq_zero B hB d,
    centre_value_eq A hA b c, centre_value_eq B hB d e, ?_⟩
  constructor
  · rintro ⟨r, hr, U, t, h⟩
    obtain ⟨hq, hl, hbilin⟩ := motion_coefficients A B hA hB b d c e r U t h
    obtain ⟨σ, hσ⟩ := spectral_permutation A B hA hB r U hbilin
    by_cases hu : kernelComponent A b = 0
    · obtain ⟨a, ha⟩ := (centre_iff_kernelComponent_eq_zero A hA b).mpr hu
      let a' := U.symm (a - t)
      have ha' : IsCentre B d a' := motion_centre A B b d r U t a ha hl hbilin
      have hv : quadraticPolynomial B d e a' = r * quadraticPolynomial A b c a := by
        have hh := h a'
        simpa [a'] using hh
      by_cases hf : quadraticPolynomial A b c a = 0
      · refine Or.inr (Or.inl ⟨a, a', ha, ha', hf, ?_, r, hr, σ, hσ⟩)
        rw [hv, hf, mul_zero]
      · refine Or.inl ⟨a, a', ha, ha', hf, ?_, σ, fun i => ?_⟩
        · rw [hv]
          exact mul_ne_zero hr hf
        · rw [hv, ← hσ i]
          field_simp
    · have hvec := motion_kernelComponent A B hA b d r hr U t hl hbilin
      have hv : kernelComponent B d ≠ 0 := by
        rw [hvec]
        intro hh
        have hh' := (smul_eq_zero.mp hh).resolve_left hr
        apply hu
        simpa using congrArg U hh'
      have hnorm : ‖kernelComponent B d‖ = |r| * ‖kernelComponent A b‖ := by
        rw [hvec, norm_smul, Real.norm_eq_abs, U.symm.norm_map]
      refine Or.inr (Or.inr ⟨hu, hv, ?_⟩)
      by_cases hrpos : 0 < r
      · refine ⟨1, Or.inl rfl, σ, fun i => ?_⟩
        simp only [one_mul]
        apply (div_eq_div_iff (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)).mpr
        rw [hnorm, abs_of_pos hrpos, ← hσ i]
        ring
      · have hrneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hrpos) hr
        refine ⟨-1, Or.inr rfl, σ, fun i => ?_⟩
        rw [neg_one_mul, ← neg_div]
        apply (div_eq_div_iff (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)).mpr
        rw [hnorm, abs_of_neg hrneg, ← hσ i]
        ring
  · rintro (⟨a, a', ha, ha', hf, hg, σ, hσ⟩ |
      ⟨a, a', ha, ha', hf, hg, r, hr, σ, hσ⟩ | huncentred)
    · refine centred_congruence A B hA hB b d c e a a' ha ha'
        (quadraticPolynomial B d e a' / quadraticPolynomial A b c a)
        (div_ne_zero hg hf) ?_ σ ?_
      · field_simp
      · intro i
        have hi := hσ i
        apply (eq_div_iff hg).mp at hi
        calc
          _ = (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i /
              quadraticPolynomial A b c a * quadraticPolynomial B d e a' := by ring
          _ = _ := hi
    · exact centred_congruence A B hA hB b d c e a a' ha ha' r hr
        (by rw [hf, hg, mul_zero]) σ hσ
    · obtain ⟨hu, hv, ε, hε, σ, hσ⟩ := huncentred
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hu0 := norm_ne_zero_iff.mpr hu
      have hv0 := norm_ne_zero_iff.mpr hv
      let r := ε * ‖kernelComponent B d‖ / ‖kernelComponent A b‖
      have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hε0 hv0) hu0
      refine uncentred_congruence A B hA hB b d c e hu hv r hr ?_ σ ?_
      · simp only [r, abs_div, abs_mul, hεabs, one_mul,
          abs_of_nonneg (norm_nonneg (kernelComponent B d)),
          abs_of_nonneg (norm_nonneg (kernelComponent A b))]
        field_simp
      · intro i
        have hi := (eq_div_iff hv0).mp (hσ i)
        calc
          _ = ε * ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i /
              ‖kernelComponent A b‖) * ‖kernelComponent B d‖ := by dsimp [r]; ring
          _ = _ := hi

end MathlibExt.Geometry.EuclideanCongruenceQuadraticEquationsWanted
