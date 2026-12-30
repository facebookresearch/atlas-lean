/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.HermitianForms
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.DdcEuclidean
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.WedgeLeibniz
public import MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
public import MathlibExt.LinearAlgebra.Alternating.Wedge
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Top powers of forms of type (1,1)

The value of `A ^ k ∧ B` with `n = k + 1` on the standard real frame of `ℂⁿ` is a constant times
`formDet A * formTrace A B`, for `A` positive and `B` of type (1,1) (`exists_mixedTop`). A top form
is multiplied by `|det L| ^ 2` under pullback by a complex linear map `L` (`top_pull`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry CoordinateFormIntegrals
open Matrix Complex

open scoped ComplexConjugate TensorProduct ComplexOrder

variable {n : ℕ}

section Alternating

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- The values of the wedge product `AlternatingMap.wedgeFin` of two alternating maps on a real
-- vector space are given by `wedgeVal`.
theorem wedgeFin_eq_wedgeVal {p q : ℕ} (a : E [⋀^Fin p]→ₗ[ℝ] ℝ) (b : E [⋀^Fin q]→ₗ[ℝ] ℝ)
    (v : Fin (p + q) → E) : a.wedgeFin b v = wedgeVal p q a b v := by
  rw [AlternatingMap.wedgeFin, AlternatingMap.wedge_eq_inv_smul_alternatization,
    AlternatingMap.domDomCongr_smul, ← MultilinearMap.alternatization_domDomCongr, smul_apply,
    MultilinearMap.alternatization_apply]
  simp [wedgeVal, Units.smul_def, mul_assoc]

-- The powers of an alternating two-form `A` on a real vector space: `powAlt A 0` is the constant
-- `1` and `powAlt A (k + 1)` is `powAlt A k ∧ A`.
def powAlt (A : E [⋀^Fin 2]→ₗ[ℝ] ℝ) : (k : ℕ) → E [⋀^Fin (2 * k)]→ₗ[ℝ] ℝ
  | 0 => haveI : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
    AlternatingMap.constOfIsEmpty ℝ E (Fin (2 * 0)) (1 : ℝ)
  | k + 1 => (powAlt A k).wedgeFin A

theorem powAlt_succ (A : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (k : ℕ) (v : Fin (2 * (k + 1)) → E) :
    powAlt A (k + 1) v = wedgeVal (2 * k) 2 (powAlt A k) A v :=
  wedgeFin_eq_wedgeVal _ _ v

omit [AddCommGroup E] [Module ℝ E] in
private theorem wedgeVal_comp {E' : Type*} {p q : ℕ} (α : (Fin p → E) → ℝ) (β : (Fin q → E) → ℝ)
    (L : E' → E) (v : Fin (p + q) → E') :
    wedgeVal p q (fun w ↦ α (L ∘ w)) (fun w ↦ β (L ∘ w)) v = wedgeVal p q α β (L ∘ v) := rfl

private theorem powAlt_comp (A : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E) (k : ℕ) (v : Fin (2 * k) → E) :
    powAlt (A.compLinearMap L) k v = powAlt A k (L ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powAlt_succ, powAlt_succ, ← wedgeVal_comp]
    have h : (⇑(powAlt (A.compLinearMap L) k) : (Fin (2 * k) → E) → ℝ) =
      fun w ↦ powAlt A k (L ∘ w) := by
      funext w; exact ih w
    rw [h]
    rfl

end Alternating

-- The standard real basis of `ℂⁿ` attached to a real coordinate map.
private def rbasis (R : RealCoordinateMap n) : Module.Basis (Fin (n * 2)) ℝ (En n) :=
  (EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis.map R.map.toLinearEquiv

private theorem rbasis_eq (R : RealCoordinateMap n) : ⇑(rbasis R) = standardRealFrame n := by
  funext j
  simp only [rbasis, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact R.basis j

private theorem top_comp (R : RealCoordinateMap n) {p : ℕ} (h : p = n * 2)
    (F : En n [⋀^Fin p]→ₗ[ℝ] ℝ) (L : En n →ₗ[ℝ] En n) :
    F (L ∘ standardRealFrame n ∘ Fin.cast h) =
      LinearMap.det L * F (standardRealFrame n ∘ Fin.cast h) := by
  subst h
  have h1 := F.eq_smul_basis_det (rbasis R)
  have h2 : ∀ v, F v = F (rbasis R) * (rbasis R).det v := by
    intro v
    conv_lhs => rw [h1]
    simp
  have h3 : (standardRealFrame n ∘ Fin.cast rfl) = ⇑(rbasis R) := by rw [rbasis_eq]; rfl
  rw [h3, h2 (L ∘ ⇑(rbasis R)), Module.Basis.det_comp, Module.Basis.det_self, mul_one, mul_comm]

theorem det_real_of_complex (L : En n →ₗ[ℂ] En n) :
    LinearMap.det (L.restrictScalars ℝ) = Complex.normSq (LinearMap.det L) := by
  have := LinearMap.det_restrictScalars (R := ℝ) (S := ℂ) (f := L)
  rw [this, Algebra.norm_complex_apply]

-- The two-form `(u, w) ↦ (im (u* H w) - im (w* H u)) / 2` on `ℂⁿ` attached to a complex matrix `H`.
-- If `H` is Hermitian, the form is `(u, w) ↦ im (u* H w)`, has type (1,1), and has `H` as its
-- complex matrix.
def formOfMat (H : Matrix (Fin n) (Fin n) ℂ) : TwoForm n :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((oneForm n).comp (LinearMap.toContinuousLinearMap
      ({ toFun := fun u ↦ LinearMap.toContinuousLinearMap
          ({ toFun := fun w ↦ (star (⇑u) ⬝ᵥ (H *ᵥ ⇑w)).im / 2
             map_add' := fun a b ↦ by
               simp [mulVec_add, dotProduct_add, add_div]
             map_smul' := fun c a ↦ by
               have : (⇑(c • a) : Fin n → ℂ) = (c : ℂ) • ⇑a := by ext i; simp
               rw [this, mulVec_smul, dotProduct_smul]
               simp [mul_div_assoc] } : En n →ₗ[ℝ] ℝ)
         map_add' := fun a b ↦ by
           ext w
           simp [add_dotProduct, add_div]
         map_smul' := fun c a ↦ by
           ext w
           have : (star ⇑(c • a) : Fin n → ℂ) = (c : ℂ) • star ⇑a := by ext i; simp
           simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, this,
             smul_dotProduct, RingHom.id_apply, smul_apply, smul_eq_mul]
           simp [mul_div_assoc] } : En n →ₗ[ℝ] En n →L[ℝ] ℝ)))

theorem formOfMat_apply {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (u w : En n) :
    formOfMat H ![u, w] = (star (⇑u) ⬝ᵥ (H *ᵥ ⇑w)).im := by
  have h1 :
      formOfMat H ![u, w] = (star (⇑u) ⬝ᵥ (H *ᵥ ⇑w)).im / 2 - (star (⇑w) ⬝ᵥ (H *ᵥ ⇑u)).im / 2 := by
    rw [formOfMat, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp [oneForm_apply, Fin.removeNth, sub_eq_add_neg]
  have h2 : star (star (⇑w) ⬝ᵥ (H *ᵥ ⇑u)) = star (⇑u) ⬝ᵥ (H *ᵥ ⇑w) := by
    rw [star_dotProduct, star_mulVec, hH.eq, dotProduct_mulVec, dotProduct_comm, star_star,
      dotProduct_comm]
  have h3 := congrArg Complex.im h2
  rw [h1, ← h3]
  simp only [RCLike.star_def, Complex.conj_im]
  ring

theorem formOfMat_oneOne {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    OneOne (formOfMat H) := by
  intro u v
  rw [formOfMat_apply hH, formOfMat_apply hH]
  have h1 : (star ⇑(I • u) : Fin n → ℂ) = (-I) • star ⇑u := by ext i; simp
  have h2 : (⇑(I • v) : Fin n → ℂ) = I • ⇑v := rfl
  rw [h1, h2, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul]
  simp

theorem formMat_formOfMat {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    formMat (formOfMat H) = H := by
  ext j k
  have h : ∀ w : En n, star (⇑(stdVec j)) ⬝ᵥ (H *ᵥ ⇑w) = ∑ i, H j i * w i := by
    intro w
    have : (star ⇑(stdVec j) : Fin n → ℂ) = Pi.single j 1 := by
      ext i; by_cases h : i = j
      · subst h; simp [stdVec]
      · simp [stdVec, h]
    rw [this, single_dotProduct, one_mul]; rfl
  simp only [formMat, sesq]
  rw [formOfMat_apply hH, formOfMat_apply hH, h, h]
  have h1 : ∑ i, H j i * (I • stdVec k) i = I * H j k := by
    rw [Finset.sum_eq_single k]
    · simp [stdVec]; ring
    · intro i _ hi; simp [stdVec, hi]
    · simp
  have h2 : ∑ i, H j i * (stdVec k) i = H j k := by
    rw [Finset.sum_eq_single k]
    · simp [stdVec]
    · intro i _ hi; simp [stdVec, hi]
    · simp
  rw [h1, h2]
  apply Complex.ext <;> simp

theorem oneOne_ext {A B : TwoForm n} (hA : OneOne A) (hB : OneOne B) (h : formMat A = formMat B) :
    A = B := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have h1 := sesq_eq hA (v 0) (v 1)
  have h2 := sesq_eq hB (v 0) (v 1)
  rw [h, ← h2] at h1
  rw [hv]
  exact congrArg Complex.im h1

-- The standard form on `ℂⁿ`: the form of type (1,1) whose complex matrix is the identity.
def stdForm (n : ℕ) : TwoForm n := formOfMat 1

theorem stdForm_oneOne : OneOne (stdForm n) := formOfMat_oneOne isHermitian_one

private theorem formMat_stdForm : formMat (stdForm n) = 1 := formMat_formOfMat isHermitian_one

theorem stdForm_quad (v : En n) : stdForm n ![v, I • v] = ‖v‖ ^ 2 := by
  have h := stdForm_oneOne.quad v
  rw [formMat_stdForm, one_mulVec] at h
  have h2 : star (⇑v) ⬝ᵥ ⇑v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h2] at h
  exact_mod_cast h.symm

theorem stdForm_pos : Pos (stdForm n) :=
  ⟨stdForm_oneOne, fun v hv ↦ by rw [stdForm_quad]; positivity⟩

theorem formDet_stdForm : formDet (stdForm n) = 1 := by simp [formDet, formMat_stdForm]

-- The complex linear map of `ℂⁿ` with a given matrix in the standard basis.
def linOfMat (P : Matrix (Fin n) (Fin n) ℂ) : En n →L[ℂ] En n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)

theorem linMat_linOfMat (P : Matrix (Fin n) (Fin n) ℂ) : linMat (linOfMat P) = P := by
  ext i j
  simp [linMat, linOfMat, stdVec, Matrix.toLpLin_apply]

theorem det_eq_linMat (L : En n →L[ℂ] En n) :
    LinearMap.det (L : En n →ₗ[ℂ] En n) = (linMat L).det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis]
  congr 1

private theorem pos_exists_pull {A : TwoForm n} (hA : Pos A) :
    ∃ L : En n →L[ℂ] En n, IsUnit (linMat L).det ∧ A = pull L (stdForm n) := by
  obtain ⟨P, d, hP, hM, -⟩ := exists_simultaneous_diagonal hA.posDef (isHermitian_one)
  refine ⟨linOfMat P, by rwa [linMat_linOfMat], oneOne_ext hA.1 (stdForm_oneOne.pull _) ?_⟩
  rw [formMat_pull _ stdForm_oneOne, formMat_stdForm, linMat_linOfMat, Matrix.mul_one, ← hM]

-- The standard real frame `e₁, i e₁, …, eₙ, i eₙ` of `ℂⁿ`, indexed by `Fin p` for a degree `p`
-- equal to the real dimension `n * 2`.
def topFrame {p : ℕ} (h : p = n * 2) : Fin p → En n := standardRealFrame n ∘ Fin.cast h

theorem top_pull (R : RealCoordinateMap n) {p : ℕ} (h : p = n * 2)
    (F : En n [⋀^Fin p]→ₗ[ℝ] ℝ) (L : En n →L[ℂ] En n) :
    F (L ∘ topFrame h) = Complex.normSq (linMat L).det * F (topFrame h) := by
  have h1 := top_comp R h F ((L : En n →ₗ[ℂ] En n).restrictScalars ℝ)
  rw [det_real_of_complex, det_eq_linMat] at h1
  exact h1

-- The value of `A ^ k ∧ B` on the standard real frame of `ℂⁿ`, for two-forms `A` and `B` and
-- `n = k + 1`.
def mixedTop (k : ℕ) (h : 2 * k + 2 = n * 2) (A B : TwoForm n) : ℝ :=
  (powAlt A.toAlternatingMap k).wedgeFin B.toAlternatingMap (topFrame h)

theorem mixedTop_eq (k : ℕ) (h : 2 * k + 2 = n * 2) (A B : TwoForm n) :
    mixedTop k h A B = wedgeVal (2 * k) 2 (powAlt A.toAlternatingMap k) B (topFrame h) :=
      wedgeFin_eq_wedgeVal _ _ _

theorem mixedTop_add (k : ℕ) (h : 2 * k + 2 = n * 2) (A B B' : TwoForm n) :
    mixedTop k h A (B + B') = mixedTop k h A B + mixedTop k h A B' := by
  rw [mixedTop_eq, mixedTop_eq, mixedTop_eq, ← wedgeVal_add_right]; rfl

theorem mixedTop_smul (k : ℕ) (h : 2 * k + 2 = n * 2) (A B : TwoForm n) (c : ℝ) :
    mixedTop k h A (c • B) = c * mixedTop k h A B := by
  rw [mixedTop_eq, mixedTop_eq, ← wedgeVal_smul_right]; rfl

private theorem pull_toAlternatingMap (L : En n →L[ℂ] En n) (A : TwoForm n) :
    (pull L A).toAlternatingMap =
      A.toAlternatingMap.compLinearMap ((L : En n →ₗ[ℂ] En n).restrictScalars ℝ) := rfl

private theorem mixedTop_pull (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2)
    (L : En n →L[ℂ] En n) (A B : TwoForm n) :
    mixedTop k h (pull L A) (pull L B) = Complex.normSq (linMat L).det * mixedTop k h A B := by
  rw [mixedTop, mixedTop, ← top_pull R h, wedgeFin_eq_wedgeVal, wedgeFin_eq_wedgeVal,
    ← wedgeVal_comp]
  congr 1
  funext w
  rw [pull_toAlternatingMap, powAlt_comp]; rfl

private theorem pull_formOfMat (P : Matrix (Fin n) (Fin n) ℂ) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : pull (linOfMat P) (formOfMat H) = formOfMat (Pᴴ * H * P) := by
  have hH' : (Pᴴ * H * P).IsHermitian := isHermitian_conjTranspose_mul_mul P hH
  refine oneOne_ext ((formOfMat_oneOne hH).pull _) (formOfMat_oneOne hH') ?_
  rw [formMat_pull _ (formOfMat_oneOne hH), formMat_formOfMat hH, formMat_formOfMat hH',
    linMat_linOfMat]

private theorem formOfMat_formMat {A : TwoForm n} (hA : OneOne A) : formOfMat (formMat A) = A :=
  oneOne_ext (formOfMat_oneOne hA.isHermitian) hA (formMat_formOfMat hA.isHermitian)

private theorem mixedTop_stdForm_unitary (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2)
    {U H : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (hH : H.IsHermitian) :
    mixedTop k h (stdForm n) (formOfMat (Uᴴ * H * U)) = mixedTop k h (stdForm n) (formOfMat H) := by
  have h1 : pull (linOfMat U) (stdForm n) = stdForm n := by
    rw [stdForm, pull_formOfMat _ isHermitian_one, Matrix.mul_one, hU]
  have h2 := mixedTop_pull R k h (linOfMat U) (stdForm n) (formOfMat H)
  rw [h1, pull_formOfMat _ hH, linMat_linOfMat] at h2
  have h3 : Complex.normSq U.det = 1 := by
    have h4 := congrArg Matrix.det hU
    rw [det_mul, det_conjTranspose, det_one] at h4
    have h5 : ((Complex.normSq U.det : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]; exact h4
    exact_mod_cast h5
  rw [h2, h3, one_mul]

theorem isHermitian_diag (d : Fin n → ℝ) : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ Complex.conj_ofReal (d i))

private theorem exists_mixedTop_stdForm (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2) :
    ∃ κ : ℝ, ∀ B : TwoForm n, OneOne B → mixedTop k h (stdForm n) B =
      κ * formTrace (stdForm n) B := by
  have hn : 0 < n := by omega
  let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  refine ⟨mixedTop k h (stdForm n) (formOfMat (diagonal fun i ↦ (e i : ℂ))), fun B hB ↦ ?_⟩
  obtain ⟨U, d, hU, hU', hBU, -⟩ := exists_unitary_diagonal hB.isHermitian
  have h1 : B = formOfMat (Uᴴ * diagonal (fun i ↦ (d i : ℂ)) * U) :=
    by rw [← hBU, formOfMat_formMat hB]
  have h2 : formTrace (stdForm n) B = ∑ i, d i := by
    rw [formTrace, formMat_stdForm, inv_one, Matrix.one_mul, hBU, trace_mul_comm,
      ← Matrix.mul_assoc, hU',
      Matrix.one_mul, trace_diagonal]
    simp
  have h3 : ∀ j : Fin n, mixedTop k h (stdForm n)
    (formOfMat (diagonal fun i ↦ ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ))) =
      mixedTop k h (stdForm n) (formOfMat (diagonal fun i ↦ (e i : ℂ))) := by
    intro j
    let σ : Equiv.Perm (Fin n) := Equiv.swap j ⟨0, hn⟩
    let P : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id
    have hPe : ∀ c b, P c b = if σ c = b then 1 else 0 := by
      intro c b; simp [P, Matrix.one_apply]
    have hP : Pᴴ * P = 1 := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm b)]
      · rw [conjTranspose_apply, hPe, hPe, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have : b ≠ a := fun h ↦ hab h.symm
          simp [hab, this]
      · intro c _ hc
        have : σ c ≠ b := fun h ↦ hc (by rw [← h]; simp)
        rw [hPe c b, ite_eq_right this, mul_zero]
      · simp
    have hPd : Pᴴ * diagonal (fun i ↦ (e i : ℂ)) * P =
        diagonal fun i ↦ ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ) := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm b)]
      · have h5 : e (σ.symm b) = (Pi.single j (1 : ℝ) : Fin n → ℝ) b := by
          simp only [e, Pi.single_apply, σ, Equiv.symm_swap]
          by_cases hb : b = j
          · subst hb; simp
          · by_cases hb0 : b = ⟨0, hn⟩
            · subst hb0; simp [hb, Ne.symm hb]
            · simp [Equiv.swap_apply_of_ne_of_ne hb hb0, hb, hb0]
        rw [Matrix.mul_diagonal, conjTranspose_apply, hPe, hPe, h5, diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have : b ≠ a := fun h ↦ hab h.symm
          simp [hab, this]
      · intro c _ hc
        have : σ c ≠ b := fun h ↦ hc (by rw [← h]; simp)
        rw [hPe c b, ite_eq_right this, mul_zero]
      · simp
    rw [← hPd, mixedTop_stdForm_unitary R k h hP (isHermitian_diag e)]
  have h4 : formOfMat (diagonal fun i ↦ (d i : ℂ)) =
      ∑ j, d j • formOfMat (diagonal fun i ↦ ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ)) := by
    have hone : ∀ s : Finset (Fin n), OneOne (∑ j ∈ s, d j •
        formOfMat (diagonal fun i ↦ ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ))) ∧
        formMat (∑ j ∈ s, d j • formOfMat (diagonal fun i ↦
          ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ))) =
          ∑ j ∈ s, d j • diagonal fun i ↦ ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨fun u v ↦ by simp, ?_⟩
        ext a b; apply Complex.ext <;> simp [formMat, sesq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ⟨((formOfMat_oneOne (isHermitian_diag _)).smul _).add ih.1, by
          rw [formMat_add, formMat_smul, formMat_formOfMat (isHermitian_diag _), ih.2]⟩
    refine oneOne_ext (formOfMat_oneOne (isHermitian_diag d)) (hone _).1 ?_
    rw [(hone _).2, formMat_formOfMat (isHermitian_diag d)]
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [Pi.single_apply, Ne.symm hc]
      · simp
    · simp [Matrix.sum_apply, hab]
  have h5 : ∀ (s : Finset (Fin n)) (f : Fin n → TwoForm n),
    mixedTop k h (stdForm n) (∑ j ∈ s, d j • f j) =
      ∑ j ∈ s, d j * mixedTop k h (stdForm n) (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using mixedTop_smul k h (stdForm n) 0 0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mixedTop_add,
      mixedTop_smul, ih]
  rw [h1, mixedTop_stdForm_unitary R k h hU (isHermitian_diag d), h4, h5, ← h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h3 j]; ring

theorem formTrace_self {A : TwoForm n} (hA : Pos A) : formTrace A A = n := by
  have h : IsUnit (formMat A).det := (Matrix.isUnit_iff_isUnit_det _).mp hA.posDef.isUnit
  rw [formTrace, nonsing_inv_mul _ h]; simp

private theorem pull_pull_inv {L : En n →L[ℂ] En n} (hL : IsUnit (linMat L).det) {B : TwoForm n}
    (hB : OneOne B) : pull L (pull (linOfMat (linMat L)⁻¹) B) = B := by
  refine oneOne_ext ((hB.pull _).pull _) hB ?_
  rw [formMat_pull _ (hB.pull _), formMat_pull _ hB, linMat_linOfMat]
  simp only [Matrix.mul_assoc]
  rw [nonsing_inv_mul _ hL, Matrix.mul_one, ← Matrix.mul_assoc, ← conjTranspose_mul,
    nonsing_inv_mul _ hL, conjTranspose_one, Matrix.one_mul]

theorem exists_mixedTop (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2) :
    ∃ κ : ℝ, ∀ A B : TwoForm n, Pos A → OneOne B → mixedTop k h A B =
      κ * (formDet A * formTrace A B) := by
  obtain ⟨κ, hκ⟩ := exists_mixedTop_stdForm R k h
  refine ⟨κ, fun A B hA hB ↦ ?_⟩
  obtain ⟨L, hL, rfl⟩ := pos_exists_pull hA
  have h1 := pull_pull_inv hL hB
  have hB' := hB.pull (linOfMat (linMat L)⁻¹)
  rw [← h1, mixedTop_pull R, hκ _ hB', formTrace_pull L hL stdForm_pos hB',
    formDet_pull L stdForm_oneOne, formDet_stdForm]
  ring

theorem powAlt_top {k : ℕ} (h : 2 * k + 2 = n * 2) (A : TwoForm n) :
    powAlt A.toAlternatingMap (k + 1) (topFrame h) = mixedTop k h A A := rfl

theorem mixedTop_anti (R : RealCoordinateMap n) (k : ℕ) (h : 2 * k + 2 = n * 2) {A N : TwoForm n}
    (hA : OneOne A) (hN : ∀ u v : En n, N ![I • u, I • v] = - N ![u, v]) :
    mixedTop k h A N = 0 := by
  let L : En n →L[ℂ] En n := I • ContinuousLinearMap.id ℂ (En n)
  have hvec : ∀ v : Fin 2 → En n, v = ![v 0, v 1] := by
    intro v; funext i; fin_cases i <;> rfl
  have h1 : pull L A = A := by
    ext v; rw [hvec v, pull_apply]; exact hA _ _
  have h2 : pull L N = (-1 : ℝ) • N := by
    ext v; rw [hvec v, pull_apply]
    exact (hN _ _).trans (by simp)
  have h3 : Complex.normSq (linMat L).det = 1 := by
    have : linMat L = I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [linMat, L, stdVec]
      · simp [linMat, L, stdVec, hij]
    rw [this, det_smul, det_one, mul_one, map_pow]; simp
  have h4 := mixedTop_pull R k h L A N
  rw [h1, h2, h3, one_mul, mixedTop_smul] at h4
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
