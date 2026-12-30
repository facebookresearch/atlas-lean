/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.KahlerClassGeometry
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.Analysis.Matrix.HermitianCongruenceMetrics

/-!
# Real two-forms of type (1,1) on complex Euclidean space

A real alternating two-form `A` on `ℂⁿ` has type (1,1) (`OneOne A`) if `A(iu, iv) = A(u, v)`. It is
nonnegative (`Psd A`) or positive (`Pos A`) if moreover `A(v, iv) ≥ 0`, or `A(v, iv) > 0` for
`v ≠ 0`. The complex matrix `formMat A` has the entries `A(eⱼ, i eₖ) + i A(eⱼ, eₖ)`; `formDet A` is
the real part of its determinant and `formTrace A B` the real part of the trace of
`(formMat A)⁻¹ * formMat B` (inverse zero for a singular matrix).

The main results are simultaneous diagonalisation (`exists_simultaneous_diagonal`) and its
consequences for positive `A` and (1,1)-form `B` (`Pos.normal`), the logarithmic concavity
`formDet_log_concave` and the monotonicity `formDet_mono` of the determinant on positive forms, the
bound `psd_formTrace_smul_sub` of a nonnegative form by a multiple of a positive one, and the
behaviour of the determinant under complex linear pullback and invariance of the trace under
invertible complex linear pullback for positive `A` and (1,1)-form `B`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

-- The real vector space of real alternating two-forms on `ℂⁿ`.
abbrev TwoForm (n : ℕ) := En n [⋀^Fin 2]→L[ℝ] ℝ

variable {n : ℕ}

theorem two_swap (A : TwoForm n) (u v : En n) : A ![v, u] = - A ![u, v] := by
  have := A.toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide)
  have h : (![u, v] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![v, u] := by
    funext i; fin_cases i <;> simp
  rw [h] at this
  simpa using this

theorem two_add_right (A : TwoForm n) (u v v' : En n) :
    A ![u, v + v'] = A ![u, v] + A ![u, v'] := by
  rw [two_swap, A.vecCons_add, two_swap A u v, two_swap A u v']; ring

theorem two_smul_right (A : TwoForm n) (c : ℝ) (u v : En n) : A ![u, c • v] = c * A ![u, v] := by
  rw [two_swap, A.vecCons_smul, two_swap A u v, smul_eq_mul]; ring

private theorem two_self (A : TwoForm n) (u : En n) : A ![u, u] = 0 := by
  have := two_swap A u u; linarith

private theorem two_neg_left (A : TwoForm n) (u v : En n) : A ![-u, v] = - A ![u, v] := by
  have := A.vecCons_smul ![v] (-1) u
  simpa using this

theorem two_neg_right (A : TwoForm n) (u v : En n) : A ![u, -v] = - A ![u, v] := by
  have := two_smul_right A (-1) u v
  simpa using this

-- A real two-form `A` on `ℂⁿ` has type (1,1) if `A(iu, iv) = A(u, v)` for all `u` and `v`.
def OneOne (A : TwoForm n) : Prop := ∀ u v : En n, A ![I • u, I • v] = A ![u, v]

-- A real two-form `A` is nonnegative if it has type (1,1) and `A(v, iv) ≥ 0` for every `v`.
def Psd (A : TwoForm n) : Prop := OneOne A ∧ ∀ v : En n, 0 ≤ A ![v, I • v]

-- A real two-form `A` is positive if it has type (1,1) and `A(v, iv) > 0` for every `v ≠ 0`.
def Pos (A : TwoForm n) : Prop := OneOne A ∧ ∀ v : En n, v ≠ 0 → 0 < A ![v, I • v]

theorem Pos.psd {A : TwoForm n} (h : Pos A) : Psd A := by
  refine ⟨h.1, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [two_self]
  · exact (h.2 v hv).le

theorem OneOne.add {A B : TwoForm n} (hA : OneOne A) (hB : OneOne B) : OneOne (A + B) := by
  intro u v; simp [hA u v, hB u v]

theorem OneOne.smul {A : TwoForm n} (c : ℝ) (hA : OneOne A) : OneOne (c • A) := by
  intro u v; simp [hA u v]

theorem OneOne.sub {A B : TwoForm n} (hA : OneOne A) (hB : OneOne B) : OneOne (A - B) := by
  intro u v; simp [hA u v, hB u v]

theorem Psd.add {A B : TwoForm n} (hA : Psd A) (hB : Psd B) : Psd (A + B) :=
  ⟨hA.1.add hB.1, fun v ↦ by simpa using add_nonneg (hA.2 v) (hB.2 v)⟩

theorem Psd.smul {A : TwoForm n} {c : ℝ} (hc : 0 ≤ c) (hA : Psd A) : Psd (c • A) :=
  ⟨hA.1.smul c, fun v ↦ by simpa using mul_nonneg hc (hA.2 v)⟩

theorem Pos.add_psd {A B : TwoForm n} (hA : Pos A) (hB : Psd B) : Pos (A + B) :=
  ⟨hA.1.add hB.1, fun v hv ↦ by simpa using add_pos_of_pos_of_nonneg (hA.2 v hv) (hB.2 v)⟩

theorem Pos.smul {A : TwoForm n} {c : ℝ} (hc : 0 < c) (hA : Pos A) : Pos (c • A) :=
  ⟨hA.1.smul c, fun v hv ↦ by simpa using mul_pos hc (hA.2 v hv)⟩

-- The complex-valued form `sesq A u v = A(u, iv) + i A(u, v)` attached to a real two-form `A`. It
-- is sesquilinear if `A` has type (1,1).
def sesq (A : TwoForm n) (u v : En n) : ℂ := ⟨A ![u, I • v], A ![u, v]⟩

-- The standard basis vector `eⱼ` of `ℂⁿ`.
abbrev stdVec (j : Fin n) : En n := EuclideanSpace.single j (1 : ℂ)

-- The complex matrix of a real two-form `A` on `ℂⁿ`, with the entries `A(eⱼ, i eₖ) + i A(eⱼ, eₖ)`.
def formMat (A : TwoForm n) : Matrix (Fin n) (Fin n) ℂ := fun j k ↦ sesq A (stdVec j) (stdVec k)

-- The real part of the determinant of the complex matrix of a real two-form. For a form of type
-- (1,1) the matrix is Hermitian, and this is its determinant.
def formDet (A : TwoForm n) : ℝ := (formMat A).det.re

private theorem sesq_add_left (A : TwoForm n) (u u' v : En n) : sesq A (u + u') v =
    sesq A u v + sesq A u' v := by
  apply Complex.ext <;> simp [sesq, A.vecCons_add]

private theorem sesq_add_right (A : TwoForm n) (u v v' : En n) : sesq A u (v + v') =
    sesq A u v + sesq A u v' := by
  apply Complex.ext <;> simp [sesq, two_add_right, smul_add]

theorem smul_complex (c : ℂ) (u : En n) : c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring

theorem I_smul_I (u : En n) : I • (I • u) = -u := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem sesq_smul_right (A : TwoForm n) (c : ℂ) (u v : En n) :
    sesq A u (c • v) = c * sesq A u v := by
  apply Complex.ext
  · simp only [sesq, Complex.mul_re]
    rw [smul_comm I c v, smul_complex c (I • v), two_add_right, two_smul_right, two_smul_right,
      I_smul_I, two_neg_right]
    ring
  · simp only [sesq, Complex.mul_im]
    rw [smul_complex c v, two_add_right, two_smul_right, two_smul_right]

theorem OneOne.left {A : TwoForm n} (h : OneOne A) (u v : En n) :
    A ![I • u, v] = - A ![u, I • v] := by
  have := h (I • u) v
  rw [I_smul_I, two_neg_left] at this
  linarith

private theorem sesq_smul_left {A : TwoForm n} (h : OneOne A) (c : ℂ) (u v : En n) :
    sesq A (c • u) v = conj c * sesq A u v := by
  apply Complex.ext
  · simp only [sesq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [smul_complex c u, A.vecCons_add, A.vecCons_smul, A.vecCons_smul, h u v, smul_eq_mul,
      smul_eq_mul]
    ring
  · simp only [sesq, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [smul_complex c u, A.vecCons_add, A.vecCons_smul, A.vecCons_smul, h.left, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem sesq_conj {A : TwoForm n} (h : OneOne A) (u v : En n) :
    conj (sesq A u v) = sesq A v u := by
  apply Complex.ext
  · simp only [sesq, Complex.conj_re]
    rw [two_swap A (I • u) v, h.left]; ring
  · simp only [sesq, Complex.conj_im]
    rw [two_swap A u v]

theorem sum_stdVec (v : En n) : v = ∑ j, v j • stdVec j := by
  ext i
  simp [stdVec, Finset.sum_apply, Pi.single_apply]

private theorem sesq_sum_left (A : TwoForm n) {ι : Type*} (s : Finset ι) (f : ι → En n) (v : En n) :
    sesq A (∑ i ∈ s, f i) v = ∑ i ∈ s, sesq A (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (w : En n) : A ![0, w] = 0 := A.map_coord_zero 0 rfl
    apply Complex.ext <;> simp [sesq, h]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sesq_add_left, ih]

private theorem sesq_sum_right (A : TwoForm n) {ι : Type*} (s : Finset ι) (f : ι → En n)
    (u : En n) : sesq A u (∑ i ∈ s, f i) = ∑ i ∈ s, sesq A u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sesq_smul_right A 0 u 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sesq_add_right, ih]

theorem sesq_eq {A : TwoForm n} (h : OneOne A) (u v : En n) :
    sesq A u v = star (⇑u) ⬝ᵥ (formMat A *ᵥ ⇑v) := by
  conv_lhs => rw [sum_stdVec u, sum_stdVec v, sesq_sum_left]
  simp only [sesq_sum_right, sesq_smul_left h, sesq_smul_right]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, formMat]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.star_def]
  ring

theorem formMat_add (A B : TwoForm n) : formMat (A + B) = formMat A + formMat B := by
  ext j k; apply Complex.ext <;> simp [formMat, sesq]

theorem formMat_smul (c : ℝ) (A : TwoForm n) : formMat (c • A) = c • formMat A := by
  ext j k; apply Complex.ext <;> simp [formMat, sesq]

theorem OneOne.isHermitian {A : TwoForm n} (h : OneOne A) : (formMat A).IsHermitian := by
  ext j k
  exact sesq_conj h (stdVec k) (stdVec j)

theorem OneOne.quad {A : TwoForm n} (h : OneOne A) (v : En n) :
    star (⇑v) ⬝ᵥ (formMat A *ᵥ ⇑v) = ((A ![v, I • v] : ℝ) : ℂ) := by
  rw [← sesq_eq h]
  apply Complex.ext <;> simp [sesq, two_self]

theorem Psd.posSemidef {A : TwoForm n} (h : Psd A) : (formMat A).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨h.1.isHermitian, fun x ↦ ?_⟩
  have := h.1.quad (WithLp.toLp 2 x)
  simp only at this
  rw [this]
  exact_mod_cast h.2 _

theorem Pos.posDef {A : TwoForm n} (h : Pos A) : (formMat A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h.1.isHermitian, fun x hx ↦ ?_⟩
  have := h.1.quad (WithLp.toLp 2 x)
  simp only at this
  rw [this]
  exact_mod_cast h.2 _ (fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0))

theorem exists_unitary_diagonal {N : Matrix (Fin n) (Fin n) ℂ} (hN : N.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      N = Uᴴ * diagonal (fun i ↦ (d i : ℂ)) * U ∧ d = hN.eigenvalues := by
  let V := (hN.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have h1 : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff'.mp hN.eigenvectorUnitary.2)
  have h2 : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hN.eigenvectorUnitary.2)
  refine ⟨Vᴴ, hN.eigenvalues, by simpa using h2, by simpa using h1, ?_, rfl⟩
  conv_lhs => rw [hN.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, conjTranspose_conjTranspose]
  rfl

theorem exists_simultaneous_diagonal {M N : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    (hN : N.IsHermitian) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ), IsUnit P.det ∧ M = Pᴴ * P ∧
      N = Pᴴ * diagonal (fun i ↦ (d i : ℂ)) * P := by
  obtain ⟨S, ⟨hS, d, hd⟩, hX⟩ := ((CongruenceMetrics.simultaneous_iff_positive_metric
    (fun _ : Fin 1 ↦ N) fun _ ↦ hN).2 M⁻¹).mp ⟨hM.inv, fun _ _ ↦ rfl⟩
  have hM1 : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  have hS1 : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hS2 : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact hS1.star
  refine ⟨S⁻¹, d 0, isUnit_nonsing_inv_det _ hS1, ?_, ?_⟩
  · rw [← nonsing_inv_nonsing_inv M hM1, hX, Matrix.mul_inv_rev, conjTranspose_nonsing_inv]
  · rw [← hd 0, conjTranspose_nonsing_inv, Matrix.mul_assoc Sᴴ, nonsing_inv_mul_cancel_left _ _ hS2,
      mul_nonsing_inv_cancel_right _ _ hS1]

-- The trace of a real two-form `B` with respect to a real two-form `A`: the real part of the trace
-- of `(formMat A)⁻¹ * formMat B`. If the matrix of `A` is singular, its inverse is zero by
-- convention.
def formTrace (A B : TwoForm n) : ℝ := ((formMat A)⁻¹ * formMat B).trace.re

theorem det_conj_diag (P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    (Pᴴ * diagonal (fun i ↦ (d i : ℂ)) * P).det = ((Complex.normSq P.det * ∏ i, d i : ℝ) : ℂ) := by
  rw [det_mul, det_mul, det_diagonal, det_conjTranspose, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, Complex.ofReal_prod]
  simp only [RCLike.star_def]
  ring

theorem Pos.normal {A B : TwoForm n} (hA : Pos A) (hB : OneOne B) :
    ∃ (c : ℝ) (d : Fin n → ℝ), 0 < c ∧
      (∀ s t : ℝ, formDet (s • A + t • B) = c * ∏ i, (s + t * d i)) ∧
      (∀ s t : ℝ, (∀ i, 0 ≤ s + t * d i) → Psd (s • A + t • B)) ∧
      (∀ s t : ℝ, Psd (s • A + t • B) → ∀ i, 0 ≤ s + t * d i) ∧
      (∀ s t : ℝ, Pos (s • A + t • B) → ∀ i, 0 < s + t * d i) ∧ formTrace A B = ∑ i, d i := by
  obtain ⟨P, d, hP, hM, hN⟩ := exists_simultaneous_diagonal hA.posDef hB.isHermitian
  have key : ∀ s t : ℝ, formMat (s • A + t • B) =
      Pᴴ * diagonal (fun i ↦ ((s + t * d i : ℝ) : ℂ)) * P := by
    intro s t
    rw [formMat_add, formMat_smul, formMat_smul, hN]
    nth_rw 1 [hM]
    have : diagonal (fun i ↦ ((s + t * d i : ℝ) : ℂ)) =
        s • (1 : Matrix (Fin n) (Fin n) ℂ) + t • diagonal (fun i ↦ (d i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [this, Matrix.mul_add, Matrix.add_mul]
    simp
  have hone : ∀ s t : ℝ, OneOne (s • A + t • B) := fun s t ↦ (hA.1.smul s).add (hB.smul t)
  have hquad : ∀ (s t : ℝ) (v : En n), (s • A + t • B) ![v, I • v] =
      ∑ i, (s + t * d i) * Complex.normSq ((P *ᵥ ⇑v) i) := by
    intro s t v
    have h := (hone s t).quad v
    rw [key s t] at h
    have h2 : star (⇑v) ⬝ᵥ ((Pᴴ * diagonal (fun i ↦ ((s + t * d i : ℝ) : ℂ)) * P) *ᵥ ⇑v) =
        ((∑ i, (s + t * d i) * Complex.normSq ((P *ᵥ ⇑v) i) : ℝ) : ℂ) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2] at h
    exact_mod_cast h.symm
  have hsurj : ∀ i, ∃ v : En n, v ≠ 0 ∧ P *ᵥ ⇑v = Pi.single i 1 := by
    intro i
    refine ⟨WithLp.toLp 2 (P⁻¹ *ᵥ Pi.single i 1), ?_, ?_⟩
    · intro h0
      have h1 : P⁻¹ *ᵥ Pi.single i 1 = 0 := by simpa using congrArg WithLp.ofLp h0
      have h2 : P *ᵥ (P⁻¹ *ᵥ Pi.single i 1) = 0 := by rw [h1]; simp
      rw [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec] at h2
      simpa using congrFun h2 i
    · simp only
      rw [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec]
  have heval : ∀ (s t : ℝ) (i : Fin n), ∃ v : En n, v ≠ 0 ∧
      (s • A + t • B) ![v, I • v] = s + t * d i := by
    intro s t i
    obtain ⟨v, hv0, hv⟩ := hsurj i
    refine ⟨v, hv0, ?_⟩
    rw [hquad, hv, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  refine ⟨Complex.normSq P.det, d, Complex.normSq_pos.mpr hP.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [formDet, key, det_conj_diag, Complex.ofReal_re]
  · intro s t h
    exact ⟨hone s t, fun v ↦ by
      rw [hquad]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (h i) (Complex.normSq_nonneg _)⟩
  · intro s t h i
    obtain ⟨v, -, hv⟩ := heval s t i
    rw [← hv]; exact h.2 v
  · intro s t h i
    obtain ⟨v, hv0, hv⟩ := heval s t i
    rw [← hv]; exact h.2 v hv0
  · have hPH : IsUnit (Pᴴ).det := by rw [det_conjTranspose]; exact hP.star
    have : (formMat A)⁻¹ * formMat B = P⁻¹ * (diagonal (fun i ↦ (d i : ℂ)) * P) := by
      rw [hN]; nth_rw 1 [hM]
      rw [Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Pᴴ)⁻¹, nonsing_inv_mul _ hPH, Matrix.one_mul]
    rw [formTrace, this, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one,
      trace_diagonal]
    simp

theorem Pos.formDet_pos {A : TwoForm n} (hA : Pos A) : 0 < formDet A := by
  have := hA.posDef.det_pos
  exact (Complex.pos_iff.mp this).1

theorem formDet_const_smul (c : ℝ) (A : TwoForm n) : formDet (c • A) = c ^ n * formDet A := by
  have h1 : formMat (c • A) = (c : ℂ) • formMat A := by
    rw [formMat_smul]; ext i j; simp
  rw [formDet, h1, det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    formDet]

theorem formDet_log_concave {A B : TwoForm n} (hA : Pos A) (hB : Pos B) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) :
    formDet A ^ (1 - p) * formDet B ^ p ≤ formDet ((1 - p) • A + p • B) := by
  obtain ⟨c, d, hc, hdt, -, -, hpos, -⟩ := hA.normal hB.1
  have hA' : formDet A = c := by simpa using hdt 1 0
  have hB' : formDet B = c * ∏ i, d i := by simpa using hdt 0 1
  have hd : ∀ i, 0 < d i := by simpa using hpos 0 1 (by simpa using hB)
  rw [hdt, hA', hB', Real.mul_rpow hc.le (Finset.prod_nonneg fun i _ ↦ (hd i).le), ← mul_assoc,
    ← Real.rpow_add hc]
  simp only [sub_add_cancel, Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [← Real.finsetProd_rpow _ _ fun i _ ↦ (hd i).le]
  refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos (hd i) _).le) fun i _ ↦ ?_
  have := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - p) h0 zero_le_one
    (hd i).le (by ring)
  simpa using this

theorem formDet_mono {A B : TwoForm n} (hA : Pos A) (hB : Psd B) : formDet A ≤ formDet (A + B) := by
  obtain ⟨c, d, hc, hdt, -, hpsd, -, -⟩ := hA.normal hB.1
  have hA' : formDet A = c := by simpa using hdt 1 0
  have hd : ∀ i, 0 ≤ d i := by simpa using hpsd 0 1 (by simpa using hB)
  have := hdt 1 1
  simp only [one_smul, one_mul] at this
  rw [this, hA']
  refine le_mul_of_one_le_right hc.le ?_
  calc (1 : ℝ) = ∏ i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ by linarith [hd i]

theorem formTrace_nonneg {A B : TwoForm n} (hA : Pos A) (hB : Psd B) : 0 ≤ formTrace A B := by
  obtain ⟨c, d, hc, hdt, -, hpsd, -, htr⟩ := hA.normal hB.1
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hpsd 0 1 (by simpa using hB) i

theorem psd_formTrace_smul_sub {A B : TwoForm n} (hA : Pos A) (hB : Psd B) :
    Psd (formTrace A B • A - B) := by
  obtain ⟨c, d, hc, hdt, hpsd', hpsd, -, htr⟩ := hA.normal hB.1
  have hd : ∀ i, 0 ≤ d i := by simpa using hpsd 0 1 (by simpa using hB)
  have := hpsd' (formTrace A B) (-1) fun i ↦ by
    rw [htr]
    have := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    linarith
  have h2 : formTrace A B • A - B = formTrace A B • A + (-1 : ℝ) • B := by
    rw [neg_one_smul ℝ B, sub_eq_add_neg]
  rw [h2]; exact this

private theorem hasDerivAt_formDet {A B : TwoForm n} (hA : Pos A) (hB : OneOne B) :
    HasDerivAt (fun s : ℝ ↦ formDet (A + s • B)) (formDet A * formTrace A B) 0 := by
  obtain ⟨c, d, hc, hdt, -, -, -, htr⟩ := hA.normal hB
  have hA' : formDet A = c := by simpa using hdt 1 0
  have hfun : (fun s : ℝ ↦ formDet (A + s • B)) = fun s ↦ c * ∏ i, (1 + s * d i) := by
    funext s; simpa using hdt 1 s
  rw [hfun, hA', htr]
  refine HasDerivAt.const_mul c ?_
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun i (s : ℝ) ↦ 1 + s * d i) (f' := fun i ↦ d i) (x := 0)
    (fun i _ ↦ by
      have h := (HasDerivAt.mul_const (hasDerivAt_id' (0 : ℝ)) (d i)).const_add (1 : ℝ)
      rw [one_mul] at h; exact h)
  simpa using h

theorem hasDerivAt_formDet_add_smul {A B : TwoForm n} {s₀ : ℝ} (hA : Pos (A + s₀ • B))
    (hB : OneOne B) :
    HasDerivAt (fun s : ℝ ↦ formDet (A + s • B)) (formDet (A + s₀ • B) * formTrace (A + s₀ • B) B)
      s₀ := by
  have h := hasDerivAt_formDet hA hB
  have h2 : HasDerivAt (fun s : ℝ ↦ s - s₀) 1 s₀ := (hasDerivAt_id' s₀).sub_const s₀
  have h3 := HasDerivAt.comp s₀ (h₂ := fun s : ℝ ↦ formDet (A + s₀ • B + s • B))
    (h := fun s ↦ s - s₀) (by simpa using h) h2
  simp only [mul_one] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp]
  congr 1
  rw [add_assoc, ← add_smul]; congr 2; ring

-- The pullback `(u, v) ↦ A(L u, L v)` of a real two-form `A` by a complex linear map `L` of `ℂⁿ`.
def pull (L : En n →L[ℂ] En n) (A : TwoForm n) : TwoForm n :=
  A.compContinuousLinearMap (L.restrictScalars ℝ)

theorem pull_apply (L : En n →L[ℂ] En n) (A : TwoForm n) (u v : En n) :
    pull L A ![u, v] = A ![L u, L v] := by
  simp only [pull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; fin_cases i <;> rfl

theorem OneOne.pull (L : En n →L[ℂ] En n) {A : TwoForm n} (hA : OneOne A) : OneOne (pull L A) := by
  intro u v
  rw [pull_apply, pull_apply, map_smul, map_smul, hA]

theorem Psd.pull (L : En n →L[ℂ] En n) {A : TwoForm n} (hA : Psd A) :
    Psd (Internal.pull L A) :=
  ⟨hA.1.pull L, fun v ↦ by rw [pull_apply, map_smul]; exact hA.2 _⟩

theorem Pos.pull (L : En n →L[ℂ] En n) (hL : Function.Injective L) {A : TwoForm n} (hA : Pos A) :
    Pos (Internal.pull L A) :=
  ⟨hA.1.pull L, fun v hv ↦ by
    rw [pull_apply, map_smul]; exact hA.2 _ fun h ↦ hv (hL (by simpa using h))⟩

-- The matrix of a complex linear map of `ℂⁿ` in the standard basis.
def linMat (L : En n →L[ℂ] En n) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ L (stdVec j) i

theorem formMat_pull (L : En n →L[ℂ] En n) {A : TwoForm n} (hA : OneOne A) :
    formMat (pull L A) = (linMat L)ᴴ * formMat A * linMat L := by
  ext j k
  have h : formMat (pull L A) j k = sesq A (L (stdVec j)) (L (stdVec k)) := by
    apply Complex.ext <;> simp [formMat, sesq, pull_apply]
  rw [h, sesq_eq hA]
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, linMat, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem formDet_pull (L : En n →L[ℂ] En n) {A : TwoForm n} (hA : OneOne A) :
    formDet (pull L A) = Complex.normSq (linMat L).det * formDet A := by
  have him : ((formMat A).det).im = 0 := by
    have := hA.isHermitian.det_eq_prod_eigenvalues (𝕜 := ℂ)
    rw [this]
    have h2 : (∏ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
        ((∏ i, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
    exact (congrArg Complex.im h2).trans (Complex.ofReal_im _)
  rw [formDet, formMat_pull L hA, det_mul, det_mul, det_conjTranspose, formDet]
  have : star (linMat L).det * (formMat A).det * (linMat L).det =
      ((Complex.normSq (linMat L).det : ℝ) : ℂ) * (formMat A).det := by
    rw [Complex.normSq_eq_conj_mul_self]; simp only [RCLike.star_def]; ring
  rw [this, Complex.re_ofReal_mul]

theorem formTrace_pull (L : En n →L[ℂ] En n) (hL : IsUnit (linMat L).det) {A B : TwoForm n}
    (hA : Pos A) (hB : OneOne B) : formTrace (pull L A) (pull L B) = formTrace A B := by
  have hPH : IsUnit ((linMat L)ᴴ).det := by rw [det_conjTranspose]; exact hL.star
  rw [formTrace, formTrace, formMat_pull L hA.1, formMat_pull L hB, Matrix.mul_assoc,
    Matrix.mul_inv_rev]
  have : ((formMat A * linMat L)⁻¹ * ((linMat L)ᴴ)⁻¹) * ((linMat L)ᴴ * formMat B * linMat L) =
      (linMat L)⁻¹ * ((formMat A)⁻¹ * formMat B * linMat L) := by
    rw [Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((linMat L)ᴴ)⁻¹, nonsing_inv_mul _ hPH, Matrix.one_mul]
  rw [this, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hL, Matrix.mul_one]

private theorem continuous_formMat : Continuous
    (formMat : TwoForm n → Matrix (Fin n) (Fin n) ℂ) := by
  refine continuous_matrix fun j k ↦ ?_
  have : (fun A : TwoForm n ↦ formMat A j k) = fun A ↦
      ((A ![stdVec j, I • stdVec k] : ℝ) : ℂ) + ((A ![stdVec j, stdVec k] : ℝ) : ℂ) * I := by
    funext A; apply Complex.ext <;> simp [formMat, sesq]
  rw [this]
  exact (Complex.continuous_ofReal.comp (continuous_eval_const _)).add
    ((Complex.continuous_ofReal.comp (continuous_eval_const _)).mul continuous_const)

theorem continuous_formDet : Continuous (formDet : TwoForm n → ℝ) :=
  Complex.continuous_re.comp continuous_formMat.matrix_det

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
