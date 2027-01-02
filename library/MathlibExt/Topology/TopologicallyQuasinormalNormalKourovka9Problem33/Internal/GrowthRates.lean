/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Growth rates of a real operator

Let `A` be an operator on a finite-dimensional real vector space. The vectors `x` such that, for
every `s > r`, every linear functional is bounded on `A ^ j x` by a constant times `s ^ j` form a
subspace `slow A r`. This file relates these subspaces to the complex eigenvalues of `A`, described
by the real and imaginary parts of eigenvectors.
-/

public section

open scoped TensorProduct
open Module

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Complex eigenvalues of real operators -/

/-- The vectors `x` and `y` are the real and imaginary parts of a complex eigenvector of `A` with
eigenvalue `l`, or both zero. -/
@[expose] def EigenPair (A : V →ₗ[ℝ] V) (l : ℂ) (x y : V) : Prop :=
  A x = l.re • x - l.im • y ∧ A y = l.im • x + l.re • y

/-- The complex number `l` is an eigenvalue of the complexification of `A`. -/
@[expose] def CEigenvalue (A : V →ₗ[ℝ] V) (l : ℂ) : Prop :=
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ EigenPair A l x y

/-- Multiplying the eigenvector by `-i`. -/
lemma EigenPair.swap {A : V →ₗ[ℝ] V} {l : ℂ} {x y : V} (h : EigenPair A l x y) :
    EigenPair A l y (-x) :=
  ⟨by rw [h.2]; module, by rw [map_neg, h.1]; module⟩

private noncomputable def re : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap ∘ₗ LinearMap.rTensor V Complex.reLm

private lemma re_tmul (c : ℂ) (v : V) : re (c ⊗ₜ[ℝ] v) = c.re • v := by simp [re]

private lemma re_baseChange (A : V →ₗ[ℝ] V) (z : ℂ ⊗[ℝ] V) :
    re (A.baseChange ℂ z) = A (re z) := by
  induction z with
  | tmul c v => simp [re_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def cvec (x y : V) : ℂ ⊗[ℝ] V := (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y

private lemma re_cvec (x y : V) : re (cvec x y) = x := by simp [cvec, re_tmul]

private lemma re_neg_I_smul_cvec (x y : V) : re ((-Complex.I) • cvec x y) = y := by
  simp [cvec, TensorProduct.smul_tmul', re_tmul]

private lemma eq_cvec (z : ℂ ⊗[ℝ] V) : z = cvec (re z) (re ((-Complex.I) • z)) := by
  induction z with
  | tmul c v =>
    rw [cvec, TensorProduct.smul_tmul', re_tmul, re_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add x y hx hy =>
    simp only [cvec, smul_add, map_add, TensorProduct.tmul_add] at hx hy ⊢
    nth_rw 1 [hx, hy]
    abel

private lemma smul_cvec (l : ℂ) (x y : V) :
    l • cvec x y = cvec (l.re • x - l.im • y) (l.im • x + l.re • y) := by
  rw [cvec, cvec, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    TensorProduct.tmul_sub, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
    ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    show l • (1 : ℂ) = l.re • (1 : ℂ) + l.im • Complex.I by apply Complex.ext <;> simp,
    show l • Complex.I = l.re • Complex.I - l.im • (1 : ℂ) by apply Complex.ext <;> simp,
    TensorProduct.add_tmul, TensorProduct.sub_tmul]
  abel

private lemma eigenPair_iff {A : V →ₗ[ℝ] V} {l : ℂ} {x y : V} :
    EigenPair A l x y ↔ A.baseChange ℂ (cvec x y) = l • cvec x y := by
  have h : A.baseChange ℂ (cvec x y) = cvec (A x) (A y) := by simp [cvec]
  rw [h, smul_cvec]
  refine ⟨fun h => by rw [h.1, h.2], fun h => ⟨?_, ?_⟩⟩
  · simpa only [re_cvec] using congrArg re h
  · simpa only [re_neg_I_smul_cvec] using congrArg (fun z => re ((-Complex.I) • z)) h

private lemma cEigenvalue_iff {A : V →ₗ[ℝ] V} {l : ℂ} :
    CEigenvalue A l ↔ Module.End.HasEigenvalue (A.baseChange ℂ : End ℂ (ℂ ⊗[ℝ] V)) l := by
  constructor
  · rintro ⟨x, y, h0, h⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := cvec x y)
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
        (eigenPair_iff.mp h), fun hz => ?_⟩)
    have hx := re_cvec x y
    have hy := re_neg_I_smul_cvec x y
    rw [hz, map_zero] at hx
    rw [hz, smul_zero, map_zero] at hy
    exact h0.elim (· hx.symm) (· hy.symm)
  · intro h
    obtain ⟨z, hz⟩ := h.exists_hasEigenvector
    refine ⟨re z, re ((-Complex.I) • z), ?_, eigenPair_iff.mpr (by
      rw [← eq_cvec]; exact hz.apply_eq_smul)⟩
    by_contra! hn
    exact hz.2 (by rw [eq_cvec z, hn.1, hn.2]; simp [cvec])

section Finite
variable [FiniteDimensional ℝ V]

/-- An operator on a nonzero finite-dimensional space has a complex eigenvalue. -/
lemma exists_cEigenvalue [Nontrivial V] (A : V →ₗ[ℝ] V) : ∃ l, CEigenvalue A l := by
  have : Nontrivial (ℂ ⊗[ℝ] V) :=
    Function.Surjective.nontrivial (f := re) fun v => ⟨cvec v 0, re_cvec v 0⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (A.baseChange ℂ : End ℂ (ℂ ⊗[ℝ] V))
  exact ⟨l, cEigenvalue_iff.mpr hl⟩

/-- An operator on a finite-dimensional space has finitely many complex eigenvalues. -/
lemma finite_cEigenvalue (A : V →ₗ[ℝ] V) : {l | CEigenvalue A l}.Finite := by
  simp only [cEigenvalue_iff]
  exact Module.End.finite_hasEigenvalue _

/-- The complex eigenvalues are the roots of the characteristic polynomial. -/
lemma cEigenvalue_iff_isRoot {A : V →ₗ[ℝ] V} {l : ℂ} :
    CEigenvalue A l ↔ (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot l := by
  rw [cEigenvalue_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]

end Finite

/-- Inverses of complex eigenvalues are complex eigenvalues of the inverse. -/
lemma CEigenvalue.symm {A : V ≃ₗ[ℝ] V} {l : ℂ} (h : CEigenvalue A.toLinearMap l) :
    l ≠ 0 ∧ CEigenvalue A.symm.toLinearMap l⁻¹ := by
  obtain ⟨x, y, h0, hx, hy⟩ := h
  have hl : l ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re, Complex.zero_im, zero_smul, sub_self, add_zero,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at hx hy
    exact h0.elim (· hx) (· hy)
  have hn : l.re ^ 2 + l.im ^ 2 ≠ 0 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply]; exact (Complex.normSq_pos.mpr hl).ne'
  have hr : (l⁻¹).re = l.re / (l.re ^ 2 + l.im ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply, pow_two, pow_two]
  have hi : (l⁻¹).im = -l.im / (l.re ^ 2 + l.im ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply, pow_two, pow_two]
  simp only [LinearEquiv.coe_coe] at hx hy
  refine ⟨hl, x, y, h0, A.injective ?_, A.injective ?_⟩ <;>
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_sub, map_add, map_smul, hx,
      hy, hr, hi] <;> match_scalars <;> field_simp <;> ring

/-! ### Slow vectors -/

/-- Vectors whose orbit under `A` grows at rate at most `r`: every linear functional is bounded on
`A ^ j x` by a constant times `s ^ j`, for every `s > r`. -/
@[expose] def slow (A : V →ₗ[ℝ] V) (r : ℝ) : Submodule ℝ V where
  carrier := {x | ∀ s > r, ∀ f : V →ₗ[ℝ] ℝ, ∃ C, ∀ j : ℕ, |f ((A ^ j) x)| ≤ C * s ^ j}
  zero_mem' := fun s _ f => ⟨0, fun j => by simp⟩
  add_mem' := by
    intro x y hx hy s hs f
    obtain ⟨C, hC⟩ := hx s hs f
    obtain ⟨D, hD⟩ := hy s hs f
    refine ⟨C + D, fun j => ?_⟩
    rw [map_add, map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC j) (hD j))
  smul_mem' := by
    intro c x hx s hs f
    obtain ⟨C, hC⟩ := hx s hs f
    refine ⟨|c| * C, fun j => ?_⟩
    rw [map_smul, map_smul, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC j) (abs_nonneg c)

/-- The subspaces of slow vectors increase with the rate. -/
lemma slow_mono (A : V →ₗ[ℝ] V) {r s : ℝ} (h : r ≤ s) : slow A r ≤ slow A s :=
  fun _ hx t ht => hx t (h.trans_lt ht)

/-- An operator that commutes with `A` preserves the slow vectors. -/
lemma mem_slow_of_commute {A B : V →ₗ[ℝ] V} (h : Commute (A : End ℝ V) B) {r : ℝ} {x : V}
    (hx : x ∈ slow A r) : B x ∈ slow A r := by
  intro s hs f
  obtain ⟨C, hC⟩ := hx s hs (f ∘ₗ B)
  refine ⟨C, fun j => ?_⟩
  have he : (A ^ j) (B x) = B ((A ^ j) x) := LinearMap.congr_fun (h.pow_left j).eq x
  rw [he]
  exact hC j

private lemma recurrence {l : ℂ} {a b : ℕ → ℂ} (h : ∀ j, a (j + 1) = l * a j + b j) {s C : ℝ}
    (hs : ‖l‖ < s) (hb : ∀ j, ‖b j‖ ≤ C * s ^ j) : ∃ M, ∀ j, ‖a j‖ ≤ M * s ^ j := by
  have hd : 0 < s - ‖l‖ := by linarith
  have hs0 : 0 < s := (norm_nonneg l).trans_lt hs
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  refine ⟨‖a 0‖ + C / (s - ‖l‖), fun j => ?_⟩
  induction j with
  | zero => simpa using div_nonneg hC hd.le
  | succ j ih =>
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left ih (norm_nonneg l)
    have hp : 0 < s ^ j := by positivity
    have he : C = (C / (s - ‖l‖)) * (s - ‖l‖) := by field_simp
    have h3 : 0 ≤ ‖a 0‖ * (s - ‖l‖) * s ^ j := by positivity
    nlinarith [h1, hb j, h3, he]

private lemma growth (B : End ℂ (ℂ ⊗[ℝ] V)) (l : ℂ) (m : ℕ) : ∀ z : ℂ ⊗[ℝ] V,
    ((B - algebraMap ℂ (End ℂ (ℂ ⊗[ℝ] V)) l) ^ m) z = 0 → ∀ s, ‖l‖ < s →
      ∀ g : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ, ∃ C, ∀ j : ℕ, ‖g ((B ^ j) z)‖ ≤ C * s ^ j := by
  induction m with
  | zero =>
    intro z hz s hs g
    exact ⟨0, fun j => by simp [show z = 0 by simpa using hz]⟩
  | succ m ih =>
    intro z hz s hs g
    obtain ⟨C, hC⟩ := ih ((B - algebraMap ℂ (End ℂ (ℂ ⊗[ℝ] V)) l) z)
      (by rw [← mul_apply_eq_comp, ← pow_succ]; exact hz) s hs g
    refine recurrence (l := l) (b := fun j => g ((B ^ j)
      ((B - algebraMap ℂ (End ℂ (ℂ ⊗[ℝ] V)) l) z))) (fun j => ?_) hs hC
    rw [pow_succ, mul_apply_eq_comp]
    simp [Module.algebraMap_end_apply]

private noncomputable def cext (f : V →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap ∘ₗ f.baseChange ℂ

private lemma apply_re (f : V →ₗ[ℝ] ℝ) (z : ℂ ⊗[ℝ] V) : f (re z) = (cext f z).re := by
  induction z with
  | tmul c v => simp [cext, re_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, Complex.add_re]

private lemma re_mem_slow (A : V →ₗ[ℝ] V) {l : ℂ} {z : ℂ ⊗[ℝ] V}
    (hz : z ∈ Module.End.maxGenEigenspace (A.baseChange ℂ : End ℂ (ℂ ⊗[ℝ] V)) l) :
    re z ∈ slow A ‖l‖ := by
  intro s hs f
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hz
  obtain ⟨C, hC⟩ := growth _ l m z hm s hs (cext f)
  refine ⟨C, fun j => ?_⟩
  rw [← re_baseChange, LinearMap.baseChange_pow, apply_re]
  exact (Complex.abs_re_le_norm _).trans (hC j)

private lemma mem_maxGenEigenspace_symm (A : V ≃ₗ[ℝ] V) {l : ℂ} (hl : l ≠ 0) {z : ℂ ⊗[ℝ] V}
    (hz : z ∈ Module.End.maxGenEigenspace
      (A.toLinearMap.baseChange ℂ : End ℂ (ℂ ⊗[ℝ] V)) l) :
    z ∈ Module.End.maxGenEigenspace
      (A.symm.toLinearMap.baseChange ℂ : End ℂ (ℂ ⊗[ℝ] V)) l⁻¹ := by
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hz
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨m, ?_⟩
  set B : End ℂ (ℂ ⊗[ℝ] V) := A.toLinearMap.baseChange ℂ
  set B' : End ℂ (ℂ ⊗[ℝ] V) := A.symm.toLinearMap.baseChange ℂ
  have h1 : B' * B = 1 := by
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_one]; congr 1; ext; simp
  have h2 : B * B' = 1 := by
    rw [← LinearMap.baseChange_mul, ← LinearMap.baseChange_one]; congr 1; ext; simp
  have he : B' - l⁻¹ • 1 = ((-l⁻¹) • B') * (B - l • 1) := by
    rw [mul_sub, smul_mul_assoc, h1, mul_smul_comm, mul_one, smul_smul,
      show l * -l⁻¹ = -1 by field_simp]
    module
  have hc : Commute ((-l⁻¹) • B') (B - l • 1) :=
    ((show Commute B' B from h1.trans h2.symm).sub_right
      ((Commute.one_right _).smul_right _)).smul_left _
  rw [he, hc.mul_pow, mul_apply_eq_comp, hm, map_zero]

/-- A subspace is everything if it contains all vectors that grow at rate at most `‖l‖` under `A`
and at rate at most `‖l‖⁻¹` under the inverse, for every complex eigenvalue `l`. -/
lemma eq_top_of_slow [FiniteDimensional ℝ V] (A : V ≃ₗ[ℝ] V) (U : Submodule ℝ V)
    (h : ∀ l : ℂ, CEigenvalue A.toLinearMap l →
      slow A.toLinearMap ‖l‖ ⊓ slow A.symm.toLinearMap ‖l‖⁻¹ ≤ U) : U = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  have hx : (1 : ℂ) ⊗ₜ[ℝ] x ∈ ⨆ l, Module.End.maxGenEigenspace
      (A.toLinearMap.baseChange ℂ : End ℂ (ℂ ⊗[ℝ] V)) l := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  have hh : re ((1 : ℂ) ⊗ₜ[ℝ] x) ∈ U := by
    refine Submodule.iSup_induction _ (motive := fun z => re z ∈ U) hx ?_ (by simp)
      fun a b ha hb => by rw [map_add]; exact U.add_mem ha hb
    intro l z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    have hl : CEigenvalue A.toLinearMap l := cEigenvalue_iff.mpr
      (Module.End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one fun hb => hz0 (by simpa [hb] using hz))
    refine h l hl ⟨re_mem_slow _ hz, ?_⟩
    rw [← norm_inv]
    exact re_mem_slow _ (mem_maxGenEigenspace_symm A hl.symm.1 hz)
  simpa [re_tmul] using hh

/-- Eigenvectors grow at rate at most `‖l‖⁻¹` under the inverse. -/
lemma EigenPair.mem_slow_symm {A : V ≃ₗ[ℝ] V} {l : ℂ} {x y : V} (hl : l ≠ 0)
    (h : EigenPair A.toLinearMap l x y) : x ∈ slow A.symm.toLinearMap ‖l‖⁻¹ := by
  rw [← norm_inv, ← re_cvec x y]
  refine re_mem_slow _ (mem_maxGenEigenspace_symm A hl
    ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩))
  simp [eigenPair_iff.mp h]

private lemma EigenPair.zpow {A : V ≃ₗ[ℝ] V} {l : ℂ} {x y : V} (hl : l ≠ 0)
    (h : EigenPair A.toLinearMap l x y) (j : ℤ) : (A ^ j) x = re (l ^ j • cvec x y) := by
  have hn (m : ℕ) (w : ℂ ⊗[ℝ] V) (hw : A.toLinearMap.baseChange ℂ w = l • w) :
      (A ^ m) (re w) = re (l ^ m • w) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_comm l, mul_smul, ← hw, ← map_smul,
        re_baseChange]
      rfl
  have hv := eigenPair_iff.mp h
  cases j with
  | ofNat m => simpa [re_cvec] using hn m _ hv
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    apply (A ^ (m + 1)).injective
    rw [hn (m + 1) _ (by rw [map_smul, hv, smul_comm]), smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hl), one_smul, re_cvec, ← mul_apply_eq_comp, mul_inv_cancel]
    rfl

/-- Eigenvectors for eigenvalues of modulus one have bounded orbits. -/
lemma EigenPair.bounded {A : V ≃ₗ[ℝ] V} {l : ℂ} {x y : V} (hl : ‖l‖ = 1)
    (h : EigenPair A.toLinearMap l x y) (f : V →ₗ[ℝ] ℝ) :
    ∃ C, ∀ j : ℤ, |f ((A ^ j) x)| ≤ C := by
  refine ⟨‖cext f (cvec x y)‖, fun j => ?_⟩
  rw [h.zpow (norm_ne_zero_iff.mp (by rw [hl]; exact one_ne_zero)), apply_re, map_smul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [smul_eq_mul, norm_mul, norm_zpow, hl, one_zpow, one_mul]

/-! ### Products of rates -/

/-- Growth rates multiply when moving functionals are applied to moving vectors. -/
lemma exists_bound_apply [FiniteDimensional ℝ V] {p : ℕ → V} {F : ℕ → V →ₗ[ℝ] ℝ} {u v : ℝ}
    (hp : ∀ g : V →ₗ[ℝ] ℝ, ∃ C, ∀ j, |g (p j)| ≤ C * u ^ j)
    (hF : ∀ w, ∃ D, ∀ j, |F j w| ≤ D * v ^ j) : ∃ C, ∀ j, |F j (p j)| ≤ C * (u * v) ^ j := by
  let b := Module.finBasis ℝ V
  choose C hC using fun i => hp (b.coord i)
  choose D hD using fun i => hF (b i)
  refine ⟨∑ i, C i * D i, fun j => ?_⟩
  have he : F j (p j) = ∑ i, b.coord i (p j) * F j (b i) := by
    calc F j (p j) = F j (∑ i, b.repr (p j) i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_pow, show C i * D i * (u ^ j * v ^ j) = (C i * u ^ j) * (D i * v ^ j) by ring]
  exact mul_le_mul (hC i j) (hD i j) (abs_nonneg _) ((abs_nonneg _).trans (hC i j))

/-- A strict bound for a product leaves room to increase both factors. -/
lemma exists_split_rates {r r' s : ℝ} (h : r * r' < s) : ∃ u > r, ∃ v > r', u * v ≤ s := by
  obtain ⟨e, he, h1⟩ := ((show Continuous fun e => (r + e) * (r' + e) by fun_prop).tendsto 0
    |>.eventually_lt_const (u := s) (by simpa using h)).exists_gt
  exact ⟨r + e, lt_add_of_pos_right r he, r' + e, lt_add_of_pos_right r' he, h1.le⟩

/-- If all vectors grow at rate at most `r` and `r * r' < 1`, then no nonzero vector grows at rate
at most `r'` under the inverse. -/
lemma eq_zero_of_slow [FiniteDimensional ℝ V] (A : V ≃ₗ[ℝ] V) {r r' : ℝ} (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (h : r * r' < 1) (hall : slow A.toLinearMap r = ⊤) {z : V}
    (hz : z ∈ slow A.symm.toLinearMap r') : z = 0 := by
  obtain ⟨s, hs, hs1⟩ := exists_between h
  obtain ⟨u, hu, v, hv, huv⟩ := exists_split_rates hs
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  obtain ⟨C, hC⟩ := exists_bound_apply (p := fun j => (A.symm.toLinearMap ^ j) z)
    (F := fun j => f ∘ₗ (A.toLinearMap ^ j)) (fun g => hz v hv g)
    (fun w => (show w ∈ slow A.toLinearMap r by rw [hall]; trivial) u hu f)
  have he (j : ℕ) : (A.toLinearMap ^ j) ((A.symm.toLinearMap ^ j) z) = z :=
    LinearMap.congr_fun (pow_mul_pow_eq_one (M := End ℝ V) j (LinearMap.ext fun x => by simp)) z
  have hlim : Filter.Tendsto (fun j : ℕ => C * (v * u) ^ j) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (hr'.trans hv.le) (hr.trans hu.le)) (by nlinarith)).const_mul C
  exact abs_nonpos_iff.mp (ge_of_tendsto' hlim fun j => by simpa [he] using hC j)

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
