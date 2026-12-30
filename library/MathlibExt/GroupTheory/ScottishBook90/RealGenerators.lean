/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ScottishBook90.ComplexRoots
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant

/-!
# Two generators over the reals

Lift the two complex elements to a Lie algebra over the real polynomial ring.
A basis determinant that does not vanish at `I` cannot vanish on the whole real line.
-/

noncomputable section

open Module Polynomial Set
open scoped TensorProduct

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma complex_killing [FiniteDimensional ℝ L] [IsSemisimple ℝ L] :
    IsKilling ℂ (ℂ ⊗[ℝ] L) := by
  let b := finBasis ℝ L
  have h : killingForm ℂ (ℂ ⊗[ℝ] L) = (killingForm ℝ L).baseChange ℂ :=
    LieModule.traceForm_baseChange ℝ L L ℂ
  have he : LinearMap.BilinForm.toMatrix (b.baseChange ℂ) (killingForm ℂ (ℂ ⊗[ℝ] L)) =
      Complex.ofRealHom.mapMatrix (LinearMap.BilinForm.toMatrix b (killingForm ℝ L)) := by
    ext i j
    simp [h, LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply,
      LinearMap.BilinForm.baseChange_tmul, Complex.real_smul]
  have hn : (killingForm ℂ (ℂ ⊗[ℝ] L)).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b.baseChange ℂ), he,
      ← RingHom.map_det]
    exact (map_ne_zero_iff _ Complex.ofRealHom.injective).mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
        (IsKilling.killingForm_nondegenerate ℝ L))
  constructor
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule]
  exact (LieIdeal.coe_killingCompl_top _ _).trans hn.ker_eq_bot

private def specialize (z : ℂ) : ℝ[X] ⊗[ℝ] L →ₗ⁅ℝ⁆ ℂ ⊗[ℝ] L :=
  ExtendScalars.map (aeval z) LieHom.id

private lemma lift_complex (x : ℂ ⊗[ℝ] L) :
    ∃ u : ℝ[X] ⊗[ℝ] L, specialize Complex.I u = x ∧
      ∀ t : ℝ, ∃ y : L, specialize t u = (1 : ℂ) ⊗ₜ[ℝ] y := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    refine ⟨(C z.re + C z.im * X) ⊗ₜ[ℝ] x, ?_, fun t => ⟨(z.re + z.im * t) • x, ?_⟩⟩
    · simp [specialize, Complex.re_add_im]
    · rw [← TensorProduct.smul_tmul]
      simp [specialize, Complex.real_smul]
  | add _ _ hx hy =>
    obtain ⟨u, hu, hu'⟩ := hx
    obtain ⟨v, hv, hv'⟩ := hy
    refine ⟨u + v, by rw [map_add, hu, hv], fun t => ?_⟩
    obtain ⟨a, ha⟩ := hu' t
    obtain ⟨b, hb⟩ := hv' t
    exact ⟨a + b, by rw [map_add, ha, hb, TensorProduct.tmul_add]⟩

omit [LieAlgebra ℝ L] in
private lemma map_family {M : Type*} [LieRing M] (f : L → M)
    (hf : ∀ a b, f ⁅a, b⁆ = ⁅f a, f b⁆) (x y : L) (k : ℕ ⊕ ℕ × ℕ) :
    f (adBracketFamily x y k) = adBracketFamily (f x) (f y) k := by
  have h (n : ℕ) : f (adBrackets x y n) = adBrackets (f x) (f y) n := by
    induction n with
    | zero => exact hf x y
    | succ n ih => rw [adBrackets, adBrackets, hf, ih]
  rcases k with n | ⟨i, j⟩
  · exact h n
  · simp only [adBracketFamily, hf, h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma specialize_det (b : Basis ι ℝ L) (v : ι → ℝ[X] ⊗[ℝ] L) (z : ℂ) :
    aeval z ((b.baseChange ℝ[X]).det v) = (b.baseChange ℂ).det (fun i => specialize z (v i)) := by
  rw [Basis.det_apply, Basis.det_apply, AlgHom.map_det]
  congr 1
  ext i j
  change aeval z (((b.baseChange ℝ[X]).repr (v j)) i) =
    ((b.baseChange ℂ).repr (specialize z (v j))) i
  induction v j using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | tmul p x => simp [specialize, Basis.baseChange_repr_tmul, map_smul]

private lemma real_det (b : Basis ι ℝ L) (v : ι → L) :
    (b.baseChange ℂ).det (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) = Complex.ofRealHom (b.det v) := by
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.baseChange_repr_tmul, Complex.real_smul]

private lemma select_family {M : Type*} [AddCommGroup M] [Module ℂ M]
    {α : Type*} (b : Basis ι ℂ M) (v : α → M) (hv : Submodule.span ℂ (range v) = ⊤) :
    ∃ k : ι → α, b.det (v ∘ k) ≠ 0 := by
  obtain ⟨s, hsub, hspan, hli⟩ := exists_linearIndependent ℂ (range v)
  let d := Basis.mk hli (by rw [Subtype.range_val, hspan, hv])
  let e := d.indexEquiv b
  choose k hk using fun i : ι => hsub (e.symm i).property
  have h : v ∘ k = ⇑(d.reindex e) := by
    funext i
    rw [Basis.reindex_apply, Function.comp_apply, hk]
    exact (Basis.mk_apply _ _ _).symm
  exact ⟨k, by rw [h]; exact (b.isUnit_det _).ne_zero⟩

/-- A finite-dimensional real semisimple Lie algebra is spanned by the positive adjoint
iterates of one element by another and brackets of pairs of these iterates. -/
public theorem exists_span_adBracketFamily_real (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [IsSemisimple ℝ L] :
    ∃ x y : L, Submodule.span ℝ (range (adBracketFamily x y)) = ⊤ := by
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := complex_killing
  obtain ⟨x, y, hxy⟩ := exists_span_adBracketFamily ℂ (ℂ ⊗[ℝ] L)
  let b := finBasis ℝ L
  obtain ⟨k, hk⟩ := select_family (b.baseChange ℂ) _ hxy
  obtain ⟨u, hu, hur⟩ := lift_complex x
  obtain ⟨v, hv, hvr⟩ := lift_complex y
  let p := (b.baseChange ℝ[X]).det (adBracketFamily u v ∘ k)
  have hp (z : ℂ) : aeval z p = (b.baseChange ℂ).det
      (adBracketFamily (specialize z u) (specialize z v) ∘ k) := by
    unfold p
    rw [specialize_det]
    simp only [Function.comp_def, map_family (specialize z) (LieHom.map_lie _)]
  have hn : p ≠ 0 := by
    intro h
    specialize hp Complex.I
    rw [hu, hv, h, map_zero] at hp
    exact hk hp.symm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, p.eval t ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun t => by simp [h])
  obtain ⟨a, ha⟩ := hur t
  obtain ⟨c, hc⟩ := hvr t
  have hinc := map_family (fun w : L => (1 : ℂ) ⊗ₜ[ℝ] w)
    (by intro r s; rw [ExtendScalars.bracket_tmul, one_mul]) a c
  have hdet : aeval (t : ℂ) p = Complex.ofRealHom (b.det (adBracketFamily a c ∘ k)) := by
    rw [hp, ha, hc, ← real_det]
    simp only [Function.comp_def, hinc]
  have hne : b.det (adBracketFamily a c ∘ k) ≠ 0 := by
    intro he
    rw [he, map_zero] at hdet
    have he' : aeval (algebraMap ℝ ℂ t) p = 0 := hdet
    rw [aeval_algebraMap_apply_eq_algebraMap_eval] at he'
    exact ht ((map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp he')
  refine ⟨a, c, eq_top_iff.mpr ?_⟩
  rw [← (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hne)).2]
  exact Submodule.span_mono (range_comp_subset_range _ _)

end LieAlgebra
