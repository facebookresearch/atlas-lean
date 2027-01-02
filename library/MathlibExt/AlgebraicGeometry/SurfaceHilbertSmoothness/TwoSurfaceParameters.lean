/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.PointDerivations
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Artinian.Module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import MathlibExt.RingTheory.Nullstellensatz.PointAvoidance
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Two functions at a finite subscheme of a surface

Choose the functions by avoiding finitely many kernels of linear forms.
Separation of the points and injectivity on tangent spaces imply generation
of the full finite quotient, by two applications of Nakayama's lemma.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open Algebra PointDerivations

universe u

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A maximal ideal of an algebra of finite type over an algebraically closed field
is the kernel of a rational point. Apply `Algebra.exists_algHom_forall_ne_zero`
to the quotient with the empty family. -/
lemma exists_point_of_maximal [IsAlgClosed k] [Algebra.FiniteType k B] (m : Ideal B)
    [m.IsMaximal] : ∃ e : B →ₐ[k] k, RingHom.ker e.toRingHom = m := by
  let := Ideal.Quotient.field m
  obtain ⟨g, -⟩ := Algebra.exists_algHom_forall_ne_zero (k := k)
    (Empty.elim : Empty → B ⧸ m) (fun i ↦ i.elim)
  refine ⟨g.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext z
  rw [RingHom.mem_ker]
  change g (Ideal.Quotient.mk m z) = 0 ↔ _
  rw [map_eq_zero_iff g g.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Vanishing of all relative point derivations at a rational point implies
that the subalgebra maps onto the quotient by the square of the point ideal.
This uses `PointDerivations.extMap` to test spanning by linear functionals. -/
private lemma span_of_vanishing (C : Subalgebra k B) (e : B →ₐ[k] k)
    (h : ∀ D : PointDerivations k B e k, (∀ c : C, D.val c = 0) → D = 0) :
    C.toSubmodule ⊔ ((RingHom.ker e.toRingHom ^ 2 : Ideal B).restrictScalars k) = ⊤ := by
  by_contra hn
  obtain ⟨d, hd, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  have he : quotientSubmodule e ≤ LinearMap.ker d := by
    apply le_trans _ hl
    exact sup_le_sup (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr C.one_mem)) le_rfl
  let D := extMap e k ((quotientSubmodule e).liftQ d he)
  have hD := h D fun c ↦ hl (Submodule.mem_sup_left c.property)
  exact hd (congrArg Subtype.val hD)

/-- Separation puts the point ideal in the Jacobson radical of the extended
ideal. Vanishing of relative derivations then gives equality by
`Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson`. -/
private lemma ker_le_map_under [IsAlgClosed k] [Module.Finite k B] (C : Subalgebra k B)
    (sep : ∀ e e' : B →ₐ[k] k, (∀ c : C, e c = e' c) → e = e')
    (e : B →ₐ[k] k) (h : ∀ D : PointDerivations k B e k, (∀ c : C, D.val c = 0) → D = 0) :
    RingHom.ker e.toRingHom ≤
      Ideal.map (algebraMap C B) ((RingHom.ker e.toRingHom).under C) := by
  let m := RingHom.ker e.toRingHom
  let J := Ideal.map (algebraMap C B) (m.under C)
  have hm : m ≤ J.jacobson := by
    refine le_sInf ?_
    rintro q ⟨hq, hmax⟩
    obtain ⟨e', rfl⟩ := exists_point_of_maximal (k := k) q
    suffices e = e' by rw [← this]
    apply sep
    intro c
    have hx : e' (c.val - algebraMap k B (e c)) = 0 := by
      apply (RingHom.mem_ker (f := e'.toRingHom)).mp
      exact hq (Ideal.mem_map_of_mem (algebraMap C B)
        (show c - algebraMap k C (e c) ∈ m.under C from sub_algebraMap_mem_ker e c))
    rw [map_sub, ev_apply_algebraMap] at hx
    exact (sub_eq_zero.mp hx).symm
  have hm2 : m ≤ J ⊔ m • m := by
    intro b hb
    have hb' : b ∈ C.toSubmodule ⊔ ((m ^ 2 : Ideal B).restrictScalars k) := by
      rw [span_of_vanishing C e h]; trivial
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hb'
    rw [Submodule.restrictScalars_mem, pow_two] at hd
    have hc' : c ∈ m := (m.add_mem_iff_left (Ideal.mul_le_right hd)).mp hb
    exact Submodule.mem_sup.mpr ⟨c, Ideal.mem_map_of_mem (algebraMap C B)
      (show (⟨c, hc⟩ : C) ∈ m.under C from hc'), d, hd, rfl⟩
  have heq := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
    ((isNoetherian_of_tower k (S := B) (M := B) inferInstance).noetherian m) hm hm2
  exact le_trans le_sup_right (heq.le.trans (sup_le le_rfl Ideal.mul_le_left))

open scoped Pointwise in
/-- For a finite algebra over an algebraically closed field, a subalgebra
separating points with zero relative tangent spaces is the whole algebra.
Apply `Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup` over the
subalgebra to the conductor at each maximal ideal. -/
private lemma eq_top_of_separates [IsAlgClosed k] [Module.Finite k B] (C : Subalgebra k B)
    (sep : ∀ e e' : B →ₐ[k] k, (∀ c : C, e c = e' c) → e = e')
    (h : ∀ (e : B →ₐ[k] k) (D : PointDerivations k B e k), (∀ c : C, D.val c = 0) → D = 0) :
    C = ⊤ := by
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite k C B
  let S := LinearMap.range (Algebra.linearMap C B)
  suffices S.colon Set.univ = ⊤ by
    refine top_unique fun b _ ↦ ?_
    have hb := Submodule.mem_colon.mp (show (1 : C) ∈ S.colon Set.univ by
      rw [this]; trivial) b (Set.mem_univ b)
    rw [one_smul] at hb
    obtain ⟨c, rfl⟩ := hb
    exact c.property
  by_contra hn
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hn
  have hker : RingHom.ker (algebraMap C B) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (show Function.Injective (algebraMap C B) from
      Subtype.val_injective)]
    exact bot_le
  obtain ⟨m, hm, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p hker
  obtain ⟨e, rfl⟩ := exists_point_of_maximal (k := k) m
  have hsup : (⊤ : Submodule C B) ≤ S ⊔ (RingHom.ker e.toRingHom).under C • ⊤ := by
    intro b _
    rw [Ideal.smul_top_eq_map]
    exact Submodule.mem_sup.mpr ⟨algebraMap k B (e b), ⟨algebraMap k C (e b), rfl⟩, _,
      ker_le_map_under C sep e (h e) (sub_algebraMap_mem_ker e b), add_sub_cancel _ _⟩
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := C) (M := B)) le_rfl hsup
  have hrm := hle (show r ∈ S.colon Set.univ from Submodule.mem_colon.mpr
    fun b _ ↦ hr' (Submodule.smul_mem_pointwise_smul b r _ (Submodule.mem_top)))
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    simpa using ((RingHom.ker e.toRingHom).under C).sub_mem hrm hr))

/-- Evaluation of a scalar point derivation on the two chosen functions. -/
def evalPair (e : A →ₐ[k] k) (x y : A) : PointDerivations k A e k →ₗ[k] k × k where
  toFun D := (D.val x, D.val y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A tangent space of dimension two contains a nonzero derivation
killing any one function, by `LinearMap.finrank_le_finrank_of_injective`. -/
private lemma exists_vanishing (e : A →ₐ[k] k) (h : Module.finrank k (PointDerivations k A e k) = 2)
    (x : A) : ∃ D : PointDerivations k A e k, D ≠ 0 ∧ D.val x = 0 := by
  let L : PointDerivations k A e k →ₗ[k] k :=
    { toFun D := D.val x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  by_contra! hn
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr
    fun D he ↦ by_contra fun hd ↦ hn D hd he
  have := LinearMap.finrank_le_finrank_of_injective hi
  rw [h, Module.finrank_self] at this
  exact Nat.not_succ_le_self 1 this

/-- A triangular pair of derivations with nonzero diagonal gives coordinates
on a two-dimensional tangent space by
`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`. -/
private lemma bijective_evalPair_of_triangular (e : A →ₐ[k] k)
    (h : Module.finrank k (PointDerivations k A e k) = 2) (x y : A)
    (d t : PointDerivations k A e k) (hd : d.val x ≠ 0) (ht : t.val x = 0)
    (hty : t.val y ≠ 0) : Function.Bijective (evalPair e x y) := by
  have : Module.Free k (PointDerivations k A e k) :=
    Module.Free.of_divisionRing k ↥(PointDerivations k A e k)
  have := Module.finite_of_finrank_eq_succ (n := 1) h
  have hs : Function.Surjective (evalPair e x y) := by
    rintro ⟨a, b⟩
    refine ⟨(a / d.val x) • d + ((b - a / d.val x * d.val y) / t.val y) • t, ?_⟩
    rw [map_add, map_smul, map_smul]
    change (_ : k) • (d.val x, d.val y) + (_ : k) • (t.val x, t.val y) = _
    ext <;> simp [ht, div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hty]
  have he : Module.finrank k ↥(PointDerivations k A e k) = Module.finrank k (k × k) := by
    rw [Module.finrank_prod, Module.finrank_self, h]
  have hi := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k)
    (V := ↥(PointDerivations k A e k)) (V₂ := k × k) (f := evalPair e x y) he
  exact ⟨hi.mpr hs, hs⟩

variable [Module.Finite k B]

/-- Over an infinite field, for a finite quotient with two-dimensional
ambient tangent spaces at its rational points, one function separates all
these points and a second completes it to tangent coordinates at each,
by `Module.Dual.exists_forall_ne_zero_of_forall_exists`. -/
private lemma exists_separating_pair [Infinite k] (f : A →ₐ[k] B)
    (hf : Function.Surjective f)
    (h : ∀ e : B →ₐ[k] k, Module.finrank k (PointDerivations k A (e.comp f) k) = 2) :
    ∃ x y : A, Function.Injective (fun e : B →ₐ[k] k ↦ e (f x)) ∧
      ∀ e : B →ₐ[k] k, Function.Bijective (evalPair (e.comp f) x y) := by
  choose d hd _ using fun e ↦ exists_vanishing _ (h e) 0
  let ι := {p : (B →ₐ[k] k) × (B →ₐ[k] k) // p.1 ≠ p.2}
  let l (p : ι) := (p.val.1.comp f).toLinearMap - (p.val.2.comp f).toLinearMap
  have hl (p : ι) : l p ≠ 0 := by
    intro hp
    have he := sub_eq_zero.mp hp
    apply p.property
    ext b
    obtain ⟨a, rfl⟩ := hf b
    exact DFunLike.congr_fun he a
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (Sum.elim (fun e ↦ (d e).val) l) (fun i ↦ DFunLike.ne_iff.mp
      (show Sum.elim (fun e ↦ (d e).val) l i ≠ 0 from
        Sum.rec (fun e he ↦ hd e (Subtype.ext he)) hl i))
  choose t ht htx using fun e ↦ exists_vanishing _ (h e) x
  obtain ⟨y, hy⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun e ↦ (t e).val) (fun e ↦ DFunLike.ne_iff.mp
      (show (t e).val ≠ 0 from fun he ↦ ht e (Subtype.ext he)))
  refine ⟨x, y, ?_, fun e ↦ bijective_evalPair_of_triangular _ (h e) x y (d e) (t e)
    (hx (.inl e)) (htx e) (hy e)⟩
  exact fun e e' he ↦ by_contra fun hn ↦ hx (.inr ⟨(e, e'), hn⟩) (sub_eq_zero.mpr he)

/-- Two functions on an affine scheme over an algebraically closed infinite field
can generate its finite quotient and give tangent coordinates at every point
of that quotient, provided the ambient tangent spaces there have dimension two.
The quotient need not be reduced. -/
theorem exists_generating_parameters [IsAlgClosed k] [Infinite k] (f : A →ₐ[k] B)
    (hf : Function.Surjective f)
    (h : ∀ e : B →ₐ[k] k, Module.finrank k (PointDerivations k A (e.comp f) k) = 2) :
    ∃ x y : A, Algebra.adjoin k ({f x, f y} : Set B) = ⊤ ∧
      ∀ e : B →ₐ[k] k, Function.Bijective (evalPair (e.comp f) x y) := by
  obtain ⟨x, y, hi, hb⟩ := exists_separating_pair f hf h
  let C := Algebra.adjoin k ({f x, f y} : Set B)
  have hx : f x ∈ C := Algebra.subset_adjoin (by simp)
  have hy : f y ∈ C := Algebra.subset_adjoin (by simp)
  refine ⟨x, y, eq_top_of_separates C (fun _ _ he ↦ hi (he ⟨_, hx⟩)) ?_, hb⟩
  intro e D hD
  let D' : PointDerivations k A (e.comp f) k :=
    ⟨D.val.comp f.toLinearMap, fun a b ↦ by
      change D.val (f (a * b)) = _
      rw [map_mul]
      exact D.property _ _⟩
  have hD' : D' = 0 := (hb e).injective (by
    rw [map_zero]
    exact Prod.ext (hD ⟨_, hx⟩) (hD ⟨_, hy⟩))
  apply Subtype.ext
  ext b
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun (congrArg Subtype.val hD') a

open TensorProduct KaehlerDifferential CategoryTheory _root_.AlgebraicGeometry

/-- At a rational point, scalar point derivations are dual to the fibre of
the Kähler differentials, by `KaehlerDifferential.linearMapEquivDerivation`
and the tensor product adjunction `TensorProduct.AlgebraTensorModule.lift.equiv`. -/
private lemma finrank_pointDerivations (e : A →ₐ[k] k) :
    letI := e.toRingHom.toAlgebra
    Module.finrank k (PointDerivations k A e k) = Module.finrank k (k ⊗[A] Ω[A⁄k]) := by
  let := e.toRingHom.toAlgebra
  have : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq fun r ↦
    (ev_apply_algebraMap e r).symm
  let l : PointDerivations k A e k ≃ₗ[k] Derivation k A k :=
    { toFun D := ⟨D.val, apply_one D.property, D.property⟩
      invFun D := ⟨D.toLinearMap, D.leibniz'⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let u := (linearMapEquivDerivation k A (M := k)).symm.restrictScalars k
  let v := (LinearMap.ringLmapEquivSelf k k (Ω[A⁄k] →ₗ[A] k)).symm
  let w := AlgebraTensorModule.lift.equiv A k k k Ω[A⁄k] k
  let E : PointDerivations k A e k ≃ₗ[k] Module.Dual k (k ⊗[A] Ω[A⁄k]) :=
    ((l.trans u).trans v).trans w
  exact E.finrank_eq.trans Subspace.dual_finrank_eq

/-- In a standard smooth localization containing the rational point,
the rank of the free module of differentials agrees with the dimension
of the original tangent space. This uses
`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`. -/
lemma rank_kaehler_of_away (e : A →ₐ[k] k) (s : A) (hs : e s ≠ 0)
    [IsStandardSmooth k (Localization.Away s)] :
    Module.rank (Localization.Away s) Ω[Localization.Away s⁄k] =
      Module.finrank k (PointDerivations k A e k) := by
  let C := Localization.Away s
  let g : C →+* k := IsLocalization.Away.lift s (g := e.toRingHom) (isUnit_iff_ne_zero.mpr hs)
  have : Nontrivial C := RingHom.domain_nontrivial g
  let := e.toRingHom.toAlgebra
  let := g.toAlgebra
  have : IsScalarTower A C k := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq s (g := e.toRingHom) (isUnit_iff_ne_zero.mpr hs) a).symm
  have : Algebra.FormallyEtale A C := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  have : Module.Free C Ω[C⁄k] := IsStandardSmooth.free_kaehlerDifferential
  let u := tensorKaehlerEquivOfFormallyEtale k A C
  let v : k ⊗[C] Ω[C⁄k] ≃ₗ[k] k ⊗[A] Ω[A⁄k] :=
    (LinearEquiv.baseChange C k _ _ u.symm).trans
      (AlgebraTensorModule.cancelBaseChange A C k k Ω[A⁄k])
  rw [finrank_pointDerivations e, ← v.finrank_eq, Module.finrank_eq_rank, Module.rank_baseChange,
    Cardinal.lift_id]

/-- On a smooth affine scheme of relative dimension `d` over a field, each
rational point has a `d`-dimensional space of scalar point derivations.
Apply `HasRingHomProperty.Spec_iff` and compute on a standard smooth chart. -/
lemma finrank_pointDerivations_of_smooth (e : A →ₐ[k] k) (d : ℕ)
    (hs : SmoothOfRelativeDimension d (Spec.algebraMap k A)) :
    Module.finrank k (PointDerivations k A e k) = d := by
  have h := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)
    (φ := CommRingCat.ofHom (algebraMap k A))).mp hs
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨s, hsS, hne⟩ : ∃ s ∈ S, e s ≠ 0 := by
    by_contra! hn
    apply RingHom.ker_ne_top e
    exact top_unique (hS ▸ Ideal.span_le.mpr (show S ⊆ RingHom.ker e from fun s ↦ hn s))
  have : IsStandardSmoothOfRelativeDimension d k (Localization.Away s) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mp (h s hsS)
  have : IsStandardSmooth k (Localization.Away s) :=
    IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have : Nontrivial (Localization.Away s) := RingHom.domain_nontrivial
    (IsLocalization.Away.lift s (g := e.toRingHom) (isUnit_iff_ne_zero.mpr hne))
  exact_mod_cast (rank_kaehler_of_away e s hne).symm.trans
    (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d)

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
