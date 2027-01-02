/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange
public import MathlibExt.Algebra.Homology.DerivedCategory.ExtHomComparison
public import MathlibExt.AlgebraicGeometry.SchemeModuleLinear
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Base change for the projections of a product over a field

Flat base change for the first projection of the product of a smooth, separated and quasi-compact
scheme over a field with itself, over the inverse images of affine open subsets under the second
projection (`goodD_product`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.ProductBaseChange

open PullbackSections SectionExt FlatBaseChange AffineVanishing SchemeModuleLinear
  ExtHomComparison MathlibExt.CategoryTheory.Triangulated.HomComparison

noncomputable section

-- A basis remains a basis after a cobase change of rings.
lemma exists_basis_of_isPushout {K S R' S' : CommRingCat.{u}} {a : K ⟶ S} {b : K ⟶ R'}
    {c : S ⟶ S'} {d : R' ⟶ S'} (h : IsPushout a b c d) {B : Type*} (β : B → R')
    (hβ : letI := b.hom.toAlgebra; ∃ bas : Module.Basis B K R', ⇑bas = β) :
    letI := c.hom.toAlgebra; ∃ bas : Module.Basis B S S', ⇑bas = fun i => d (β i) := by
  algebraize [a.hom, b.hom, c.hom, d.hom, (a ≫ c).hom]
  have t1 : IsScalarTower K S S' := .of_algebraMap_eq' rfl
  have t2 : IsScalarTower K R' S' := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have h1 : Algebra.IsPushout K S R' S' := CommRingCat.isPushout_iff_isPushout.1 h
  obtain ⟨bas, rfl⟩ := hβ
  refine ⟨(bas.baseChange S).map h1.out.equiv, ?_⟩
  funext i
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, IsBaseChange.equiv_tmul,
    one_smul]
  rfl

section Field

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

-- The constants as functions.
def kMap (V : X.left.Opens) : k →+* Γ(X.left, V) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ V le_top).hom

-- The scalar action of the base field on functions.
abbrev secModule (V : X.left.Opens) : Module k Γ(X.left, V) := Module.compHom _ (kMap X V)

-- The first projection.
abbrev p₁ : pullback X.hom X.hom ⟶ X.left := pullback.fst X.hom X.hom

-- The second projection.
abbrev p₂ : pullback X.hom X.hom ⟶ X.left := pullback.snd X.hom X.hom

variable {V : X.left.Opens} {B : Type u} (c : B → Γ(X.left, V))

-- The pulled back functions.
def rP (b : B) : Γ(pullback X.hom X.hom, p₂ X ⁻¹ᵁ V) := (p₂ X).app V (c b)

lemma isPushout_product {U : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout (X.hom.appLE ⊤ U le_top) (X.hom.appLE ⊤ V le_top)
      ((p₁ X).appLE U (cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U) inf_le_left)
      ((p₂ X).appLE V (cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U) inf_le_right) := by
  have H : IsPullback (p₁ X) (p₂ X) X.hom X.hom := IsPullback.of_hasPullback _ _
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := V) (UX := U) le_top le_top
    (UY := cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U) rfl (isAffineOpen_top _) hV hU
  exact (isIso_pushoutSection_iff H le_top le_top rfl).1 h1

lemma isAffineOpen_cutI {U : X.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U) := by
  have H : IsPullback (p₁ X) (p₂ X) X.hom X.hom := IsPullback.of_hasPullback _ _
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  have : IsAffine _ := isAffineOpen_top (Spec (.of k))
  exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := ⊤) (UT := V) (UX := U) le_top le_top
    (UY := cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U) rfl).isoPullback.hom

lemma basis_product (hV : IsAffineOpen V)
    (hc : letI := secModule X V; ∃ bas : Module.Basis B k Γ(X.left, V), ⇑bas = c)
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    letI := ((p₁ X).appLE U (cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U) (cutI_le _ _ U)).hom.toAlgebra
    ∃ b : Module.Basis B Γ(X.left, U) Γ(pullback X.hom X.hom, cutI (p₁ X) (p₂ X ⁻¹ᵁ V) U),
      ⇑b = rr (p₁ X) (p₂ X ⁻¹ᵁ V) (rP X c) U := by
  have h1 := exists_basis_of_isPushout (isPushout_product X hU hV) c (by
    let _ := secModule X V
    let _ := (X.hom.appLE ⊤ V le_top).hom.toAlgebra
    obtain ⟨bas, hbas⟩ := hc
    let e : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    exact ⟨bas.mapCoeffs e fun _ _ => rfl, (Module.Basis.coe_mapCoeffs _ _ _).trans hbas⟩)
  obtain ⟨b, hb⟩ := h1
  refine ⟨b, hb.trans ?_⟩
  funext i
  rfl

lemma exists_affine_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (n : ℕ) (V : Fin n → X.Opens), (∀ i, IsAffineOpen (V i)) ∧ ⨆ i, V i = ⊤ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).2) (by
      intro x _
      have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      simpa using h1)
  let e := t.equivFin
  refine ⟨_, fun i => ((e.symm i : X.affineOpens) : X.Opens), fun i => (e.symm i : X.affineOpens).2,
    ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  refine Opens.mem_iSup.2 ⟨e ⟨U, hU⟩, ?_⟩
  simpa using hx

attribute [local instance] HasDerivedCategory.standard

/-- **Flat base change along a projection of a product.** Let `X` be a smooth, separated and
quasi-compact scheme over a field `k`, `V` an affine open subset of `X` with a `k`-basis `c b` of
`Γ(X, V)`, and `M` an object of the derived category of module sheaves on `X` with quasi-coherent
homology that is nonzero in finitely many degrees only. Let `p₁` and `p₂` be the projections of
`X ×_k X`. For every integer `n`, every morphism `Zf (p₂⁻¹(V)) ⟶ (p₁^* M)⟦n⟧` is
`∑ b, p₂^*(c b) • p₁^*(x b)` for a unique finitely supported family of morphisms
`x b : Zf ⊤ ⟶ M⟦n⟧`, in the sense of the class `goodD`. -/
theorem goodD_product [Smooth X.hom] [IsSeparated X.hom] [CompactSpace X.left] (hV : IsAffineOpen V)
    (hc : letI := secModule X V; ∃ bas : Module.Basis B k Γ(X.left, V), ⇑bas = c)
    (M : DerivedCategory X.left.Modules)
    (hM : ∀ n, SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf)
      ((DerivedCategory.homologyFunctor X.left.Modules n).obj M))
    (hfin : {n : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor X.left.Modules n).obj M)}.Finite) :
    goodD (Scheme.Modules.pullback (p₁ X)).mapDerivedCategory
      (tauD (Scheme.Modules.pullback (p₁ X)) (sig (p₁ X) (p₂ X ⁻¹ᵁ V) (rP X c) ⊤)) M := by
  have hsep : X.left.IsSeparated := by
    have h1 : IsSeparated (X.hom ≫ terminal.from (Spec (.of k))) := inferInstance
    rw [terminal.comp_from] at h1
    exact ⟨h1⟩
  obtain ⟨n, W, hW, hW'⟩ := exists_affine_cover X.left
  refine goodD_of_finite _ _ M hfin fun j m => ?_
  have h1 := good_iSup (p₁ X) (p₂ X ⁻¹ᵁ V) (rP X c) _ (hM j) (fun U U' hU hU' => hU.inf hU')
    (fun U hU => isAffineOpen_cutI X hU hV) (fun U hU => basis_product X c hV hc hU) n W hW m
  rw [hW'] at h1
  exact h1

end Field

end

end MathlibExt.AlgebraicGeometry.ProductBaseChange
