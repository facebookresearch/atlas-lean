/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Integral birational morphisms onto normal schemes are isomorphisms

* `AlgebraicGeometry.isIso_of_isIntegralHom_of_isIso_stalkMap`: let `g : Y ⟶ N` be an integral
  morphism of integral schemes whose stalk map at the generic point of `Y` is an isomorphism. If
  `N` is normal, in the form that the ring of sections over every nonempty affine open of `N` is
  integrally closed, then `g` is an isomorphism. That `g` maps the generic point of `Y` to the
  generic point of `N` is not assumed: it follows from the stalk map being an isomorphism;
* `AlgebraicGeometry.isIntegrallyClosed_of_isIntegrallyClosed_stalk`: for an integral scheme and
  any open `U` such that the stalks at the points of `U` are integrally closed, the ring of sections
  over `U` is integrally closed. So stalkwise normality implies the affine-section hypothesis of the
  theorem.

Over an affine open `Spec A` of `N` with preimage `Spec B`, the map `A → B` is integral and
injective, and `B` lies in the fraction field of `A`; since `A` is integrally closed, `A = B`.
This is the step of B. Conrad's proof of Theorem 4.4 in *Semistable reduction for abelian
varieties* (Stanford seminar notes, 2011, p. 13) in which a finite surjective map onto a normal
scheme that is an isomorphism on generic fibres is an isomorphism. The Stacks project, Tag 0AB1,
states the result for integral birational morphisms onto normal schemes; that statement is the
special case of the theorem here in which `g` is also assumed to map the generic point to the
generic point.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace AlgebraicGeometry

/-- Transport of `functionField_isFractionRing_of_isAffineOpen` along `x = genericPoint N`. -/
private lemma isFractionRing_germ_of_eq_genericPoint (N : Scheme.{u}) [IsIntegral N] {W : N.Opens}
    (hW : IsAffineOpen W) (x : N) (hx : x = genericPoint N) (hxW : x ∈ W) :
    letI := (N.presheaf.germ W x hxW).hom.toAlgebra
    IsFractionRing Γ(N, W) (N.presheaf.stalk x) := by
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  subst hx
  exact functionField_isFractionRing_of_isAffineOpen N W hW

/-- For an integral scheme `N` and an open `U` of `N` such that the stalk of `N` at every point
of `U` is integrally closed, the ring of sections `Γ(N, U)` is integrally closed. In particular, if
all stalks of `N` are integrally closed, then `Γ(N, U)` is integrally closed for every open `U`. -/
theorem isIntegrallyClosed_of_isIntegrallyClosed_stalk {N : Scheme.{u}} [IsIntegral N]
    (U : N.Opens) (hN : ∀ x : N, x ∈ U → IsIntegrallyClosed (N.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(N, U) := by
  -- Sections are determined by their images in the function field at every point.
  have sep : ∀ (V : N.Opens) (a b : Γ(N, V)),
      (∀ (z : N) (hz : z ∈ V),
        algebraMap (N.presheaf.stalk z) N.functionField (N.presheaf.germ V z hz a) =
          algebraMap (N.presheaf.stalk z) N.functionField (N.presheaf.germ V z hz b)) → a = b := by
    intro V a b h
    exact TopCat.Presheaf.section_ext N.sheaf V a b fun z hz =>
      IsFractionRing.injective (N.presheaf.stalk z) N.functionField (h z hz)
  by_cases hU : (U : Set N).Nonempty
  swap
  · have hs : Subsingleton Γ(N, U) := ⟨fun a b => sep U a b fun z hz => (hU ⟨z, hz⟩).elim⟩
    have h01 : (0 : FractionRing Γ(N, U)) = 1 := by
      rw [← map_zero (algebraMap Γ(N, U) (FractionRing Γ(N, U))),
        ← map_one (algebraMap Γ(N, U) (FractionRing Γ(N, U))), Subsingleton.elim (0 : Γ(N, U)) 1]
    have : Subsingleton (FractionRing Γ(N, U)) := subsingleton_of_zero_eq_one h01
    exact ⟨fun a b _ => Subsingleton.elim a b,
      fun {_} => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun ⟨y, hy⟩ => hy ▸ isIntegral_algebraMap⟩⟩
  have : Nonempty U := hU.to_subtype
  have : FaithfulSMul Γ(N, U) N.functionField := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact germ_injective_of_isIntegral N _ _
  have : IsIntegrallyClosedIn Γ(N, U) N.functionField := by
    refine ⟨FaithfulSMul.algebraMap_injective _ _, fun {s} => ⟨fun hs => ?_, ?_⟩⟩
    swap
    · rintro ⟨y, rfl⟩
      exact isIntegral_algebraMap
    have loc : ∀ x : U, ∃ (W : N.Opens) (_ : W ≤ U) (_ : (x : N) ∈ W) (f : Γ(N, W)),
        ∀ (z : N) (hz : z ∈ W),
          algebraMap (N.presheaf.stalk z) N.functionField (N.presheaf.germ W z hz f) = s := by
      intro x
      have := hN x x.2
      have hsx : _root_.IsIntegral (N.presheaf.stalk (x : N)) s := hs.tower_top
      obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hsx
      obtain ⟨W, hxW, f, hf⟩ := TopCat.Presheaf.exists_germ_eq N.presheaf t
      refine ⟨W ⊓ U, inf_le_right, ⟨hxW, x.2⟩, N.presheaf.map (homOfLE inf_le_left).op f, ?_⟩
      intro z hz
      have : Nonempty (W ⊓ U : N.Opens) := ⟨⟨z, hz⟩⟩
      have : Nonempty W := ⟨⟨x, hxW⟩⟩
      rw [Scheme.algebraMap_germ_eq_germToFunctionField, ← ht, ← hf,
        Scheme.algebraMap_germ_eq_germToFunctionField]
      exact TopCat.Presheaf.germ_res_apply N.presheaf _ _ _ _
    choose W hWU hxW f hf using loc
    obtain ⟨gl, hgl, -⟩ := TopCat.Sheaf.existsUnique_gluing' N.sheaf W U
      (fun x => homOfLE (hWU x))
      (fun z hz => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩) f (by
        intro i j
        apply sep
        intro z hz
        erw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hf, hf])
    obtain ⟨x0, hx0⟩ := hU
    have h1 := hf ⟨x0, hx0⟩ x0 (hxW ⟨x0, hx0⟩)
    rw [← hgl ⟨x0, hx0⟩] at h1
    erw [TopCat.Presheaf.germ_res_apply, Scheme.algebraMap_germ_eq_germToFunctionField] at h1
    exact ⟨gl, h1⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(N, U) N.functionField

/-- Let `g : Y ⟶ N` be an integral morphism of integral schemes such that the stalk map of `g` at
the generic point of `Y` is an isomorphism. If `N` is normal, in the form that `Γ(N, U)` is
integrally closed for every nonempty affine open `U` of `N`, then `g` is an isomorphism.
Stalkwise normality implies this affine form for integral schemes, by
`isIntegrallyClosed_of_isIntegrallyClosed_stalk`. It is not assumed that `g` maps the generic
point of `Y` to the generic point of `N`: this follows from the stalk map being an isomorphism,
since the stalk of `N` at the image point is then a field. The statement for integral birational
morphisms (Stacks, Tag 0AB1), which do map the generic point to the generic point and induce an
isomorphism of function fields, is the special case. -/
theorem isIso_of_isIntegralHom_of_isIso_stalkMap {Y N : Scheme.{u}} [IsIntegral Y] [IsIntegral N]
    (g : Y ⟶ N) [IsIntegralHom g]
    (hN : ∀ U : N.Opens, IsAffineOpen U → (U : Set N).Nonempty → IsIntegrallyClosed Γ(N, U))
    (hiso : IsIso (g.stalkMap (genericPoint Y))) :
    IsIso g := by
  -- The stalk of `N` at the image of the generic point of `Y` is a field, so that point is the
  -- generic point of `N`.
  have hη : g (genericPoint Y) = genericPoint N := by
    set x := g (genericPoint Y) with hxdef
    obtain ⟨W, hxW⟩ : ∃ W : N.affineOpens, x ∈ (W : N.Opens) := by
      have hx : x ∈ ⨆ U : N.affineOpens, (U : N.Opens) := by
        rw [iSup_affineOpens_eq_top]
        trivial
      exact TopologicalSpace.Opens.mem_iSup.mp hx
    have hW : IsAffineOpen (W : N.Opens) := W.2
    have : Nonempty (W : N.Opens) := ⟨⟨x, hxW⟩⟩
    have hfield : IsField (N.presheaf.stalk x) :=
      MulEquiv.isField (Field.toIsField Y.functionField)
        (asIso (g.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv.toMulEquiv
    let x' : (W : N.Opens) := ⟨x, hxW⟩
    have hfield' : IsField (N.presheaf.stalk (x' : N)) := hfield
    let : Algebra Γ(N, (W : N.Opens)) (N.presheaf.stalk (x' : N)) :=
      TopCat.Presheaf.algebra_section_stalk N.presheaf x'
    have hloc := hW.isLocalization_stalk x'
    have hP : (hW.primeIdealOf x').asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [Ideal.mem_bot]
      by_contra ha0
      have hinj := IsLocalization.injective (N.presheaf.stalk (x' : N))
        (Ideal.primeCompl_le_nonZeroDivisors (hW.primeIdealOf x').asIdeal)
      have hne : algebraMap Γ(N, (W : N.Opens)) (N.presheaf.stalk (x' : N)) a ≠ 0 := by
        intro h
        exact ha0 (hinj (h.trans (map_zero _).symm))
      obtain ⟨b, hb⟩ := hfield'.mul_inv_cancel hne
      have hu : IsUnit (algebraMap Γ(N, (W : N.Opens)) (N.presheaf.stalk (x' : N)) a) :=
        IsUnit.of_mul_eq_one _ hb
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff (N.presheaf.stalk (x' : N))
        (hW.primeIdealOf x').asIdeal a).mp hu) ha
    have hηW : genericPoint N ∈ (W : N.Opens) :=
      ((genericPoint_spec N).mem_open_set_iff (W : N.Opens).isOpen).mpr
        (by simpa using ‹Nonempty (W : N.Opens)›)
    have hgen := hW.primeIdealOf_genericPoint
    have heq : hW.primeIdealOf ⟨x, hxW⟩ = hW.primeIdealOf ⟨genericPoint N, hηW⟩ := by
      rw [hgen, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hP
    have h1 := hW.fromSpec_primeIdealOf ⟨x, hxW⟩
    have h2 := hW.fromSpec_primeIdealOf ⟨genericPoint N, hηW⟩
    rw [heq] at h1
    exact h1.symm.trans h2
  -- The map on sections over every nonempty affine open of `N` is an isomorphism.
  have key : ∀ W : N.Opens, IsAffineOpen W → (W : Set N).Nonempty → IsIso (g.app W) := by
    intro W hW hne
    have : Nonempty W := hne.to_subtype
    have hxW : g (genericPoint Y) ∈ W := by
      rw [hη]
      exact ((genericPoint_spec N).mem_open_set_iff W.isOpen).mpr (by simpa using hne)
    have hyV : genericPoint Y ∈ g ⁻¹ᵁ W := hxW
    set γN := N.presheaf.germ W (g (genericPoint Y)) hxW
    set γY := Y.presheaf.germ (g ⁻¹ᵁ W) (genericPoint Y) hyV
    set σ := g.stalkMap (genericPoint Y)
    have hrel : ∀ a, σ.hom (γN.hom a) = γY.hom ((g.app W).hom a) := fun a =>
      g.germ_stalkMap_apply W (genericPoint Y) hxW a
    have hγN : Function.Injective γN.hom := germ_injective_of_isIntegral N _ hxW
    have hγY : Function.Injective γY.hom := germ_injective_of_isIntegral Y _ hyV
    have hσ : Function.Injective σ.hom :=
      ((ConcreteCategory.isIso_iff_bijective σ).mp hiso).1
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro a a' h
      apply hγN
      apply hσ
      rw [hrel, hrel]
      exact congrArg γY.hom h
    · intro b
      let _ := γN.hom.toAlgebra
      have := isFractionRing_germ_of_eq_genericPoint N hW _ hη hxW
      have := hN W hW hne
      set ψ : Γ(Y, g ⁻¹ᵁ W) →+* N.presheaf.stalk (g (genericPoint Y)) :=
        (inv σ).hom.comp γY.hom
      have hψ : ∀ a, ψ ((g.app W).hom a) = algebraMap Γ(N, W) _ a := by
        intro a
        change (inv σ).hom (γY.hom ((g.app W).hom a)) = γN.hom a
        rw [← hrel]
        change (σ ≫ inv σ).hom (γN.hom a) = γN.hom a
        rw [IsIso.hom_inv_id]
        rfl
      have hint : _root_.IsIntegral Γ(N, W) (ψ b) := by
        obtain ⟨p, hp, hpb⟩ := IsIntegralHom.isIntegral_app g W hW b
        refine ⟨p, hp, ?_⟩
        have : (algebraMap Γ(N, W) _) = ψ.comp (g.app W).hom := by
          ext a
          exact (hψ a).symm
        rw [this, ← Polynomial.hom_eval₂, hpb, map_zero]
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hint
      refine ⟨a, hγY ?_⟩
      rw [← hrel]
      change σ.hom (algebraMap Γ(N, W) _ a) = γY.hom b
      rw [ha]
      change (inv σ ≫ σ).hom (γY.hom b) = γY.hom b
      rw [IsIso.inv_hom_id]
      rfl
  -- Hence `g` is an isomorphism over every nonempty affine open of `N`.
  rw [← MorphismProperty.isomorphisms.iff]
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun U : {U : N.Opens // IsAffineOpen U ∧ (U : Set N).Nonempty} => U.1)
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⨆ U : N.affineOpens, (U : N.Opens) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U.1, U.2, ⟨x, hU⟩⟩, hU⟩
  · rintro ⟨U, hU, hne⟩
    have : IsAffine (g ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
    have : IsAffine U := hU
    have hU' : IsAffineOpen (U.ι ''ᵁ ⊤) := by rw [Scheme.Opens.ι_image_top]; exact hU
    have hne' : ((U.ι ''ᵁ ⊤ : N.Opens) : Set N).Nonempty := by
      rw [Scheme.Opens.ι_image_top]; exact hne
    have hk : IsIso (g.app (U.ι ''ᵁ ⊤)) := key _ hU' hne'
    have : IsIso (g ∣_ U).appTop := by
      rw [morphismRestrict_appTop]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hk
        (by
          rw [eqToHom_op, eqToHom_map]
          have eqIso : ∀ {A B : CommRingCat} (h : A = B), IsIso (eqToHom h) :=
            fun h => (eqToIso h).isIso_hom
          exact eqIso _)
    change IsIso (g ∣_ U)
    have e : g ∣_ U = (g ⁻¹ᵁ U).toScheme.isoSpec.hom ≫ Spec.map (g ∣_ U).appTop ≫
        (U : Scheme).isoSpec.inv := by
      rw [Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]
    rw [e]
    infer_instance

end AlgebraicGeometry
