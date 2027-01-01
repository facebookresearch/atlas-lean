/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import MathlibExt.AlgebraicGeometry.Morphisms.FiberStalk
public import MathlibExt.RingTheory.LocalRing.FlatTower

/-!
# The fibrewise criterion of flatness for locally Noetherian schemes

Let `S` be a scheme, `X` and `Y` locally Noetherian schemes over `S`, with `X` flat over `S`, and
`f : X ⟶ Y` a morphism over `S`. Then `f` is flat if and only if, for every point `s` of `S`, the
base change `X_s ⟶ Y_s` of `f` to the fibres over `s` is flat. The base `S` need not be locally
Noetherian, nor `X` and `Y` locally of finite type over it: the setting of the Stacks project's
Lemma 37.16.3 (Tag 039D), a locally Noetherian `S` with `X` and `Y` locally of finite type over
it, is a special case, as `X` and `Y` are then locally Noetherian.

The converse direction is the stability of flatness under base change. For the direct one, at a
point `x` of `X` over `y` in `Y` and `s` in `S`, the local rings of the fibres are
`𝒪_{X,x} ⧸ 𝔪_s 𝒪_{X,x}` and `𝒪_{Y,y} ⧸ 𝔪_s 𝒪_{Y,y}`
(`MathlibExt.AlgebraicGeometry.Morphisms.FiberStalk`), and the local criterion
`Module.flat_and_flat_of_flat_of_flat_quotient_maximalIdeal_smul` applied to
`𝒪_{S,s} ⟶ 𝒪_{Y,y} ⟶ 𝒪_{X,x}` gives the flatness of `𝒪_{X,x}` over `𝒪_{Y,y}`; it needs only
the local rings `𝒪_{Y,y}` and `𝒪_{X,x}` to be Noetherian.

## Main results

* `AlgebraicGeometry.Flat.iff_forall_flat_fiberMap`: the fibrewise criterion of flatness.

## References

* The Stacks project, More on Morphisms, the first assertion of Lemma 37.16.3 (Tag 039D), a special
  case, and Morphisms, Lemma 29.26.8 (Tag 01U9).
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry

-- A map of quotient rings is flat when it is identified, through surjections with the expected
-- kernels, with a flat ring map.
private theorem flat_quotient_smul_of_flat {A B A' B' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] (φ' : A' →+* B') (σA : A →+* A') (σB : B →+* B')
    (hA : Function.Surjective σA) (hB : Function.Surjective σB)
    (hcomm : φ'.comp σA = σB.comp (algebraMap A B)) (J : Ideal A)
    (hJA : RingHom.ker σA = J) (hJB : RingHom.ker σB = J.map (algebraMap A B))
    (hflat : φ'.Flat) :
    Module.Flat (A ⧸ J) (B ⧸ (J • ⊤ : Submodule A B)) := by
  let eA : A ⧸ J ≃+* A' := (Ideal.quotEquivOfEq hJA.symm).trans
    (RingHom.quotientKerEquivOfSurjective hA)
  let eB : B ⧸ J.map (algebraMap A B) ≃+* B' := (Ideal.quotEquivOfEq hJB.symm).trans
    (RingHom.quotientKerEquivOfSurjective hB)
  let ψ : A ⧸ J →+* B ⧸ J.map (algebraMap A B) :=
    Ideal.quotientMap _ (algebraMap A B) Ideal.le_comap_map
  have hψ : ψ = (eB.symm.toRingHom.comp φ').comp eA.toRingHom := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    apply eB.injective
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
    have := congrArg (fun φ => φ a) hcomm
    simp only [RingHom.comp_apply] at this
    simp only [Ideal.quotientMap_mk, Ideal.Quotient.mk_algebraMap, RingEquiv.coe_trans,
      Function.comp_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
      this, eB, ψ, eA]
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  have hψflat : ψ.Flat := by
    rw [hψ]
    exact ((RingHom.Flat.of_bijective eA.bijective).comp hflat).comp
      (RingHom.Flat.of_bijective (f := eB.symm.toRingHom) eB.symm.bijective)
  let := ψ.toAlgebra
  have : Module.Flat (A ⧸ J) (B ⧸ J.map (algebraMap A B)) := hψflat
  let e₀ : (B ⧸ (J • ⊤ : Submodule A B)) ≃ₗ[A] (B ⧸ J.map (algebraMap A B)) :=
    (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map J)).trans
      (Submodule.Quotient.restrictScalarsEquiv A _)
  let e : (B ⧸ (J • ⊤ : Submodule A B)) ≃ₗ[A ⧸ J] (B ⧸ J.map (algebraMap A B)) :=
    { e₀ with
      map_smul' := fun c y => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        have h1 : (Ideal.Quotient.mk J c) • y = c • y := by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          rfl
        have h2 : ∀ z : B ⧸ J.map (algebraMap A B), (Ideal.Quotient.mk J c) • z = c • z :=
          fun z => by
            rw [Algebra.smul_def, Algebra.smul_def]
            rfl
        change e₀ (_ • y) = _ • e₀ y
        rw [RingHom.id_apply, h2, h1]
        exact e₀.map_smul c y }
  exact (Module.Flat.equiv_iff e).mpr this

open FiberStalk in
/-- **Fibrewise criterion of flatness for locally Noetherian schemes.** Let `S` be a scheme,
`X` and `Y` locally Noetherian schemes, `p : X ⟶ S` a flat morphism, `q : Y ⟶ S` a morphism and
`f : X ⟶ Y` a morphism over `S`. Then `f` is flat if and only if, for every point `s` of `S`, the
base change `X_s ⟶ Y_s` of `f` to the fibres over `s` is flat. The first assertion of Lemma 37.16.3
(Tag 039D) of the Stacks project, More on Morphisms, where `S` is locally Noetherian and `X` and
`Y` are locally of finite type over `S`, is the special case in which `X` and `Y` are locally
Noetherian by `LocallyOfFiniteType.isLocallyNoetherian`; Morphisms, Lemma 29.26.8 (Tag 01U9) gives
the converse. -/
theorem Flat.iff_forall_flat_fiberMap {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (p : X ⟶ S) (q : Y ⟶ S) (w : f ≫ q = p) [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [Flat p] :
    Flat f ↔ ∀ s : S, Flat (pullback.map p (S.fromSpecResidueField s) q
      (S.fromSpecResidueField s) f (𝟙 _) (𝟙 _) (by simp [w]) (by simp) :
        p.fiber s ⟶ q.fiber s) := by
  subst w
  constructor
  · intro hf s
    have hbig : IsPullback (pullback.fst (f ≫ q) (S.fromSpecResidueField s))
        (pullback.map (f ≫ q) (S.fromSpecResidueField s) q (S.fromSpecResidueField s) f (𝟙 _)
          (𝟙 _) (by simp) (by simp) ≫ pullback.snd q (S.fromSpecResidueField s))
        (f ≫ q) (S.fromSpecResidueField s) := by
      rw [pullback.lift_snd, Category.comp_id]
      exact IsPullback.of_hasPullback (f ≫ q) (S.fromSpecResidueField s)
    exact MorphismProperty.of_isPullback
      (IsPullback.of_bot hbig (pullback.lift_fst _ _ _).symm
        (IsPullback.of_hasPullback q (S.fromSpecResidueField s))) hf
  · intro H
    rw [Flat.iff_flat_stalkMap]
    intro x
    obtain ⟨x', hx'⟩ : x ∈ Set.range ((f ≫ q).fiberι (q (f x))) := by
      rw [Scheme.Hom.range_fiberι]
      rfl
    let fs := pullback.map (f ≫ q) (S.fromSpecResidueField (q (f x))) q
      (S.fromSpecResidueField (q (f x))) f (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hw : fs ≫ q.fiberι (q (f x)) = (f ≫ q).fiberι (q (f x)) ≫ f := pullback.lift_fst _ _ _
    have hy : q.fiberι (q (f x)) (fs x') = f x :=
      (congrArg (fun φ => φ x') hw).trans (congrArg f hx')
    let := (q.stalkMap (f x)).hom.toAlgebra
    let := (f.stalkMap x).hom.toAlgebra
    let := ((f.stalkMap x).hom.comp (q.stalkMap (f x)).hom).toAlgebra
    have : IsScalarTower (S.presheaf.stalk (q (f x))) (Y.presheaf.stalk (f x))
        (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsLocalHom (algebraMap (S.presheaf.stalk (q (f x))) (Y.presheaf.stalk (f x))) :=
      inferInstanceAs (IsLocalHom (q.stalkMap (f x)).hom)
    have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    have hflat : Module.Flat (S.presheaf.stalk (q (f x))) (X.presheaf.stalk x) := by
      have h := Flat.stalkMap (f ≫ q) x
      rw [Scheme.Hom.stalkMap_comp] at h
      exact h
    have hJB : RingHom.ker ((X.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫
        ((f ≫ q).fiberι (q (f x))).stalkMap x').hom =
          Ideal.map (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x))
            (Ideal.map (algebraMap (S.presheaf.stalk (q (f x))) (Y.presheaf.stalk (f x)))
              (maximalIdeal _)) := by
      refine (ker_stalkMap_fiberι_eq (f ≫ q) (q (f x)) x rfl x' hx').trans ?_
      rw [Ideal.map_map]
      change Ideal.map ((f ≫ q).stalkMap x).hom _ =
        Ideal.map ((f.stalkMap x).hom.comp (q.stalkMap (f x)).hom) _
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    have hcomm := stalkMap_square _ _ f _ hw x' x hx' hy
    exact (Module.flat_and_flat_of_flat_of_flat_quotient_maximalIdeal_smul (X.presheaf.stalk x)
      hflat (flat_quotient_smul_of_flat (fs.stalkMap x').hom _ _
        (surjective_stalkMap_fiberι q _ (f x) (fs x') hy)
        (surjective_stalkMap_fiberι (f ≫ q) _ x x' hx')
        (congrArg CommRingCat.Hom.hom hcomm) _
        (ker_stalkMap_fiberι_eq q _ (f x) rfl (fs x') hy) hJB (Flat.stalkMap fs x'))).2

end AlgebraicGeometry
