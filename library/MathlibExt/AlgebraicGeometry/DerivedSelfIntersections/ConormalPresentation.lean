/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.TensorResolution
public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ConormalMap
public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.StalkGenerators
public import MathlibExt.AlgebraicGeometry.Modules.FreeStalk

/-!
# Tensor presentations from conormal extensions

On the first neighborhood, a locally free extension of the conormal
sheaf yields the linear form for a tensor presentation. For a smooth
closed subscheme in a smooth scheme over a field of characteristic
zero, at each point the coefficients on a finite basis lift to
weakly regular generators of the ideal in the ambient stalk.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory Limits _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {k : Type u} [Field k] [CharZero k] {X S Y : Scheme.{u}}
  (r : X ⟶ S) (j : S ⟶ Y) [IsClosedImmersion r] [IsClosedImmersion j]
  (hs : ∀ x : X, RingHom.ker (j.stalkMap (r x)).hom =
    RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2)

include hs in
/-- Suppose two successive closed immersions satisfy the first
neighborhood kernel condition and the first is onto. A locally
free module on the middle scheme restricting to the conormal sheaf
of the composite gives a tensor presentation of the first immersion.
Use `exists_conormal_map` and `idealStalkEquiv_apply`. -/
theorem exists_tensorPresentation (hr : Function.Surjective r) (L : S.Modules)
    (hf : SheafOfModules.IsLocallyFree (R := S.ringCatSheaf) L)
    (u : (Scheme.Modules.pullback r).obj L ≅ conormalModule (r ≫ j)) :
    ∃ l : L ⟶ SheafOfModules.unit S.ringCatSheaf, TensorPresentation r l := by
  obtain ⟨g, hg⟩ := exists_conormal_map r j hs hr L u
  let a : idealModule r ⟶ (SheafOfModules.unit S.ringCatSheaf : S.Modules) :=
    kernel.ι (SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom)
  let l := g ≫ a
  have he (x : X) (m : (stalk (r x)).obj L) : stalkForm (r x) l m =
      (idealStalkEquiv r x ((stalk (r x)).map g m) : S.presheaf.stalk (r x)) := by
    apply (unitStalkEquiv (r x)).symm_apply_eq.mpr
    rw [idealStalkEquiv_apply]
    exact ConcreteCategory.congr_hom ((stalk (r x)).map_comp g a) m
  refine ⟨l, hr, fun x => free_stalk L (r x) hf, ?_, ?_⟩
  · intro x
    ext z
    constructor
    · rintro ⟨m, rfl⟩
      rw [he]
      exact Subtype.property _
    · intro hz
      obtain ⟨m, hm⟩ := ((idealStalkEquiv r x).surjective.comp (hg x).1) ⟨z, hz⟩
      exact ⟨m, (he x m).trans (congrArg Subtype.val hm)⟩
  · intro x
    rw [← (hg x).2]
    ext m
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker]
    exact ⟨fun e => (idealStalkEquiv r x).injective (by rw [map_zero]; exact Subtype.ext e),
      fun e => by change _ = 0 at e; erw [e, map_zero]; rfl⟩

namespace TensorPresentation

variable {r} {L : S.Modules} {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}
  (h : TensorPresentation r l) (p : Y ⟶ Spec (.of k))

include h in
/-- At a point of a smooth closed subscheme in a smooth scheme
over a characteristic-zero field, assume the first-neighborhood
kernel condition at that point and a tensor presentation of the
reduction. The coefficients of the form on any finite stalk basis
lift to weakly regular generators of the ambient ideal. -/
theorem lifts [Smooth p] [Smooth ((r ≫ j) ≫ p)] (x : X)
    (hx : RingHom.ker (j.stalkMap (r x)).hom = RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2)
    {ι : Type u} [Finite ι] (b : Module.Basis ι (S.presheaf.stalk (r x)) ((stalk (r x)).obj L)) :
    ∃ v : ι → Y.presheaf.stalk (j (r x)), (∀ i, j.stalkMap (r x) (v i) = stalkForm (r x) l (b i)) ∧
      Ideal.span (Set.range v) = RingHom.ker ((r ≫ j).stalkMap x).hom ∧
      ∀ {n : ℕ} (e : Fin n → ι), Function.Injective e →
        RingTheory.Sequence.IsWeaklyRegular (Y.presheaf.stalk (j (r x)))
          (List.ofFn fun t => v (e t)) := by
  let a := stalkForm (r x) l
  let g := a.codRestrict (RingHom.ker (r.stalkMap x).hom)
    (fun m => (h.image x).le (LinearMap.mem_range_self a m))
  refine exists_stalk_generators p r j x hx g b ?_ ?_
  · intro z
    obtain ⟨m, hm⟩ := (h.image x).ge z.property
    exact ⟨m, Subtype.ext hm⟩
  · rw [← h.ker x]
    intro m hm
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hm)

include p in
/-- Every factorial is a unit in any local ring of a scheme over
a characteristic-zero field, by applying the map from the field
to the stalk. -/
theorem factorial_unit (s : Y) (n : ℕ) : IsUnit (n.factorial : Y.presheaf.stalk s) := by
  have e : Nonempty (CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk (p s)) := by
    have he : p s = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [he]
    exact ⟨(stalkClosedPointIso (.of k)).symm⟩
  obtain ⟨a⟩ := e
  let f : k →+* Y.presheaf.stalk s := (p.stalkMap s).hom.comp a.hom.hom
  rw [← map_natCast f]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).map f

end TensorPresentation

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
