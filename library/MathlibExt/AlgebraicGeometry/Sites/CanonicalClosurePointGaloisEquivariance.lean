/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.CanonicalClosureGaloisTransport
public import MathlibExt.AlgebraicGeometry.Sites.FieldGeometricStalkGaloisAction

/-!
# The genuine canonical closure point and Galois action

The actual closure-point map commutes with conjugate Galois actions. Its
induced stalk map therefore preserves the original action on every germ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u w
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.DerivedSections

attribute [local instance] fieldCanonicalResidueClosureAlgebra
attribute [local instance] fieldCanonicalResidueClosure_isSepClosure
attribute [local instance] IsSepClosure.sep_closed

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual closure point map intertwines the original Galois action with the real restriction
conjugation. -/
theorem fieldCanonicalClosurePointHom_galois_comm (x : Spec (.of k)) (g : Gal(Ω/k)) :
    let S := fieldCanonicalResidueClosure k x
    let e := fieldCanonicalResidueClosureEquiv k Ω x
    let h := fieldClosureCommonPointIso.{u, w} k S Ω e.toAlgHom
    let r := fieldCanonicalClosureGaloisRestriction k Ω x g
    h.hom ≫ fieldGaloisPointEndomorphism.{u, w} k S r =
      fieldGaloisPointEndomorphism.{u, w} k Ω g ≫ h.hom := by
  intro S e h r
  apply GrothendieckTopology.Point.hom_ext
  apply NatTrans.ext
  funext U
  have hs : fieldGaloisSpec k Ω g ≫ fieldClosureSpec k S Ω e.toAlgHom =
      fieldClosureSpec k S Ω e.toAlgHom ≫ fieldGaloisSpec k S r := by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom r.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (GaloisUnits.FieldMap.restrictHom_comm (fieldCanonicalClosureFieldMap k Ω x) g a).symm
  have ho : fieldGaloisOver k Ω g ≫ fieldClosureOverHom k S Ω e.toAlgHom =
      fieldClosureOverHom k S Ω e.toAlgHom ≫ fieldGaloisOver k S r := by
    apply Over.OverMorphism.ext
    exact hs
  have hy :=
      congrArg (fun f => (coyoneda.map f.op).app ((Scheme.Etale.forget (Spec (.of k))).obj U)) ho
  change uliftFunctor.{w, u}.map ((coyoneda.map (fieldGaloisOver k S r).op).app _) ≫
      uliftFunctor.{w, u}.map ((coyoneda.map (fieldClosureOverHom k S Ω e.toAlgHom).op).app _) =
    uliftFunctor.{w, u}.map ((coyoneda.map (fieldClosureOverHom k S Ω e.toAlgHom).op).app _) ≫
      uliftFunctor.{w, u}.map ((coyoneda.map (fieldGaloisOver k Ω g).op).app _)
  rw [← uliftFunctor.map_comp, ← uliftFunctor.map_comp]
  apply congrArg uliftFunctor.{w, u}.map
  simpa only [op_comp, Functor.map_comp, NatTrans.comp_app] using hy.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual stalk arrow induced by the closure point map preserves the same original Galois
actions. -/
theorem fieldCanonicalClosureStalkHom_galois_comm (x : Spec (.of k)) (g : Gal(Ω/k))
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) :
    let S := fieldCanonicalResidueClosure k x
    let e := fieldCanonicalResidueClosureEquiv k Ω x
    let h := fieldClosureCommonPointIso.{u, w} k S Ω e.toAlgHom
    let r := fieldCanonicalClosureGaloisRestriction k Ω x g
    let t := h.hom.sheafFiber (A := AddCommGrpCat.{max u w})
    (fieldGaloisPointEndomorphism.{u, w} k S r).sheafFiber.app Q ≫ t.app Q =
      t.app Q ≫ (fieldGaloisPointEndomorphism.{u, w} k Ω g).sheafFiber.app Q := by
  intro S e h r t
  have hp := fieldCanonicalClosurePointHom_galois_comm.{u, w} k Ω x g
  have hs := congrArg
    (fun a => a.sheafFiber (A := AddCommGrpCat.{max u w})) hp
  rw [GrothendieckTopology.Point.Hom.sheafFiber_comp,
    GrothendieckTopology.Point.Hom.sheafFiber_comp] at hs
  exact congrArg (fun f => f.app Q) hs

set_option backward.isDefEq.respectTransparency.types false in
/-- The canonical point action is the original standard closure action transported through its
actual spectral identity. -/
def fieldCanonicalPointEndomorphism (x : Spec (.of k))
    (g : Gal(fieldCanonicalResidueClosure k x/k)) :
    smallEtaleGeometricPointCommon.{u, w} (smallEtaleCanonicalGeometricMorphism (Spec (.of k)) x) ⟶
      smallEtaleGeometricPointCommon.{u, w}
          (smallEtaleCanonicalGeometricMorphism (Spec (.of k)) x) :=
  let j := eqToIso (congrArg (fun f => smallEtaleGeometricPointCommon.{u, w} f)
    (fieldCanonicalResidueClosure_algebraMap_spec k x).symm)
  j.hom ≫ fieldGaloisPointEndomorphism.{u, w} k (fieldCanonicalResidueClosure k x) g ≫ j.inv

set_option backward.isDefEq.respectTransparency.types false in
/-- The actual canonical-to-prescribed point iso intertwines the original conjugate Galois
endomorphisms. -/
theorem fieldCanonicalCommonPointIso_galois_comm (x : Spec (.of k)) (g : Gal(Ω/k)) :
    let a := fieldCanonicalCommonPointIso.{u, w} k Ω x
    fieldCanonicalPointEndomorphism.{u, w} k x
        (fieldCanonicalClosureGaloisRestriction k Ω x g) ≫ a.hom =
      a.hom ≫ fieldGaloisPointEndomorphism.{u, w} k Ω g := by
  intro a
  let S := fieldCanonicalResidueClosure k x
  let j := eqToIso (congrArg (fun f => smallEtaleGeometricPointCommon.{u, w} f)
    (fieldCanonicalResidueClosure_algebraMap_spec k x).symm)
  let e := fieldCanonicalResidueClosureEquiv k Ω x
  let h := fieldClosureCommonPointIso.{u, w} k S Ω e.toAlgHom
  let r := fieldCanonicalClosureGaloisRestriction k Ω x g
  let s := fieldGaloisPointEndomorphism.{u, w} k S r
  let t := fieldGaloisPointEndomorphism.{u, w} k Ω g
  have hh : h.hom ≫ s = t ≫ h.hom := fieldCanonicalClosurePointHom_galois_comm.{u, w} k Ω x g
  have hi : s ≫ h.inv = h.inv ≫ t := by
    apply (cancel_epi h.hom).1
    rw [← Category.assoc, hh, Category.assoc, h.hom_inv_id, Category.comp_id,
      ← Category.assoc, h.hom_inv_id, Category.id_comp]
  change (j.hom ≫ s ≫ j.inv) ≫ (j.hom ≫ h.inv) = (j.hom ≫ h.inv) ≫ t
  rw [Category.assoc, Category.assoc, ← Category.assoc j.inv j.hom, j.inv_hom_id,
    Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => j.hom ≫ f) hi).trans (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency.types false in
/-- Its actual prescribed-to-canonical stalk iso intertwines the same original point actions. -/
theorem fieldCanonicalCommonStalkIso_galois_comm (x : Spec (.of k)) (g : Gal(Ω/k))
    (Q : Sheaf (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{max u w}) :
    let a := fieldCanonicalCommonStalkIso.{u, w} k Ω x
    (fieldGaloisPointEndomorphism.{u, w} k Ω g).sheafFiber.app Q ≫ a.hom.app Q =
      a.hom.app Q ≫
        (fieldCanonicalPointEndomorphism.{u, w} k x
          (fieldCanonicalClosureGaloisRestriction k Ω x g)).sheafFiber.app Q := by
  intro a
  have hp := fieldCanonicalCommonPointIso_galois_comm.{u, w} k Ω x g
  have hs := congrArg (fun h => h.sheafFiber (A := AddCommGrpCat.{max u w})) hp
  rw [GrothendieckTopology.Point.Hom.sheafFiber_comp,
    GrothendieckTopology.Point.Hom.sheafFiber_comp] at hs
  exact (congrArg (fun f => f.app Q) hs).symm

end AlgebraicGeometry.Scheme.DerivedSections
