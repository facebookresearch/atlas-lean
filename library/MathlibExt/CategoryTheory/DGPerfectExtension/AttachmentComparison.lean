/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.AttachmentLifts

/-!
# Comparing twisted extensions via their summands

Isomorphisms on the two summands give a closed block isomorphism on the extensions when
they intertwine the degree-one attaching maps.
-/

public noncomputable section

open CategoryTheory MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
namespace MathlibExt.DGPerfectExtension.Attachment
universe u v
variable {k : Type u} [CommRing k] {E : Type v} [DGCategory k E]
variable {A B X A' B' Y : E} (s : Attachment (k := k) A B X) (t : Attachment (k := k) A' B' Y)
variable (a : GrIso (k := k) A A' 0 0) (b : GrIso (k := k) B B' 0 0)

private abbrev compMap := s.assemble (pre a.hom t.i) (pre b.hom t.j)

private theorem comp_inv_aux {U V : E} (e : GrIso (k := k) U V 0 0) (u : DGHom k 0 U X) (v :
    DGHom k 0 V Y)
    (d : DGHom k 0 Y X) (hd : pre v d = pre e.inv u) : pre (pre e.hom v) d = u := by
  rw [← source_comp, hd]
  exact e.cancel u rfl

private theorem comp_inv : pre (s.compMap t a b) (t.compMap s a.symm b.symm) = dgId k X := by
  let d := t.compMap s a.symm b.symm
  apply s.ext
  · rw [source_comp, show pre s.i (s.compMap t a b) = pre a.hom t.i from s.left ..]
    exact (comp_inv_aux a s.i t.i d (t.left ..)).trans (dgComp_dgId k s.i).symm
  · rw [source_comp, show pre s.j (s.compMap t a b) = pre b.hom t.j from s.right ..]
    exact (comp_inv_aux b s.j t.j d (t.right ..)).trans (dgComp_dgId k s.j).symm

private theorem comp_closed (sq : post s.twist a.hom = pre b.hom t.twist) : dgDifferential k 0
    (s.compMap t a b) = 0 := by
  let z := s.compMap t a b
  apply s.ext
  · rw [← d_pre s.i s.di, show pre s.i z = pre a.hom t.i from s.left ..,
      d_pre a.hom a.closed_hom, t.di]
    exact (dgComp_zero ..).trans (dgComp_zero ..).symm
  · have hc : post (dgDifferential k 0 s.j) z = pre b.hom (post t.twist t.i) := by
      rw [s.dj]
      calc
        post (post s.twist s.i) z = post s.twist (pre s.i z) :=
          dgComp_assoc k _ _ _ (add_zero 1) rfl rfl
        _ = post s.twist (pre a.hom t.i) := congrArg (post s.twist) (s.left ..)
        _ = post (post s.twist a.hom) t.i := (dgComp_assoc k _ _ _ (add_zero 1) rfl rfl).symm
        _ = post (pre b.hom t.twist) t.i := congrArg (post · t.i) sq
        _ = _ := pre_post _ _ _
    have hz := congrArg (dgDifferential k 0) (s.right (pre a.hom t.i) (pre b.hom t.j))
    change dgDifferential k 0 (pre s.j z) = dgDifferential k 0 (pre b.hom t.j) at hz
    rw [d_pre b.hom b.closed_hom, t.dj, pre, dgDifferential_dgComp, Int.negOnePow_zero,
        one_smul] at hz
    have key : post (dgDifferential k 0 s.j) z + pre s.j (dgDifferential k 0 z) = post
        (dgDifferential k 0 s.j) z := hz.trans hc.symm
    exact (add_eq_left.mp key).trans (dgComp_zero ..).symm

/-- The closed block isomorphism induced by isomorphisms intertwining the twists. -/
def compare (sq : post s.twist a.hom = pre b.hom t.twist) : GrIso (k := k) X Y 0 0 :=
  let f := s.compMap t a b
  let g := t.compMap s a.symm b.symm
  let h := s.comp_closed t a b sq
  let hfg := s.comp_inv t a b
  let hgf := t.comp_inv s a.symm b.symm
  ⟨rfl, f, g, h, dgDifferential_eq_zero_of_dgComp_eq_dgId k h rfl hfg hgf, hfg, hgf⟩

end MathlibExt.DGPerfectExtension.Attachment
