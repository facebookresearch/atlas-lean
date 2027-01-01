/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.InfiniteAlternatingGroup
public import MathlibExt.GroupTheory.AmenableGroup
import MathlibExt.GroupTheory.JuschenkoMonod.AffineFolner
import MathlibExt.GroupTheory.JuschenkoMonod.CosetLift
import MathlibExt.GroupTheory.JuschenkoMonod.CutStabilizers

/-! # Følner amenability of the Thue–Morse alternating group

Represent the group on a shift orbit and use its induced action on finite modifications of
the half-line. Finite Følner families for this action lift to the group because their point
stabilizers are locally finite.
-/

namespace MathlibExt.GroupTheory.JuschenkoMonod

/-- The alternating group of the two-sided Thue–Morse subshift satisfies the discrete
left Følner condition. -/
public theorem thueMorseAlternatingGroup_amenable : IsAmenable ThueMorseAlternatingGroup := by
  classical
  obtain ⟨x,hx⟩ := thueMorseSubshift_nonempty
  let p : thueMorseSubshift.carrier := ⟨x,hx⟩
  let T := restrictedShift thueMorseSubshift 1
  let ι := (alternatingFullGroup T).subtype
  let π := (orbitHom T p (thueMorseOrbit_injective p)).comp ι
  apply isAmenable_of_action (halfLineAction.comp π)
  · intro E L fix
    let S := L.image ι
    have finiteH : Finite (Subgroup.closure (S : Set (fullGroup T))) := by
      apply finite_closure_halfLine_stabilizer p E S
      intro g hg j
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      exact halfLineAction_mem_iff_of_fixed (π f) (fix f hf) (z := j)
    let H := Subgroup.closure (S : Set (fullGroup T))
    let K := Subgroup.closure (L : Set ThueMorseAlternatingGroup)
    have incl : K ≤ H.comap ι := (Subgroup.closure_le _).mpr (fun f hf =>
      Subgroup.subset_closure (Finset.mem_image_of_mem ι hf))
    exact Finite.of_injective (fun f : K => (⟨ι f.val, incl f.property⟩ : H))
      (fun a b h => by
        have he : ι a.val = ι b.val := congrArg (fun u : H => u.val) h
        exact Subtype.ext (Subtype.ext he))
  · intro K d hd
    obtain ⟨A, _, hA⟩ := halfLineAction_folner π K d hd
    exact ⟨A, hA⟩

end MathlibExt.GroupTheory.JuschenkoMonod
