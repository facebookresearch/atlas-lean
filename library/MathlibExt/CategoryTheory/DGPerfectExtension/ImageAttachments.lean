/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.ImageGenerators
public import MathlibExt.CategoryTheory.DGPerfectExtension.FullFaithfulness
public import MathlibExt.CategoryTheory.DGPerfectExtension.AttachmentComparison

/-!
# The image of a finite-cell attachment

If `U` and `V` satisfy `CellImage L`, then attaching them along a closed degree-one map from `V` to
`U` gives a twisted cell that also satisfies `CellImage L`.
-/

public noncomputable section

open CategoryTheory MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
namespace MathlibExt.DGPerfectExtension
universe u
variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}

/-- Transport the twist through the summand isomorphisms and realize the resulting native cell
attachment. -/
theorem attachImage (L : ExtensionModel f R) {U V : TwistedCells C}
    (g : DGHom k 1 V U) (hg : dgDifferential k 1 g = 0) (hu : CellImage L U) (hv : CellImage L V) :
    CellImage L (DGTwistedObject.extension U V g hg) := by
  obtain ⟨lU, P, ⟨a⟩⟩ := hu
  obtain ⟨lV, Q, ⟨b⟩⟩ := hv
  let T := DGTwistedObject.extension U V g hg
  let src := (Attachment.native g hg).map (rawCell C)
  have lT : Liftable (realized T) := fun p hp => src.lifts ((mem_dgCycles k).mp
      (asCycle p).property) (lU p hp) (lV p hp)
  let s := Attachment.extend L (X := bundleCell U lU) (Y := bundleCell V lV)
    (Z := bundleCell T lT) src
  let c := pre b.inv (post s.twist a.hom)
  obtain ⟨w, hw⟩ := (cell_fullyFaithful Q P.obj 1).2 c
  have dw : dgDifferential k 1 w = 0 := by
    apply (cell_fullyFaithful Q P.obj 2).1
    refine ((rawCell D).dgMap_dgDifferential w).trans <| ((congrArg
        (dgDifferential k 1) hw).trans ?_).trans (map_zero _).symm
    change dgDifferential k 1 (pre b.inv (post s.twist a.hom)) = 0
    rw [d_pre b.inv b.closed_inv, d_post s.twist a.hom a.closed_hom, s.dt]
    exact (congrArg (pre b.inv) (zero_dgComp ..)).trans (dgComp_zero ..)
  let Z : FiniteCellDG D := ⟨DGTwistedObject.extension P.obj Q.obj w dw,
      P.property.extension Q.property dw⟩
  let t := (Attachment.native w dw).map (rawCell D)
  refine ⟨lT, Z, ⟨s.compare t a b ?_⟩⟩
  change post s.twist a.hom = pre b.hom ((rawCell D).dgMap 1 w)
  exact (b.cancel (post s.twist a.hom) rfl).symm.trans (congrArg (pre b.hom) hw.symm)

/-- The extension of a native finite cell module is isomorphic to a native finite cell module. -/
theorem image (L : ExtensionModel f R) (P : FiniteCellDG C) : CellImage L P.obj :=
  finiteCellInduction (CellImage L) (fun U _ => emptyImage L U) (fun U _ => singleImage L U)
    (attachImage L) (fun _ _ da db ab ba => transportImage L ⟨rfl, _, _, da, db, ab, ba⟩) P

/-- The module of a one-sided cell is the restriction of its ambient twisted representable. -/
theorem cellModule_eq {E : DGCat k} (P : FiniteCellDG E) : cellModule P = realized P.obj :=
  cellModule_realization P

end MathlibExt.DGPerfectExtension
