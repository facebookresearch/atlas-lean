/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FamilyHomologyIndexRetractCoverage

/-!
# Actual coefficient retracts retain native family homology

For additive coefficient functors E,H:D→A with i:E→H,r:H→E and
 i;r=id_E, native mapped-complex natural transformations form a retract
on every original complex. Applying the native homology functor retains
its split identity, so nonzero E-homology maps cannot be lost through
this coefficient comparison. Index retract coverage still detects the
actual mapped family components; no coefficient exactness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace HomologicalComplex

universe uD vD uA vA uI

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  {ι : Type uI} (c : ComplexShape ι)
  (E H : D ⥤ A) [E.Additive] [H.Additive]
  (i : E ⟶ H) (r : H ⟶ E) (hir : i ≫ r = 𝟙 E)
  (K : HomologicalComplex D c) (n : ι)

include hir

/-- **A structural coefficient retract gives an actual retract on every mapped-complex homology.**
For E,H,i,r,hir,K,n as above, native mapHomologicalComplex sends the
coefficient maps to chain maps E(K)→H(K)→E(K). Their composite is the
identity by the original coefficient retract. Native homologyFunctor
therefore sends their degree-n homology maps to a split identity, without
preservation of kernels, cokernels or homology by E or H.

Source: derived here.
-/
theorem coefficientRetract_homology_split_identity :
    homologyMap ((NatTrans.mapHomologicalComplex i c).app K) n ≫
        homologyMap ((NatTrans.mapHomologicalComplex r c).app K) n =
      𝟙 (((E.mapHomologicalComplex c).obj K).homology n) := by
  rw [← homologyMap_comp]
  have hc : (NatTrans.mapHomologicalComplex i c).app K ≫
      (NatTrans.mapHomologicalComplex r c).app K =
        𝟙 ((E.mapHomologicalComplex c).obj K) := by
    apply hom_ext
    intro j
    have hj := congrArg (fun a => a.app (K.X j)) hir
    simpa only [comp_f, NatTrans.comp_app, NatTrans.id_app, id_f] using hj
  rw [hc, homologyMap_id]

/-- **The forward coefficient-retract homology map is monic on each original mapped complex.**
For the structural coefficient retract and original K,n, the return
homology map is a left inverse of the forward map. Native Mono is earned
by postcomposition with that return map and the preceding split identity.
No global faithfulness or coefficient exactness premise is required.

Source: derived here.
-/
theorem coefficientRetract_homology_forward_mono :
    Mono (homologyMap ((NatTrans.mapHomologicalComplex i c).app K) n) where
  right_cancellation {Z} a b h := by
    have hh := congrArg (fun q => q ≫
      homologyMap ((NatTrans.mapHomologicalComplex r c).app K) n) h
    simpa only [Category.assoc,
      coefficientRetract_homology_split_identity c E H i r hir K n, Category.comp_id] using hh

end HomologicalComplex
