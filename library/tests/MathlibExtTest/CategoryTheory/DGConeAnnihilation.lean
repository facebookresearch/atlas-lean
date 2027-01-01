/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGConeAnnihilation
import MathlibExt.CategoryTheory.DGSplitCell

/-! # Sums of shifts, split cells and scalars annihilating mapping cones -/

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGShiftedSum MathlibExt.CategoryTheory.DGSplitCell
open MathlibExt.CategoryTheory.DGConeAnnihilation
open MathlibExt.DGPerfectExtension DGHomotopyCategory

universe u

variable {k : Type u} [CommRing k]

-- An empty sum of shifts is a zero object: its identity vanishes.
example {C : Type u} [DGCategory k C] {D W : C} (s : Fin 0 → ℤ) (t : ShiftedSum k s D W) :
    dgId k W = 0 := by
  simpa using t.sum_pr_inc.symm

-- The zero scalar satisfies the condition at every map.
example {A B : Cochains k} (f : A ⟶ B) : KillsCone f 0 :=
  (killsCone_iff f 0).mpr fun _ _ => zero_smul _ _

-- The scalar one satisfies it at the identity, and scalars multiply along composites.
example {A B : Cochains k} (f : A ⟶ B) (a : k) (h : KillsCone f a) : KillsCone (𝟙 A ≫ f) a := by
  simpa using (killsCone_one_of_quasiIso (𝟙 A)).comp h

-- Conversely the condition annihilates the cohomology of the mapping cone in every degree.
example {A B : Cochains k} (f : A ⟶ B) (a : k) (h : KillsCone f a) (n : ℤ)
    (z : (CochainComplex.mappingCone f).homology n) : a • z = 0 :=
  (killsCone_iff f a).mp h n z

-- An untwisted cell with shifts of opposite signs is a sum of shifts of the representable module.
example {D : DGCat k} (x : D) :
    Nonempty (ShiftedSum k ![(2 : ℤ), -3] (generator x).obj (cellModule (C := D)
      ⟨DGTwistedObject.ofObj k (shiftedCopies (k := k) x ![(2 : ℤ), -3]),
        DGTwistedObject.isOneSided_ofObj _⟩)) :=
  nonempty_shiftedSum_cellModule D x _

-- With no maps outside degree zero and inner inverses in degree zero, twisted cells split.
example {D : DGCat k} (H : IsDiscreteRegular k D) (T : FiniteCellDG D) :
    Nonempty (Retract (of k T.obj) (of k (DGTwistedObject.ofObj k T.obj.obj))) :=
  nonempty_retract_ofObj H T.obj
