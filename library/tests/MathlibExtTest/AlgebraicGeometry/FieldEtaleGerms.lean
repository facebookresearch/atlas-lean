/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldEtaleGerms

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

variable {X : Scheme.{0}} {U : X.Etale} (F : Coefficients X)

example [IsEmpty U.left] : Subsingleton (F.obj.obj (op U)) :=
  ⟨fun _ _ => etaleSectionExt F fun x => isEmptyElim x⟩

example (a : F.obj.obj (op U)) :
    ∃! b : F.obj.obj (op U), F.obj.map (𝟙 U).op b = a := by
  have h := glueEtaleSections F (V := fun _ : Unit => U) (fun _ => 𝟙 _)
    (fun x => ⟨(), x, rfl⟩) (fun _ => a) (by simp)
  obtain ⟨b, hb, hu⟩ := h
  exact ⟨b, hb (), fun c hc => hu c fun _ => hc⟩
