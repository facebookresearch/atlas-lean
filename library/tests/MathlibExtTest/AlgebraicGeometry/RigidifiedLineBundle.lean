/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.RigidifiedLineBundle

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.Rigidification

universe u

variable {X S T : Scheme.{u}} (f : X ⟶ S) (e : S ⟶ X) (he : e ≫ f = 𝟙 S) (t : T ⟶ S)

example : sectionAt f e he t ≫ pullback.fst f t = t ≫ e := by simp [sectionAt]

example : sectionAt f e he t ≫ pullback.snd f t = 𝟙 T := by simp [sectionAt]

-- The identity section gives a concrete rigidification of the structure sheaf after base change.
noncomputable example : RigidifiedLineBundle (𝟙 S) (𝟙 S) (Category.id_comp _) t where
  line := ⟨_, isLineBundle_structureModule _⟩
  rigidification := (pullbackStructureModuleIso (sectionAt (𝟙 S) (𝟙 S) (Category.id_comp _) t)).symm

-- The identity on any bundle preserves its chosen trivialization.
noncomputable example (L : RigidifiedLineBundle f e he t) : RigidifiedLineBundle.Iso L L where
  iso := CategoryTheory.Iso.refl _
  comm := by
    apply CategoryTheory.Iso.ext
    change L.rigidification.hom ≫ (Scheme.Modules.pullback (sectionAt f e he t)).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _

-- The triangle on the underlying morphisms, in the direction from the first choice to the second.
example {L M : RigidifiedLineBundle f e he t} (u : RigidifiedLineBundle.Iso L M) :
    L.rigidification.hom ≫ (Scheme.Modules.pullback (sectionAt f e he t)).map u.iso.hom =
      M.rigidification.hom :=
  congrArg CategoryTheory.Iso.hom u.comm
