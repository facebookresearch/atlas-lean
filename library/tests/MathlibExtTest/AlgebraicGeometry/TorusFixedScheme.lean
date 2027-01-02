/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.TorusFixedScheme
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Tests for the fixed subscheme

Check the factorization criterion on arbitrary test schemes and recover the entire
scheme, not just its reduction, for a trivial action.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open MathlibExt.AlgebraicGeometry IntegralChowChernModels AlgebraicWeightBundleModels
open TorusFixedSchemeModels WantedExt.AlgebraicGeometry.VirtualLocalizationSources

variable (X : SchemeData)

example [ModObj Gm X.scheme] {T : Over base} (x : T ⟶ X.scheme) :
    (Gm ◁ x) ≫ γ[Gm,X.scheme] = snd Gm T ≫ x ↔
      ∃! f : T ⟶ (actual_fixed_scheme X).scheme, f ≫ (actual_fixed_scheme X).inclusion = x := by
  refine ⟨(actual_fixed_scheme X).universal T x, ?_⟩
  rintro ⟨f, rfl, -⟩
  exact fixedReindex Gm X.scheme f _ (actual_fixed_scheme X).fixed

local instance instTrivialAction : ModObj Gm X.scheme := ModObj.trivialAction Gm X.scheme

example : IsIso (actual_fixed_scheme X).inclusion := by
  let F := actual_fixed_scheme X
  have h : FixedPoint Gm X.scheme (𝟙 _) := by
    exact whiskerLeft_snd Gm (𝟙 X.scheme)
  obtain ⟨r, hr, -⟩ := F.universal X.scheme (𝟙 _) h
  refine ⟨r, ?_, hr⟩
  obtain ⟨s, -, hs⟩ := F.universal F.scheme F.inclusion F.fixed
  have he : (F.inclusion ≫ r) ≫ F.inclusion = F.inclusion := by
    rw [Category.assoc, hr, Category.comp_id]
  exact (hs _ he).trans (hs (𝟙 _) (Category.id_comp _)).symm
