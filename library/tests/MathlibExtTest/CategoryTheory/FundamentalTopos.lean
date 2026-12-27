/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.FundamentalTopos
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Topos.Sheaf

open CategoryTheory CategoryTheory.Limits
open MathlibExt.CategoryTheory.FundamentalToposWanted.ToposTheory

private theorem pairPresheaf_isTopos : IsTopos ((Discrete Bool)ᵒᵖ ⥤ Type) := by
  exact ⟨inferInstance, inferInstance, ⟨inferInstance⟩, inferInstance⟩

private def booleanBase : (Discrete Bool)ᵒᵖ ⥤ Type :=
  (Functor.const _).obj Bool

example : HasPullbacks (Over booleanBase) := by
  let : HasFiniteLimits (Over booleanBase) :=
    (fundamental_topos_theory pairPresheaf_isTopos booleanBase).1
  infer_instance

example : IsRegularMonoCategory (Over booleanBase) := by
  obtain ⟨_, _, _, hclassifier⟩ :=
    fundamental_topos_theory pairPresheaf_isTopos booleanBase
  let : HasSubobjectClassifier (Over booleanBase) := hclassifier
  infer_instance

example : ∃ cm : CartesianMonoidalCategory (Over booleanBase),
    letI : MonoidalCategory (Over booleanBase) := cm.toMonoidalCategory
    ∀ A : Over booleanBase, (MonoidalCategory.tensorLeft A).IsLeftAdjoint := by
  obtain ⟨_, cm, hclosed, _⟩ :=
    fundamental_topos_theory pairPresheaf_isTopos booleanBase
  refine ⟨cm, ?_⟩
  let : MonoidalClosed (Over booleanBase) := hclosed.some
  intro A
  infer_instance

example (Y : Over booleanBase) : IsTopos (Over Y) :=
  fundamental_topos_theory
    (fundamental_topos_theory pairPresheaf_isTopos booleanBase) Y
