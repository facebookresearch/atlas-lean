/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.NerveTests

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.NerveLocalization

-- Source and target share the object universe but have distinct arrow universes.
example {A : Type 2} [Category.{1} A] {D : Type 2} [SmallCategory D] (Q : A ⥤ D) :
    ∃! f : nerve A ⟶ nerve D, generators A ⋙ readNerve f = Q := by
  obtain ⟨q, hq, _⟩ := exists_nerve_test Q
  exact ⟨q, hq, fun f hf => readNerve.injective (generators_injective (hf.trans hq.symm))⟩
