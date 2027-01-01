/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.PredicateTransformer
import Mathlib.Data.Set.Insert

namespace Cslib.Languages.PredicateTransformer.Tests

private def skip : PredicateTransformer Bool := OrderHom.id
private def always : PredicateTransformer Bool := OrderHom.const _ Set.univ
private def never : PredicateTransformer Bool := OrderHom.const _ ∅

-- Test pointwise inclusion and the direction of refinement.
example : skip ≤ always := OrderHom.le_def.mpr fun _ => Set.subset_univ _

example : ¬ always ≤ skip := by
  intro h
  have hp : Triple {true} always ∅ := Set.subset_univ _
  exact ((le_iff_triple _ _).mp h _ _ hp) (Set.mem_singleton true)

example : Triple {false} (always.comp never) ∅ :=
  (triple_comp_iff _ _ _ _).mpr ⟨∅, Set.subset_univ _, Set.Subset.rfl⟩

example : ¬ Triple {false} (never.comp always) ∅ :=
  fun h => h (Set.mem_singleton false)

example : Strict skip := (strict_iff_exists_botHom _).mpr ⟨⟨skip, rfl⟩, rfl⟩

example : Miraculous always := by
  intro h
  have e : ({true} : Set Bool) = ∅ := (strict_iff_triple_empty _).mp h _ (Set.subset_univ _)
  exact (Set.singleton_nonempty true).ne_empty e

example : ¬ ∃ S : PredicateTransformer Empty, Miraculous S := by
  intro h
  exact (exists_miraculous_iff.mp h).elim Empty.elim

example : Triple {s : IMP.State | s 0 = 3} (ofIMP .skip) {s | s 0 = 3} :=
  (triple_ofIMP_iff _ _ _).mpr (IMP.TValid.skip _)

end Cslib.Languages.PredicateTransformer.Tests
