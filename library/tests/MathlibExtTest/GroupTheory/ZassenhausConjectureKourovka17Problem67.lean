/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.ZassenhausConjectureKourovka17Problem67
import MathlibExt.GroupTheory.ZassenhausConjecture.EndpointExpansion

/-!
# The refutation and its concrete conjugacy obstruction

The group itself has an element of order $133$. It is the diagonal class sum, not an absent
order, that separates the specified torsion element from signed basis vectors.
-/

open MonoidAlgebra MathlibExt.GroupTheory.ZassenhausConjecture
open MathlibExt.GroupTheory.ZassenhausConjectureKourovka17Problem67Wanted

example : (∃ g : ExampleGroup, orderOf g = 7 * 19) ∧ ¬ zassenhausConjecture :=
  ⟨⟨diagonal, orderOf_diagonal⟩, zassenhausConjecture_refuted⟩

example : blockTranslation firstOffset ^ 133 = 1 ∧
    (mapDomain ConjClasses.mk (blockTranslation firstOffset)).coeff (ConjClasses.mk diagonal) = 2 :=
  ⟨endpoint_actions.1, first_endpoint_classSum⟩
