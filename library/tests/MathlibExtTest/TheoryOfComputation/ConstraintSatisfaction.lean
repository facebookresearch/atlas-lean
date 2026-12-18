/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

/-!
# Tests for finite relational templates and CSP(A)

The edge template `graphTemplate 2 [(0, 1)]` lists its edge in both orientations and is a
well-formed template; a single edge maps to it by the identity; an empty-domain triple is not
well formed; and a structure over another signature has no homomorphism to it.
-/

namespace MathlibExtTest.TheoryOfComputation.ConstraintSatisfaction

open MetaMathlibExt.Complexity.CSP

-- `graphTemplate` lists every edge in both orientations.
example : graphTemplate 2 [(0, 1)] = ([2], 2, [[[0, 1], [1, 0]]]) := rfl

-- The edge template is a well-formed template.
example : TemplateWellFormed (graphTemplate 2 [(0, 1)]) := by
  unfold TemplateWellFormed StructWellFormed SigWellFormed graphTemplate
  decide

-- An empty-domain triple is not a well-formed structure.
example : ¬ StructWellFormed ([2], 0, [[]]) := by
  unfold StructWellFormed SigWellFormed
  decide

-- The identity maps a single edge homomorphically to the edge template.
example : HomExists ([2], 2, [[[0, 1]]]) (graphTemplate 2 [(0, 1)]) := by
  unfold HomExists
  exact ⟨id, by unfold IsHom graphTemplate; decide⟩

-- A homomorphism needs equal signatures.
example (f : ℕ → ℕ) : ¬ IsHom ([1], 1, [[]]) (graphTemplate 2 [(0, 1)]) f := by
  unfold IsHom
  intro h
  exact absurd h.2.1 (by decide)

end MathlibExtTest.TheoryOfComputation.ConstraintSatisfaction
