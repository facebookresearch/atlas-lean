/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.Bounds

/-!
# Tests: the locality reduction
-/

@[expose] public section

set_option autoImplicit false

namespace CslibTest.Complexity.Classes.QMA.LocalityReductionTests

open Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.LocalityReduction

/-- The string $X_0 Z_1$ has bit-flip vector $(1, 0)$ and phase-flip vector $(0, 1)$. -/
example : xVec 2 [(0, .X), (1, .Z)] = ![1, 0] ∧ zVec 2 [(0, .X), (1, .Z)] = ![0, 1] := by
  decide

/-- A string on one qubit $q \ne 0$ is emitted on the pair $(0, q)$; a string on qubit $0$ on
$(0, 1)$; a string on two qubits on the sorted pair. -/
example : emitSites [(3, .X)] = (0, 3) ∧ emitSites [(0, .Y)] = (0, 1) ∧
    emitSites [(4, .Z), (2, .Y)] = (2, 4) := by
  decide

/-- One subdivision round replaces a string of weight $4$ by four terms of weights
$0, 1, 3, 3$, with mediator qubit $4$. -/
example : (subdivide 4 1 [(1, [(0, .X), (1, .X), (2, .X), (3, .X)])]).map (·.2.length) =
    [0, 1, 3, 3] := by
  decide

/-- The light terms pass through a subdivision round unchanged. -/
example : subdivide 2 1 [(1 / 2, [(0, .Z), (1, .Z)])] = [(1 / 2, [(0, .Z), (1, .Z)])] := by
  simp [subdivide, heavyPart, lightPart, IsHeavy]

/-- The identity string emits no term; every other string emits one. -/
example : (emit [(3, []), (1, [(0, .X)]), (-1, [(0, .Z), (1, .Z)])]).length = 2 := by
  decide

/-- The emission scale is $8 \sum_k |c_k| + 1$ and the shift
$\sum_{P_k \ne 1} |c_k| - \sum_{P_k = 1} c_k$. -/
example : emitScale [(3, []), (1, [(0, .X)]), (-1, [(0, .Z), (1, .Z)])] = 41 ∧
    emitShift [(3, []), (1, [(0, .X)]), (-1, [(0, .Z), (1, .Z)])] = -1 := by
  constructor <;> norm_num [emitScale, emitShift, normBound]

/-- Every term emitted for $\frac12 X_0 Z_1$ on two qubits is valid. -/
example : ∀ term ∈ emit [(1 / 2, [(0, .X), (1, .Z)])], localTermValid 2 term := by
  refine localTermValid_emit le_rfl ?_ ?_
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨by decide, by simp⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp

/-- The three-body reduction of a single cubic term $Z_0 Z_1 Z_2$ uses three mediator qubits. -/
example : (threeBodyStep 3 1 [(1, [(0, .Z), (1, .Z), (2, .Z)])]).1 = 6 := by
  decide

/-- The end-to-end statement applied to $X_0 X_1 X_2 X_3 X_4$ on five qubits: the emitted terms
are valid and the ground energy is reproduced up to $\varepsilon / \sigma$. -/
example {ε : ℚ} (hε : 0 < ε) :
    (∀ term ∈ (reduce 5 ε [(1, [(0, .X), (1, .X), (2, .X), (3, .X), (4, .X)])]).2.1,
      localTermValid (reduce 5 ε [(1, [(0, .X), (1, .X), (2, .X), (3, .X), (4, .X)])]).1 term) :=
  (reduce_spec (by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨by decide, by simp⟩) (by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    simp) hε).1

end CslibTest.Complexity.Classes.QMA.LocalityReductionTests
