/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange

/-!
# Tests for fusions, fissions and block-interchanges of circular genomes

Genes are numbered from `0`, and a chromosome `(a₁ a₂ ⋯ aₖ)` is `List.formPerm [a₁, a₂, …, aₖ]`.
The last examples are those of C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, BMC
Bioinformatics 7 (2006), 295, section "Algorithm", with every gene lowered by one.
-/

open Equiv Equiv.Perm MetaMathlibExt
open Domains.Biology.ComputationalBiology.FusionFissionBlockInterchange

namespace FusionFissionBlockInterchangeTest

-- The chromosomes `(0 1)` and `(2 3)`, fused along `1` and `2`, give `(0 2 3 1)`.
example : IsEvent .fusion (List.formPerm [(0 : Fin 4), 1] * List.formPerm [2, 3])
    (List.formPerm [0, 2, 3, 1]) :=
  ⟨1, 2, by decide, by decide⟩

-- The fission back, and the numbers of chromosomes.
example : IsEvent .fission (List.formPerm [(0 : Fin 4), 2, 3, 1])
    (List.formPerm [0, 1] * List.formPerm [2, 3]) :=
  ⟨1, 2, by decide, by decide, by decide⟩

example : cycleQuotientCount (swap (1 : Fin 4) 2 * (List.formPerm [0, 1] * List.formPerm [2, 3])) +
    1 = cycleQuotientCount (List.formPerm [(0 : Fin 4), 1] * List.formPerm [2, 3]) :=
  cycleQuotientCount_swap_mul_of_not_sameCycle (by decide)

-- Swapping the blocks `1` and `3 4` of the chromosome `(0 1 2 3 4)` gives `(0 3 4 2 1)`: the split
-- `swap 0 2` into `(0 1)` and `(2 3 4)`, then the join `swap 1 3`.
example : IsEvent .blockInterchange (List.formPerm [(0 : Fin 5), 1, 2, 3, 4])
    (List.formPerm [0, 3, 4, 2, 1]) :=
  ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- A degenerate block-interchange, a split and the join that undoes it, changes nothing.
example : IsEvent .blockInterchange (List.formPerm [(0 : Fin 5), 1, 2, 3, 4])
    (List.formPerm [0, 1, 2, 3, 4]) :=
  ⟨0, 2, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! The source's example: `α = (1 2 10)(11 8 9 3 6)(7 4 5 12)` and
`I = (1 2 3)(4 5)(6 7 8)(9 10 11 12)`, with every gene lowered by one. -/

def srcα : Perm (Fin 12) :=
  List.formPerm [0, 1, 9] * List.formPerm [10, 7, 8, 2, 5] * List.formPerm [6, 3, 4, 11]

def srcI : Perm (Fin 12) :=
  List.formPerm [0, 1, 2] * List.formPerm [3, 4] * List.formPerm [5, 6, 7] *
    List.formPerm [8, 9, 10, 11]

-- The source's optimal scenario: the fusions `(3 10)` and `(4 8)`, the block-interchange
-- `(11 7)` then `(11 1)`, and the fissions `(1 9)`, `(1 6)` and `(12 4)`, in its numbering.
def srcSteps : List (EventKind × Perm (Fin 12)) :=
  [(.fusion, swap 2 9 * srcα),
    (.fusion, swap 3 7 * (swap 2 9 * srcα)),
    (.blockInterchange, swap 10 0 * swap 10 6 * (swap 3 7 * (swap 2 9 * srcα))),
    (.fission, swap 0 8 * (swap 10 0 * swap 10 6 * (swap 3 7 * (swap 2 9 * srcα)))),
    (.fission, swap 0 5 * (swap 0 8 * (swap 10 0 * swap 10 6 * (swap 3 7 * (swap 2 9 * srcα))))),
    (.fission, srcI)]

theorem isScenario_srcSteps : IsScenario srcα srcSteps srcI := by
  refine .cons ⟨2, 9, by decide, rfl⟩ (.cons ⟨3, 7, by decide, rfl⟩ (.cons
    ⟨10, 6, 10, 0, by decide, by decide, by decide, by decide, by decide, rfl⟩ (.cons
    ⟨0, 8, by decide, by decide, rfl⟩ (.cons ⟨0, 5, by decide, by decide, rfl⟩ (.cons
    ⟨11, 3, by decide, by decide, by decide⟩ (.nil _))))))

example : distance srcα srcI ≤ 6 := Nat.sInf_le ⟨_, isScenario_srcSteps, rfl⟩

-- The algorithm finds two fusions, one block-interchange and three fissions, so the distance is
-- `6`, as in the source, where `n = 12`, `f(I α⁻¹) = 5`, `χ(α) = 3`, `χ(I) = 4` and `ω = 1`.
theorem kinds_canonicalScenario_src :
    (canonicalScenario (List.finRange 12) srcα srcI).map Prod.fst =
      [.fusion, .fusion, .blockInterchange, .fission, .fission, .fission] := by
  decide +kernel

example : distance srcα srcI = 6 := by
  rw [← length_canonicalScenario (genes := List.finRange 12) (by simp) srcα srcI,
    ← List.length_map (f := Prod.fst), kinds_canonicalScenario_src]
  rfl

end FusionFissionBlockInterchangeTest
