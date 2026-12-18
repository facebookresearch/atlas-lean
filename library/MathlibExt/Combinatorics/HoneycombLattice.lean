/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The lattice definitions and lemmas below were moved from
`WantedExt/Combinatorics/HoneycombConnectiveConstantWanted.lean` (ATLAS,
`86da4d7fd060d61ab1308154f407cc08da3de7a4`, lines 60–114). They originate in
`LeanEval.Combinatorics.HoneycombConnectiveConstant` (`leanprover/lean-eval`,
`38361be884302c7edce1908c4aef8296eb2cb27e`, Apache License, Version 2.0,
https://www.apache.org/licenses/LICENSE-2.0). The corresponding problem manifest
credits Kim Morrison as submitter. The declarations keep their original names and
bodies; the imports are narrowed for the separate lattice module.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# Integer coordinates for the honeycomb lattice

Each vertex has two integer coordinates and a side of the bipartition. Every
vertex has three neighbors, indexed by directions in `Fin 3`. A step followed
by the step with the same direction label returns to the starting vertex.

## References

* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb
  lattice equals sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

-- Retain the qualified names used by the original statement and its article links.
namespace MathlibExt.Combinatorics.HoneycombConnectiveConstantWanted
namespace Combinatorics.HoneycombConnectiveConstant

-- The repeated namespace component is part of these existing public names.
set_option linter.dupNamespace false

/-- **Vertices of the honeycomb lattice.** A vertex of the honeycomb lattice is a triple
$(x, y, s)$ with $x, y \in \mathbb{Z}$ and $s$ a boolean recording which of the two classes of
the bipartition the vertex belongs to. -/
structure HoneycombVertex where
  x : ℤ
  y : ℤ
  side : Bool
deriving DecidableEq

/-- **Steps in the honeycomb lattice.** For a vertex $v = (x, y, s)$ and a direction label
$d \in \{0, 1, 2\}$, the step from $v$ in direction $d$ is a vertex on the other side of the
bipartition. If $s$ is true, it is $(x, y, \mathrm{false})$, $(x + 1, y, \mathrm{false})$ or
$(x, y + 1, \mathrm{false})$ for $d = 0, 1, 2$ respectively. If $s$ is false, it is
$(x, y, \mathrm{true})$, $(x - 1, y, \mathrm{true})$ or $(x, y - 1, \mathrm{true})$ for
$d = 0, 1, 2$ respectively. -/
def step (v : HoneycombVertex) (direction : Fin 3) : HoneycombVertex :=
  if v.side then
    match direction.1 with
    | 0 => ⟨v.x, v.y, false⟩
    | 1 => ⟨v.x + 1, v.y, false⟩
    | _ => ⟨v.x, v.y + 1, false⟩
  else
    match direction.1 with
    | 0 => ⟨v.x, v.y, true⟩
    | 1 => ⟨v.x - 1, v.y, true⟩
    | _ => ⟨v.x, v.y - 1, true⟩

/-- **Steps are involutions.** For every vertex $v$ of the honeycomb lattice and every
direction label $d \in \{0, 1, 2\}$, taking the step in direction $d$ from $v$ and then the
step in direction $d$ again returns to $v$.

In particular, the coordinate model defines an undirected graph. -/
@[simp]
theorem step_step (v : HoneycombVertex) (direction : Fin 3) :
    step (step v direction) direction = v := by
  rcases v with ⟨x, y, side⟩
  fin_cases direction
  all_goals cases side
  all_goals simp [step]

/-- **Distinct labels give distinct neighbors.** For every vertex $v$ of the honeycomb
lattice, the steps from $v$ in the directions $0$, $1$ and $2$ are three distinct vertices. -/
theorem step_injective (v : HoneycombVertex) : Function.Injective (step v) := by
  intro direction₁ direction₂ h
  rcases v with ⟨x, y, side⟩
  cases side
  all_goals fin_cases direction₁
  all_goals fin_cases direction₂
  all_goals simp [step] at h ⊢
  all_goals omega

/-- **Origin of the honeycomb lattice.** The origin is the vertex $(0, 0, \mathrm{false})$.

The honeycomb lattice is vertex-transitive, so the choice of base vertex is arbitrary. -/
def origin : HoneycombVertex := ⟨0, 0, false⟩

end Combinatorics.HoneycombConnectiveConstant
end MathlibExt.Combinatorics.HoneycombConnectiveConstantWanted
