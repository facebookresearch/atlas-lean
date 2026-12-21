/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision

/-!
# Complexity of Eulerian circuits with turning costs

The decision problems are those of `CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision`,
on bitstrings decoded with the canonical `MetaMathlibExt.BitstringEncoding`:

* `eulerianTurningCostDec`: a loopless Eulerian multigraph with non-negative rational turning
  costs and a bound `c`; is there an Eulerian circuit of turning cost at most `c`?
* `zeroOneEulerianTurningCostDec`: the same question when every listed turning cost is `0` or
  `1` and `c = 0`, that is, whether a zero-cost Eulerian circuit exists; a well-formed instance
  lists each pairing at most once, and an unlisted pairing costs `0`;
* `zeroOneEulerianTurningCostMaxDegreeEightDec`: the zero-cost question restricted to
  multigraphs of maximum degree at most `8`;
* `planeATrailTurningCostDec`: a connected four-regular multigraph with at least one edge and a
  rotation system satisfying `n + F = m + 2` for `n` vertices, `m` edges and `F` faces, turning
  costs and a bound `c`; is there an Eulerian circuit of turning cost at most `c` all of whose
  consecutive edges occur, and are consecutive, in the rotation at their common vertex?

Recorded statements: membership of `eulerianTurningCostDec` in NP; polynomial-time many-one
reductions from SAT (`Cslib.CookLevin.satDec`) to the first three problems, which give their
NP-hardness through `Cslib.Complexity.NPHard.of_polyManyOneRed`; and membership of
`planeATrailTurningCostDec` in P. The source reduces from 3-SAT; a reduction from SAT follows by
composing with the reduction from SAT to 3SAT.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Proposition 1,
Theorem 1 and Corollary 1 (Section 3), Theorems 3 and 4 (Section 5).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- **EULERIAN CIRCUIT WITH TURNING COSTS belongs to NP.** The decision problem
`eulerianTurningCostDec` belongs to NP: a yes-instance has a polynomially bounded certificate
that is checked in polynomial time.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Corollary 1
(Section 3). -/
public theorem_wanted eulerianTurningCostDec_mem_NP :
    eulerianTurningCostDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to EULERIAN CIRCUIT WITH TURNING COSTS.** There is a polynomial-time many-one
reduction from SAT to `eulerianTurningCostDec` that preserves the answer on every bitstring.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Proposition 1,
Theorem 1 and Corollary 1 (Section 3). -/
public theorem_wanted satDec_polyManyOneRed_eulerianTurningCostDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec eulerianTurningCostDec

/-- **SAT reduces to ZERO-COST EULERIAN CIRCUIT WITH 0/1 TURNING COSTS.** There is a
polynomial-time many-one reduction from SAT to `zeroOneEulerianTurningCostDec` that preserves
the answer on every bitstring.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Proposition 1 and
Theorem 1 (Section 3). -/
public theorem_wanted satDec_polyManyOneRed_zeroOneEulerianTurningCostDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec zeroOneEulerianTurningCostDec

/-- **SAT reduces to the zero-cost problem on maximum degree eight.** There is a
polynomial-time many-one reduction from SAT to `zeroOneEulerianTurningCostMaxDegreeEightDec`,
the zero-cost Eulerian circuit problem with turning costs in $\{0, 1\}$ on multigraphs of maximum
degree at most $8$, that preserves the answer on every bitstring.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Observation 1
(Section 3) and Theorem 4 (Section 5). -/
public theorem_wanted satDec_polyManyOneRed_zeroOneEulerianTurningCostMaxDegreeEightDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
      zeroOneEulerianTurningCostMaxDegreeEightDec

/-- **Minimum-cost A-trails of four-regular plane graphs in polynomial time.** The decision
problem `planeATrailTurningCostDec`, asking whether a four-regular plane multigraph with turning
costs has an Eulerian circuit without crossing transitions of turning cost at most a given bound,
belongs to P.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 3
(Section 5). -/
public theorem_wanted planeATrailTurningCostDec_mem_P :
    planeATrailTurningCostDec ∈ Cslib.Complexity.P

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
