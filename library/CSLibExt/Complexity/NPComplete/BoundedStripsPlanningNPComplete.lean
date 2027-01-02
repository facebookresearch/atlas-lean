/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningHardness
import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningMemNP

/-!
# BOUNDED STRIPS PLANNING with the plan length in unary is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

/-- **BOUNDED STRIPS PLANNING with the plan length in unary is NP-complete.** With the plan
length bound given in unary, deciding whether a plan of at most that length reaches a goal state
belongs to NP. Every decision problem in NP has a polynomial-time many-one reduction to it.

Source: T. Bylander, "The computational complexity of propositional STRIPS planning", Artificial
Intelligence 69 (1994), 165-204, doi:10.1016/0004-3702(94)90081-7, Section 2.1 (propositional
STRIPS planning, PLANMIN) and Theorem 4.2 (3SAT reduces to PLANMIN with bound $k = 2m + n$). D.
Speck, M. Hecher, D. Gnad, J. K. Fichte, and A. B. Corrêa, "Counting and reasoning with plans",
Proceedings of the AAAI Conference on Artificial Intelligence 39 (2025),
doi:10.1609/aaai.v39i25.34871; extended version arXiv:2502.00145, Section 2 (bounded plan
existence with a polynomially bounded plan length is NP-complete, Bylander 1994). -/
public theorem boundedStripsPlanning_npComplete :
    Cslib.Complexity.NPComplete boundedStripsPlanningDec :=
  Cslib.Complexity.NPComplete.mk boundedStripsPlanning_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_boundedStripsPlanning)

end MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning
