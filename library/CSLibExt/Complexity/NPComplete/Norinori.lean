/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NorinoriDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.Norinori.Hardness
import CSLibExt.Complexity.NPComplete.Norinori.Membership

/-!
# Norinori is NP-complete

The input is a bitstring encoding a nonempty rectangular grid with a natural number at
each cell. Equal labels must form a connected region. Undecodable strings and malformed
grids are rejected. A solution colours two cells black in every region, with exactly one
black neighbour for each black cell. Neighbours share a side.

The two constructions are independent. `Verifier.membership` checks the colouring together
with ranks certifying connectivity. `Code.hard` gives the polynomial-time reduction from
dense SAT. `Reduction.correct` covers both directions of the matrix construction, using
the tile certificates verified in `Patterns`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Norinori

/-- **NORINORI is NP-complete.** Source: Biro and Schmidt (2017), Theorem 1. -/
public theorem norinori_npComplete :
    norinoriDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L norinoriDec :=
  ⟨Verifier.membership, Code.hard⟩

end MetaMathlibExt.Complexity.NPComplete.Norinori
