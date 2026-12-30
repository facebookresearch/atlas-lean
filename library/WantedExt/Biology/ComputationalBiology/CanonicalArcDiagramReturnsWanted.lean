/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite
public import Domains.Biology.ComputationalBiology.CanonicalArcDiagramReturnsDefs

/-!
# Return locations in canonical arc diagrams

A partial matching of linearly ordered vertices represents an arc diagram. A return is the
right endpoint of an irreducible component, not the end of a gap or of an arc crossed by a
later part of the diagram. The distribution here samples diagrams uniformly at fixed length.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4 and the proof of Proposition 2. The numerator of equation (7.7) counts diagrams with a
return. For uniform sampling we divide it by the number of diagrams of length `n`, not by
the sum of the counts over all return positions. This retains the count's leading constant.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures (IsStructure)
open MetaMathlibExt (PartialChordDiagram)
open Filter
open scoped Asymptotics

variable {n : ℕ}

/-- For `2 ≤ k`, `1 ≤ σ`, and `1 ≤ i ≤ n`, the number of canonical diagrams of length `n`
with a return at position `i` is `Tₖ,σ(n - i) * (Tₖ,σ(i) - Tₖ,σ(i - 1))`.

The prefix ending at `i` must not be obtained from a length-`i-1` diagram by appending an
isolated vertex. The suffix is an arbitrary length-`n-i` diagram.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
proof of Proposition 2 (the count in the numerator of equation (7.7)). -/
theorem_wanted returnCount_eq_mul_sub (k σ n i : ℕ) :
    2 ≤ k → 1 ≤ σ → 1 ≤ i → i ≤ n →
    returnCount k σ n i =
      diagramCount k σ (n - i) * (diagramCount k σ i - diagramCount k σ (i - 1))

end WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
