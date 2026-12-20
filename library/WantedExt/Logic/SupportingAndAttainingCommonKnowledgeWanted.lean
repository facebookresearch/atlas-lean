/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.CoeSort

@[expose] public section

namespace Cslib.Logic.SupportingAndAttainingCommonKnowledgeWanted

universe u v

/-- **Supporting and attaining common knowledge.** Let `P` be a set of processors,
`Formula` the set of formulas, `K i φ` the formula that processor `i ∈ P` knows `φ`,
`holds φ` its truth at a fixed time, and `p` a formula. The type of `K` expresses closure
of the formula set under individual knowledge. A processor knows `φ` when `holds (K i φ)`.

The data `(supports, everyone, common, attained)` have these defining conditions:
`supports i ↔ ∀ l : List P, holds (K i (l.foldr K p))`;
`everyone k ↔ ∀ l : List P, l.length = k → holds (l.foldr K p)`;
`common ↔ ∀ k : Nat, everyone k`; and `attained ↔ ∀ i : P, supports i`.
Here `[i₁, …, iₙ].foldr K p` is `K i₁ (… (K iₙ p))`, with the empty list giving `p`.
Thus `everyone k` is the truth of `Eᵏ p`, and `common` is the truth of
`C p = p ∧ E p ∧ E² p ∧ ⋯`.

Source: J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed
environment", PODC 1984, pp. 50–61, https://doi.org/10.1145/800222.806735,
p. 51 (the operators) and p. 54 (support and attainment). -/
public def_wanted supportingAndAttainingCommonKnowledge
    (Processor : Type u) (Formula : Type v) (P : Set Processor)
    (K : P → Formula → Formula) (holds : Formula → Prop) (p : Formula) :
    { predicates : (P → Prop) × (Nat → Prop) × Prop × Prop //
      (∀ i : P, predicates.1 i ↔
        ∀ l : List P, holds (K i (l.foldr K p))) ∧
      (∀ k : Nat, predicates.2.1 k ↔
        ∀ l : List P, l.length = k → holds (l.foldr K p)) ∧
      (predicates.2.2.1 ↔ ∀ k : Nat, predicates.2.1 k) ∧
      (predicates.2.2.2 ↔ ∀ i : P, predicates.1 i) }

end Cslib.Logic.SupportingAndAttainingCommonKnowledgeWanted
