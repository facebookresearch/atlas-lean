/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Languages.IMP.Denotational
public import CSLibExt.Languages.IMP.HoareTotal
public import Mathlib.Data.Set.BooleanAlgebra

/-!
# Total preconditions as least fixed points

The total-correctness `wp` of an IMP while loop is the least fixed point of its
guarded predicate transformer. Leastness is transported from the relational
denotation through `Denote.while_ind`; no new execution semantics or
loop induction principle is assumed. Unlike liberal preconditions, these
preconditions require a terminating execution.

For deterministic IMP, total correctness is exactly termination together with
liberal correctness. This characterization does not assert must-termination for
arbitrary nondeterministic relations.

The total-correctness setting follows Nipkow and Klein, *Concrete Semantics*,
Section 12.5, https://concrete-semantics.org/concrete-semantics.pdf.
The predicate fixed-point characterization is derived using the IMP relational
least-fixed-point semantics and Mathlib's Knaster–Tarski API.
-/

@[expose] public section
namespace Cslib.IMP.wp

/-- **Guarded transformer for total preconditions of a while loop.** For a guard $b$, a body $c$ and
a postcondition $Q$, `whileStep b c Q` sends a set of states $I$ to
$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. In words: either the guard
is false and $Q$ holds, or the guard is true and some terminating run of $c$ from $s$ ends in $I$;
as IMP is deterministic, it is the only run. The map $F$ is monotone. -/
def whileStep (b : BExp) (c : Cmd) (Q : Assertion) : Set State →o Set State where
  toFun I := {s | (b.eval s = false ∧ Q s) ∨ (b.eval s = true ∧ wp c (fun t => t ∈ I) s)}
  monotone' := by
    intro I J h s hs
    rcases hs with h | ⟨hb, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨hb, wp.monotone h hc⟩

/-- **The total precondition of a while loop is a fixed point of its transformer.** The set $W$ of
states from which `while b c` terminates in a state satisfying $Q$ satisfies $F(W) = W$, for the
guarded transformer
$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. -/
theorem whileStep_wp (b : BExp) (c : Cmd) (Q : Assertion) :
    whileStep b c Q {s | wp (.while b c) Q s} = {s | wp (.while b c) Q s} := by
  ext s
  exact wp.while_iff.symm

/-- **Least-fixed-point induction for total preconditions.** For the guarded transformer
$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$, every set of states $I$ with
$F(I) \subseteq I$ contains every state from which `while b c` terminates in a state satisfying
$Q$. -/
theorem while_le_of_prefixed (b : BExp) (c : Cmd) (Q : Assertion) (I : Set State)
    (hI : whileStep b c Q I ⊆ I) : {s | wp (.while b c) Q s} ⊆ I := by
  rintro s ⟨t, hrun, hQ⟩
  have hdenote := Denote.iff_bigStep.mpr hrun
  apply Denote.while_ind (P := fun s t => Q t → s ∈ I) ?_ hdenote hQ
  intro s t hstep hpost
  rcases hstep with ⟨hb, rfl⟩ | ⟨hb, m, hc, hm⟩
  · exact hI (Or.inl ⟨hb, hpost⟩)
  · exact hI (Or.inr ⟨hb, m, Denote.iff_bigStep.mp hc, hm hpost⟩)

/-- **Total preconditions of a while loop as a least fixed point.** The set of states from which
`while b c` terminates in a state satisfying $Q$ is the least fixed point of the guarded transformer
$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$
where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. -/
theorem while_eq_lfp (b : BExp) (c : Cmd) (Q : Assertion) :
    {s | wp (.while b c) Q s} = (whileStep b c Q).lfp := by
  apply le_antisymm
  · exact while_le_of_prefixed b c Q _ (whileStep b c Q).map_lfp.le
  · exact (whileStep b c Q).lfp_le (whileStep_wp b c Q).le

/-- For deterministic IMP, total correctness is termination plus liberal correctness. -/
theorem iff_terminates_and_wlp {c : Cmd} {Q : Assertion} {s : State} :
    wp c Q s ↔ (∃ t, BigStep c s t) ∧ wlp c Q s := by
  constructor
  · intro h
    exact ⟨⟨h.choose, h.choose_spec.1⟩, wp.le_wlp h⟩
  · rintro ⟨⟨t, ht⟩, hQ⟩
    exact ⟨t, ht, hQ ht⟩

end Cslib.IMP.wp
