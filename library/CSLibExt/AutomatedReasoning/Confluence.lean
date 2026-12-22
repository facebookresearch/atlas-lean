/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Termination

/-!
# Confluence of a relation

Joinability, the Church–Rosser property, confluence, local confluence and convergence of a
binary relation, characterized through CSLib's relation predicates `Relation.ChurchRosser`,
`Relation.Confluent`, `Relation.LocallyConfluent` and `Relation.Convergent`, with joinability
written as `Relation.Join (Relation.ReflTransGen r)`.

## Main results

* `Cslib.AutomatedReasoning.confluence_characterizations`: each of these notions holds exactly
  when its defining condition does.

## Implementation notes

The reflexive transitive symmetric closure is written as the reflexive transitive closure of
`Relation.SymmGen r`, which equals the equivalence closure `EqvGen r` that
`Relation.ChurchRosser` uses, and termination as the absence of an infinite forward chain, which
is equivalent to the well-foundedness of the inverse relation that `Relation.Terminating` uses.

## References

* [U. Waldmann, *Automated Reasoning I* (§1.2, pp. 3–4; §4.3, p. 110)][waldmann2019ar1]
-/

@[expose] public section

namespace Cslib.AutomatedReasoning

open Relation

/-- **Joinability, the Church–Rosser property, confluence and convergence.** Let $r$ be a
binary relation on a type $A$, the empty type included, and write $a \to b$ for $r\,a\,b$.
Write $\to^*$ for the reflexive transitive closure of $\to$, $\leftarrow$ for its inverse,
$\leftrightarrow\ = {\to} \cup {\leftarrow}$ for its symmetric closure and $\leftrightarrow^*$
for the reflexive transitive closure of $\leftrightarrow$. Then:

- elements $b, c \in A$ are *joinable*, written $b \downarrow c$
  (`Relation.Join (Relation.ReflTransGen r) b c`), if and only if $b \to^* a$ and $c \to^* a$
  for some $a \in A$;
- $\to$ is *Church–Rosser* (`Relation.ChurchRosser r`) if and only if $b \leftrightarrow^* c$
  implies $b \downarrow c$ for all $b, c \in A$;
- $\to$ is *confluent* (`Relation.Confluent r`) if and only if $a \to^* b$ and $a \to^* c$
  imply $b \downarrow c$ for all $a, b, c \in A$;
- $\to$ is *locally confluent* (`Relation.LocallyConfluent r`) if and only if $a \to b$ and
  $a \to c$ imply $b \downarrow c$ for all $a, b, c \in A$;
- $\to$ is *convergent* (`Relation.Convergent r`) if and only if it is confluent and
  terminating, that is, there is no infinite chain $b_0 \to b_1 \to b_2 \to \cdots$ in $A$.

Source: [U. Waldmann, *Automated Reasoning I* (§4.3, p. 110)][waldmann2019ar1], which defines
these notions for an abstract reduction system $(A, \to)$, a nonempty set $A$ with a binary
relation $\to$, using the closures and the termination of §1.2 (pp. 3–4). -/
public theorem confluence_characterizations (A : Type*) (r : A → A → Prop) :
    (∀ b c : A, Join (ReflTransGen r) b c ↔ ∃ a : A, ReflTransGen r b a ∧ ReflTransGen r c a) ∧
    (ChurchRosser r ↔ ∀ b c : A, ReflTransGen (SymmGen r) b c → Join (ReflTransGen r) b c) ∧
    (Confluent r ↔
      ∀ a b c : A, ReflTransGen r a b → ReflTransGen r a c → Join (ReflTransGen r) b c) ∧
    (LocallyConfluent r ↔ ∀ a b c : A, r a b → r a c → Join (ReflTransGen r) b c) ∧
    (Convergent r ↔ Confluent r ∧ ¬ ∃ f : ℕ → A, ∀ n : ℕ, r (f n) (f (n + 1))) := by
  refine ⟨fun _ _ => Iff.rfl, ?_, Iff.rfl, Iff.rfl, ?_⟩
  · rw [EqvGen.reflTransGen_symmGen]
  · exact and_congr_right' (Terminating.iff_isEmpty_chain.trans
      ((isEmpty_subtype _).trans not_exists.symm))

end Cslib.AutomatedReasoning
