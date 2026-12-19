/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from fairinternal/formal-math at `7f0f951227ee766bba21a6d5a5e56d9065fe85aa`.
Original formalization by Zeina Migeed (@migeed-z); ported with permission.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Regularity

/-!
# Minimal DFAs and their transition monoids

For an accessible, state-separated DFA, two words have the same transition action exactly when
they are syntactically equivalent.  The embedding of the syntactic monoid into state
transformations therefore lands precisely in the transition monoid and is an isomorphism onto it.
This identifies the abstract syntactic monoid with the concrete transition monoid of every minimal
DFA presentation.
-/

@[expose] public section

open scoped Computability

namespace Cslib.Language

universe u v

variable {Symbol : Type u} {State : Type v}

/-- **From the syntactic monoid to the transition monoid of a minimal automaton.**
A deterministic automaton $M$ over an alphabet $\Sigma$ has states, a start state, a transition
function and a set of accepting states; it accepts the language $L(M)$. It is accessible when every
state is reached from the start state by some word, and state-separated when two states accepting
exactly the same words from them are equal. The transition monoid of $M$ is the monoid of the state
transformations $T_x : q \mapsto$ (the state reached from $q$ after reading $x$), over all words
$x$, with multiplication in reading order, $(f \cdot g)(q) = g(f(q))$, so that $T_{xy} = T_x \cdot
T_y$. The syntactic monoid of a language $L$ is the monoid of words modulo the syntactic congruence,
which identifies $u$ and $v$ when $xuy \in L \iff xvy \in L$ for all words $x, y$. If $M$ is
accessible and state-separated, two syntactically congruent words induce the same state
transformation of $M$, so sending the class of a word to its state transformation is a well-defined
monoid homomorphism from the syntactic monoid of $L(M)$ to the transition monoid of $M$. No
finiteness of the states is assumed. -/
def syntacticToTransitionMonoid (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) : SyntacticMonoid M.accepts →* TransitionMonoid M :=
  (syntacticActionHom M hacc hsep).codRestrict (TransitionMonoid M) <| by
    intro q
    rw [← syntacticActionHom_range M hacc hsep]
    exact ⟨q, rfl⟩

@[simp]
theorem syntacticToTransitionMonoid_val (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) (q : SyntacticMonoid M.accepts) :
    (syntacticToTransitionMonoid M hacc hsep q).val = syntacticActionHom M hacc hsep q :=
  rfl

@[simp]
theorem syntacticToTransitionMonoid_morphism (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) (x : FreeMonoid Symbol) :
    syntacticToTransitionMonoid M hacc hsep (syntacticMorphism M.accepts x) =
      toTransitionMonoid M x := by
  apply Subtype.ext
  exact syntacticActionHom_mk M hacc hsep x

theorem syntacticToTransitionMonoid_injective (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) : Function.Injective (syntacticToTransitionMonoid M hacc hsep) := by
  intro p q hpq
  apply syntacticActionHom_injective M hacc hsep
  exact congrArg Subtype.val hpq

theorem syntacticToTransitionMonoid_surjective (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) : Function.Surjective (syntacticToTransitionMonoid M hacc hsep) := by
  intro f
  obtain ⟨x, rfl⟩ := toTransitionMonoid_surjective M f
  exact ⟨syntacticMorphism M.accepts x,
    syntacticToTransitionMonoid_morphism M hacc hsep x⟩

/-- **The syntactic monoid is the transition monoid of the minimal automaton.**
A deterministic automaton $M$ over an alphabet $\Sigma$ has states, a start state, a transition
function and a set of accepting states; it accepts the language $L(M)$. It is accessible when every
state is reached from the start state by some word, and state-separated when two states accepting
exactly the same words from them are equal. The transition monoid of $M$ is the monoid of the state
transformations $T_x : q \mapsto$ (the state reached from $q$ after reading $x$), over all words
$x$, with multiplication in reading order, $(f \cdot g)(q) = g(f(q))$, so that $T_{xy} = T_x \cdot
T_y$. The syntactic monoid of a language $L$ is the monoid of words modulo the syntactic congruence,
which identifies $u$ and $v$ when $xuy \in L \iff xvy \in L$ for all words $x, y$. If $M$ is
accessible and state-separated, then the syntactic monoid of $L(M)$ is isomorphic, as a monoid, to
the transition monoid of $M$, by the map sending the class of a word $x$ to the state transformation
of $x$. No finiteness of the states is assumed. -/
noncomputable def syntacticMonoidEquivTransitionMonoid (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M) :
    SyntacticMonoid M.accepts ≃* TransitionMonoid M :=
  MulEquiv.ofBijective (syntacticToTransitionMonoid M hacc hsep)
    ⟨syntacticToTransitionMonoid_injective M hacc hsep,
      syntacticToTransitionMonoid_surjective M hacc hsep⟩

@[simp]
theorem syntacticMonoidEquivTransitionMonoid_apply (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M) (q : SyntacticMonoid M.accepts) :
    syntacticMonoidEquivTransitionMonoid M hacc hsep q =
      syntacticToTransitionMonoid M hacc hsep q :=
  rfl

@[simp]
theorem syntacticMonoidEquivTransitionMonoid_morphism (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M) (x : FreeMonoid Symbol) :
    syntacticMonoidEquivTransitionMonoid M hacc hsep (syntacticMorphism M.accepts x) =
      toTransitionMonoid M x :=
  syntacticToTransitionMonoid_morphism M hacc hsep x

/-- **A minimal automaton has as many word-induced state transformations as the syntactic monoid has
elements.**
A deterministic finite automaton $M$ over an alphabet $\Sigma$ has states, a start state, a
transition function and a set of accepting states; it accepts the language $L(M)$. It is accessible
when every state is reached from the start state by some word, and state-separated when two states
accepting exactly the same words from them are equal. The transition monoid of $M$ is the monoid of
the state transformations $T_x : q \mapsto$ (the state reached from $q$ after reading $x$), over all
words $x$, with multiplication in reading order, $(f \cdot g)(q) = g(f(q))$, so that $T_{xy} = T_x
\cdot T_y$. The syntactic monoid of a language $L$ is the monoid of words modulo the syntactic
congruence, which identifies $u$ and $v$ when $xuy \in L \iff xvy \in L$ for all words $x, y$. Let
$M$ be accessible and state-separated, and suppose the syntactic monoid of $L(M)$ and the transition
monoid of $M$ are finite. Then they have the same number of elements: the number of distinct state
transformations induced by words equals the number of syntactic classes. -/
theorem card_syntacticMonoid_eq_card_transitionMonoid (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M)
    [Fintype (SyntacticMonoid M.accepts)] [Fintype (TransitionMonoid M)] :
    Fintype.card (SyntacticMonoid M.accepts) = Fintype.card (TransitionMonoid M) :=
  Fintype.card_congr (syntacticMonoidEquivTransitionMonoid M hacc hsep).toEquiv

/-- **The quotient map inverts the canonical isomorphism.**
A deterministic automaton $M$ over an alphabet $\Sigma$ has states, a start state, a transition
function and a set of accepting states; it accepts the language $L(M)$. It is accessible when every
state is reached from the start state by some word, and state-separated when two states accepting
exactly the same words from them are equal. The transition monoid of $M$ is the monoid of the state
transformations $T_x : q \mapsto$ (the state reached from $q$ after reading $x$), over all words
$x$, with multiplication in reading order, $(f \cdot g)(q) = g(f(q))$, so that $T_{xy} = T_x \cdot
T_y$. The syntactic monoid of a language $L$ is the monoid of words modulo the syntactic congruence,
which identifies $u$ and $v$ when $xuy \in L \iff xvy \in L$ for all words $x, y$. For any automaton
$M$, the map from its transition monoid to the syntactic monoid of $L(M)$ sends the transformation
of a word $x$ to the syntactic class of $x$. If $M$ is accessible and state-separated, composing the
isomorphism from the syntactic monoid to the transition monoid with this map gives the identity of
the syntactic monoid. No finiteness of the states is assumed. -/
theorem transitionMonoidToSyntactic_rightInverse (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M) :
    Function.LeftInverse (transitionMonoidToSyntactic M)
      (syntacticMonoidEquivTransitionMonoid M hacc hsep) := by
  intro q
  induction q using Con.induction_on with
  | _ x =>
    change transitionMonoidToSyntactic M
      (syntacticMonoidEquivTransitionMonoid M hacc hsep
        (syntacticMorphism M.accepts x)) = syntacticMorphism M.accepts x
    rw [syntacticMonoidEquivTransitionMonoid_morphism,
      transitionMonoidToSyntactic_word]

theorem transitionMonoidToSyntactic_leftInverse (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M) :
    Function.LeftInverse (syntacticMonoidEquivTransitionMonoid M hacc hsep)
      (transitionMonoidToSyntactic M) := by
  intro f
  obtain ⟨x, rfl⟩ := toTransitionMonoid_surjective M f
  rw [transitionMonoidToSyntactic_word,
    syntacticMonoidEquivTransitionMonoid_morphism]

/-- **On a minimal automaton the quotient map to the syntactic monoid is injective.**
A deterministic automaton $M$ over an alphabet $\Sigma$ has states, a start state, a transition
function and a set of accepting states; it accepts the language $L(M)$. It is accessible when every
state is reached from the start state by some word, and state-separated when two states accepting
exactly the same words from them are equal. The transition monoid of $M$ is the monoid of the state
transformations $T_x : q \mapsto$ (the state reached from $q$ after reading $x$), over all words
$x$, with multiplication in reading order, $(f \cdot g)(q) = g(f(q))$, so that $T_{xy} = T_x \cdot
T_y$. The syntactic monoid of a language $L$ is the monoid of words modulo the syntactic congruence,
which identifies $u$ and $v$ when $xuy \in L \iff xvy \in L$ for all words $x, y$. For any automaton
$M$, the map from its transition monoid to the syntactic monoid of $L(M)$ sends the transformation
of a word $x$ to the syntactic class of $x$. If $M$ is accessible and state-separated, this map is
injective. No finiteness of the states is assumed. -/
theorem transitionMonoidToSyntactic_injective_of_minimal (M : DFA Symbol State)
  (hacc : Accessible M) (hsep : StateSeparated M) :
    Function.Injective (transitionMonoidToSyntactic M) :=
  (transitionMonoidToSyntactic_leftInverse M hacc hsep).injective

end Cslib.Language
