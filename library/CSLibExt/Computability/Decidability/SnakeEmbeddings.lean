/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Snake embeddings between finitely generated groups

An invertible-reversible transducer has injective output maps at each state and a permutation
of states for each input letter. Its action on signed words realizes a snake embedding when it
represents the given group map and preserves and reflects equality of represented elements.
-/

@[expose] public section

namespace Cslib.Automata

/-- An invertible-reversible transducer on finite state type $Q$ and finite alphabets $S$ and $T$
has a start state, an injective output map from $S$ to $T$ at every state, and a transition for
each letter of $S$ with a unique predecessor of every state. The transitions are stored as
permutations of $Q$.

Source: [N. Aubrun and N. Bitar, *Domino Snake Problems on Groups*
(arXiv:2307.12655v1, §5, Definition 7) (not read; unverified)][aubrunbitar2023dominosnake]. -/
structure InvertibleReversibleTransducer (Q S T : Type*) [Finite Q] [Finite S] [Finite T] where
  /-- The initial state. -/
  start : Q
  /-- For each positive input letter, the permutation sending a state to its successor. -/
  transition : S → Equiv.Perm Q
  /-- For each state, the injective map giving its output on positive letters. -/
  output : Q → S ↪ T

namespace InvertibleReversibleTransducer

variable {Q S T : Type*} [Finite Q] [Finite S] [Finite T]

/-- Extend the transducer to signed input and output letters, with `true` for positive and
`false` for inverse. From state $q$, reading $s$ moves to its successor and emits the output at
$(q,s)$. Reading $s^{-1}$ moves to the unique predecessor $q'$ under the transition for $s$ and
emits the inverse of the output at $(q',s)$. The initial state is unchanged.

Source: [N. Aubrun and N. Bitar, *Domino Snake Problems on Groups*
(arXiv:2307.12655v1, §5, Definition 7) (not read; unverified)][aubrunbitar2023dominosnake]. -/
def toSignedMealy (M : InvertibleReversibleTransducer Q S T) :
    MealyMachine Q (S × Bool) (T × Bool) where
  start := M.start
  step q
    | (s, true) => (M.transition s q, (M.output q s, true))
    | (s, false) =>
      let q' := (M.transition s).symm q
      (q', (M.output q' s, false))

/-- The output word $f_{\mathcal M}(w)$ on a signed word $w$, starting at the initial state.
The empty word has empty output. Appending a letter to $w$ appends the signed output of that
letter at the state reached after reading $w$.

Source: [N. Aubrun and N. Bitar, *Domino Snake Problems on Groups*
(arXiv:2307.12655v1, §5, Definition 7) (not read; unverified)][aubrunbitar2023dominosnake]. -/
def transduce (M : InvertibleReversibleTransducer Q S T) (w : List (S × Bool)) :
    List (T × Bool) := M.toSignedMealy.transduce w

end InvertibleReversibleTransducer
end Cslib.Automata

namespace Cslib.Decidability

open Cslib.Automata

/-- A map $\phi : G \to H$ is a snake embedding for finite subsets $S \subseteq G$ and
$T \subseteq H$ if the subsets generate their respective groups and there is an
invertible-reversible transducer from $S$ to $T$ with finitely many states. Its output on every
signed input word representing $g$ must represent $\phi(g)$, and two signed input words must
represent the same element of $G$ exactly when their outputs represent the same element of $H$.
Words are lists of generators tagged by sign and are evaluated in order in the corresponding
group; the empty word represents the identity. No homomorphism condition is imposed on $\phi$.

Source: [N. Aubrun and N. Bitar, *Domino Snake Problems on Groups*
(§5, Definitions 7 and 8, arXiv:2307.12655v1)
(not read; unverified)][aubrunbitar2023dominosnake]. -/
def IsSnakeEmbedding {G H : Type*} [Group G] [Group H] (S : Set G) (T : Set H)
    [Finite S] [Finite T] (φ : G → H) : Prop :=
  let evalS := fun w => FreeGroup.lift (Subtype.val : S → G) (FreeGroup.mk w)
  let evalT := fun w => FreeGroup.lift (Subtype.val : T → H) (FreeGroup.mk w)
  Subgroup.closure S = ⊤ ∧ Subgroup.closure T = ⊤ ∧
    ∃ (n : ℕ) (M : InvertibleReversibleTransducer (Fin n) S T),
      (∀ w, evalT (M.transduce w) = φ (evalS w)) ∧
      (∀ w w', evalS w = evalS w' ↔
        evalT (M.transduce w) = evalT (M.transduce w'))

end Cslib.Decidability
