/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.List.Induction

/-!
# Sequential and subsequential functions

A left sequential transducer reads a word letter by letter with a partial next-state function
and a partial output function that have the same domain; a subsequential transducer adds a
partial final output. The partial functions on words that they realize are the sequential and
the subsequential functions, and a right sequential function is one whose reversal is
sequential. This module also defines the distance of two words and the partial functions of
bounded variation.

Unlike `Cslib.Automata.SequentialTransducer`, whose transitions are total and which has accepting
states and an initial output, the transducers here have partial transitions and no initial
output. A partial function into a type $X$ is a function into `Option X`; in particular, a partial
function $A^* \to B^*$ is a function `List A → Option (List B)`.

## Main definitions

* `Cslib.Automata.LeftSequentialTransducer`: left sequential transducers.
* `Cslib.Automata.LeftSequentialTransducer.nextWord` and
  `Cslib.Automata.LeftSequentialTransducer.outputWord`: the next-state and output functions
  extended to words.
* `Cslib.Automata.LeftSequentialTransducer.realize`: the partial function a sequential transducer
  realizes.
* `Cslib.Automata.IsSequential`: sequential functions.
* `Cslib.Automata.SubsequentialTransducer` and `Cslib.Automata.SubsequentialTransducer.realize`:
  subsequential transducers and the partial functions they realize.
* `Cslib.Automata.IsSubsequential`: subsequential functions.
* `Cslib.Automata.IsRightSequential`: right sequential functions.
* `Cslib.Automata.wordDistance`: the distance of two words.
* `Cslib.Automata.HasBoundedVariation`: partial functions of bounded variation.
-/

public section

namespace Cslib.Automata

/-- **Left sequential transducer.** A (left) sequential transducer
$L = \langle A, B, Q, q_- \rangle$ has a finite set $Q$ of states, an initial state $q_-$, and
partial functions $\delta : Q \times A \to Q$ (the next state, written $q \cdot a$) and
$\lambda : Q \times A \to B^*$ (the output, written $q * a$) with the same domain. The fields do
not use that $Q$ is finite. It is not `Cslib.Automata.SequentialTransducer`, whose transition
function is total and which has accepting states and an initial output.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
structure LeftSequentialTransducer (A B Q : Type*) [Finite Q] where
  /-- The partial next-state function $\delta$: `next q a` is $q \cdot a$. -/
  next : Q → A → Option Q
  /-- The partial output function $\lambda$: `output q a` is $q * a$. -/
  output : Q → A → Option (List B)
  /-- The initial state $q_-$. -/
  start : Q
  /-- The next-state and output functions have the same domain. -/
  isSome_next_iff : ∀ q a, (next q a).isSome ↔ (output q a).isSome

namespace LeftSequentialTransducer

variable {A B Q : Type*} [Finite Q]

/-- **Next state on a word.** The next-state function of a sequential transducer extends to words
by $q \cdot 1 = q$ and $q \cdot wa = (q \cdot w) \cdot a$, a partial function.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def nextWord (T : LeftSequentialTransducer A B Q) (q : Q) (w : List A) : Option Q :=
  w.reverseRecOn (some q) fun _ a p ↦ p.bind fun p ↦ T.next p a

/-- **Output on a word.** The output function of a sequential transducer extends to words by
$q * 1 = 1$ and $q * wa = (q * w)((q \cdot w) * a)$, a partial function.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def outputWord (T : LeftSequentialTransducer A B Q) (q : Q) (w : List A) : Option (List B) :=
  w.reverseRecOn (some []) fun v a y =>
    y.bind fun y ↦ (T.nextWord q v).bind fun p ↦ (T.output p a).map fun z ↦ y ++ z

/-- **Function realized by a sequential transducer.** A sequential transducer realizes the
partial function $w \mapsto q_- * w$ from $A^*$ to $B^*$.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def realize (T : LeftSequentialTransducer A B Q) (w : List A) : Option (List B) :=
  T.outputWord T.start w

end LeftSequentialTransducer

/-- **Sequential function.** A partial function $\alpha : A^* \to B^*$ is sequential if it is
realized by a sequential transducer, which has a finite set of states.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def IsSequential {A B : Type*} (α : List A → Option (List B)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (T : LeftSequentialTransducer A B Q), T.realize = α

/-- **Subsequential transducer.** A subsequential transducer is a sequential transducer, with a
finite set $Q$ of states, together with a partial final output $\rho : Q \to B^*$. The fields do
not use that $Q$ is finite.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
structure SubsequentialTransducer (A B Q : Type*) [Finite Q]
    extends LeftSequentialTransducer A B Q where
  /-- The partial final output $\rho$. -/
  finalOutput : Q → Option (List B)

namespace SubsequentialTransducer

variable {A B Q : Type*} [Finite Q]

/-- **Function realized by a subsequential transducer.** A subsequential transducer realizes the
partial function $x \mapsto (q_- * x)\,\rho(q_- \cdot x)$ from $A^*$ to $B^*$.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def realize (T : SubsequentialTransducer A B Q) (x : List A) : Option (List B) :=
  (T.outputWord T.start x).bind fun y ↦
    (T.nextWord T.start x).bind fun p ↦ (T.finalOutput p).map fun r ↦ y ++ r

end SubsequentialTransducer

/-- **Subsequential function.** A partial function $\alpha : A^* \to B^*$ is subsequential if it
is realized by a subsequential transducer, which has a finite set of states.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def IsSubsequential {A B : Type*} (α : List A → Option (List B)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (T : SubsequentialTransducer A B Q), T.realize = α

/-- **Right sequential function.** A partial function $\alpha : A^* \to B^*$ is right sequential if
its reversal $x \mapsto \alpha(\tilde x)^\sim$ is sequential, where $\tilde w$ is the reversal of
a word $w$.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def IsRightSequential {A B : Type*} (α : List A → Option (List B)) : Prop :=
  IsSequential fun x ↦ (α x.reverse).map List.reverse

/-- **Distance of words.** The distance of words $u$ and $v$ is
$\|u, v\| = |u| + |v| - 2|u \wedge v|$, where $u \wedge v$ is their longest common prefix,
`Cslib.Algorithms.Lean.RadixTrie.commonPrefix u v`.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def wordDistance {A : Type*} [DecidableEq A] (u v : List A) : ℕ :=
  u.length + v.length - 2 * (Cslib.Algorithms.Lean.RadixTrie.commonPrefix u v).length

/-- **Bounded variation.** A partial function $\alpha : A^* \to B^*$ has bounded variation if for
every $k \ge 0$ there is $K \ge 0$ such that $u, v \in \mathrm{dom}(\alpha)$ and
$\|u, v\| \le k$ imply $\|\alpha(u), \alpha(v)\| \le K$.

Source: J. Berstel, *Transductions and Context-Free Languages*, Teubner (1979) (Section IV.2,
numbered as in the electronic edition of Chapters I–IV, 2007) (not read; unverified). -/
def HasBoundedVariation {A B : Type*} [DecidableEq A] [DecidableEq B]
    (α : List A → Option (List B)) : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, ∀ u v : List A, ∀ x y : List B, α u = some x → α v = some y →
    wordDistance u v ≤ k → wordDistance x y ≤ K

end Cslib.Automata
