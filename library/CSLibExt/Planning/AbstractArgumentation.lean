/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Abstract argumentation

An argumentation framework is a `Digraph A`: the type `A` supplies the arguments, and
`G.Adj a b` means that `a` attacks `b`. The relation need not be symmetric or irreflexive.
Neither the argument type nor the set of attackers of an argument has to be finite.
-/

@[expose] public section

namespace Cslib.Planning.Argumentation

variable {A : Type*} (G : Digraph A)

/-- In an argumentation framework `G` on an arbitrary set of arguments, the ordered pairs
of the attack relation are the edges of `G`. A set `S` attacks `b` if some member of `S`
attacks `b`.

Source: [P. M. Dung, *On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games*
(§2, Definition 2 and Remark 4)][dung1995acceptability] (not read; unverified). -/
def Attacks (S : Set A) (b : A) : Prop :=
  ∃ a ∈ S, G.Adj a b

/-- A set is conflict-free if no member attacks any member, including itself.

Source: [P. M. Dung, *On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games*
(§2, Definition 5)][dung1995acceptability] (not read; unverified). -/
def ConflictFree (S : Set A) : Prop :=
  ∀ a ∈ S, ¬ Attacks G S a

/-- An argument `a`, not necessarily in `S`, is acceptable with respect to `S` if `S` attacks
all attackers of `a`.

Source: [P. M. Dung, *On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games*
(§2, Definition 6)][dung1995acceptability] (not read; unverified). -/
def Acceptable (S : Set A) (a : A) : Prop :=
  ∀ b, G.Adj b a → Attacks G S b

/-- An admissible set is conflict-free and defends each of its members against every attacker.

Source: [P. M. Dung, *On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games*
(§2, Definition 6)][dung1995acceptability] (not read; unverified). -/
def Admissible (S : Set A) : Prop :=
  ConflictFree G S ∧ ∀ a ∈ S, Acceptable G S a

/-- A preferred extension is an admissible set maximal under inclusion among admissible sets.

Source: [P. M. Dung, *On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games*
(§2, Definition 7)][dung1995acceptability] (not read; unverified). -/
def PreferredExtension (S : Set A) : Prop :=
  Maximal (Admissible G) S

/-- A framework is finitary if each argument has only finitely many attackers.

Source: [P. M. Dung, *On the acceptability of arguments and its fundamental role in
nonmonotonic reasoning, logic programming and n-person games*
(§2, Definition 27, p. 330)][dung1995acceptability] (not read; unverified). -/
def Finitary : Prop :=
  ∀ a, {b | G.Adj b a}.Finite

/-- The empty set is admissible in every argumentation framework. -/
@[simp] theorem admissible_empty : Admissible G ∅ := by
  simp [Admissible, ConflictFree]

end Cslib.Planning.Argumentation
