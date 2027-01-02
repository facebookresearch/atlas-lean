/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.WithOne.Basic

/-!
# Identities of semigroups as pairs of words

Words are lists of letters `0, 1, 2, …`; the value of a word in a semigroup `S` is taken in
`WithOne S`, so that contexts may be empty.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities

/-- The value of the word `w` at the assignment `x`, in `S` with a unit adjoined. -/
def ev {S : Type} [Semigroup S] (x : ℕ → S) (w : List ℕ) : WithOne S :=
  (w.map fun i => (x i : WithOne S)).prod

/-- `S` satisfies the identity `u = v`: both words have the same value at every assignment. -/
def Sat (S : Type) [Semigroup S] (u v : List ℕ) : Prop :=
  ∀ x : ℕ → S, ev x u = ev x v

/-- `T` satisfies every identity of `S` in the letters `0, …, N - 1`. -/
def Follows (N : ℕ) (S T : Type) [Semigroup S] [Semigroup T] : Prop :=
  ∀ u v : List ℕ, (∀ i ∈ u, i < N) → (∀ i ∈ v, i < N) → Sat S u v → Sat T u v

/-- `S` has a basis of identities in few letters: for some `N`, every semigroup that satisfies the
identities of `S` in the letters `0, …, N - 1` satisfies all identities of `S`. -/
def FewLetterBased (S : Type) [Semigroup S] : Prop :=
  ∃ N : ℕ, ∀ (T : Type) [Semigroup T], Follows N S T → ∀ u v, Sat S u v → Sat T u v

end MathlibExt.Algebra.SemigroupIdentities
