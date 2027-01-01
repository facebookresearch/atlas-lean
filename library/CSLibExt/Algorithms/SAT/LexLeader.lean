/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Lex-leader constraints of a group of symmetries keep exactly one model in each orbit

How many solutions can a search skip without losing satisfiability? Let $P$ be a property of the
assignments $a : \{0, \dots, n - 1\} \to \{\mathrm{false}, \mathrm{true}\}$ of $n$ variables, for
instance satisfaction of a formula, and call a permutation $\sigma$ of the variables a symmetry of
$P$ when $P(a \circ \sigma)$ holds if and only if $P(a)$ does, for every assignment $a$. With the
words $a_0 a_1 \cdots a_{n-1}$ compared in lexicographic order, false before true, the lex-leader
constraints of a set $S$ of permutations ask that $a$ be at most each of its images $a \circ \sigma$
under $S$. For every set $S$ of symmetries, $P$ together with these constraints has a model if and
only if $P$ has one. For a group $G$ of symmetries of $P$, every orbit
$\{a \circ \sigma : \sigma \in G\}$ of a model $a$ contains exactly one model which satisfies all
the constraints of $G$.

**Setting.** An assignment of $n$ variables is a map $a$ from $\{0, \dots, n - 1\}$ to
$\{\mathrm{false}, \mathrm{true}\}$, and $a \circ \sigma$ gives variable $i$ the value of variable
$\sigma(i)$. In the words $a_0 a_1 \cdots a_{n-1}$ the first letter is the most significant.

* `IsLexLeader`: the assignment $a$ is at most each of its images $a \circ \sigma$ under a set $S$
  of permutations.
* `exists_isLexLeader_iff`: for every set $S$ of symmetries of $P$, some model of $P$ satisfies the
  constraints of $S$ if and only if $P$ has a model.
* `existsUnique_isLexLeader`: for a group $G$ of symmetries of $P$, every orbit of a model contains
  exactly one model which satisfies all the constraints of $G$.

## References

* J. Crawford, M. Ginsberg, E. Luks and A. Roy, *Symmetry-breaking predicates for search problems*,
  Proceedings of the Fifth International Conference on Principles of Knowledge Representation and
  Reasoning (KR 1996).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.LexLeader

/-- **The lex-leader constraints of a set $S$ of permutations of the variables: the assignment $a$
is at most each of its images $a \circ \sigma$ under $S$, the words $a_0 \cdots a_{n-1}$ compared in
lexicographic order, false before true.** For a set $S$ of permutations of $\{0, \dots, n - 1\}$, an
assignment $a : \{0, \dots, n - 1\} \to \{\mathrm{false}, \mathrm{true}\}$ satisfies the constraints
of $S$ when the word $a_0 \cdots a_{n-1}$ is at most the word of $a \circ \sigma$, the assignment
that gives variable $i$ the value $a_{\sigma(i)}$, for every $\sigma \in S$. Every assignment
satisfies the constraints of the empty set and of the identity.

Source: the lex-leader predicates of J. Crawford, M. Ginsberg, E. Luks and A. Roy,
*Symmetry-breaking predicates for search problems*, Proceedings of the Fifth International
Conference on Principles of Knowledge Representation and Reasoning (KR 1996), written here for a set
of permutations. -/
def IsLexLeader {n : ℕ} (S : Set (Equiv.Perm (Fin n))) (a : Fin n → Bool) : Prop :=
  ∀ σ ∈ S, List.ofFn a ≤ List.ofFn (a ∘ σ)

/-- **For every set $S$ of symmetries of a property $P$ of assignments, some model of $P$ is at most
each of its images $a \circ \sigma$ under $S$, with the words $a_0 a_1 \cdots a_{n-1}$ compared in
lexicographic order, false before true, if and only if $P$ has a model.** Let $P$ be a property of
the assignments of $n$ variables and $S$ a set of permutations of the variables such that
$P(a \circ \sigma)$ holds if and only if $P(a)$ does, for every $\sigma \in S$ and every assignment
$a$. Then some assignment satisfies $P$ and the lex-leader constraints of $S$ if and only if some
assignment satisfies $P$.

Source: J. Crawford, M. Ginsberg, E. Luks and A. Roy, *Symmetry-breaking predicates for search
problems*, Proceedings of the Fifth International Conference on Principles of Knowledge
Representation and Reasoning (KR 1996), in substance; derived here for every property of Boolean
assignments, with its proof. -/
theorem exists_isLexLeader_iff {n : ℕ} (P : (Fin n → Bool) → Prop) (S : Set (Equiv.Perm (Fin n)))
    (hS : ∀ σ ∈ S, ∀ a, P (a ∘ σ) ↔ P a) :
    (∃ a, P a ∧ IsLexLeader S a) ↔ ∃ a, P a := by
  refine ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ?_⟩
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image {a | P a} (fun a => List.ofFn a) (Set.toFinite _)
    ⟨a, ha⟩
  exact ⟨b, hb, fun σ hσ => hmin _ ((hS σ hσ b).2 hb)⟩

/-- **For a group $G$ of symmetries of a property $P$ of assignments, every orbit
$\{a \circ \sigma : \sigma \in G\}$ of a model $a$ contains exactly one model which satisfies all
the constraints of $G$, each assignment being at most each of its images under $G$ with the words
$a_0 a_1 \cdots a_{n-1}$ compared in lexicographic order, false before true.** Let $P$ be a property
of the assignments of $n$ variables and $G$ a subgroup of the permutations of the variables such
that $P(a \circ \sigma)$ holds if and only if $P(a)$ does, for every $\sigma \in G$ and every
assignment $a$. For every assignment $a$ with $P(a)$, there is exactly one assignment $b$ such that
$b = a \circ \sigma$ for some $\sigma \in G$, $P(b)$ holds, and $b$ satisfies the lex-leader
constraints of $G$.

Source: J. Crawford, M. Ginsberg, E. Luks and A. Roy, *Symmetry-breaking predicates for search
problems*, Proceedings of the Fifth International Conference on Principles of Knowledge
Representation and Reasoning (KR 1996), in substance; derived here for every property of Boolean
assignments, with its proof. -/
theorem existsUnique_isLexLeader {n : ℕ} (P : (Fin n → Bool) → Prop)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ∀ σ ∈ G, ∀ a, P (a ∘ σ) ↔ P a) (a : Fin n → Bool)
    (ha : P a) :
    ∃! b, (∃ σ ∈ G, b = a ∘ σ) ∧ P b ∧ IsLexLeader G b := by
  obtain ⟨b, ⟨σ, hσ, rfl⟩, hmin⟩ := Set.exists_min_image {b | ∃ σ ∈ G, b = a ∘ σ}
    (fun b => List.ofFn b) (Set.toFinite _) ⟨a, 1, G.one_mem, rfl⟩
  refine ⟨a ∘ σ, ⟨⟨σ, hσ, rfl⟩, (hG σ hσ a).2 ha, fun τ hτ => hmin _ ⟨σ * τ, G.mul_mem hσ hτ, ?_⟩⟩,
    ?_⟩
  · rw [Equiv.Perm.coe_mul]
    rfl
  · rintro b' ⟨⟨σ', hσ', rfl⟩, -, hlead⟩
    have h1 : List.ofFn (a ∘ σ) ≤ List.ofFn (a ∘ σ') :=
      hmin _ ⟨σ', hσ', rfl⟩
    have h2 : List.ofFn (a ∘ σ') ≤ List.ofFn (a ∘ σ) := by
      have := hlead (σ'⁻¹ * σ) (G.mul_mem (G.inv_mem hσ') hσ)
      rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc, Function.comp_assoc a,
        Equiv.Perm.coe_inv, Equiv.self_comp_symm, Function.comp_id] at this
    exact List.ofFn_injective (le_antisymm h2 h1)

end Cslib.Algorithms.SAT.LexLeader
