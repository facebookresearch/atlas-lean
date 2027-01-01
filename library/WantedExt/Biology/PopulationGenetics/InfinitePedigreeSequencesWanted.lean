/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
public import MathlibExt.Dynamics.EventuallyPeriodicSequence

/-!
# Sex sequences in infinite pedigrees
-/

public section

namespace Domains.Biology.PopulationGenetics.InfinitePedigree

universe u

/-- **Unavoidable and avoidable sex sequences.** Let $n$ be a natural number. Consider an
infinite directed graph with edges from parents to children, finitely many parentless vertices
and finitely many children per vertex. Real birthdates increase strictly along edges, and only
finitely many vertices are born by any given real date. Each edge carries one of $n$ labels,
numbered from zero. Every vertex with a parent has an incoming edge of each label. There is no
such population for $n=0$.

A line realizes a sequence $s$ if it consists of vertices $v_0,v_1,\ldots$ with an edge from
$v_i$ to $v_{i+1}$ labelled $s_i$ for every $i\ge 0$. Alexander's claims are:

* Every such population realizes every eventually periodic sequence (one with a positive
  period after a finite prefix). In fact there is a single set $S$ closed under taking parents
  such that each such sequence has a realizing line in $S$ on which every member of $S$ has a
  descendant, reached by a nonempty directed path.
* For two labels there exist a sequence with no three consecutive labels equal and a population
  in which no line realizes that sequence.

Source: [Samuel Alexander, *Biologically Unavoidable Sequences* (arXiv:1212.0186, §1 Definitions
1–2, §2 Lemma 2, Definition 4, Proposition 5, Theorem 6 and Corollary 7, §3 Definition 6,
Proposition 11 and Corollary 12, §4 corollary on blocks of length
at most 2) (not read; unverified)][alexander2013unavoidable]. -/
theorem_wanted eventuallyPeriodic_unavoidable_and_exists_avoidable_binary :
    let isPopulation {V : Type u} {n : ℕ} (G : Digraph V) (t : V → ℝ)
        (g : ∀ x y, G.Adj x y → Fin n) : Prop :=
      Infinite V ∧ {y | ¬ ∃ x, G.Adj x y}.Finite ∧
      (∀ x, {y | G.Adj x y}.Finite) ∧ (∀ r, {x | t x ≤ r}.Finite) ∧
      (∀ x y, G.Adj x y → t x < t y) ∧
      ∀ y, (∃ x, G.Adj x y) → ∀ a : Fin n, ∃ (x : V) (h : G.Adj x y), g x y h = a
    let realizes {V : Type u} {n : ℕ} (G : Digraph V) (g : ∀ x y, G.Adj x y → Fin n)
        (s : ℕ → Fin n) (v : ℕ → V) : Prop :=
      ∀ i, ∃ h : G.Adj (v i) (v (i + 1)), g _ _ h = s i
    (∀ (n : ℕ) (V : Type u) (G : Digraph V) (t : V → ℝ) (g : ∀ x y, G.Adj x y → Fin n),
      isPopulation G t g → ∃ S : Set V, (∀ x y, G.Adj x y → y ∈ S → x ∈ S) ∧
        ∀ s : ℕ → Fin n, MetaMathlibExt.IsEventuallyPeriodic s →
          ∃ v : ℕ → V, realizes G g s v ∧ (∀ i, v i ∈ S) ∧
            ∀ x ∈ S, ∃ i, Relation.TransGen G.Adj x (v i)) ∧
    (∃ s : ℕ → Fin 2, (∀ i, ¬(s i = s (i + 1) ∧ s (i + 1) = s (i + 2))) ∧
      ∃ (V : Type u) (G : Digraph V) (t : V → ℝ) (g : ∀ x y, G.Adj x y → Fin 2),
        isPopulation G t g ∧ ¬∃ v : ℕ → V, realizes G g s v)

end Domains.Biology.PopulationGenetics.InfinitePedigree
