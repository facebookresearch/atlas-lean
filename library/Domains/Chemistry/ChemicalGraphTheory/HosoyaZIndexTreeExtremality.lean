/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Fib.Basic

import MathlibExt.Combinatorics.SimpleGraph.HosoyaIndexTreeExtremality

/-!
# Hosoya's $Z$-index tree extremality theorem

Thin domain wrapper specializing the generic simple-graph extremality theorems from
`MathlibExt.Combinatorics.SimpleGraph.HosoyaIndexTreeExtremality` to the computable
`hosoyaMatchingIndex` invariant in `Domains.Chemistry.ChemicalGraphTheory`.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

private def castPath {m k : ℕ} (h : m = k) :
    SimpleGraph.pathGraph m ≃g SimpleGraph.pathGraph k :=
  h ▸ SimpleGraph.Iso.refl

private theorem hosoyaMatchingIndex_eq_hosoyaIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : hosoyaMatchingIndex G = G.hosoyaIndex := by
  classical
  unfold hosoyaMatchingIndex SimpleGraph.hosoyaIndex
  congr 1
  ext M
  simp

/-- **Hosoya index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$ has Hosoya index $Z(K_{1,n-1}) = n$.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 2.2, Theorem 2), which gives $Z(S_n) = n$. -/
public theorem hosoyaMatchingIndex_starGraph (n : ℕ) (r : Fin n) :
    hosoyaMatchingIndex (SimpleGraph.starGraph r) = n := by
  rw [hosoyaMatchingIndex_eq_hosoyaIndex, SimpleGraph.hosoyaIndex_starGraph, Fintype.card_fin]

/-- **Hosoya index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Hosoya index $Z(P_n) = F_{n+1}$, where $F_0 = 0$, $F_1 = 1$ and
$F_{j+2} = F_{j+1} + F_j$ are the Fibonacci numbers.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 2.2, Theorem 2), which gives $Z(P_n) = F_{n+1}$ with $F_0 = 0$ and
$F_1 = 1$. The source does not treat $n = 0$, where both sides are $1$. -/
public theorem hosoyaMatchingIndex_pathGraph (n : ℕ) :
    hosoyaMatchingIndex (SimpleGraph.pathGraph n) = Nat.fib (n + 1) := by
  rw [hosoyaMatchingIndex_eq_hosoyaIndex, SimpleGraph.hosoyaIndex_pathGraph]

/-- **Hosoya's $Z$-index tree extremality theorem.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$,

$$n \le Z(T) \le F_{n+1},$$

where $Z$ is the Hosoya index, the number of matchings of $T$ with the empty one included, and
$F_{n+1}$ is the Fibonacci number with $F_0 = 0$ and $F_1 = 1$. For $n \ge 4$, equality on the
left holds if and only if $T$ is isomorphic to a star $K_{1,n-1}$, and equality on the right if
and only if $T$ is isomorphic to the path $P_n$ on $0, \dots, n - 1$. For $n \le 3$, $T$ is
isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and both bounds are equalities.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the Merrifield-Simmons
index: a survey of results and techniques*, Acta Applicandae Mathematicae 112(3) (2010) 323–346,
https://doi.org/10.1007/s10440-010-9575-5; read in the authors' preprint (Section 2.2, Theorem 2,
with the convention stated at the start of Section 2 that the extremal graphs of its theorems
are unique unless stated otherwise), which states that among trees on $n$ vertices the star
minimizes and the path maximizes $Z$, crediting I. Gutman (1977) and I. Gutman and O. E. Polansky
(1986). The source does not state the case $n \le 3$. -/
public theorem extremal_hosoyaMatchingIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) :
    n ≤ hosoyaMatchingIndex T ∧ hosoyaMatchingIndex T ≤ Nat.fib (n + 1) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = Nat.fib (n + 1) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        hosoyaMatchingIndex T = n ∧ hosoyaMatchingIndex T = Nat.fib (n + 1)) := by
  obtain ⟨hlow, hupp, hstar, hpath, hle3⟩ := SimpleGraph.extremal_hosoyaIndex_of_isTree T hT
  have hZ : hosoyaMatchingIndex T = T.hosoyaIndex := hosoyaMatchingIndex_eq_hosoyaIndex T
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hp : SimpleGraph.pathGraph (Fintype.card (Fin n)) ≃g SimpleGraph.pathGraph n :=
    castPath hcard
  refine ⟨by rw [hZ]; rwa [hcard] at hlow, by rw [hZ]; rwa [hcard] at hupp, ?_, ?_, ?_⟩
  · intro hn4
    simpa only [hZ, hcard] using hstar (hcard.symm ▸ hn4)
  · intro hn4
    have h4 := hpath (hcard.symm ▸ hn4)
    rw [hZ]
    refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
    · obtain ⟨e⟩ := h4.mp (by rw [heq, hcard])
      exact ⟨e.trans hp⟩
    · simpa only [hcard] using h4.mpr ⟨e.trans hp.symm⟩
  · intro hn3
    obtain ⟨hs, ⟨e⟩, h1, h2⟩ := hle3 (hcard.symm ▸ hn3)
    exact ⟨hs, ⟨e.trans hp⟩, by rw [hZ, h1, hcard], by rw [hZ, h2, hcard]⟩

end WantedExt.Chemistry.ChemicalGraphTheory
