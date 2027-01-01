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

import MathlibExt.Combinatorics.SimpleGraph.EstradaIndex

/-!
# Deng's extremal Estrada index theorem for trees

Among trees with $n$ vertices, the Estrada index $\sum_i e^{\lambda_i}$ of the adjacency
spectrum is minimized by the path and maximized by the star, and for $n \ge 4$ only by them.

## Main results

* `WantedExt.Chemistry.ChemicalGraphTheory.estradaSpectralIndex_pathGraph`: closed-form Estrada
  index of the path graph $P_n$.
* `WantedExt.Chemistry.ChemicalGraphTheory.estradaSpectralIndex_starGraph`: closed-form Estrada
  index of the star graph $K_{1,n-1}$ for $n \ge 2$.
* `WantedExt.Chemistry.ChemicalGraphTheory.extremal_estradaSpectralIndex_of_isTree`: for any
  $n$-vertex tree $T$, $\mathrm{EE}(P_n) \le \mathrm{EE}(T) \le \mathrm{EE}(K_{1,n-1})$, with
  strict inequalities outside isomorphism classes for $n \ge 4$.

## References

* [H. Deng, *A Proof of a Conjecture on the Estrada Index*][deng2009proof].
* [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*][brouwerhaemers2011spectra].
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Estrada index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has

$$EE(P_n) = \sum_{j=1}^{n} \exp\left(2 \cos \frac{\pi j}{n + 1}\right);$$

for $n = 0$ both sides are $0$.

Sources: [H. Deng, *A Proof of a Conjecture on the Estrada Index* (p. 599)][deng2009proof], for
the definition of $EE$; [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*
(Section 1.4.4, p. 9)][brouwerhaemers2011spectra], for the adjacency eigenvalues
$2 \cos(\pi j/(n + 1))$, $j = 1, \dots, n$, of $P_n$. The formula is the definition evaluated at
these eigenvalues. -/
public theorem estradaSpectralIndex_pathGraph (n : ℕ) :
    estradaSpectralIndex (SimpleGraph.pathGraph n) =
      ∑ j ∈ Finset.range n,
        Real.exp (2 * Real.cos (Real.pi * ((j : ℝ) + 1) / ((n : ℝ) + 1))) :=
  SimpleGraph.estradaIndex_pathGraph n

/-- **Estrada index of the star.** For $n \ge 2$ and every vertex $r$ of the vertex set
$\{0, \dots, n - 1\}$, the star $K_{1,n-1}$ with centre $r$ has

$$EE(K_{1,n-1}) = n - 2 + 2 \cosh \sqrt{n - 1}.$$

Sources: [H. Deng, *A Proof of a Conjecture on the Estrada Index* (p. 599)][deng2009proof], for
the definition of $EE$; [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*
(Section 1.4.2, p. 8)][brouwerhaemers2011spectra], for the adjacency eigenvalues $\pm\sqrt{mn}$
and $0$, with multiplicity $m + n - 2$, of $K_{m,n}$. The formula is the definition evaluated at
these eigenvalues with $m = 1$. -/
public theorem estradaSpectralIndex_starGraph (n : ℕ) (r : Fin n) (hn : 2 ≤ n) :
    estradaSpectralIndex (SimpleGraph.starGraph r) =
      (n : ℝ) - 2 + 2 * Real.cosh (Real.sqrt ((n : ℝ) - 1)) :=
  (SimpleGraph.estradaIndex_starGraph r (by simpa using hn)).trans (by simp)

/-- **Deng's extremal Estrada index theorem for trees.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$, and every vertex $r$,

$$EE(P_n) \le EE(T) \le EE(K_{1,n-1}),$$

where $EE$ is the Estrada index, $P_n$ is the path on $0, \dots, n - 1$ and $K_{1,n-1}$ is the
star with centre $r$. For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic
to $P_n$, and equality on the right if and only if $T$ is isomorphic to a star $K_{1,n-1}$. For
$n \le 3$, $T$ is isomorphic both to $P_n$ and to a star $K_{1,n-1}$.

Source: [H. Deng, *A Proof of a Conjecture on the Estrada Index*
(Theorem 5, p. 604)][deng2009proof], which states the displayed strict chain
$EE(P_n) < EE(T) < EE(S_n)$ for every tree $T$ on $n$ vertices other than the path $P_n$ and the
star $S_n$; its upper-bound argument on pp. 604–605 (repeating Transformation I via Lemma 2) also
applies to $T = P_n$ when $n \ge 4$. The source does not state the case $n \le 3$. -/
public theorem extremal_estradaSpectralIndex_of_isTree
    (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (r : Fin n)
    (hT : T.IsTree) :
    estradaSpectralIndex (SimpleGraph.pathGraph n) ≤ estradaSpectralIndex T ∧
      estradaSpectralIndex T ≤ estradaSpectralIndex (SimpleGraph.starGraph r) ∧
      (4 ≤ n →
        (estradaSpectralIndex T = estradaSpectralIndex (SimpleGraph.pathGraph n) ↔
          Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (4 ≤ n →
        (estradaSpectralIndex T = estradaSpectralIndex (SimpleGraph.starGraph r) ↔
          ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (n ≤ 3 →
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
          ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := SimpleGraph.extremal_estradaIndex_of_isTree T r hT
  have hP : (SimpleGraph.pathGraph (Fintype.card (Fin n))).estradaIndex =
      (SimpleGraph.pathGraph n).estradaIndex := by
    rw [SimpleGraph.estradaIndex_pathGraph, SimpleGraph.estradaIndex_pathGraph, Fintype.card_fin]
  rw [hP] at h1 h3
  simp only [Fintype.card_fin] at h1 h2 h3 h4 h5
  let eP : SimpleGraph.pathGraph (Fintype.card (Fin n)) ≃g SimpleGraph.pathGraph n :=
    { toEquiv := finCongr (Fintype.card_fin n)
      map_rel_iff' := fun {a b} => by simp [SimpleGraph.pathGraph_adj] }
  have hpIff : Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card (Fin n))) ↔
      Nonempty (T ≃g SimpleGraph.pathGraph n) :=
    ⟨fun ⟨e⟩ => ⟨e.trans eP⟩, fun ⟨e⟩ => ⟨e.trans eP.symm⟩⟩
  refine ⟨h1, h2, ?_, h4, ?_⟩
  · intro hn4
    rw [← hpIff]
    exact h3 hn4
  · intro hn3
    obtain ⟨hp, hs⟩ := h5 hn3
    exact ⟨hpIff.mp hp, hs⟩

end WantedExt.Chemistry.ChemicalGraphTheory
