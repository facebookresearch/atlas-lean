/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.EvolutionaryRegimes
public import Domains.Biology.Ecology.LGraphSuppressor.Basic

/-!
# Fitness-dependent transitions between amplification and suppression

Alcalde Cuesta, González Sequeiros and Lozano Rojo classify the connected graphs with at most
$10$ vertices by their evolutionary regime under the birth-death Moran process: amplifier or
suppressor of selection compared with the well-mixed population, and the fitness values at which
the regime changes. The regimes, transitions and counts of graphs up to isomorphism are those of
`Domains.Biology.Ecology.EvolutionaryRegimes`.

## Main statements

* `fitness_dependent_regime_transitions`: the fixation probability of a connected graph is a
  rational function of the fitness with rational coefficients, and equals the well-mixed one
  exactly for the regular graphs; the counts of regimes and transitions for orders $6$ and $7$,
  the prevalence of amplifiers among the graphs of order at most $7$ and of each order from $8$
  to $10$, graphs of orders $8$, $9$ and $10$ with two or three transitions, and the unique
  transition of the ℓ-graphs $\ell_N^{2,2}$, $7 \le N \le 15$.

## Implementation notes

* The source computes the fixation probabilities of the graphs of order at most $7$ exactly, as
  rational functions of the fitness, and those of order $8$ to $10$ numerically at the fitness
  values $0.25, 0.5, \dots, 10$ (and some from $10$ to $2000$); the statements for orders $8$ to
  $10$ are made here for every fitness value in the ranges, as in the source's text.
* That $\ell_6$, the graph `Domains.Biology.Ecology.LGraphSuppressor.lGraph 2`, is a suppressor for
  every fitness value $r > 1$ is `Domains.Biology.Ecology.LGraphSuppressor.lGraph_suppressor`; the
  statement here adds that no other connected graph of order $6$ is one.
* The "if" direction of item 2 is main's
  `Domains.Biology.Ecology.MoranPhaseTransition.fixationProb_of_isRegular`: on a connected regular
  graph with $N$ vertices and for $r > 0$, `BirthDeathMoran.fixationProb` equals
  `MathlibExt.Biology.PopulationGenetics.Moran.moranFixation r N 1`, which is `moranFixation r N`
  for $r \ne 1$.
* At $r = 1$, `moranFixation` is $0$ by the convention $x / 0 = 0$ (the well-mixed fixation
  probability there is $1/N$); item 2 compares the two fixation probabilities for $r > 0$,
  $r \ne 1$.

## References

* [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime transitions
  in structured populations* (Introduction; Materials and methods; Results, Table
  1)][alcaldecuesta2018regime].
-/

public section

namespace WantedExt.Biology.Ecology.EvolutionaryRegimesWanted

open Domains.Biology.Ecology.EvolutionaryRegimes
open Domains.Biology.Ecology.LGraphSuppressor (lGraph)

open Classical in
/-- **Fitness-dependent transitions between amplification and suppression.** Consider the
birth-death Moran process on a connected undirected graph $G$ with $N$ vertices, with a single
mutant of fitness $r > 0$, placed at a uniformly random vertex, among residents of fitness $1$:
an individual is chosen to reproduce with probability proportional to its fitness and its
offspring replaces a uniformly chosen neighbour. Let $\Phi_G(r)$ be the fixation probability of
the mutant and, for $r \ne 1$, $\Phi_0(r) = (1 - r^{-1})/(1 - r^{-N})$ that of the well-mixed
population of size $N$. For a set of fitness values $r > 0$, $r \ne 1$, $G$ is an amplifier of
selection if $\Phi_G(r) > \Phi_0(r)$ for all $r$ in it and a suppressor if
$\Phi_G(r) < \Phi_0(r)$ for all of them; $G$ has a unique transition from suppression to
amplification at $r_c > 1$ if it is a suppressor for $1 < r < r_c$ and an amplifier for
$r > r_c$, and a unique transition from amplification to suppression at $r_c$ if it is an
amplifier for $1 < r < r_c$ and a suppressor for $r > r_c$. Graphs are counted up to isomorphism,
and a graph is regular if all its vertices have the same degree. Then:

1. for every connected graph $G$, $\Phi_G$ is a rational function of the fitness with rational
   coefficients: there are polynomials $p$ and $q$ with rational coefficients such that
   $q(r) \ne 0$ and $\Phi_G(r) = p(r)/q(r)$ for every $r > 0$;
2. a connected graph $G$ has $\Phi_G(r) = \Phi_0(r)$ for every $r > 0$ with $r \ne 1$ if and only
   if $G$ is regular;
3. more than half of the non-regular connected graphs of order at most $7$ are amplifiers for all
   $r > 1$, and for each $8 \le N \le 10$ more than half of the non-regular connected graphs of
   order $N$ are amplifiers for all $1 < r \le 10$;
4. there are $112$ connected graphs of order $6$; five of them are regular; one of them, the
   ℓ-graph $\ell_6$ (a clique $K_4$ split into two halves, with an extra vertex joined to each
   half and the two extra vertices adjacent), is a suppressor for all $r > 1$, and no other is;
   and six have a unique transition from suppression to amplification;
5. there are $853$ connected graphs of order $7$; three of them are suppressors for all $r > 1$,
   $52$ have a unique transition from suppression to amplification, and three have a unique
   transition from amplification to suppression, at fitness values within $0.01$ of $4.98$,
   $6.37$ and $24.79$;
6. there is a connected graph of order $8$ with two transitions in $(1, 10)$, at some
   $r_1 < r_2$: a suppressor for $1 < r < r_1$, an amplifier for $r_1 < r < r_2$ and again a
   suppressor for $r_2 < r \le 10$; one of order $9$ with two transitions $r_1 < r_2$ in $(1, 10)$
   that is an amplifier, then a suppressor, then again an amplifier on the same intervals; and one
   of order $10$ with three transitions $r_1 < r_2 < r_3$ in $(1, 10)$ that is a suppressor for
   $1 < r < r_1$, an amplifier for $r_1 < r < r_2$, a suppressor for $r_2 < r < r_3$ and an
   amplifier for $r_3 < r \le 10$;
7. for $7 \le N \le 15$, the ℓ-graph $\ell_N^{2,2}$, a clique $K_{N-2}$ with two adjacent extra
   vertices joined to disjoint pairs of vertices of the clique, has a unique transition from
   suppression to amplification.

Source: [F. Alcalde Cuesta, P. González Sequeiros and Á. Lozano Rojo, *Evolutionary regime
transitions in structured populations* (Introduction, 3rd paragraph; Materials and methods:
"Mathematical model", after (9), and "Computation method", 1st paragraph; Results: first
paragraph, Table 1 and the paragraph after it; "Amplifiers and suppressors of order 7"; "Regime
transitions for ℓ-graphs", before Fig 6; "Amplifiers and suppressors of order 8 and more"; and
Discussion)][alcaldecuesta2018regime]. The source credits item 2 to the isothermal theorem of its
references [2–4], and the rationality of item 1 to its reference [7] and its S1 Text. Its
sentence before Fig 6 covers the graphs $\ell_N^{2,2}$ for $6 \le N \le 15$; for $N = 6$ the
graph $\ell_6^{2,2} = \ell_6$ is its suppressor for all $r > 1$ (Table 1 and the paragraph after
it), which item 4 states, and item 7 is stated for $7 \le N \le 15$. The source does not prove the
clauses on orders $8$ to $10$ (the second half of item 3 and item 6): it solves the linear system
(6) for those graphs numerically, at the fitness values $0.25, 0.5, \dots, 10$ and, for some
graphs, $10, 11, \dots, 2000$ (Materials and methods, Database; Results, first paragraph and
"Amplifiers and suppressors of order 8 and more"), and its Table 1 does not mark their counts of
suppressors and transitions as exact. -/
public theorem_wanted fitness_dependent_regime_transitions :
    (∀ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected →
      ∃ p q : Polynomial ℚ, ∀ r : ℝ, 0 < r → Polynomial.aeval r q ≠ 0 ∧
        Domains.Biology.Ecology.BirthDeathMoran.fixationProb G (fun _ => r) (fun _ => 1) =
          Polynomial.aeval r p / Polynomial.aeval r q) ∧
    (∀ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected →
      ((∀ r : ℝ, 0 < r → r ≠ 1 → fixationGap G r = 0) ↔ ∃ k, G.IsRegularOfDegree k)) ∧
    (∑ N ∈ Finset.range 8, connectedClassCount N (fun G => ¬∃ k, G.IsRegularOfDegree k)) <
      2 * ∑ N ∈ Finset.range 8, connectedClassCount N (fun G => IsAmplifierOn G (Set.Ioi 1)) ∧
    (∀ N : ℕ, 8 ≤ N → N ≤ 10 →
      connectedClassCount N (fun G => ¬∃ k, G.IsRegularOfDegree k) <
        2 * connectedClassCount N (fun G => IsAmplifierOn G (Set.Ioc 1 10))) ∧
    connectedClassCount 6 (fun _ => True) = 112 ∧
    connectedClassCount 6 (fun G => ∃ k, G.IsRegularOfDegree k) = 5 ∧
    (∀ G : SimpleGraph (Fin 6), G.Connected →
      (IsSuppressorOn G (Set.Ioi 1) ↔ Nonempty (G ≃g lGraph 2))) ∧
    connectedClassCount 6 (fun G => ∃ rc, HasUniqueSuppressorAmplifierTransitionAt G rc) = 6 ∧
    connectedClassCount 7 (fun _ => True) = 853 ∧
    connectedClassCount 7 (fun G => IsSuppressorOn G (Set.Ioi 1)) = 3 ∧
    connectedClassCount 7 (fun G => ∃ rc, HasUniqueSuppressorAmplifierTransitionAt G rc) = 52 ∧
    connectedClassCount 7 (fun G => ∃ rc, HasUniqueAmplifierSuppressorTransitionAt G rc) = 3 ∧
    (∃ (G₁ G₂ G₃ : SimpleGraph (Fin 7)) (r₁ r₂ r₃ : ℝ),
      G₁.Connected ∧ G₂.Connected ∧ G₃.Connected ∧
      HasUniqueAmplifierSuppressorTransitionAt G₁ r₁ ∧
      HasUniqueAmplifierSuppressorTransitionAt G₂ r₂ ∧
      HasUniqueAmplifierSuppressorTransitionAt G₃ r₃ ∧
      |r₁ - 4.98| < 1 / 100 ∧ |r₂ - 6.37| < 1 / 100 ∧ |r₃ - 24.79| < 1 / 100) ∧
    (∃ G : SimpleGraph (Fin 8), G.Connected ∧ ∃ r₁ r₂ : ℝ, 1 < r₁ ∧ r₁ < r₂ ∧ r₂ < 10 ∧
      IsSuppressorOn G (Set.Ioo 1 r₁) ∧ IsAmplifierOn G (Set.Ioo r₁ r₂) ∧
      IsSuppressorOn G (Set.Ioc r₂ 10)) ∧
    (∃ G : SimpleGraph (Fin 9), G.Connected ∧ ∃ r₁ r₂ : ℝ, 1 < r₁ ∧ r₁ < r₂ ∧ r₂ < 10 ∧
      IsAmplifierOn G (Set.Ioo 1 r₁) ∧ IsSuppressorOn G (Set.Ioo r₁ r₂) ∧
      IsAmplifierOn G (Set.Ioc r₂ 10)) ∧
    (∃ G : SimpleGraph (Fin 10), G.Connected ∧ ∃ r₁ r₂ r₃ : ℝ, 1 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      r₃ < 10 ∧ IsSuppressorOn G (Set.Ioo 1 r₁) ∧ IsAmplifierOn G (Set.Ioo r₁ r₂) ∧
      IsSuppressorOn G (Set.Ioo r₂ r₃) ∧ IsAmplifierOn G (Set.Ioc r₃ 10)) ∧
    ∀ N : ℕ, 7 ≤ N → N ≤ 15 → ∃ rc, HasUniqueSuppressorAmplifierTransitionAt (lGraphNM N 2 2) rc

end WantedExt.Biology.Ecology.EvolutionaryRegimesWanted
