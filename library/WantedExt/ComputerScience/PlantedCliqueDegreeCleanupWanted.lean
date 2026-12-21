/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique

/-!
# Exact recovery of a planted clique by degree cleanup

The analysis of the second stage of Algorithm A of Alon, Krivelevich and Sudakov: a vector close
to the scaled clique indicator $z$ puts most of the clique among its $k$ largest coordinates in
absolute value, and in the planted-clique model the vertices with at least $3k/4$ neighbours
among those coordinates are almost surely exactly the clique.

## References

* Noga Alon, Michael Krivelevich and Benny Sudakov, *Finding a large hidden clique in a random
  graph*, Random Structures & Algorithms 13(3–4), 1998, Section 2.1 (Algorithm A) and
  Section 2.2 (last two paragraphs), <https://www.math.tau.ac.il/~nogaa/PDFS/clique3.pdf>.
-/

open Filter Topology MeasureTheory Asymptotics

namespace SimpleGraph

@[expose] public section

open Classical in
/-- **Exact recovery of a planted clique by degree cleanup.** The statement has two parts.

First part (deterministic). Let $G$ be a graph on `Fin n` containing a clique $Q$ of size
$k = |Q|$, with $k < n/6$, and let $z_v = n - k$ for $v \in Q$ and $z_v = -k$ for $v \notin Q$.
Let $x = c\,(z - d)$ with $c \ne 0$ and $\sum_v d_v^2 \le k n^2 / 60$. Then every set $W$ of $k$
vertices such that $|x_v| \le |x_u|$ for all $u \in W$ and $v \notin W$ (a set of $k$ coordinates
of $x$ largest in absolute value, ties broken in any way) satisfies $|W \cap Q| \ge 5k/6$. The
clique hypothesis is part of the setting of the source.

Second part (almost sure). Let $k_n$ be a sequence of sizes with $k_n \ge 10\sqrt n$ for all
large $n$ and $k_n = O(\sqrt{n \log n})$. For each $n$ draw $Q$ uniformly among the $k_n$-subsets
of `Fin n` and then $G$ from the conditional law of `plantedCliqueModel n` given $Q$, that is
$G(n, 1/2)$ with every edge inside $Q$ added. The probability of the event below is written as
the average over all $k_n$-subsets $Q$ of its conditional probability given $Q$. Then there is a
sequence $\varepsilon_n \to 0$ such that, with probability tending to $1$, for all $c \ne 0$,
all $d$ with $\sum_v d_v^2 \le k_n n^2 / 60$, $x = c\,(z - d)$ (with $z$ built from $Q$ and
$k_n$ as above) and every set $W$ of $k_n$ coordinates of $x$ largest in absolute value:
every vertex outside $Q$ has at most $(1 + \varepsilon_n) k_n / 2 + k_n / 6$ and fewer than
$3k_n/4$ neighbours in $W$, every vertex of $Q$ has at least $3k_n/4$ neighbours in $W$, and the
set of vertices with at least $3k_n/4$ neighbours in $W$ is exactly $Q$.

Source: N. Alon, M. Krivelevich and B. Sudakov, *Finding a large hidden clique in a random
graph*, Random Structures & Algorithms 13 (1998), Section 2.1 (Algorithm A) and Section 2.2,
penultimate paragraph for the first part and last paragraph for the second. -/
public theorem_wanted plantedCliqueModel_topK_degreeCleanup :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (c : ℝ) (d x : Fin n → ℝ)
        (W : Finset (Fin n)),
      G.IsNClique Q.card Q → (Q.card : ℝ) < n / 6 → c ≠ 0 →
      ∑ v, d v ^ 2 ≤ Q.card * (n : ℝ) ^ 2 / 60 →
      (∀ v, x v = c * ((if v ∈ Q then (n : ℝ) - Q.card else -(Q.card : ℝ)) - d v)) →
      W.card = Q.card → (∀ u ∈ W, ∀ v ∉ W, |x v| ≤ |x u|) →
      5 * (Q.card : ℝ) / 6 ≤ (W ∩ Q).card) ∧
    ∀ k : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 10 * Real.sqrt n ≤ (k n : ℝ)) →
      (fun n : ℕ => (k n : ℝ)) =O[atTop] (fun n : ℕ => Real.sqrt (n * Real.log n)) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => ((n.choose (k n) : ℕ) : ℝ)⁻¹ *
          ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard (k n),
            ((plantedCliqueModel n).conditionalLaw Q).toMeasure.real
              {G | ∀ (c : ℝ) (d x : Fin n → ℝ) (W : Finset (Fin n)), c ≠ 0 →
                ∑ v, d v ^ 2 ≤ k n * (n : ℝ) ^ 2 / 60 →
                (∀ v, x v = c * ((if v ∈ Q then (n : ℝ) - k n else -(k n : ℝ)) - d v)) →
                W.card = k n → (∀ u ∈ W, ∀ v ∉ W, |x v| ≤ |x u|) →
                (∀ v ∉ Q, ((W.filter (G.Adj v)).card : ℝ) ≤ (1 + ε n) * k n / 2 + k n / 6 ∧
                  ((W.filter (G.Adj v)).card : ℝ) < 3 * k n / 4) ∧
                (∀ v ∈ Q, 3 * (k n : ℝ) / 4 ≤ (W.filter (G.Adj v)).card) ∧
                Finset.univ.filter (fun v => 3 * (k n : ℝ) / 4 ≤ (W.filter (G.Adj v)).card) = Q})
          atTop (𝓝 1)

end

end SimpleGraph
