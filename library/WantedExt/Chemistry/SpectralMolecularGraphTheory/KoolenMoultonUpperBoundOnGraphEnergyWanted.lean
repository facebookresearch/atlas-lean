/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Koolen–Moulton upper bounds on graph energy

Upper bounds on the energy of a graph in terms of its numbers of vertices and edges, and in terms
of its number of vertices alone, with their cases of equality.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Koolen–Moulton bound.** Let $G$ be a finite simple graph with $n$ vertices, $m$ edges and
$n \le 2m$, let $d = 2m/n$ be its average degree, read as $0$ when $n = 0$, and let $E(G)$ be its
energy. Then $(n - 1)(2m - d^2) \ge 0$ and $E(G) \le d + \sqrt{(n - 1)(2m - d^2)}$. Equality
holds if and only if every vertex of $G$ has degree $1$, or $G$ is complete, or $G$ is connected,
not complete and strongly regular of degree $d$ with every adjacency eigenvalue other than $d$ of
absolute value $\sqrt{(2m - d^2)/(n - 1)}$.

Source: [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.15, Exercise 9(i), pp. 64–65)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=74),
crediting J. H. Koolen and V. Moulton (Adv. Appl. Math. 26, 2001), as
$E(G) \le \bar k + \sqrt{\bar k (n - \bar k)(n - 1)}$ for average degree $\bar k \ge 1$, with
equality exactly for $\frac{n}{2} K_2$, $K_n$ and the strongly regular graphs with
$\lambda = \mu = k(k - 1)/(n - 1)$; the cited source does not prove the case of equality in the
form above. -/
public theorem_wanted koolenMoulton_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ 2 * G.edgeFinset.card →
      let n : ℝ := Fintype.card V
      let m : ℝ := G.edgeFinset.card
      let d : ℝ := 2 * m / n
      0 ≤ (n - 1) * (2 * m - d ^ 2) ∧
        graphEnergy G ≤ d + Real.sqrt ((n - 1) * (2 * m - d ^ 2)) ∧
        (graphEnergy G = d + Real.sqrt ((n - 1) * (2 * m - d ^ 2)) ↔
          G.IsRegularOfDegree 1 ∨ G = ⊤ ∨
            (G.Connected ∧ G ≠ ⊤ ∧
              (∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ ∧ (k : ℝ) = d) ∧
              ∀ v : V, adjEigenvalues G v ≠ d →
                |adjEigenvalues G v| = Real.sqrt ((2 * m - d ^ 2) / (n - 1))))

/-- **Koolen–Moulton absolute bound.** Every finite simple graph $G$ on $n \ge 1$ vertices has
energy $E(G) \le \frac{n}{2}(1 + \sqrt{n})$. Equality holds if and only if $n = 4$ and $G$ is
complete, or $G$ is not complete and strongly regular with parameters
$\big(n, \frac{n + \sqrt{n}}{2}, \frac{n + 2\sqrt{n}}{4}, \frac{n + 2\sqrt{n}}{4}\big)$.
A graph of the latter kind has $n = s^2$ for an even integer $s \ge 4$, so $n \ge 16$.

Source: [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.15, Exercise 9(ii), p. 65)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=75),
crediting J. H. Koolen and V. Moulton (Adv. Appl. Math. 26, 2001), with equality for the
strongly regular graphs with $k = (n + \sqrt{n})/2$ and $\lambda = \mu = (n + 2\sqrt{n})/4$;
the cited source does not prove the case $K_4$ or the form $n = s^2$. -/
public theorem_wanted koolenMoulton_absolute_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < Fintype.card V →
    let n : ℝ := Fintype.card V
    graphEnergy G ≤ n / 2 * (1 + Real.sqrt n) ∧
      (graphEnergy G = n / 2 * (1 + Real.sqrt n) ↔
        (Fintype.card V = 4 ∧ G = ⊤) ∨
          (G ≠ ⊤ ∧ ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ ∧
            (k : ℝ) = (n + Real.sqrt n) / 2 ∧ (ℓ : ℝ) = (n + 2 * Real.sqrt n) / 4 ∧
            (μ : ℝ) = (n + 2 * Real.sqrt n) / 4)) ∧
      ((G ≠ ⊤ ∧ ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ ∧
          (k : ℝ) = (n + Real.sqrt n) / 2 ∧ (ℓ : ℝ) = (n + 2 * Real.sqrt n) / 4 ∧
          (μ : ℝ) = (n + 2 * Real.sqrt n) / 4) →
        ∃ s : ℕ, Fintype.card V = s ^ 2 ∧ Even s ∧ 4 ≤ s)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
