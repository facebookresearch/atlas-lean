/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Wei–Prater exact linearization and monotone relaxation for monomolecular systems

A reversible first-order (monomolecular) reaction network on species $A_1, \dots, A_N$ that
satisfies detailed balance at a positive concentration vector $c^*$ has a rate matrix $K$ that
is similar, through $D^{1/2} = \operatorname{diag}(\sqrt{c^*_1}, \dots, \sqrt{c^*_N})$, to a
symmetric negative semidefinite matrix. The eigenvalue $0$ of $K$ is simple with eigenvector
$c^*$, the other eigenvalues are real and negative, and every solution of $\dot c = Kc$ is an
explicit superposition of straight-line modes that relax monotonically to equilibrium.

Both statements below take $N = n + 1 \ge 1$ species, write $k_{ij}$ for the rate constant of
the step $A_j \to A_i$ when $i \ne j$ (the values $k_{ii}$ are not used), and assume:
the rate constants $k_{ij}$, $i \ne j$, are nonnegative; the network is reversible, that is,
$k_{ij} > 0$ exactly when $k_{ji} > 0$; the graph on $\{1, \dots, N\}$ with an edge between
$i \ne j$ whenever $k_{ij} > 0$ or $k_{ji} > 0$ is connected; and $c^* \in (0, \infty)^N$
satisfies detailed balance, $k_{ij} c^*_j = k_{ji} c^*_i$ for all $i \ne j$. The rate matrix
$K$ has entries $K_{ij} = k_{ij}$ for $i \ne j$ and $K_{jj} = -\sum_{l \ne j} k_{lj}$, so each
of its columns sums to $0$.

Source: N. Manz, Y. Holovatch and J. Tyson, *Julian Hirniak, an early proponent of periodic chemical
reactions*, Reaction Kinetics, Mechanisms and Catalysis 137 (2024), 2507–2538, pp. 2520–2521,
(26)–(30), which describe the symmetrization $D^{-1/2} K D^{1/2}$ and the quadratic-form argument of
J. Wei and C. D. Prater, *The structure and analysis of complex reaction systems*, Advances in
Catalysis 13 (1962), 203–392, pp. 364–371 (not read; unverified); and A. N. Gorban and I. V. Karlin,
*Method of invariant manifold for chemical kinetics*, arXiv:cond-mat/0207231v1 (2002), §2.6, which
credits the spectral decomposition of linear kinetic equations to Wei and Prater.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Matrix

/-- **Symmetrization of a detailed-balanced monomolecular network.** Let $N = n + 1$, let
$k_{ij}$ ($i \ne j$) be nonnegative rate constants of the steps $A_j \to A_i$ (the values
$k_{ii}$ are not used) such that $k_{ij} > 0$ exactly when $k_{ji} > 0$, such that the graph on
$\{1, \dots, N\}$ joining $i \ne j$ whenever $k_{ij} > 0$ or $k_{ji} > 0$ is connected, and let
$c^* \in (0, \infty)^N$ satisfy $k_{ij} c^*_j = k_{ji} c^*_i$ for all $i \ne j$. Let $K$ be the
rate matrix, $K_{ij} = k_{ij}$ for $i \ne j$ and $K_{jj} = -\sum_{l \ne j} k_{lj}$, and let
$S = D^{-1/2} K D^{1/2}$ with $D^{\pm 1/2} = \operatorname{diag}\bigl((c^*_1)^{\pm 1/2}, \dots,
(c^*_N)^{\pm 1/2}\bigr)$. Then $S$ is symmetric, $-S$ is positive semidefinite, $Sx = 0$ holds
exactly when $x$ is a real multiple of $(\sqrt{c^*_1}, \dots, \sqrt{c^*_N})$, and for every
$x \in \mathbb R^N$

$$x^{\mathsf T} S x = -\frac12 \sum_{i \ne j} k_{ij}\, c^*_j
  \Bigl(\frac{x_i}{\sqrt{c^*_i}} - \frac{x_j}{\sqrt{c^*_j}}\Bigr)^2 .$$

Source: N. Manz, Y. Holovatch and J. Tyson, *Julian Hirniak, an early proponent of periodic chemical
reactions*, Reaction Kinetics, Mechanisms and Catalysis 137 (2024), 2507–2538, pp. 2520–2521,
(26)–(30), crediting J. Wei and C. D. Prater, *The structure and analysis of complex reaction
systems*, Advances in Catalysis 13 (1962), 203–392, pp. 364–371 (not read; unverified). The source
works the quadratic form out for three species; it does not state the general identity or the kernel
in this form. -/
public theorem_wanted weiPrater_symmetrized_negSemidef {n : ℕ}
    (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (cstar : Fin (n + 1) → ℝ) :
    let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then -∑ l ∈ Finset.univ.erase j, k l j else k i j
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (fun i ↦ (Real.sqrt (cstar i))⁻¹) * K *
        Matrix.diagonal (fun i ↦ Real.sqrt (cstar i))
    (∀ i j : Fin (n + 1), i ≠ j → 0 ≤ k i j) →
    (∀ i j : Fin (n + 1), i ≠ j → (0 < k i j ↔ 0 < k j i)) →
    (SimpleGraph.fromRel fun i j : Fin (n + 1) ↦ 0 < k i j).Connected →
    (∀ i : Fin (n + 1), 0 < cstar i) →
    (∀ i j : Fin (n + 1), i ≠ j → k i j * cstar j = k j i * cstar i) →
      S.IsSymm ∧ (-S).PosSemidef ∧
      (∀ x : Fin (n + 1) → ℝ, S *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • fun i ↦ Real.sqrt (cstar i)) ∧
      ∀ x : Fin (n + 1) → ℝ,
        ∑ i, x i * (S *ᵥ x) i =
          -(1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
            k i j * cstar j * (x i / Real.sqrt (cstar i) - x j / Real.sqrt (cstar j)) ^ 2

/-- **Wei–Prater spectral decomposition and monotone relaxation.** Under the hypotheses of the
symmetrization statement ($N = n + 1$ species, nonnegative reversible rate constants $k_{ij}$
with a connected reaction graph, and $c^* \in (0, \infty)^N$ in detailed balance), with the rate
matrix $K$ ($K_{ij} = k_{ij}$ for $i \ne j$, $K_{jj} = -\sum_{l \ne j} k_{lj}$), write
$\langle u, w \rangle_{D^{-1}} = \sum_i u_i w_i / c^*_i$ and
$\lVert u \rVert_{D^{-1}} = \langle u, u \rangle_{D^{-1}}^{1/2}$. Then $K c^* = 0$, and $Kx = 0$
holds exactly when $x$ is a real multiple of $c^*$. Moreover there are real numbers
$\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$, all negative, and vectors
$v_1, \dots, v_n \in \mathbb R^N$ with $K v_m = \lambda_m v_m$,
$\langle v_m, v_{m'} \rangle_{D^{-1}} = 1$ if $m = m'$ and $0$ otherwise,
$\langle v_m, c^* \rangle_{D^{-1}} = 0$ and $\sum_i v_{m,i} = 0$, such that every differentiable
$c : \mathbb R \to \mathbb R^N$ with $\dot c(t) = K c(t)$ for all real $t$ has the following
properties, where $c_\infty = \bigl(\sum_i c_i(0) / \sum_i c^*_i\bigr)\, c^*$:

- $c(t) = c_\infty + \sum_{m=1}^{n} \langle c(0), v_m \rangle_{D^{-1}}\, e^{\lambda_m t}\, v_m$
  for every real $t$;
- the total amount is conserved: $\sum_i c_i(t) = \sum_i c_i(0)$ for every real $t$;
- straight-line reaction paths: if $c(0) = c_\infty + s v_m$ for some $m$ and some real $s$,
  then for every real $t$ there is a real $s'$ with $c(t) = c_\infty + s' v_m$;
- monotone relaxation: $t \mapsto \lVert c(t) - c_\infty \rVert_{D^{-1}}$ is nonincreasing on
  $\mathbb R$, and there are a real $C$ and a real $\mu > 0$ with
  $\lVert c(t) - c_\infty \rVert_{D^{-1}} \le C e^{-\mu t}$ for all $t \ge 0$.

For a single species ($n = 0$) there are no modes $v_m$.

Source: N. Manz, Y. Holovatch and J. Tyson, *Julian Hirniak, an early proponent of periodic chemical
reactions*, Reaction Kinetics, Mechanisms and Catalysis 137 (2024), 2507–2538, pp. 2520–2521,
(26)–(30), crediting J. Wei and C. D. Prater, *The structure and analysis of complex reaction
systems*, Advances in Catalysis 13 (1962), 203–392, pp. 364–371 (not read; unverified), for real,
nonpositive eigenvalues; and A. N. Gorban and I. V. Karlin, *Method of invariant manifold for
chemical kinetics*, arXiv:cond-mat/0207231v1 (2002), §2.6, crediting Wei and Prater with the
spectral decomposition of linear kinetic equations. The sources do not state the expansion of
solutions, the straight-line paths or the monotone relaxation in this form. -/
public theorem_wanted weiPrater_spectral_decomposition_and_relaxation {n : ℕ}
    (k : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (cstar : Fin (n + 1) → ℝ) :
    let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then -∑ l ∈ Finset.univ.erase j, k l j else k i j
    let ip : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ := fun u w ↦ ∑ i, u i * w i / cstar i
    (∀ i j : Fin (n + 1), i ≠ j → 0 ≤ k i j) →
    (∀ i j : Fin (n + 1), i ≠ j → (0 < k i j ↔ 0 < k j i)) →
    (SimpleGraph.fromRel fun i j : Fin (n + 1) ↦ 0 < k i j).Connected →
    (∀ i : Fin (n + 1), 0 < cstar i) →
    (∀ i j : Fin (n + 1), i ≠ j → k i j * cstar j = k j i * cstar i) →
      K *ᵥ cstar = 0 ∧
      (∀ x : Fin (n + 1) → ℝ, K *ᵥ x = 0 ↔ ∃ a : ℝ, x = a • cstar) ∧
      ∃ (lam : Fin n → ℝ) (v : Fin n → Fin (n + 1) → ℝ),
        (∀ m, K *ᵥ v m = lam m • v m) ∧
        (∀ m, lam m < 0) ∧
        Antitone lam ∧
        (∀ m m', ip (v m) (v m') = if m = m' then 1 else 0) ∧
        (∀ m, ip (v m) cstar = 0) ∧
        (∀ m, ∑ i, v m i = 0) ∧
        ∀ c : ℝ → Fin (n + 1) → ℝ,
          (∀ t, HasDerivAt c (K *ᵥ c t) t) →
            let cinf : Fin (n + 1) → ℝ := ((∑ i, c 0 i) / ∑ i, cstar i) • cstar
            (∀ t, c t = cinf + ∑ m, (ip (c 0) (v m) * Real.exp (lam m * t)) • v m) ∧
            (∀ t, ∑ i, c t i = ∑ i, c 0 i) ∧
            (∀ (m : Fin n) (s : ℝ), c 0 = cinf + s • v m →
              ∀ t, ∃ s' : ℝ, c t = cinf + s' • v m) ∧
            Antitone (fun t ↦ Real.sqrt (ip (c t - cinf) (c t - cinf))) ∧
            ∃ C μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t →
              Real.sqrt (ip (c t - cinf) (c t - cinf)) ≤ C * Real.exp (-μ * t)

end WantedExt.Chemistry.StoichiometricKinetics
