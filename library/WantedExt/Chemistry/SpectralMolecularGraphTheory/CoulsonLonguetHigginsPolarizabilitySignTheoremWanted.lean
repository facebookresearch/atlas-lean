/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
public import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

/-!
# Coulson–Longuet-Higgins alternant polarizability sign theorem

In an alternant hydrocarbon without nonbonding orbitals, the atom–atom polarizabilities of the
Hückel model with atom-dependent Coulomb integrals have signs fixed by the starring of the
atoms.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- **Coulson–Longuet-Higgins polarizability sign theorem.** Let $G$ be a finite simple graph with
$n \ge 2$ vertices that is bipartite with parts $S$ and its complement, with nonsingular adjacency
matrix $A$; let $\varepsilon_r = 1$ for $r \in S$ and $\varepsilon_r = -1$ otherwise; and let
$\alpha_0$ and $\beta < 0$ be real. For $\alpha \in \mathbb{R}^V$ let
$H(\alpha) = \operatorname{diag}(\alpha) + \beta A$. Then there are $\delta > 0$ and functions
$q_r$ on $\mathbb{R}^V$, one for each vertex $r$, such that on the open box $B$ of the $\alpha$
with $|\alpha_s - \alpha_0| < \delta$ for every vertex $s$:

* for every $\alpha \in B$ and every real orthogonal $U$ and real $\mu$ with
  $H(\alpha) = U \operatorname{diag}(\mu) U^{\top}$, some set $O$ of exactly $n/2$ indices has
  $\mu_i < \mu_j$ for all $i \in O$ and $j \notin O$; and for every set $O$ of exactly $n/2$
  indices with $\mu_i \le \mu_j$ for all $i \in O$ and $j \notin O$, and every vertex $r$,
  $q_r(\alpha) = 2 \sum_{i \in O} U_{ri}^2$ (the $\pi$-electron charge of atom $r$ when $n$
  electrons fill the $n/2$ lowest orbitals of $H(\alpha)$);
* each $q_r$ is infinitely differentiable on $B$.

Moreover, let $\pi_{rs}$ be the derivative of $q_r$ at the point $(\alpha_0, \dots, \alpha_0)$
in the direction of the coordinate vector of $s$, and take any real orthogonal $U$ and real $\mu$
with $A = U \operatorname{diag}(\mu) U^{\top}$. For $t > 0$ let
$K_t = U \operatorname{diag}(k_t(\mu_i)) U^{\top}$, where $k_t(x) = e^{-tx}$ for $x > 0$ and
$k_t(x) = 0$ otherwise. Then:

* for all vertices $r$ and $s$, $t \mapsto (K_t)_{rs}^2$ is integrable on $(0, \infty)$ and
  $\pi_{rs} = \frac{4 \varepsilon_r \varepsilon_s}{\beta} \int_0^\infty (K_t)_{rs}^2\,dt$;
* $\pi_{rs} = \pi_{sr}$; $\pi_{rs} \le 0$ when $r$ and $s$ lie in the same part;
  $\pi_{rs} \ge 0$ when they lie in different parts; and $\pi_{rr} < 0$;
* $\pi_{rs} = 0$ if and only if $(Q_\nu)_{rs} = 0$ for every $\nu > 0$, where
  $Q_\nu = U \operatorname{diag}(c_i) U^{\top}$ with $c_i = 1$ if $\mu_i = \nu$ and $c_i = 0$
  otherwise is the orthogonal projection onto the eigenspace of $A$ for $\nu$ (zero when $\nu$ is
  not an eigenvalue).

Source: [V. Gineityte, *Perturbational non-canonical theory of molecular orbitals and its applications*, arXiv:1803.03156v1, 2018 (§3.2, Eq. (3.2.1), pp. 37–38)](https://arxiv.org/pdf/1803.03156v1#page=37),
crediting C. A. Coulson and H. C. Longuet-Higgins (Proc. R. Soc. Lond. A 192, 1947, and A 193,
1948), where the atom–atom polarizabilities of an alternant hydrocarbon are the derivatives of
the charges with respect to the Coulomb parameters, and their signs follow the rule of
alternating polarity; the cited source does not prove the integral formula, the case
$\pi_{rs} = 0$, or smoothness on a box. -/
public theorem_wanted coulsonLonguetHiggins_polarizability {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (α₀ β : ℝ) :
    G.IsBipartiteWith S Sᶜ → 2 ≤ Fintype.card V → (G.adjMatrix ℝ).det ≠ 0 → β < 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ q : (V → ℝ) → V → ℝ,
        (∀ α : V → ℝ, (∀ s : V, |α s - α₀| < ε) →
          ∀ (U : Matrix V V ℝ) (μ : V → ℝ),
            IsOrthonormalEigendecomposition (coulombVariedHuckelMatrix (G.adjMatrix ℝ) β α) U μ →
              (∃ O : Finset V, 2 * O.card = Fintype.card V ∧ ∀ i ∈ O, ∀ j ∉ O, μ i < μ j) ∧
              ∀ O : Finset V, 2 * O.card = Fintype.card V → (∀ i ∈ O, ∀ j ∉ O, μ i ≤ μ j) →
                ∀ r : V, q α r = 2 * ∑ i ∈ O, U r i ^ 2) ∧
        (∀ r : V, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun α : V → ℝ => q α r)
          {α : V → ℝ | ∀ s : V, |α s - α₀| < ε}) ∧
        ∀ (U : Matrix V V ℝ) (μ : V → ℝ), IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
          let kernel : ℝ → V → V → ℝ := fun t r s =>
            spectralCalculus U μ (fun x => if 0 < x then Real.exp (-(t * x)) else 0) r s
          let pol : V → V → ℝ := fun r s =>
            fderiv ℝ (fun α : V → ℝ => q α r) (fun _ => α₀) (Pi.single s 1)
          (∀ r s : V, MeasureTheory.IntegrableOn (fun t => kernel t r s ^ 2) (Set.Ioi 0)) ∧
          (∀ r s : V, pol r s = 4 * partSign S r * partSign S s / β *
            ∫ t in Set.Ioi (0 : ℝ), kernel t r s ^ 2) ∧
          (∀ r s : V, pol r s = pol s r) ∧
          (∀ r s : V, (r ∈ S ↔ s ∈ S) → pol r s ≤ 0) ∧
          (∀ r s : V, (r ∈ S ↔ s ∉ S) → 0 ≤ pol r s) ∧
          (∀ r : V, pol r r < 0) ∧
          ∀ r s : V, (pol r s = 0 ↔
            ∀ ν : ℝ, 0 < ν → spectralCalculus U μ (fun x => if x = ν then 1 else 0) r s = 0)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
