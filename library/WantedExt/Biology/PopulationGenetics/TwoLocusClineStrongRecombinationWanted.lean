/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TwoLocusCline.Threshold

/-!
# Two-locus clines under strong recombination

For the two-locus cline model of `Domains.Biology.PopulationGenetics.TwoLocusCline` with unit
diffusion, selection strength `λ` and recombination rate `ε⁻¹`, this module states that for every
`λ` other than the larger single-locus threshold and every small `ε` there is an equilibrium that
attracts every trajectory with no locus fixed: below that threshold it is the product of the two
single-locus attractors, with a locus fixed, and above it an internal two-locus cline within
`O(ε)` of that product.
-/

public section

namespace WantedExt.Biology.TwoLocusCline

open Filter Set
open scoped ENNReal
open Domains.Biology.PopulationGenetics.TwoLocusCline
open MathlibExt.Biology.PopulationGenetics.Linkage (alleleFreqFst alleleFreqSnd linkageDiseq)

variable {n : ℕ}

/-- **Global attraction of the two-locus cline under strong recombination.** Let $\Omega$ be a
bounded smooth habitat and $\alpha$, $\beta$ selection coefficients satisfying (A) (both Hölder
continuous on $\bar\Omega$ and changing sign in $\Omega$), let $\lambda > 0$ be the selection
strength and $\rho = 1/\varepsilon$ the recombination rate, with unit diffusion and homogeneous
Neumann boundary conditions. For $h \in \{\alpha, \beta\}$ let $\theta_h$ be the globally attracting
equilibrium of the one-locus equation $\partial_t\theta = \Delta\theta + \lambda h\theta(1-\theta)$,
and let $\lambda_h = \lambda^*(h)$ if $\bar h < 0$, $\lambda_h = \lambda^*(-h)$ if $\bar h > 0$ and
$\lambda_h = 0$ if $\bar h = 0$, where $\lambda^*(h)$ is the positive value of $\lambda$ for which
$\Delta\varphi + \lambda h\varphi = 0$ has a positive Neumann solution. If
$\lambda \ne \max\{\lambda_\alpha, \lambda_\beta\}$, then for all sufficiently small
$\varepsilon > 0$ there is an equilibrium attracting every trajectory whose initial data have no
locus fixed, with convergence in $C^2(\bar\Omega)$; if
$\lambda < \max\{\lambda_\alpha, \lambda_\beta\}$ there is no internal equilibrium and the
attractor is $(\theta_\alpha, \theta_\beta, 0)$, in which at least one locus is fixed; if
$\lambda > \max\{\lambda_\alpha, \lambda_\beta\}$ the attractor is internal and
$\|(\hat p_A, \hat p_B) - (\theta_\alpha, \theta_\beta)\|_{C^1(\bar\Omega)} +
\|\hat D\|_{C(\bar\Omega)} = O(\varepsilon)$.

The following readings are introduced here. The model is its gamete-frequency form with unit
diffusion, selection strength $\lambda$ and recombination rate $\varepsilon^{-1}$, and an
equilibrium is a solution constant in time; $(\theta_\alpha, \theta_\beta, 0)$ is the vector of
gamete frequencies with allele frequencies $\theta_\alpha$ and $\theta_\beta$ in linkage
equilibrium. The one-locus equation is the model on the face of the simplex on which the other
locus is fixed (only gametes carrying allele $B$, for $\theta_\alpha$, or allele $A$, for
$\theta_\beta$), where $D = 0$ and the allele frequency obeys that equation; $\theta_\alpha$ and
$\theta_\beta$ enter as hypotheses through their defining property: on that face, the state with
allele frequency $\theta_h$ is an equilibrium and attracts, uniformly on $\bar\Omega$, every
solution on the face whose initial allele frequency is neither identically $0$ nor identically
$1$. The threshold $\lambda^*(h)$ is the infimum of the positive $\lambda$ at which the least
eigenvalue $\mu$ of the Neumann problem $\Delta\varphi + \lambda h\varphi + \mu\varphi = 0$ is
negative. A locus is fixed when its allele frequency is identically $0$ or $1$ on $\bar\Omega$; an
equilibrium is internal when all four gamete frequencies are positive on $\bar\Omega$. Convergence
in $C^2(\bar\Omega)$ is uniform convergence on $\Omega$ of the gamete frequencies and of their
derivatives of order at most two. The $O(\varepsilon)$ bound is a constant $C$ such that, for all
small $\varepsilon$ and at each point of $\Omega$, the sum of $|\hat p_A - \theta_\alpha|$,
$|\nabla(\hat p_A - \theta_\alpha)|$, the same two terms for $B$ and $|\hat D|$ is at most
$C\varepsilon$.

Source: as stated on the repository page
[Two-locus cline under strong recombination](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/migration-hybrid-zones-and-introgression/migration-and-selection/two-locus-clines-under-diffusion/two-locus-cline-under-strong-recombination.md),
which credits L. Su, K.-Y. Lam and R. Bürger, *Two-locus clines maintained by diffusion and
recombination in a heterogeneous environment*, Journal of Differential Equations 266(12)
(2019), 7909–7947, with locators from its [preprint version, arXiv:1808.03665 (2018) (Theorem 7.1
(strong recombination), with the model in Section 2 and the one-locus theory in Theorem
3.4)][su2018twolocus] (not read; unverified). -/
theorem_wanted strong_recombination_attractor (H : Habitat n) (a b : Space n → ℝ)
    (hA : SelectionHypotheses H a b) (lam : ℝ) (hlam : 0 < lam) (θa θb : Space n → ℝ)
    (hθa : IsTrajectory H a b 1 lam 0
        (fun _ x k => if k.2 then (if k.1 then θa x else 1 - θa x) else 0) ∧
      ∀ u, IsTrajectory H a b 1 lam 0 u →
        (∀ t ≥ 0, ∀ x ∈ closure H.region, ∀ k : Gamete, k.2 = false → u t x k = 0) →
        (¬ ∀ x ∈ closure H.region, u 0 x (true, true) = 0) →
        (¬ ∀ x ∈ closure H.region, u 0 x (true, true) = 1) →
        ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ closure H.region, |u t x (true, true) - θa x| < δ)
    (hθb : IsTrajectory H a b 1 lam 0
        (fun _ x k => if k.1 then (if k.2 then θb x else 1 - θb x) else 0) ∧
      ∀ u, IsTrajectory H a b 1 lam 0 u →
        (∀ t ≥ 0, ∀ x ∈ closure H.region, ∀ k : Gamete, k.1 = false → u t x k = 0) →
        (¬ ∀ x ∈ closure H.region, u 0 x (true, true) = 0) →
        (¬ ∀ x ∈ closure H.region, u 0 x (true, true) = 1) →
        ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ closure H.region, |u t x (true, true) - θb x| < δ) :
    let thr : (Space n → ℝ) → ℝ≥0∞ := fun h =>
      if average H h < 0 then cutoff (principal H h) 0
      else if 0 < average H h then cutoff (principal H fun x => -h x) 0 else 0
    ENNReal.ofReal lam ≠ max (thr a) (thr b) →
    ∃ ε₀ > 0, ∃ P : ℝ → Space n → Frequencies,
      (∀ ε ∈ Ioo 0 ε₀, IsTrajectory H a b 1 lam ε⁻¹ (fun _ => P ε) ∧
        ∀ u, IsTrajectory H a b 1 lam ε⁻¹ u →
          (¬ ∀ x ∈ closure H.region, alleleFreqFst (u 0 x) true = 0) →
          (¬ ∀ x ∈ closure H.region, alleleFreqFst (u 0 x) true = 1) →
          (¬ ∀ x ∈ closure H.region, alleleFreqSnd (u 0 x) true = 0) →
          (¬ ∀ x ∈ closure H.region, alleleFreqSnd (u 0 x) true = 1) →
          ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ H.region, ∀ k, ∀ i ≤ 2,
            ‖iteratedFDeriv ℝ i (fun y => u t y k - P ε y k) x‖ < δ) ∧
      (ENNReal.ofReal lam < max (thr a) (thr b) → ∀ ε ∈ Ioo 0 ε₀,
        (∀ Q : Space n → Frequencies, IsTrajectory H a b 1 lam ε⁻¹ (fun _ => Q) →
          ¬ ∀ x ∈ closure H.region, ∀ k, 0 < Q x k) ∧
        (∀ x ∈ closure H.region, ∀ k : Gamete,
          P ε x k = (if k.1 then θa x else 1 - θa x) * (if k.2 then θb x else 1 - θb x)) ∧
        ((∀ x ∈ closure H.region, θa x = 0) ∨ (∀ x ∈ closure H.region, θa x = 1) ∨
          (∀ x ∈ closure H.region, θb x = 0) ∨ (∀ x ∈ closure H.region, θb x = 1))) ∧
      (max (thr a) (thr b) < ENNReal.ofReal lam →
        (∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ closure H.region, ∀ k, 0 < P ε x k) ∧
        ∃ C : ℝ, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ H.region,
          |alleleFreqFst (P ε x) true - θa x| +
            ‖fderiv ℝ (fun y => alleleFreqFst (P ε y) true - θa y) x‖ +
          |alleleFreqSnd (P ε x) true - θb x| +
            ‖fderiv ℝ (fun y => alleleFreqSnd (P ε y) true - θb y) x‖ +
          |linkageDiseq (P ε x)| ≤ C * ε)

end WantedExt.Biology.TwoLocusCline
