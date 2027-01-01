/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.Biology.LogisticGrazingUniquePositiveStateWanted

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- **Unique positive state for logistic grazing.** Let $N\ge 1$. Boundedness of
$\Omega\subset\mathbb R^N$ gives it compact closure. Connectedness includes nonemptiness.
A defining function $\rho\in C^2(\mathbb R^N)$ supplies two continuous derivatives.
The identity $\Omega=\{x:\rho(x)<0\}$ specifies the open habitat. Nonvanishing of
$\nabla\rho$ on $\partial\Omega$ gives a regular boundary with outward unit normal
$\eta=\nabla\rho/\|\nabla\rho\|$.

The effort cap $0<H<1$ leaves a positive linear growth rate even at maximum effort.
The coefficient $c>0$ makes grazing a loss. The coefficient $q>0$ prescribes a partly
hostile Robin boundary. Suppose grazing satisfies the bound $c<2(1-H)$.

There is $K^*>0$ such that for every $K>K^*$ there is $\Lambda>0$ such that, for every
$\lambda>\Lambda$ and every $h\in L^2(\Omega)$ with $0\le h\le H$ almost everywhere,
there is exactly one positive $u\in H^1(\Omega)$ satisfying, for every $v$ smooth up
to the boundary,
$\int_\Omega \nabla u\cdot\nabla v\,dx+q\int_{\partial\Omega}(\operatorname{Tr}u)v\,ds
=\lambda\int_\Omega\bigl(u-\frac{u^2}{K}-\frac{cu^2}{1+u^2}-hu\bigr)v\,dx$.

To give the weak state its boundary values, $(u,\nabla u,\operatorname{Tr}u)$ is taken
as a simultaneous $L^2$ limit of $(w,\nabla w,w|_{\partial\Omega})$ for smooth
$w$ on $\mathbb R^N$, with volume measure in the first two components and Euclidean
$(N-1)$-dimensional surface measure in the third. Positivity means that the class has a
representative positive throughout $\Omega$, equivalently that $u>0$ almost everywhere
there; uniqueness is up to equality almost everywhere in $\Omega$.

Source: Mohan Mallick, Ardra A and Sarath Sasi, “Optimal harvesting for a logistic model
with grazing,” Evolution Equations and Control Theory 14 (2025), 511–529. -/
theorem_wanted existsUnique_positiveState_of_grazing_lt
    {N : ℕ} (_hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (_hbounded : Bornology.IsBounded Ω) (_hconnected : IsConnected Ω)
    (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (_hρ : ContDiff ℝ 2 ρ)
    (_hsublevel : Ω = {x | ρ x < 0})
    (_hregular : ∀ x ∈ frontier Ω, gradient ρ x ≠ 0)
    (H c q : ℝ) (_hH : 0 < H ∧ H < 1) (_hc : 0 < c) (_hq : 0 < q)
    (_hgrazing : c < 2 * (1 - H)) :
    let μ := volume.restrict Ω
    let σ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (N - 1))) (1 / 2)) •
      (μH[(N - 1 : ℕ)] : Measure (EuclideanSpace ℝ (Fin N))).restrict (frontier Ω)
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ K : ℝ, Kstar < K →
        ∃ L : ℝ, 0 < L ∧
          ∀ lam : ℝ, L < lam →
            ∀ h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) →
              ∃! u : Lp ℝ 2 μ,
                (∀ᵐ x ∂μ, 0 < u x) ∧
                ∃ g : Lp (EuclideanSpace ℝ (Fin N)) 2 μ, ∃ t : Lp ℝ 2 σ,
                  (∀ ε : ℝ≥0∞, 0 < ε →
                    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
                      (∀ k : ℕ, ContDiff ℝ k w) ∧
                      eLpNorm (fun x => w x - u x) 2 μ < ε ∧
                      eLpNorm (fun x => gradient w x - g x) 2 μ < ε ∧
                      eLpNorm (fun x => w x - t x) 2 σ < ε) ∧
                  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
                    (∀ k : ℕ, ContDiffOn ℝ k φ (closure Ω)) →
                      (∫ x, (fderiv ℝ φ x) (g x) ∂μ) +
                          q * (∫ x, t x * φ x ∂σ) =
                        lam * (∫ x, (u x - (u x) ^ 2 / K -
                          c * (u x) ^ 2 / (1 + (u x) ^ 2) - h x * u x) * φ x ∂μ)

end WantedExt.Biology.LogisticGrazingUniquePositiveStateWanted
