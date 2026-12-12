/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Economics.MelitzIndustryEquilibriumWanted

noncomputable def cesDemandShift (X P σ : ℝ) : ℝ :=
  X * P ^ (σ - 1)

noncomputable def cesDemand (A σ p : ℝ) : ℝ :=
  A * p ^ (-σ)

noncomputable def melitzProfitShift (σ w A : ℝ) : ℝ :=
  (σ - 1) ^ (σ - 1) / σ ^ σ * w ^ (1 - σ) * A

noncomputable def melitzLabor (f q φ : ℝ) : ℝ :=
  f + q / φ

noncomputable def melitzPrice (σ w φ : ℝ) : ℝ :=
  σ / (σ - 1) * (w / φ)

noncomputable def melitzProfit (B w f σ φ : ℝ) : ℝ :=
  B * φ ^ (σ - 1) - w * f

/-- **Industry equilibrium with heterogeneous firms (Melitz model).**
Consider one monopolistically competitive sector in a closed economy. Its input price, spending and
CES price index are $w,X,P>0$, and its elasticity of substitution is $\sigma>1$. A firm takes
$A=XP^{\sigma-1}$ as given and faces demand $Ap^{-\sigma}$ at price $p>0$.

Entry costs $f_E>0$ input units. Productivity has probability law $G$ with Lebesgue density $g$,
zero on $(-\infty,0]$, and finite $(\sigma-1)$-moment. Producing $q$ at productivity $\varphi>0$
requires $f+q/\varphi$ input units, with $f>0$. Conditional on producing, price and quantity are
$p(\varphi)=\sigma w/((\sigma-1)\varphi)$ and $q(\varphi)=Ap(\varphi)^{-\sigma}$.
Write $r(\varphi)=p(\varphi)q(\varphi)$ for revenue and $\pi(\varphi)=B\varphi^{\sigma-1}-wf$
for the profit from producing, where $B=(\sigma-1)^{\sigma-1}w^{1-\sigma}A/\sigma^\sigma$.

Let $c>0$ be the candidate cutoff, $T=[c,\infty)$ and $M_E\ge0$ the entrant mass. With active
mass $M$, input supply $L$, aggregate revenue $R$ and aggregate profit $\Pi$, the equilibrium
predicate holds exactly when all the following conditions hold:

- For every $\varphi>0$, $\pi(\varphi)=r(\varphi)-w(f+q(\varphi)/\varphi)$ and
  $\varphi\ge c\iff\pi(\varphi)\ge0$; these are the productivities that produce.
- Zero profit at the cutoff and free entry require $Bc^{\sigma-1}=wf$ and $\int_T\pi\,dG=wf_E$.
- The price index and active mass satisfy $P^{1-\sigma}=M_E\int_T p^{1-\sigma}\,dG$
  and $M=M_E G(T)$.
- $R=M_E\int_T r\,dG$, $\Pi=M_E\int_T\pi\,dG$, $R=X$ and $L=(R-\Pi)/w+M_E f_E$.

Source: M. J. Melitz and S. J. Redding, "Heterogeneous firms and trade", in G. Gopinath,
E. Helpman and K. Rogoff (eds.), Handbook of International Economics, Vol. 4, Elsevier,
2014, pp. 1-54, https://doi.org/10.1016/B978-0-444-54314-1.00001-X, Section 3
(preferences (1)-(2), technology, firm behavior, entry and exit with the zero-profit
condition (3) and free entry (4)) and Section 4.1 (the mass of active firms and
factor-market clearing). The model stated here is the survey chapter's restatement, not
the original definitions of Melitz (2003), https://doi.org/10.1111/1468-0262.00467. -/
def_wanted melitzIndustryEquilibrium
    (σ w X P f fE : ℝ)
    (hσ : 1 < σ) (hw : 0 < w) (hX : 0 < X) (hP : 0 < P)
    (hf : 0 < f) (hfE : 0 < fE)
    (G : Measure ℝ) [IsProbabilityMeasure G]
    (g : ℝ → ℝ≥0∞) (hgMeas : AEMeasurable g volume)
    (hG : G = volume.withDensity g)
    (hg : ∀ φ : ℝ, φ ≤ 0 → g φ = 0)
    (hmoment : Integrable (fun φ : ℝ => φ ^ (σ - 1)) G)
    (φstar ME M L R Prof : ℝ)
    (hφ : 0 < φstar) (hME : 0 ≤ ME) :
    { isEq : Prop //
      isEq ↔
        (∀ φ ∈ Set.Ioi 0,
          melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ =
            melitzPrice σ w φ *
                cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ) -
              w * melitzLabor f
                (cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ)) φ) ∧
        (melitzProfitShift σ w (cesDemandShift X P σ) * φstar ^ (σ - 1) = w * f) ∧
        ((∫ φ in Set.Ici φstar,
          melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ ∂G) =
          w * fE) ∧
        (∀ φ ∈ Set.Ioi 0,
          (φstar ≤ φ ↔
            0 ≤ melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ))
              w f σ φ)) ∧
        (P ^ (1 - σ) =
          ME * ∫ φ in Set.Ici φstar, (melitzPrice σ w φ) ^ (1 - σ) ∂G) ∧
        (M = (1 - G.real (Set.Iio φstar)) * ME) ∧
        (R = ME * ∫ φ in Set.Ici φstar,
          (melitzPrice σ w φ *
            cesDemand (cesDemandShift X P σ) σ (melitzPrice σ w φ)) ∂G) ∧
        (Prof = ME * ∫ φ in Set.Ici φstar,
          melitzProfit (melitzProfitShift σ w (cesDemandShift X P σ)) w f σ φ ∂G) ∧
        (R = X) ∧
        (L = (R - Prof) / w + ME * fE) }

end WantedExt.Economics.MelitzIndustryEquilibriumWanted
