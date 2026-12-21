/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dornbusch's exchange-rate overshooting theorem

This module fixes the sticky-price monetary model of a small open economy with perfect foresight,
and states Dornbusch's exchange-rate overshooting theorem.
-/

set_option autoImplicit false

namespace WantedExt.Economics.DornbuschOvershootingWanted

-- Parameters of the sticky-price monetary model of a small open economy.
private structure StickyPriceModel where
  -- interest semi-elasticity of money demand
  lam : ℝ
  -- income elasticity of money demand
  phi : ℝ
  -- response of goods demand to the relative price e - p
  delta : ℝ
  -- response of goods demand to the interest rate
  sigma : ℝ
  -- speed of price adjustment
  piAdj : ℝ
  -- income coefficient of goods demand
  gamma : ℝ
  lam_pos : 0 < lam
  phi_pos : 0 < phi
  delta_pos : 0 < delta
  sigma_pos : 0 < sigma
  piAdj_pos : 0 < piAdj

-- Long-run price level m + λ r* - φ y.
private def longRunPrice (M : StickyPriceModel) (m y rStar : ℝ) : ℝ :=
  m + M.lam * rStar - M.phi * y

-- Long-run exchange rate: long-run price plus (σ r* - u - (γ - 1) y) / δ.
private noncomputable def longRunExchangeRate (M : StickyPriceModel) (m y rStar u : ℝ) : ℝ :=
  longRunPrice M m y rStar + (M.sigma * rStar - u - (M.gamma - 1) * y) / M.delta

-- Perfect-foresight expectations coefficient: θ > 0 equal to the implied convergence rate.
private def IsPerfectForesightRate (M : StickyPriceModel) (θ : ℝ) : Prop :=
  0 < θ ∧ θ = M.piAdj * (M.delta / (M.lam * θ) + M.delta + M.sigma / M.lam)

-- Asset-market equilibrium at predetermined price p: money market and interest parity with
-- regressive expectations.
private noncomputable def IsAssetMarketEquilibrium (M : StickyPriceModel)
    (θ m y rStar u p e r : ℝ) : Prop :=
  m - p = -M.lam * r + M.phi * y ∧ r = rStar + θ * (longRunExchangeRate M m y rStar u - e)

-- Price path p̄ + (p₀ - p̄) exp(-θ t).
private noncomputable def pricePath (M : StickyPriceModel) (θ m y rStar p₀ t : ℝ) : ℝ :=
  longRunPrice M m y rStar + (p₀ - longRunPrice M m y rStar) * Real.exp (-(θ * t))

-- Exchange-rate path on the asset-market line, ē - (p(t) - p̄) / (λ θ).
private noncomputable def exchangeRatePath (M : StickyPriceModel) (θ m y rStar u p₀ t : ℝ) :
    ℝ :=
  longRunExchangeRate M m y rStar u -
    (pricePath M θ m y rStar p₀ t - longRunPrice M m y rStar) / (M.lam * θ)

-- Interest-rate path from the money market, (p(t) - m + φ y) / λ.
private noncomputable def interestRatePath (M : StickyPriceModel) (θ m y rStar p₀ t : ℝ) : ℝ :=
  (pricePath M θ m y rStar p₀ t - m + M.phi * y) / M.lam

-- Closed form of the perfect-foresight convergence rate.
private noncomputable def foresightRoot (M : StickyPriceModel) : ℝ :=
  M.piAdj / 2 * (M.delta + M.sigma / M.lam) +
    Real.sqrt (M.piAdj ^ 2 / 4 * (M.delta + M.sigma / M.lam) ^ 2 + M.piAdj * M.delta / M.lam)

/-- **Dornbusch's exchange-rate overshooting theorem.**

Rudiger Dornbusch, *Expectations and Exchange Rate Dynamics*, Journal of Political Economy 84(6),
1976, https://doi.org/10.1086/260506 (Section III, equations (14)–(15), for the perfect-foresight
rate, and Section IV, equations (16)–(17), for the impact effect; not read; unverified) states that
when goods prices adjust slowly, a permanent monetary expansion makes the exchange rate depreciate
on impact by more than in the long run. The statement to prove here:

In the sticky-price monetary model of a small open economy, all variables except interest rates
are logarithms: $e$ is the exchange rate, $p$ the price level, $m$ the money supply, $y$ fixed
output, $u$ a demand shift, $r$ the domestic and $r^*$ the foreign interest rate. The
parameters satisfy $\lambda, \phi, \delta, \sigma, \pi > 0$, and $\gamma$ is real. For money
supply $m$, the long-run price level is $\bar p(m) = m + \lambda r^* - \phi y$ and the long-run
exchange rate is $\bar e(m) = \bar p(m) + (\sigma r^* - u - (\gamma - 1) y) / \delta$. A
coefficient $\theta$ is consistent with perfect foresight when $\theta > 0$ and
$\theta = \pi \big( \frac{\delta}{\lambda \theta} + \delta + \frac{\sigma}{\lambda} \big)$. At
money supply $m$, expectations coefficient $\theta$ and predetermined price level $p$, a pair
$(e, r)$ is in asset-market equilibrium when $m - p = -\lambda r + \phi y$ and
$r = r^* + \theta (\bar e(m) - e)$. Let
$\tilde\theta = \frac{\pi}{2} \big( \delta + \frac{\sigma}{\lambda} \big) +
\sqrt{\frac{\pi^2}{4} \big( \delta + \frac{\sigma}{\lambda} \big)^2 + \frac{\pi \delta}{\lambda}}$.

Fix $y$, $r^*$, $u$, an initial money supply $m_0$, and a permanent increase $dm > 0$; write
$m_1 = m_0 + dm$, $\bar p_0 = \bar p(m_0)$, $\bar e_0 = \bar e(m_0)$, $\bar p_1 = \bar p(m_1)$
and $\bar e_1 = \bar e(m_1)$. After the shock, the price path is
$p(t) = \bar p_1 + (\bar p_0 - \bar p_1) e^{-\tilde\theta t}$, the exchange-rate path is
$e(t) = \bar e_1 - (p(t) - \bar p_1) / (\lambda \tilde\theta)$, and the interest-rate path is
$r(t) = (p(t) - m_1 + \phi y) / \lambda$.

Then:

1. a coefficient $\theta$ is consistent with perfect foresight if and only if
   $\theta = \tilde\theta$;
2. $\bar p_1 - \bar p_0 = dm$ and $\bar e_1 - \bar e_0 = dm$;
3. on impact, every pair $(e, r)$ in asset-market equilibrium at money supply $m_1$,
   coefficient $\tilde\theta$ and price level $\bar p_0$ satisfies $r - r^* = -dm / \lambda$,
   $e - \bar e_0 = \big( 1 + \frac{1}{\lambda \tilde\theta} \big) dm$ and $e - \bar e_0 > dm$;
4. the price path $p$ is strictly increasing in $t$ and tends to $\bar p_1$ as
   $t \to \infty$, and the exchange-rate path $e$ is strictly decreasing in $t$ and tends to
   $\bar e_1$;
5. for every real $t$, the pair $(e(t), r(t))$ is in asset-market equilibrium at money supply
   $m_1$, coefficient $\tilde\theta$ and price level $p(t)$; the derivative of the price path is
   $\dot p(t) = \pi \big( u + \delta (e(t) - p(t)) - \sigma r(t) + (\gamma - 1) y \big)$; and
   the derivative of the exchange-rate path is $\dot e(t) = \tilde\theta (\bar e_1 - e(t))$.

Source: Rudiger Dornbusch, *Expectations and Exchange Rate Dynamics*, Journal of Political Economy
84(6), 1976, https://doi.org/10.1086/260506, Section III, equations (14)–(15) (the
perfect-foresight rate), and Section IV, equations (16)–(17) (the impact effect) (not read;
unverified). -/
public theorem_wanted dornbusch_overshooting (M : StickyPriceModel) (y rStar u m₀ dm : ℝ)
    (hdm : 0 < dm) :
    (∀ θ : ℝ, IsPerfectForesightRate M θ ↔ θ = foresightRoot M) ∧
      longRunPrice M (m₀ + dm) y rStar - longRunPrice M m₀ y rStar = dm ∧
      longRunExchangeRate M (m₀ + dm) y rStar u - longRunExchangeRate M m₀ y rStar u = dm ∧
      (∀ e r : ℝ, IsAssetMarketEquilibrium M (foresightRoot M) (m₀ + dm) y rStar u
          (longRunPrice M m₀ y rStar) e r →
        r - rStar = -(dm / M.lam) ∧
        e - longRunExchangeRate M m₀ y rStar u = (1 + 1 / (M.lam * foresightRoot M)) * dm ∧
        dm < e - longRunExchangeRate M m₀ y rStar u) ∧
      StrictMono (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar)) ∧
      Filter.Tendsto
        (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar))
        Filter.atTop (nhds (longRunPrice M (m₀ + dm) y rStar)) ∧
      StrictAnti
        (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar)) ∧
      Filter.Tendsto
        (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar))
        Filter.atTop (nhds (longRunExchangeRate M (m₀ + dm) y rStar u)) ∧
      ∀ t : ℝ,
        IsAssetMarketEquilibrium M (foresightRoot M) (m₀ + dm) y rStar u
            (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar) t)
            (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
              (longRunPrice M m₀ y rStar) t)
            (interestRatePath M (foresightRoot M) (m₀ + dm) y rStar
              (longRunPrice M m₀ y rStar) t) ∧
          HasDerivAt
            (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar))
            (M.piAdj * (u + M.delta *
              (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
                  (longRunPrice M m₀ y rStar) t -
                pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar) t) -
              M.sigma * interestRatePath M (foresightRoot M) (m₀ + dm) y rStar
                (longRunPrice M m₀ y rStar) t +
              (M.gamma - 1) * y)) t ∧
          HasDerivAt
            (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
              (longRunPrice M m₀ y rStar))
            (foresightRoot M * (longRunExchangeRate M (m₀ + dm) y rStar u -
              exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
                (longRunPrice M m₀ y rStar) t)) t

end WantedExt.Economics.DornbuschOvershootingWanted
