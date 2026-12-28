/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Heckscher–Ohlin model

This module fixes the two-country, two-good, two-factor Heckscher–Ohlin model with common
constant-returns technologies, and states the Heckscher–Ohlin trade theorem and Samuelson's
factor-price equalization theorem.
-/

set_option autoImplicit false

namespace WantedExt.Economics.HeckscherOhlinModelWanted

-- Unit cost of a production function f at factor prices (w, r):
-- the infimum of w L + r K over K, L ≥ 0 with f(K, L) ≥ 1.
private noncomputable def unitCost (f : ℝ → ℝ → ℝ) (w r : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ 1 ≤ f K L ∧ z = w * L + r * K}

-- Cost-minimizing unit input requirements: at all w, r > 0, capital input ≥ 0, labor input > 0,
-- at least one unit of output, and cost exactly the unit cost.
private def IsUnitInputRequirement (f : ℝ → ℝ → ℝ) (aK aL : ℝ → ℝ → ℝ) : Prop :=
  ∀ w r : ℝ, 0 < w → 0 < r →
    0 ≤ aK w r ∧ 0 < aL w r ∧ 1 ≤ f (aK w r) (aL w r) ∧
      w * aL w r + r * aK w r = unitCost f w r

-- Heckscher–Ohlin technology: production functions of goods 1 and 2 (indices 0 and 1) shared by
-- both countries, their unit input requirements, and the standing assumptions on them.
private structure HOTechnology where
  -- production function of good i
  f : Fin 2 → ℝ → ℝ → ℝ
  -- cost-minimizing capital input per unit of good i
  aK : Fin 2 → ℝ → ℝ → ℝ
  -- cost-minimizing labor input per unit of good i
  aL : Fin 2 → ℝ → ℝ → ℝ
  -- nondecreasing in both inputs
  mono : ∀ (i : Fin 2) (K K' L L' : ℝ), 0 ≤ K → 0 ≤ L → K ≤ K' → L ≤ L' →
    f i K L ≤ f i K' L'
  -- homogeneous of degree one
  homog : ∀ (i : Fin 2) (t K L : ℝ), 0 < t → 0 ≤ K → 0 ≤ L →
    f i (t * K) (t * L) = t * f i K L
  -- strictly quasi-concave on the positive quadrant
  strictQuasiconcave : ∀ (i : Fin 2) (K L K' L' s : ℝ), 0 < K → 0 < L → 0 < K' → 0 < L' →
    (K, L) ≠ (K', L') → 0 < s → s < 1 →
      min (f i K L) (f i K' L') < f i (s * K + (1 - s) * K') (s * L + (1 - s) * L')
  -- the input functions are cost-minimizing unit input requirements
  unitInput : ∀ i : Fin 2, IsUnitInputRequirement (f i) (aK i) (aL i)
  -- good 1 is capital intensive at all factor prices (no factor-intensity reversals)
  capitalIntensive : ∀ w r : ℝ, 0 < w → 0 < r →
    aK 1 w r * aL 0 w r < aK 0 w r * aL 1 w r

-- The bundle D ≥ 0 maximizes V over the budget set {x ≥ 0 : p₁ x₁ + p₂ x₂ ≤ I}.
private def IsUtilityMaximizer (V : ℝ × ℝ → ℝ) (p₁ p₂ I : ℝ) (D : ℝ × ℝ) : Prop :=
  0 ≤ D.1 ∧ 0 ≤ D.2 ∧ p₁ * D.1 + p₂ * D.2 ≤ I ∧
    ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → p₁ * x.1 + p₂ * x.2 ≤ I → V x ≤ V D

-- Production side of a competitive equilibrium of one country (the competition conditions):
-- positive factor prices, nonnegative outputs, zero profit for goods produced, no positive
-- profit for any good, and factor-market clearing.
private def IsProductionEquilibrium (T : HOTechnology) (K L p₁ p₂ w r : ℝ) (y : ℝ × ℝ) :
    Prop :=
  0 < w ∧ 0 < r ∧ 0 ≤ y.1 ∧ 0 ≤ y.2 ∧
    p₁ ≤ unitCost (T.f 0) w r ∧ p₂ ≤ unitCost (T.f 1) w r ∧
    (0 < y.1 → p₁ = unitCost (T.f 0) w r) ∧ (0 < y.2 → p₂ = unitCost (T.f 1) w r) ∧
    T.aL 0 w r * y.1 + T.aL 1 w r * y.2 = L ∧ T.aK 0 w r * y.1 + T.aK 1 w r * y.2 = K

-- Competitive equilibrium of one country: production side plus utility-maximizing demand at
-- income w L + r K.
private def IsCountryEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ) (K L p₁ p₂ w r : ℝ)
    (y D : ℝ × ℝ) : Prop :=
  IsProductionEquilibrium T K L p₁ p₂ w r y ∧ IsUtilityMaximizer V p₁ p₂ (w * L + r * K) D

-- Autarky equilibrium: country equilibrium with own goods markets clearing, D = y.
private def IsAutarkyEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ) (K L p₁ p₂ w r : ℝ)
    (y : ℝ × ℝ) : Prop :=
  IsCountryEquilibrium T V K L p₁ p₂ w r y y

-- Free-trade equilibrium: both countries in equilibrium at common goods prices, world markets
-- for both goods clear.
private def IsFreeTradeEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ)
    (KH LH KF LF p₁ p₂ wH rH wF rF : ℝ) (yH yF DH DF : ℝ × ℝ) : Prop :=
  IsCountryEquilibrium T V KH LH p₁ p₂ wH rH yH DH ∧
    IsCountryEquilibrium T V KF LF p₁ p₂ wF rF yF DF ∧
    DH.1 + DF.1 = yH.1 + yF.1 ∧ DH.2 + DF.2 = yH.2 + yF.2

/-- **Heckscher–Ohlin trade theorem.**

Ronald W. Jones, *Trade Theory and Factor Intensities: An Interpretative Essay*, in E. Kwan Choi
and James Harrigan (eds.), Handbook of International Trade, Blackwell, 2003 (Chapter 1, Section 1.1
(The Four Core Theorems), pp. 6–7; not read; unverified) states that each country exports the good
that uses its abundant factor intensively, crediting Ronald W. Jones, *Factor Proportions and the
Heckscher-Ohlin Theorem*, The Review of Economic Studies 24(1), 1956,
https://doi.org/10.2307/2296232 (not read; unverified). The statement to prove here:

Two countries $H$ and $F$ produce goods $1$ and $2$ from capital and labor with common
production functions $f_1, f_2 : \mathbb{R}^2 \to \mathbb{R}$, where $f_i(K, L)$ is the output
of good $i$ from capital $K$ and labor $L$. Each $f_i$ is nondecreasing in both inputs on the
nonnegative quadrant, homogeneous of degree one ($f_i(tK, tL) = t f_i(K, L)$ for $t > 0$ and
$K, L \ge 0$), and strictly quasi-concave on the open positive quadrant (for distinct positive
input pairs and $0 < s < 1$, the output at the convex combination with weight $s$ strictly
exceeds the smaller of the two outputs). The unit cost of good $i$ at wage $w$ and rental $r$ is
$c_i(w, r) = \inf \{ wL + rK : K, L \ge 0,\ f_i(K, L) \ge 1 \}$. The functions
$a_{Ki}(w, r)$ and $a_{Li}(w, r)$ are cost-minimizing unit input requirements: for all
$w, r > 0$ one has $a_{Ki} \ge 0$, $a_{Li} > 0$, $f_i(a_{Ki}, a_{Li}) \ge 1$ and
$w a_{Li} + r a_{Ki} = c_i(w, r)$. Good $1$ is capital intensive with no factor-intensity
reversals: $a_{K2} a_{L1} < a_{K1} a_{L2}$ for all $w, r > 0$.

A country with endowment $(K, L)$ is in competitive equilibrium at goods prices $(p_1, p_2)$
with factor prices $(w, r)$, outputs $y = (y_1, y_2)$ and demand $D = (D_1, D_2)$ when
$w, r > 0$, $y_1, y_2 \ge 0$, $p_i \le c_i(w, r)$ for both goods with equality whenever
$y_i > 0$, factor markets clear,
$a_{L1} y_1 + a_{L2} y_2 = L$ and $a_{K1} y_1 + a_{K2} y_2 = K$, and $D$ maximizes the common
utility $V : \mathbb{R}^2 \to \mathbb{R}$ over bundles $x \ge 0$ with
$p_1 x_1 + p_2 x_2 \le wL + rK$ (with $D \ge 0$ inside this budget set). An autarky equilibrium
is a competitive equilibrium with $D = y$. A free-trade equilibrium at prices $(q_1, q_2)$ is a
pair of competitive equilibria of $H$ and $F$ at these common prices, each with its own factor
prices, outputs $z^H, z^F$ and demands $D^H, D^F$, with $D^H_i + D^F_i = z^H_i + z^F_i$ for
$i = 1, 2$.

Let $\rho : \mathbb{R} \to \mathbb{R}$ be strictly decreasing on $(0, \infty)$, and assume that
whenever $p_1, p_2, I > 0$ and $D$ maximizes $V$ over the budget set at prices $(p_1, p_2)$ and
income $I$, then $p_1 D_1 + p_2 D_2 = I$, $D_2 > 0$ and $D_1 = \rho(p_1 / p_2) D_2$. Let the
endowments satisfy $K^H, L^H, K^F, L^F > 0$ and $K^F L^H < K^H L^F$, so $H$ is capital abundant
in the physical sense. Let $(p^H_1, p^H_2, w^H, r^H, y^H)$ and $(p^F_1, p^F_2, w^F, r^F, y^F)$
be autarky equilibria of $H$ and $F$ with $y^H_1, y^H_2, y^F_1, y^F_2 > 0$.

Then $p^H_1 / p^H_2 < p^F_1 / p^F_2$ and $r^H / w^H < r^F / w^F$ (so $H$ is also capital
abundant in the price sense), and in every free-trade equilibrium at prices $q_1, q_2 > 0$ with
$z^H_1, z^H_2, z^F_1, z^F_2 > 0$, country $H$ exports good $1$ and imports good $2$:
$z^H_1 - D^H_1 > 0$ and $z^H_2 - D^H_2 < 0$.

Sources: Ronald W. Jones, *Trade Theory and Factor Intensities: An Interpretative Essay*, in E.
Kwan Choi and James Harrigan (eds.), Handbook of International Trade, Blackwell, 2003, Chapter 1,
Section 1.1 (The Four Core Theorems), pp. 6–7 (not read; unverified), crediting Ronald W. Jones,
*Factor Proportions and the Heckscher-Ohlin Theorem*, The Review of Economic Studies 24(1), 1956,
https://doi.org/10.2307/2296232 (not read; unverified). -/
public theorem_wanted heckscherOhlin_tradePattern (T : HOTechnology) (V : ℝ × ℝ → ℝ)
    (ρ : ℝ → ℝ) (hρ : StrictAntiOn ρ (Set.Ioi 0))
    (hdemand : ∀ (p₁ p₂ I : ℝ) (D : ℝ × ℝ), 0 < p₁ → 0 < p₂ → 0 < I →
      IsUtilityMaximizer V p₁ p₂ I D →
        p₁ * D.1 + p₂ * D.2 = I ∧ 0 < D.2 ∧ D.1 = ρ (p₁ / p₂) * D.2)
    (KH LH KF LF : ℝ) (hKH : 0 < KH) (hLH : 0 < LH) (hKF : 0 < KF) (hLF : 0 < LF)
    (habund : KF * LH < KH * LF)
    (pH₁ pH₂ wH rH pF₁ pF₂ wF rF : ℝ) (yH yF : ℝ × ℝ)
    (hautH : IsAutarkyEquilibrium T V KH LH pH₁ pH₂ wH rH yH)
    (hautF : IsAutarkyEquilibrium T V KF LF pF₁ pF₂ wF rF yF)
    (hincH : 0 < yH.1 ∧ 0 < yH.2) (hincF : 0 < yF.1 ∧ 0 < yF.2) :
    pH₁ / pH₂ < pF₁ / pF₂ ∧ rH / wH < rF / wF ∧
      ∀ (q₁ q₂ wH' rH' wF' rF' : ℝ) (zH zF DH DF : ℝ × ℝ), 0 < q₁ → 0 < q₂ →
        IsFreeTradeEquilibrium T V KH LH KF LF q₁ q₂ wH' rH' wF' rF' zH zF DH DF →
        0 < zH.1 → 0 < zH.2 → 0 < zF.1 → 0 < zF.2 →
          0 < zH.1 - DH.1 ∧ zH.2 - DH.2 < 0

/-- **Samuelson's factor-price equalization theorem.**

Paul A. Samuelson, *International Trade and the Equalisation of Factor Prices*, The Economic
Journal 58(230), 1948, https://doi.org/10.2307/2225933 (Section VIII (Proof of factor-price
equalisation), beginning on p. 172; not read; unverified) states that free trade in goods equalizes
factor prices between two countries that share their technologies and both produce both goods.
The statement to prove here:

Two countries $H$ and $F$ share production functions $f_1, f_2 : \mathbb{R}^2 \to \mathbb{R}$
for goods $1$ and $2$, where $f_i(K, L)$ is the output from capital $K$ and labor $L$. Each
$f_i$ is nondecreasing in both inputs on the nonnegative quadrant, homogeneous of degree one,
and strictly quasi-concave on the open positive quadrant. The unit cost of good $i$ at wage $w$
and rental $r$ is $c_i(w, r) = \inf \{ wL + rK : K, L \ge 0,\ f_i(K, L) \ge 1 \}$, and
$a_{Ki}(w, r)$, $a_{Li}(w, r)$ are cost-minimizing unit input requirements: for all $w, r > 0$,
$a_{Ki} \ge 0$, $a_{Li} > 0$, $f_i(a_{Ki}, a_{Li}) \ge 1$ and
$w a_{Li} + r a_{Ki} = c_i(w, r)$. Good $1$ is capital intensive with no factor-intensity
reversals: $a_{K2} a_{L1} < a_{K1} a_{L2}$ for all $w, r > 0$.

Both countries face the same goods prices $(p_1, p_2)$. Country $H$, with endowment
$(K^H, L^H)$, factor prices $(w^H, r^H)$ and outputs $y^H$, satisfies the competitive conditions
$w^H, r^H > 0$, $y^H_1, y^H_2 \ge 0$, $p_i \le c_i(w^H, r^H)$ for both goods with equality
whenever $y^H_i > 0$, and full employment
$a_{L1} y^H_1 + a_{L2} y^H_2 = L^H$, $a_{K1} y^H_1 + a_{K2} y^H_2 = K^H$, with all input
requirements evaluated at $(w^H, r^H)$; country $F$ satisfies the same conditions with its own
endowment $(K^F, L^F)$, factor prices $(w^F, r^F)$ and outputs $y^F$. Both countries are
incompletely specialized: $y^H_1, y^H_2, y^F_1, y^F_2 > 0$.

Then $w^H = w^F$ and $r^H = r^F$.

Source: Paul A. Samuelson, *International Trade and the Equalisation of Factor Prices*, The
Economic Journal 58(230), 1948, https://doi.org/10.2307/2225933, Section VIII (Proof of
factor-price equalisation), beginning on p. 172 (not read; unverified). -/
public theorem_wanted samuelson_factorPriceEqualization (T : HOTechnology)
    (KH LH KF LF p₁ p₂ wH rH wF rF : ℝ) (yH yF : ℝ × ℝ)
    (hH : IsProductionEquilibrium T KH LH p₁ p₂ wH rH yH)
    (hF : IsProductionEquilibrium T KF LF p₁ p₂ wF rF yF)
    (hincH : 0 < yH.1 ∧ 0 < yH.2) (hincF : 0 < yF.1 ∧ 0 < yF.2) :
    wH = wF ∧ rH = rF

end WantedExt.Economics.HeckscherOhlinModelWanted
