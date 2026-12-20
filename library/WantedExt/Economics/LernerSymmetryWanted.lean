/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-!
# Lerner's symmetry theorem

This module fixes the two-good trade model of a small economy with border taxes, and states
Lerner's symmetry theorem: an import tariff and an export tax at the same rate give the same
equilibria.
-/

set_option autoImplicit false

namespace WantedExt.Economics.LernerSymmetryWanted

-- Competitive equilibrium at world prices (px, pm), domestic prices (qx, qm) and lump-sum
-- revenue T: profit-maximizing production in Y, utility-maximizing consumption on the budget
-- set, and balanced trade at world prices.
private def IsBorderTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm qx qm T : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  y ∈ Y ∧ (∀ y' ∈ Y, qx * y'.1 + qm * y'.2 ≤ qx * y.1 + qm * y.2) ∧
    0 ≤ c.1 ∧ 0 ≤ c.2 ∧ qx * c.1 + qm * c.2 ≤ qx * y.1 + qm * y.2 + T ∧
    (∀ c' : ℝ × ℝ, 0 ≤ c'.1 → 0 ≤ c'.2 → qx * c'.1 + qm * c'.2 ≤ qx * y.1 + qm * y.2 + T →
      U c' ≤ U c) ∧
    px * (y.1 - c.1) = pm * (c.2 - y.2)

-- Equilibrium under an ad valorem import tariff at rate t.
private def IsTariffEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  IsBorderTaxEquilibrium Y U px pm px ((1 + t) * pm) (t * pm * (c.2 - y.2)) y c

-- Equilibrium under an ad valorem export tax at rate t.
private def IsExportTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  IsBorderTaxEquilibrium Y U px pm (px / (1 + t)) pm (t / (1 + t) * px * (y.1 - c.1)) y c

/-- **Lerner's symmetry theorem.**

Arnaud Costinot and Iván Werning, *The Lerner Symmetry Theorem: Generalizations and
Qualifications*, NBER Working Paper 23427, 2017, https://www.nber.org/papers/w23427 (Section 2.2 (A
General Lerner Symmetry Theorem); not read; unverified) states that an import tariff and an export
tax at the same rate lead to the same real allocation, crediting A. P. Lerner, *The Symmetry
between Import and Export Taxes*, Economica 3(11), 1936, https://doi.org/10.2307/2549223
(not read; unverified). The statement to prove here:

An economy produces and consumes an exportable good $x$ and an importable good $m$. Let
$Y \subseteq \mathbb{R}^2$ be its set of production plans, $U : \mathbb{R}^2 \to \mathbb{R}$
the utility of a representative consumer, $p^*_x, p^*_m$ given world prices and $t > 0$ a tax
rate. At domestic prices $(q_x, q_m)$ and lump-sum revenue $T$, a production plan
$y = (y_x, y_m)$ and a consumption bundle $c = (c_x, c_m)$ form a border-tax equilibrium when
$y \in Y$ maximizes $q_x y'_x + q_m y'_m$ over $y' \in Y$; $c \ge 0$ satisfies
$q_x c_x + q_m c_m \le q_x y_x + q_m y_m + T$ and maximizes $U$ over all bundles $c' \ge 0$
satisfying the same budget inequality; and trade is balanced at world prices,
$p^*_x (y_x - c_x) = p^*_m (c_m - y_m)$. They form an equilibrium under the import tariff at
rate $t$ when this holds with $(q_x, q_m) = (p^*_x, (1 + t) p^*_m)$ and
$T = t p^*_m (c_m - y_m)$, and an equilibrium under the export tax at rate $t$ when it holds
with $(q_x, q_m) = (p^*_x / (1 + t), p^*_m)$ and $T = \frac{t}{1 + t} p^*_x (y_x - c_x)$.
The export-tax domestic prices are thus the tariff domestic prices scaled by $1 / (1 + t)$.

Then $(y, c)$ is an equilibrium under the import tariff at rate $t$ if and only if it is an
equilibrium under the export tax at rate $t$.

Sources: Arnaud Costinot and Iván Werning, *The Lerner Symmetry Theorem: Generalizations and
Qualifications*, NBER Working Paper 23427, 2017, https://www.nber.org/papers/w23427, Section 2.2 (A
General Lerner Symmetry Theorem) (not read; unverified), crediting A. P. Lerner, *The Symmetry
between Import and Export Taxes*, Economica 3(11), 1936, https://doi.org/10.2307/2549223 (not read;
unverified). -/
public theorem_wanted lerner_symmetry (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ)
    (px pm t : ℝ) (ht : 0 < t) (y c : ℝ × ℝ) :
    IsTariffEquilibrium Y U px pm t y c ↔ IsExportTaxEquilibrium Y U px pm t y c

end WantedExt.Economics.LernerSymmetryWanted
