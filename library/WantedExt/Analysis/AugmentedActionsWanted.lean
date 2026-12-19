/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Augmented actions for functional and pointwise constraints
-/

public section

namespace WantedExt.Analysis.AugmentedActionsWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ContDiff

/-- **Augmented actions for functional and pointwise constraints.** Fix $a<b$,
endpoint values $x_a,x_b\in\mathbb R^m$, a smooth Lagrangian $L$, and smooth
position constraints $F_1,\ldots,F_s$. Trial paths are smooth on $[a,b]$ and
satisfy $u(a)=x_a$ and $u(b)=x_b$; their velocity is the derivative within $[a,b]$.
For arbitrary real-valued functionals $\Psi_1,\ldots,\Psi_s$ on these paths, the
augmented actions are the two families defined by
$S_c[u]=\int_a^b L(u(t),\dot u(t),t)\,dt-\sum_{j=1}^s c_j\Psi_j[u]$
for constant real multipliers $c_j$, and
$S_\lambda[u]=\int_a^b\bigl(L(u(t),\dot u(t),t)
-\sum_{j=1}^s\lambda_j(t)F_j(u(t),t)\bigr)\,dt$
for multipliers $\lambda_j$ smooth on $[a,b]$.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto
APM346, snapshot of 7 June 2021, §§10.2.3–10.2.4, (10.2.12)–(10.2.14),
Example 10.2.3, pp. 304–305; §10.1.2, (10.1.4), Assumption 10.1.1, pp. 296–297.
[PDF](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=314). -/
def_wanted augmentedActions (m s : ℕ) (a b : ℝ) (hab : a < b)
    (x_a x_b : E m) (L : E m × E m × ℝ → ℝ) (hL : ContDiff ℝ ∞ L)
    (F : Fin s → E m × ℝ → ℝ) (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (Ψ : Fin s →
      {u : ℝ → E m // ContDiffOn ℝ ∞ u (Set.Icc a b) ∧ u a = x_a ∧ u b = x_b} → ℝ) :
    let Trial :=
      {u : ℝ → E m // ContDiffOn ℝ ∞ u (Set.Icc a b) ∧ u a = x_a ∧ u b = x_b}
    let Multipliers :=
      {lam : Fin s → ℝ → ℝ // ∀ j, ContDiffOn ℝ ∞ (lam j) (Set.Icc a b)}
    {actions : ((Fin s → ℝ) → Trial → ℝ) × (Multipliers → Trial → ℝ) //
      (∀ (c : Fin s → ℝ) (u : Trial),
        actions.1 c u =
          (∫ t in a..b, L (u.1 t, derivWithin u.1 (Set.Icc a b) t, t)) -
            ∑ j, c j * Ψ j u) ∧
      (∀ (lam : Multipliers) (u : Trial),
        actions.2 lam u =
          ∫ t in a..b, L (u.1 t, derivWithin u.1 (Set.Icc a b) t, t) -
            ∑ j, lam.1 j t * F j (u.1 t, t))}

end WantedExt.Analysis.AugmentedActionsWanted
