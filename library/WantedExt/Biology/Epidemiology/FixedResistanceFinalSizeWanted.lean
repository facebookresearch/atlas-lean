/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold

/-!
# Double threshold for the final size of an epidemic with fixed dose resistance

* `fixedResistance_double_threshold`: the statement that, for a Kermack–McKendrick epidemic with
  infectivity age and fixed dose resistance $m > 0$
  (`WantedExt.Biology.KermackMcKendrickDoseThresholdWanted`), an initial cumulative force of
  infection with limit $J_0^\infty \le m$ produces no further infection, while a finite
  $J_0^\infty > m$ and a finite basic reproduction number $\mathcal R_0$ make the limit $J^\infty$
  of the cumulative force of infection a finite solution $z > m$ of the final-size equation
  $z = \mathcal R_0 f(z - m) + J_0^\infty$, with $f(y) = 1 - e^{-y}$.

The solutions of the final-size equation are studied in
`Domains.Biology.Epidemiology.FixedResistanceFinalSize`.
-/

public section

namespace WantedExt.Biology.Epidemiology.FixedResistanceFinalSizeWanted

open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted
open MeasureTheory Set
open scoped ENNReal

/-- **Double threshold for an epidemic with fixed dose resistance.** Consider a
Kermack–McKendrick type epidemic with infectivity age in which every host has the same resistance
$m > 0$. Susceptibles $S$, with $S(0) \ge 0$, are continuous on $[0, \infty)$ and satisfy
$S'(t) = -S(t)I(t)$ for $t > 0$, where the force of infection $I$ is nonnegative on $[0, \infty)$
and integrable on $[0, t]$ for every $t \ge 0$, with cumulative force of infection
$J(t) = \int_0^t I(s)\,ds$. Infectives of infectivity age $a \ge 0$ have survival factor
$0 \le P(a) \le 1$ and almost everywhere nonnegative infectivity $\kappa(a)$, the cumulative force
of infection $J_0$ due to the initial infectives is nondecreasing on $[0, \infty)$, and, with
$f(y) = 1 - e^{-y}$ and $[y]_+ = \max(y, 0)$, for every $t \ge 0$ the integrand below is
integrable on $[0, t]$ and

$$J(t) = \int_0^t S(0)\, f\bigl([J(t-a) - m]_+\bigr) P(a)\kappa(a)\,da + J_0(t).$$

Let $J_0^\infty$ and $J^\infty$ in $[0, \infty]$ be the limits of $J_0$ and $J$, and let
$\mathcal R_0 = S(0)\int_0^\infty P(a)\kappa(a)\,da$ in $[0, \infty]$ be the basic reproduction
number without resistance.

J. Ponce and H. R. Thieme, *A Kermack–McKendrick type epidemic model with double threshold
phenomenon (and a possible application to Covid-19)*, J. Math. Biol. 92 (2026), 33, Theorems 3.2
and 3.3 in the numbering of arXiv:2409.17278 (not read; unverified), as the page credits it,
states that:

1. if $J_0^\infty \le m$, then $J = J_0$ and $S(t) \ge S(0)e^{-m}$ for all $t \ge 0$;
2. if $J_0^\infty > m$, then $J^\infty$ is the unique solution $z > m$ of
   $z = \mathcal R_0 f(z - m) + J_0^\infty$.

This statement asserts item 1 as written and item 2 when $J_0^\infty$ and $\mathcal R_0$ are
finite: $J^\infty$ is then finite, $J^\infty > m$ and
$J^\infty = \mathcal R_0 f(J^\infty - m) + J_0^\infty$. The source's claim needs
$\mathcal R_0 < \infty$, which is assumed here.

Source: as stated on the repository page [Double threshold for the final size of an epidemic with
fixed dose
resistance](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/separable-heterogeneity-in-kermack-mckendrick-models/epidemics-with-dose-threshold-resistance/double-threshold-final-size-with-fixed-resistance.md),
which credits [J. Ponce and H. R. Thieme, *A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)* (Theorems 3.2 and
3.3)][ponceThieme2026kermack] (not read; unverified). -/
theorem_wanted fixedResistance_double_threshold
    (S I J J₀ P κ : ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (hS₀ : 0 ≤ S 0) (hScont : ContinuousOn S (Ici 0))
    (hSderiv : ∀ t, 0 < t → HasDerivAt S (-(S t * I t)) t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s)
    (hP : ∀ a, 0 ≤ a → 0 ≤ P a ∧ P a ≤ 1)
    (hκnonneg : ∀ᵐ a ∂volume.restrict (Ici 0), 0 ≤ κ a)
    (hJ₀mono : MonotoneOn J₀ (Ici 0))
    (hvolterraInt : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun a => S 0 * doseResponse (max (J (t - a) - m) 0) * P a * κ a) volume 0 t)
    (hvolterra : ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t, S 0 * doseResponse (max (J (t - a) - m) 0) * P a * κ a) + J₀ t) :
    (cumulativeLimit J₀ ≤ ENNReal.ofReal m →
      (∀ t, 0 ≤ t → J t = J₀ t) ∧ ∀ t, 0 ≤ t → S 0 * Real.exp (-m) ≤ S t) ∧
    (ENNReal.ofReal m < cumulativeLimit J₀ → cumulativeLimit J₀ < ⊤ →
      basicReproductionNumber (S 0) P κ < ⊤ →
      cumulativeLimit J < ⊤ ∧ m < (cumulativeLimit J).toReal ∧
        (cumulativeLimit J).toReal =
          (basicReproductionNumber (S 0) P κ).toReal *
            doseResponse ((cumulativeLimit J).toReal - m) + (cumulativeLimit J₀).toReal)

end WantedExt.Biology.Epidemiology.FixedResistanceFinalSizeWanted
