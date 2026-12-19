/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Open superlevel sets of centered maximal averages

The centered maximal function on Euclidean space and the openness of its superlevel sets.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace WantedExt.MeasureTheory.CenteredMaximalWanted

-- **Centered maximal function.** For a dimension $n$ and a function
-- $f : \mathbb{R}^n \to \mathbb{R}$, the centered maximal function
-- $Mf : \mathbb{R}^n \to [0, \infty]$ is $Mf(x) = \sup_{r > 0} \frac{1}{|B(x, r)|}$
-- $\int_{B(x, r)} |f(y)| \, dy$, where $B(x, r)$ is the open Euclidean ball of radius $r$
-- about $x$ and $|B(x, r)|$ is its Lebesgue volume. The integral is the lower Lebesgue
-- integral of $|f|$ and the quotient is taken in $[0, \infty]$, so the formula holds for
-- every $f$; the supremum may be infinite.
--
-- Source: Juha Kinnunen, *Real Analysis*, Aalto University, 2026, Definition 2.1,
-- pp. 33–34 (https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36).
private noncomputable def centeredMaximal {n : ℕ} (f : E n → ℝ) (x : E n) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (∫⁻ y in Metric.ball x r, ‖f y‖ₑ) / volume (Metric.ball x r)

/-- **Open superlevel sets of centered maximal averages.** Let $n \ge 1$ and let
$f : \mathbb{R}^n \to \mathbb{R}$ be Lebesgue measurable with $|f|$ integrable on every
compact subset. Then the centered maximal function $Mf$,
$Mf(x) = \sup_{r > 0} |B(x, r)|^{-1} \int_{B(x, r)} |f(y)| \, dy$, is lower
semicontinuous: for every real $\lambda$, the superlevel set $\{x : Mf(x) > \lambda\}$ is
open. In particular $Mf$ is Borel measurable.

Source: Juha Kinnunen, *Real Analysis*, Aalto University, 2026, §2.1, Lemma 2.5 and proof,
p. 36 (https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=39). Lemma 2.5 states
the lower semicontinuity (each superlevel set open); the measurability conclusion follows
from it and is not stated in the source. -/
theorem_wanted centeredMaximal_open_superlevel {n : ℕ} (hn : 1 ≤ n) (f : E n → ℝ)
    (hf : AEMeasurable f volume)
    (hfin : ∀ K : Set (E n), IsCompact K → IntegrableOn (fun y => |f y|) K volume)
    (lam : ℝ) :
    IsOpen {x | (lam : EReal) < (centeredMaximal f x : EReal)} ∧ Measurable (centeredMaximal f)

end WantedExt.MeasureTheory.CenteredMaximalWanted
