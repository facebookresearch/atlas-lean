/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# An entropy bound controls high-density tails uniformly in time

For a nonnegative density on `(0, T) × ℝ²` whose absolute entropy `∫ u |log u|` has essential
supremum at most `B` over the times in `(0, T)`, the module states the bound `B / log K` recorded
on the repository page for the essential supremum of the mass above every level `K > 1`.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace WantedExt.Biology.KellerSegelEntropyTailWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

/-- **An entropy bound controls high-density tails uniformly in time.** Let $T > 0$ and let
$u \geq 0$ be a Lebesgue-measurable function of $(t, x) \in (0, T) \times \mathbb{R}^2$, with the
natural logarithm and $u \lvert \log u \rvert = 0$ where $u = 0$. The repository page states that
if the essential supremum over $t \in (0, T)$ of
$\int_{\mathbb{R}^2} u(t, x) \lvert \log u(t, x) \rvert \, dx$ is at most a real number $B$, then
for every $K > 1$ the essential supremum over $t \in (0, T)$ of
$\int_{\{x \in \mathbb{R}^2 \,:\, u(t, x) > K\}} u(t, x) \, dx$ is at most $B / \log K$. Taking $u$
defined for all real times, of which only those in $(0, T)$ enter, reading Lebesgue measurability
as almost everywhere measurability for the product of the Lebesgue measures on $(0, T)$ and
$\mathbb{R}^2$, and taking the integrals and essential suprema in $[0, \infty]$ are introduced
here.

Source: as stated on the repository page `graph/roadmap/Biology/pattern-formation/`
`chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/`
`entropy-controls-density-tails.md`, which credits [A. Blanchet, J. Dolbeault and B. Perthame,
*Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the
solutions* (Theorem 3.5, opening tail estimate in the proof, p. 23)][blanchet2006kellersegel]
(not read; unverified). -/
theorem_wanted essSup_lintegral_tail_le (T B : ℝ) (hT : 0 < T) (u : ℝ → Plane → ℝ)
    (hu : ∀ t x, 0 ≤ u t x)
    (hmeas : AEMeasurable (Function.uncurry u) ((volume.restrict (Set.Ioo 0 T)).prod volume))
    (hB : essSup (fun t => ∫⁻ x, ENNReal.ofReal (u t x * |Real.log (u t x)|))
      (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal B) :
    ∀ K : ℝ, 1 < K →
      essSup (fun t => ∫⁻ x in {x | K < u t x}, ENNReal.ofReal (u t x))
        (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal (B / Real.log K)

end WantedExt.Biology.KellerSegelEntropyTailWanted
