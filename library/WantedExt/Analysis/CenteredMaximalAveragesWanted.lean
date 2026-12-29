/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

@[expose] public section

namespace WantedExt.Analysis.CenteredMaximalAveragesWanted

open MeasureTheory
open scoped ENNReal

/-- **Essential supremum bound for centered maximal averages.** Let $n \ge 1$ and let
$f : \mathbb{R}^n \to \mathbb{R}$ be locally Lebesgue-integrable and belong to
$L^\infty(\mathbb{R}^n)$. With $B(x,r)$ the open Euclidean ball centered at $x$, define
$Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$ as a nonnegative extended real
number. Then $Mf(x)\le\|f\|_{L^\infty}$ for every $x\in\mathbb{R}^n$. In particular,
its real-valued realization belongs to $L^\infty(\mathbb{R}^n)$,
and $\|Mf\|_{L^\infty}\le\|f\|_{L^\infty}$.

Sources: Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124),
2026, §5.1, Lemma 5.2, printed pp. 121–122; and
[*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=41),
2026, §2.2, Lemma 2.9, pp. 38–39. -/
theorem_wanted centeredMaximalAverages_le_essSup
    (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hlocal : LocallyIntegrable f volume) (hf : MemLp f ∞ volume) :
    let Mf : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x =>
      ⨆ (r : ℝ) (_ : 0 < r),
        (volume (WithLp.ofLp '' Metric.ball x r))⁻¹ *
          ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂volume
    (∀ x, Mf x ≤ essSup (fun y => ‖f y‖ₑ) volume) ∧
      MemLp (fun x => (Mf x).toReal) ∞ volume ∧
      eLpNorm (fun x => (Mf x).toReal) ∞ volume ≤ eLpNorm f ∞ volume

end WantedExt.Analysis.CenteredMaximalAveragesWanted
