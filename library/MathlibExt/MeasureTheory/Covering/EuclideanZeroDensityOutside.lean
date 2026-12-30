/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Zero density almost everywhere outside a measurable set

For a Lebesgue measurable set `A` in Euclidean space, almost every point outside `A` has density
zero in `A`: the fraction of the open ball `B(x, r)` occupied by `A` tends to `0` as `r → 0⁺`.
-/

public section

namespace MathlibExt.MeasureTheory.EuclideanZeroDensityOutside

open _root_.MeasureTheory Filter Topology Metric

/-- **Zero density almost everywhere outside a measurable set.** Let $n \ge 1$ and let
$A \subseteq \mathbb{R}^n$ be Lebesgue measurable, where $\mathbb{R}^n$ is
`EuclideanSpace ℝ (Fin n)` with the Euclidean distance. Write $|\cdot|$ for Lebesgue measure
(`MeasureTheory.volume`) and $B(x, r)$ for the open ball (`Metric.ball x r`). For Lebesgue-almost
every $x \in \mathbb{R}^n \setminus A$,

$$
\lim_{r \to 0^+} \frac{|A \cap B(x, r)|}{|B(x, r)|} = 0,
$$

with the ratio in `ℝ≥0∞` and the limit along `nhdsWithin 0 (Set.Ioi 0)`. "Lebesgue measurable" is
`NullMeasurableSet A volume`: measurable for the completion of Lebesgue measure, that is, equal to a
Borel set up to a null set.

Derived from Mathlib's `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`, applied to a
measurable hull of $A$, and `Measure.addHaar_closedBall_eq_addHaar_ball`.

Source: as stated on the repository page `graph/roadmap/MeasureTheory/differentiation-of-measures/`
`differentiation-of-measures/densities-of-euclidean-sets/`
`zero-density-almost-everywhere-outside-a-measurable-set.md`, which credits [Juha Kinnunen,
*Real Analysis* (§2.5, opening density formulas, p. 53)][kinnunen2026real] (not read;
unverified). -/
theorem ae_tendsto_volume_inter_ball_div_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∉ A →
      Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hBA : toMeasurable volume A =ᵐ[volume] A := hA.toMeasurable_ae_eq
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
    (measurableSet_toMeasurable volume A), hBA.mem_iff] with x hx hxBA hxA
  rw [Set.indicator_of_notMem (fun h => hxA (hxBA.1 h))] at hx
  refine hx.congr fun r => ?_
  have hcb : (closedBall x r : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] ball x r :=
    (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  rw [measure_congr (hBA.inter hcb), Measure.addHaar_closedBall_eq_addHaar_ball]

end MathlibExt.MeasureTheory.EuclideanZeroDensityOutside
