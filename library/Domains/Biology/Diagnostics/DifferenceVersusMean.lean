/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Difference-versus-mean plot

The difference-versus-mean (Bland–Altman) plot
`WantedExt.Biology.DifferenceVersusMeanWanted.differenceVersusMeanPlot` of paired readings from two
devices: each subject's point is the mean and the signed difference of its two readings. It is
bundled with that formula and its three stated consequences. The declaration keeps the full name
under which it was stated as a wanted definition, so its page stays linked.
-/

@[expose] public section

namespace WantedExt.Biology.DifferenceVersusMeanWanted

/-- The difference-versus-mean plot assigns one point to each subject with paired readings
of the same quantity in a fixed common unit. Its coordinates are the arithmetic mean and
signed difference, oriented as device A minus device B; both coordinates use that unit.
The subject index is retained even when points coincide. Zero difference means equal readings,
without reference to a known true value. Exchanging device labels preserves the mean and
negates the difference. Readings 494 and 512 L/min give the point (503, -18) L/min.

An approximately horizontal band supports considering a single additive summary; a trend
or widening band questions that choice. These are qualitative interpretations of the plot.

Source: J. M. Bland and D. G. Altman, "Statistical methods for assessing agreement between
two methods of clinical measurement", The Lancet (1986), Table 1 and "Measuring agreement",
Figure 2, https://www-users.york.ac.uk/~mb55/meas/ba.pdf. -/
noncomputable def differenceVersusMeanPlot (ι : Type*) :
    { plot : (ι → ℝ) → (ι → ℝ) → ι → ℝ × ℝ //
      (∀ (a b : ι → ℝ) (i : ι),
        plot a b i = ((a i + b i) / 2, a i - b i)) ∧
      (∀ (a b : ι → ℝ) (i : ι),
        (plot a b i).2 = 0 ↔ a i = b i) ∧
      (∀ (a b : ι → ℝ) (i : ι),
        plot b a i = ((plot a b i).1, -(plot a b i).2)) ∧
      (∀ (i : ι), plot (fun _ => 494) (fun _ => 512) i = (503, -18)) } :=
  ⟨fun a b i => ((a i + b i) / 2, a i - b i),
    fun _ _ _ => rfl,
    fun _ _ _ => sub_eq_zero,
    fun _ _ _ => Prod.ext (by dsimp only; ring) (by dsimp only; ring),
    fun _ => Prod.ext (by norm_num) (by norm_num)⟩

end WantedExt.Biology.DifferenceVersusMeanWanted
