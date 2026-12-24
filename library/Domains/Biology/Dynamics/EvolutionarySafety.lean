/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Evolutionary safety of a mutagenic drug

A mutagenic drug raises the mutation rate of a virus from its natural value `u₀` per base to
`u₁ = s u₀`, with a fold increase `s > 1`. The treatment is *evolutionarily safe* when it does not
raise the number of mutants of concern above the number expected without treatment. In the
simplified within-host model of Lobinska, Pilpel and Nowak, which follows only the growth phase of
length `T` with replication rate `b`, mutation of any of `m` positions is lethal and mutation of
any of `n` other positions gives the mutant of concern. Write `h = b T`. To first order in the
mutation rate, using `(1 - u)^(m + n) ≈ 1 - u (m + n)` and `1 - e^(-h n u) ≈ h n u`, the mutant
load at time `T` is proportional to `u e^(-h m u)` (`firstOrderMutantLoad`), and the
*evolutionary risk factor*, the ratio of the mutant loads with and without treatment, becomes
`ERF = u₁ e^(-h m u₁) / (u₀ e^(-h m u₀))` (`firstOrderRiskFactor`).

* `firstOrderRiskFactor_lt_one_iff`: for `h > 0`, `u₀ > 0` and `s > 1`, the treatment is safe in
  this approximation, `ERF < 1`, exactly when `m > log s / (h u₀ (s - 1))`.
* `strictMonoOn_firstOrderMutantLoad`, `strictAntiOn_firstOrderMutantLoad`: for `h > 0` (and
  `m > 0` for the second), the first-order mutant load is one-humped in the mutation rate, with its
  maximum at `u* = 1 / (h m)` (`humpRate`).
* `firstOrderRiskFactor_lt_one_of_humpRate_lt`: if `u₀ > u*`, every increase of the mutation rate
  is safe in this approximation.

All statements concern the first-order approximation, not the exact model. For the full model,
which adds a clearance phase, the source reads the inequality on `m` as a sufficient condition.

## References

* G. Lobinska, Y. Pilpel and M. A. Nowak, *Evolutionary safety of lethal mutagenesis driven by
  antiviral treatment*, PLoS Biology 21 (2023), e3002214, Results, Eq. (4), and Methods,
  Eqs. (25)–(33), <https://doi.org/10.1371/journal.pbio.3002214>.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.EvolutionarySafety

open Real Set

/-- **First-order mutant load.** For `h = b T`, the product of the replication rate `b` and the
length `T` of the growth phase, `m` lethal positions and a mutation rate `u` per base, the
first-order mutant load is `u e^(-h m u)`.

Source: G. Lobinska, Y. Pilpel and M. A. Nowak, *Evolutionary safety of lethal mutagenesis driven
by antiviral treatment*, PLoS Biology 21 (2023), e3002214, Methods, Eqs. (25)–(31): with
`(1 - u)^(m + n)` replaced by `1 - u (m + n)` and `1 - e^(-h n u)` by `h n u`, for the `n`
positions whose mutation gives the mutant of concern, the ratio of the mutant loads at two mutation
rates becomes the ratio of `u e^(-h m u)` at those rates (Eq. (31)). -/
noncomputable def firstOrderMutantLoad (h : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  u * exp (-(h * m * u))

/-- **First-order evolutionary risk factor.** For `h = b T`, `m` lethal positions, the natural
mutation rate `u₀` and the mutation rate `u₁` under treatment, the first-order evolutionary risk
factor is `ERF = u₁ e^(-h m u₁) / (u₀ e^(-h m u₀))`, the ratio of the first-order mutant loads
(`firstOrderMutantLoad`) with and without treatment. With Lean's `x / 0 = 0` it is `0` when
`u₀ = 0`.

Source: G. Lobinska, Y. Pilpel and M. A. Nowak, *Evolutionary safety of lethal mutagenesis driven
by antiviral treatment*, PLoS Biology 21 (2023), e3002214, Methods, Eq. (31). -/
noncomputable def firstOrderRiskFactor (h : ℝ) (m : ℕ) (u₀ u₁ : ℝ) : ℝ :=
  firstOrderMutantLoad h m u₁ / firstOrderMutantLoad h m u₀

/-- **Hump of the mutant load.** For `h = b T`, the product of the replication rate `b` and the
length `T` of the growth phase, and `m` lethal positions, the hump rate is `u* = 1 / (h m)`. With
Lean's `x / 0 = 0` it is `0` when `h m = 0`.

Source: G. Lobinska, Y. Pilpel and M. A. Nowak, *Evolutionary safety of lethal mutagenesis driven
by antiviral treatment*, PLoS Biology 21 (2023), e3002214, Methods, Eq. (27), which places
the single maximum of the mutant load at the end of the growth phase near `u*` when `m u*` is
small. -/
noncomputable def humpRate (h : ℝ) (m : ℕ) : ℝ :=
  1 / (h * m)

/-- The first-order risk factor at `u₁ = s u₀` is `s e^(-h m u₀ (s - 1))` when `u₀ ≠ 0`. -/
private theorem firstOrderRiskFactor_smul (h : ℝ) (m : ℕ) {u₀ : ℝ} (hu : u₀ ≠ 0) (s : ℝ) :
    firstOrderRiskFactor h m u₀ (s * u₀) = s * exp (-(h * m * u₀ * (s - 1))) := by
  unfold firstOrderRiskFactor firstOrderMutantLoad
  have he : exp (-(h * m * (s * u₀))) = exp (-(h * m * u₀)) * exp (-(h * m * u₀ * (s - 1))) := by
    rw [← exp_add]
    ring_nf
  rw [he]
  field_simp

/-- **Evolutionary safety condition.** Let `h = b T > 0` be the product of the replication rate
and the length of the growth phase, `m` the number of lethal positions, `u₀ > 0` the natural
mutation rate per base and `s > 1` the fold increase of the mutation rate under treatment, so
that `u₁ = s u₀`. Then the first-order evolutionary risk factor
`ERF = u₁ e^(-h m u₁) / (u₀ e^(-h m u₀))` (`firstOrderRiskFactor`) is less than `1`, that is, the
treatment is evolutionarily safe in this approximation, if and only if
`m > log s / (h u₀ (s - 1))`.

Source: G. Lobinska, Y. Pilpel and M. A. Nowak, *Evolutionary safety of lethal mutagenesis driven
by antiviral treatment*, PLoS Biology 21 (2023), e3002214, Results, Eq. (4), and Methods,
Eqs. (31)–(33). -/
theorem firstOrderRiskFactor_lt_one_iff (m : ℕ) {h u₀ s : ℝ} (hh : 0 < h) (hu : 0 < u₀)
    (hs : 1 < s) :
    firstOrderRiskFactor h m u₀ (s * u₀) < 1 ↔ Real.log s / (h * u₀ * (s - 1)) < m := by
  rw [firstOrderRiskFactor_smul h m hu.ne' s]
  have hs0 : 0 < s := by linarith
  have hpos : 0 < h * u₀ * (s - 1) := mul_pos (mul_pos hh hu) (by linarith)
  have hexp : s * exp (-(h * m * u₀ * (s - 1))) = exp (Real.log s - h * m * u₀ * (s - 1)) := by
    rw [exp_sub, exp_log hs0, div_eq_mul_inv, exp_neg]
  rw [hexp, Real.exp_lt_one_iff, div_lt_iff₀ hpos, sub_neg]
  constructor <;> intro hlt <;> linarith

/-- The derivative of the first-order mutant load is `e^(-h m u) (1 - h m u)`. -/
private theorem hasDerivAt_firstOrderMutantLoad (h : ℝ) (m : ℕ) (u : ℝ) :
    HasDerivAt (firstOrderMutantLoad h m) (exp (-(h * m * u)) * (1 - h * m * u)) u := by
  have h1 : HasDerivAt (fun v : ℝ => -(h * m * v)) (-(h * m)) u := by
    simpa [neg_mul] using (hasDerivAt_id u).const_mul (-(h * m))
  unfold firstOrderMutantLoad
  convert (hasDerivAt_id' u).mul h1.exp using 1
  ring

private theorem continuous_firstOrderMutantLoad (h : ℝ) (m : ℕ) :
    Continuous (firstOrderMutantLoad h m) := by
  unfold firstOrderMutantLoad
  fun_prop

/-- **The first-order mutant load rises up to the hump.** For `h = b T > 0` and `m` lethal
positions, the first-order mutant load `u e^(-h m u)` (`firstOrderMutantLoad`) is strictly
increasing in the mutation rate `u` for `u ≤ u* = 1 / (h m)` (`humpRate`).

Source: derived here, for the first-order load. G. Lobinska, Y. Pilpel and M. A. Nowak,
*Evolutionary safety of lethal mutagenesis driven by antiviral treatment*, PLoS Biology 21 (2023),
e3002214, Methods, Eq. (27), place the single maximum of the mutant load at the end of the growth
phase near `u*` when `m u*` is small. -/
theorem strictMonoOn_firstOrderMutantLoad {h : ℝ} {m : ℕ} (hh : 0 < h) :
    StrictMonoOn (firstOrderMutantLoad h m) (Iic (humpRate h m)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_firstOrderMutantLoad h m).continuousOn fun u hu => ?_
  rw [interior_Iic, mem_Iio] at hu
  rw [(hasDerivAt_firstOrderMutantLoad h m u).deriv]
  refine mul_pos (exp_pos _) ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hhm : 0 < h * m := mul_pos hh (Nat.cast_pos.mpr hm)
    rw [humpRate, lt_div_iff₀ hhm] at hu
    linarith

/-- **The first-order mutant load falls beyond the hump.** For `h = b T > 0` and `m > 0` lethal
positions, the first-order mutant load `u e^(-h m u)` (`firstOrderMutantLoad`) is strictly
decreasing in the mutation rate `u` for `u ≥ u* = 1 / (h m)` (`humpRate`).

Source: derived here, for the first-order load. G. Lobinska, Y. Pilpel and M. A. Nowak,
*Evolutionary safety of lethal mutagenesis driven by antiviral treatment*, PLoS Biology 21 (2023),
e3002214, Methods, Eq. (27), place the single maximum of the mutant load at the end of the growth
phase near `u*` when `m u*` is small. -/
theorem strictAntiOn_firstOrderMutantLoad {h : ℝ} {m : ℕ} (hh : 0 < h) (hm : 0 < m) :
    StrictAntiOn (firstOrderMutantLoad h m) (Ici (humpRate h m)) := by
  have hhm : 0 < h * m := mul_pos hh (Nat.cast_pos.mpr hm)
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_firstOrderMutantLoad h m).continuousOn fun u hu => ?_
  rw [interior_Ici, mem_Ioi, humpRate, div_lt_iff₀ hhm] at hu
  rw [(hasDerivAt_firstOrderMutantLoad h m u).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (by linarith)

/-- **Beyond the hump every increase is safe.** Let `h = b T > 0`, `m > 0` lethal positions and a
natural mutation rate `u₀` greater than `u* = 1 / (h m)` (`humpRate`). Then for every fold
increase `s > 1` of the mutation rate the first-order evolutionary risk factor
`ERF = s u₀ e^(-h m s u₀) / (u₀ e^(-h m u₀))` (`firstOrderRiskFactor`) is less than `1`: in this
approximation any increase of the mutation rate is evolutionarily safe.

Source: G. Lobinska, Y. Pilpel and M. A. Nowak, *Evolutionary safety of lethal mutagenesis driven
by antiviral treatment*, PLoS Biology 21 (2023), e3002214, Results (before Eq. (4)) and Methods
(after Eq. (27)). -/
theorem firstOrderRiskFactor_lt_one_of_humpRate_lt {h u₀ s : ℝ} {m : ℕ} (hh : 0 < h)
    (hm : 0 < m) (hu : humpRate h m < u₀) (hs : 1 < s) :
    firstOrderRiskFactor h m u₀ (s * u₀) < 1 := by
  have hhm : 0 < h * m := mul_pos hh (Nat.cast_pos.mpr hm)
  have hu0 : 0 < u₀ := lt_trans (by unfold humpRate; positivity) hu
  rw [humpRate, div_lt_iff₀ hhm] at hu
  rw [firstOrderRiskFactor_lt_one_iff m hh hu0 hs, div_lt_iff₀ (by nlinarith)]
  have hlog : Real.log s < s - 1 := Real.log_lt_sub_one_of_pos (by linarith) hs.ne'
  nlinarith

end Domains.Biology.Dynamics.EvolutionarySafety
