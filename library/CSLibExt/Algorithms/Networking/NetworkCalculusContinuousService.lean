/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.NetworkCalculusExtendedBounds
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-! # Left-limit witnesses for continuous minimum service curves

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Proposition 1.3.1 and Theorem 3.1.8.
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.NetworkCalculus.ExtendedCurve

open scoped ENNReal Topology
open Set Filter

/-- The value just to the left of a time, computed as the supremum over
strictly earlier times. This differs from the value at a right-hand jump.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Proposition 1.3.1 and Theorem 3.1.8. -/
noncomputable def leftValue (R : ExtendedCurve) (t : ℝ) : ℝ≥0∞ :=
  ⨆ s : Set.Iio t, R s

private theorem leftValue_le (R : ExtendedCurve) (t : ℝ) : R.leftValue t ≤ R t :=
  iSup_le fun s => R.toOrderHom.monotone s.2.le

private theorem leftValue_zero (R : ExtendedCurve) : R.leftValue 0 = 0 := by
  apply le_antisymm _ zero_le
  exact iSup_le fun s : Set.Iio (0 : ℝ) => (R.zero_of_neg s.2).le

private theorem lowerSemicontinuous_leftValue (R : ExtendedCurve) :
    LowerSemicontinuous R.leftValue := by
  intro t y hy
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hy
  filter_upwards [isOpen_Ioi.mem_nhds s.2] with x hx
  exact hs.trans_le (le_iSup (fun r : Set.Iio x => R r) ⟨s, hx⟩)

/-- For continuous service, every split using the input's left value is
an upper bound on the original convolution. This does not require that
the infimum is attained using the input's actual value.

Derived here by approaching the split from below and using continuity
only on the service term.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Theorem 3.1.8, Eq. (3.11) and proof. -/
theorem conv_le_leftValue_add {R β : ExtendedCurve} (h0 : R 0 = 0)
    (hβ : Continuous (β : ℝ → ℝ≥0∞)) {t x : ℝ} (hx : x ∈ Set.Icc 0 t) :
    R.conv β t ≤ R.leftValue x + β (t - x) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    simpa only [sub_self, h0, zero_add, leftValue_zero, sub_zero] using
      (conv_le R β (s := t) hx.2 le_rfl)
  · have hnb : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
    have hc : Continuous (fun y : ℝ => R.leftValue x + β (t - y)) :=
      continuous_const.add (hβ.comp (continuous_const.sub continuous_id))
    have hlim : Tendsto (fun y : ℝ => R.leftValue x + β (t - y)) (𝓝[<] x)
        (𝓝 (R.leftValue x + β (t - x))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    have hn : Set.Ioi (0 : ℝ) ∈ 𝓝[<] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds h)
    filter_upwards [hn, self_mem_nhdsWithin] with y hy hyx
    have hy0 : 0 ≤ y := hy.le
    have hyt : y ≤ t := hyx.le.trans hx.2
    have hb := conv_le R β (s := t - y) (sub_nonneg.mpr hyt) (sub_le_self t hy0)
    rw [sub_sub_cancel] at hb
    exact hb.trans (add_le_add (le_iSup (fun u : Set.Iio x => R u) ⟨y, hyx⟩) le_rfl)

/-- With continuous `β`, convolution is attained at some split after
replacing the input at the split by its left value. It need not be attained
using the input's actual value at that split.

Derived here by minimizing a lower semicontinuous function on `[0,t]` and
approaching a positive split from below. At zero the normalized input
already agrees with its left value.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Theorem 3.1.8, Eq. (3.10). -/
theorem exists_conv_eq_leftValue_add {R β : ExtendedCurve} (h0 : R 0 = 0)
    (hβ : Continuous (β : ℝ → ℝ≥0∞)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x ∈ Set.Icc 0 t, R.conv β t = R.leftValue x + β (t - x) := by
  have hc : Continuous (fun x : ℝ => β (t - x)) :=
    hβ.comp (continuous_const.sub continuous_id)
  have hl := (lowerSemicontinuous_leftValue R).add hc.lowerSemicontinuous
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht⟩
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    hne isCompact_Icc (hl.lowerSemicontinuousOn (Set.Icc 0 t))
  refine ⟨x, hx, le_antisymm (conv_le_leftValue_add h0 hβ hx) ?_⟩
  apply (le_conv_iff R β ht).2
  intro s hs
  have hmem : t - s ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
  have hh : R.leftValue x + β (t - x) ≤ R.leftValue (t - s) + β (t - (t - s)) :=
    hmin hmem
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add (leftValue_le R _) le_rfl)

/-- For continuous `β`, the minimum service guarantee is equivalent to
having a left-value witness at every nonnegative time, with `β(0) = 0`.
Only the service curve needs continuity; the input may jump.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Proposition 1.3.1, Eq. (1.9). -/
theorem isServiceFor_iff_leftValue {R D β : ExtendedCurve} (h0 : R 0 = 0)
    (hβ : Continuous (β : ℝ → ℝ≥0∞)) :
    β.IsServiceFor R D ↔ β 0 = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ x ∈ Set.Icc 0 t, R.leftValue x + β (t - x) ≤ D t := by
  constructor
  · rintro ⟨hβ0, h⟩
    refine ⟨hβ0, fun t ht => ?_⟩
    obtain ⟨x, hx, heq⟩ := exists_conv_eq_leftValue_add h0 hβ ht
    exact ⟨x, hx, heq ▸ h t ht⟩
  · rintro ⟨hβ0, h⟩
    refine ⟨hβ0, fun t ht => ?_⟩
    obtain ⟨x, hx, hx'⟩ := h t ht
    exact (conv_le_leftValue_add h0 hβ hx).trans hx'

end Cslib.Algorithms.Networking.NetworkCalculus.ExtendedCurve
