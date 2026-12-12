/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PrepAdapter

@[expose] public section

/-! # The cutoff of a preprocessed buyer: `a < 1`, and strict chord or no tail above `c`

For a concave, continuous revenue curve `r` with `r 0 ≥ 0` and the cutoff
`a = virtualQuantile r c = Pr[Φ ≥ c]`:

* `virtualQuantile_lt_one`: if `Pr[value ≥ c] < 1` then `a < 1` (slopes `≥ c` on all of `(0, 1)`
  would give `c q ≤ r q` for every `q < 1`);
* `le_rightSlope_of_lt_cutoff`, `rightSlope_lt_of_cutoff_lt`: right slopes are `≥ c` on `(0, a)`
  and `< c` on `(a, 1)`; the slope **at** `a` itself is not determined (endpoint exception);
* `cutoff_cases`: if `0 < a < 1`, either the chord is strict, `c a < r(a)`, or `r 0 = 0` and
  `r q = c q` on `[0, a]` (a threshold atom: every virtual value on `(0, a)` is exactly `c`, so no
  virtual value lies strictly above `c`);
* `dilate_virtualCDF_eq_one`: in the second case, and when `a = 0`, the dilated buyer has right
  slopes `≤ 1`, so its virtual CDF is `1` at every `x > 1`;
* `buyer_cases`: every buyer with `Pr[value ≥ c] < 1` is either active for `prep_goodT`
  (`0 < a < 1` and the strict chord) or has dilated virtual CDF `1` on `(1, ∞)`.

No generic-`ε` assumption is used.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant

variable {r : ℝ → ℝ} {c : ℝ}

/-- The right slope of a function that is affine on `[w, b]`. -/
theorem rightSlope_eq_of_affine {f : ℝ → ℝ} {w b α β : ℝ} (hwb : w < b)
    (h : ∀ q ∈ Icc w b, f q = α * q + β) : rightSlope f w = α := by
  have hev : f =ᶠ[𝓝[Ioi w] w] fun q => α * q + β := by
    filter_upwards [Ioo_mem_nhdsGT hwb] with q hq using h q ⟨hq.1.le, hq.2.le⟩
  rw [rightSlope, hev.derivWithin_eq (h w ⟨le_rfl, hwb.le⟩)]
  have hd : HasDerivAt (fun q => α * q + β) α w := by
    simpa using ((hasDerivAt_id w).const_mul α).add_const β
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi w)

/-- Right slopes are at least `c` below the cutoff. -/
theorem le_rightSlope_of_lt_cutoff (hr : ConcaveOn ℝ (Icc 0 1) r) {w : ℝ} (hw0 : 0 < w)
    (hw : w < virtualQuantile r c) : c ≤ rightSlope r w := by
  have hw' : w < sSup (insert 0 (virtualSet r c)) := hw
  obtain ⟨x, hx, hwx⟩ := exists_lt_of_lt_csSup (insert_nonempty 0 (virtualSet r c)) hw'
  rcases hx with rfl | ⟨hx, hcx⟩
  · linarith
  · exact hcx.trans (antitoneOn_rightSlope hr ⟨hw0, hwx.trans hx.2⟩ hx hwx.le)

/-- Right slopes are below `c` above the cutoff. -/
theorem rightSlope_lt_of_cutoff_lt {w : ℝ} (hw : virtualQuantile r c < w) (hw1 : w < 1) :
    rightSlope r w < c := by
  by_contra h
  push Not at h
  have hmem : w ∈ virtualSet r c :=
    ⟨⟨lt_of_le_of_lt (virtualQuantile_nonneg (r := r) c) hw, hw1⟩, h⟩
  have hle : w ≤ virtualQuantile r c :=
    le_csSup (bddAbove_insert_virtualSet (r := r) c) (mem_insert_of_mem 0 hmem)
  linarith

/-- Slopes at least `c` on `(x, y)` give the chord bound `c (y - x) ≤ r y - r x`. -/
theorem chord_ge_of_slopes (hr : ConcaveOn ℝ (Icc 0 1) r) (hcr : ContinuousOn r (Icc 0 1))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hs : ∀ w ∈ Ioo x y, c ≤ rightSlope r w) : c * (y - x) ≤ r y - r x := by
  have hpt : ∀ w ∈ Ioo x y, 0 ≤ r w - r x - c * (w - x) := by
    intro w hw
    have h1 := (hs w hw).trans (rightSlope_le_slope_left hr hx hw.1 (hw.2.trans_le hy))
    rw [slope_def_field, le_div_iff₀ (by linarith [hw.1])] at h1
    linarith
  have hcont : ContinuousWithinAt r (Ioo x y) y :=
    (hcr y ⟨by linarith, hy⟩).mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hlin : Continuous fun w : ℝ => c * (w - x) := by fun_prop
  have ht : Tendsto (fun w => r w - r x - c * (w - x)) (𝓝[Ioo x y] y)
      (𝓝 (r y - r x - c * (y - x))) :=
    (hcont.tendsto.sub tendsto_const_nhds).sub ((hlin.tendsto y).mono_left nhdsWithin_le_nhds)
  have : (𝓝[Ioo x y] y).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hxy]; infer_instance
  have := ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with w hw using hpt w hw)
  linarith

/-- For `r` concave on `[0, 1]` with `r(0) ≥ 0` and `sellQuantile r c < 1`, `virtualQuantile r c
< 1`. -/
theorem virtualQuantile_lt_one (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0)
    (hs : sellQuantile r c < 1) : virtualQuantile r c < 1 := by
  by_contra h
  push Not at h
  refine absurd hs (not_lt.2 (le_of_forall_lt fun q hq => ?_))
  set q' := max ((q + 1) / 2) (1 / 2) with hq'
  have hqq : q < q' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hq'1 : q' < 1 := max_lt (by linarith) (by norm_num)
  have hq'0 : 0 < q' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hch := (le_rightSlope_of_lt_cutoff hr hq'0 (hq'1.trans_le h)).trans
    (rightSlope_le_slope_left hr le_rfl hq'0 hq'1)
  rw [slope_def_field, sub_zero, le_div_iff₀ hq'0] at hch
  have hmem : q' ∈ sellSet r c := ⟨⟨hq'0.le, hq'1.le⟩, by linarith⟩
  exact hqq.trans_le (le_csSup (bddAbove_sellSet c) hmem)

/-- For `r` concave and continuous on `[0, 1]` with `r 0 ≥ 0`, and `a = virtualQuantile r c`
with `0 < a < 1`: either `c * a < r a`, or `r 0 = 0` and `r q = c * q` for every `q ∈ [0, a]`. -/
theorem cutoff_cases (hr : ConcaveOn ℝ (Icc 0 1) r) (hcr : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) (ha0 : 0 < virtualQuantile r c) (ha1 : virtualQuantile r c < 1) :
    c * virtualQuantile r c < r (virtualQuantile r c) ∨
      (r 0 = 0 ∧ ∀ q ∈ Icc 0 (virtualQuantile r c), r q = c * q) := by
  set a := virtualQuantile r c with ha
  have hslope : ∀ w ∈ Ioo 0 a, c ≤ rightSlope r w := fun w hw =>
    le_rightSlope_of_lt_cutoff hr hw.1 hw.2
  have hga := chord_ge_of_slopes hr hcr le_rfl ha0 ha1.le hslope
  rcases lt_or_eq_of_le (show c * a ≤ r a by linarith) with hlt | heq
  · exact Or.inl hlt
  · right
    have hz : r 0 = 0 := le_antisymm (by linarith) hr0
    refine ⟨hz, fun q hq => ?_⟩
    rcases eq_or_lt_of_le hq.1 with h0 | hq0
    · rw [← h0, hz, mul_zero]
    rcases eq_or_lt_of_le hq.2 with h1 | hqa
    · rw [h1]; exact heq.symm
    have hlo := chord_ge_of_slopes hr hcr le_rfl hq0 (hqa.le.trans ha1.le) fun w hw =>
      hslope w ⟨hw.1, hw.2.trans hqa⟩
    have hhi := chord_ge_of_slopes hr hcr hq0.le hqa ha1.le fun w hw =>
      hslope w ⟨hq0.trans hw.1, hw.2⟩
    linarith

/-- **No tail above the threshold**: if `r q = c q` on `(0, a]` (vacuous for `a = 0`), the dilated
buyer has virtual CDF `1` at every `x > 1`. -/
theorem dilate_virtualCDF_eq_one (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0)
    (hr1 : 0 ≤ r 1) {u a : ℝ} (hu : 1 ≤ u) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hlin : ∀ q ∈ Ioc 0 a, r q = c * q) {x : ℝ} (hx : 1 < x) :
    virtualCDF (dilateCurve r c u a) x = 1 := by
  have hu0 : 0 ≤ u := by linarith
  have hlow : ∀ q ∈ Ioc 0 a, dilateCurve r c u a q = q := by
    intro q hq
    rw [dilateCurve_eq_capCurve hc hr hr1 hu0 ha1 hq.1.le hq.2]
    unfold capCurve
    rw [hlin q hq, mul_div_cancel_left₀ q hc.ne']
    exact min_eq_left (by nlinarith [hq.1])
  have hva : 0 ≤ dilateCurve r c u a a := by
    rcases eq_or_lt_of_le ha0 with h | h
    · have h00 := dilateCurve_zero (u := u) hc hr hr0 hr1 hu0 (le_refl (0 : ℝ)) one_pos
      exact le_of_eq (by rw [← h, h00])
    · rw [hlow a ⟨h, le_rfl⟩]; exact h.le
  have hne : (1 : ℝ) - a ≠ 0 := by linarith
  have htop : ∀ w ∈ Ioo (0 : ℝ) 1, rightSlope (dilateCurve r c u a) w ≤ 1 := by
    intro w hw
    rcases lt_or_ge w a with hwa | haw
    · rw [rightSlope_eq_of_affine (α := 1) (β := 0) hwa fun q hq => by
        rw [hlow q ⟨by linarith [hw.1, hq.1], hq.2⟩]; ring]
    · set K := dilateCurve r c u a a / (1 - a) with hKd
      have hK : 0 ≤ K := div_nonneg hva (by linarith)
      rw [rightSlope_eq_of_affine (α := -K) (β := K) hw.2 fun q hq => by
        rw [dilateCurve_eq_chord hc hr hr1 hu0 ha0 ha1 (haw.trans hq.1) hq.2, hKd]
        field_simp
        ring]
      linarith
  have hconc := concaveOn_dilateCurve (u := u) (a := a) hc hr
  unfold virtualCDF
  rw [virtualLaw_real_Iio hconc x, virtualQuantile_eq_zero htop hx, sub_zero]

/-- For `c > 0`, `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `r(1) ≥ 0`, `u ≥ 1`,
and `sellQuantile r c < 1`: either `a = virtualQuantile r c` satisfies `0 < a < 1` and `c * a <
r a`, or `virtualCDF (dilateCurve r c u a) x = 1` for every `x > 1`. -/
theorem buyer_cases (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hcr : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) {u : ℝ} (hu : 1 ≤ u)
    (hs : sellQuantile r c < 1) :
    (0 < virtualQuantile r c ∧ virtualQuantile r c < 1 ∧
        c * virtualQuantile r c < r (virtualQuantile r c)) ∨
      ∀ x, 1 < x → virtualCDF (dilateCurve r c u (virtualQuantile r c)) x = 1 := by
  have ha1 := virtualQuantile_lt_one hr hr0 hs
  rcases eq_or_lt_of_le (virtualQuantile_nonneg (r := r) c) with h0 | ha0
  · right
    intro x hx
    refine dilate_virtualCDF_eq_one hc hr hr0 hr1 hu (virtualQuantile_nonneg c) ha1
      (fun q hq => absurd (hq.1.trans_le hq.2) (by rw [← h0]; exact lt_irrefl 0)) hx
  · rcases cutoff_cases hr hcr hr0 ha0 ha1 with h | ⟨-, hlin⟩
    · exact Or.inl ⟨ha0, ha1, h⟩
    · right
      intro x hx
      exact dilate_virtualCDF_eq_one hc hr hr0 hr1 hu ha0.le ha1
        (fun q hq => hlin q ⟨hq.1.le, hq.2⟩) hx

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
