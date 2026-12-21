/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Forward
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-! # A regular law from convex odds

Derived converse of `odds_convexOn`, for a law with a finite positive top `ū > 0`. Let `Y` be
nonnegative, nondecreasing and convex on the open interior `(0, ū)` with `Y(p) → 0` as `p → 0⁺`.
Define the revenue curve

`r(q) = sup {q p : 0 ≤ p < ū, q (1 + Y(p)) ≤ 1}`   (with `Y` extended by `0` at `0`),

the perspective form of the upper inverse of `1 + Y`. Then (`OddsData`):

* `r` is concave and continuous on `[0, 1]`, `r(0) = 0` and `0 ≤ r(1)`;
* its value law (`RevenueCurveLaw.valueLaw`, an actual probability law) has odds `Y` on `(0, ū)`:
  `Pr[value < p] = Y(p)/(1 + Y(p))`;
* `Pr[value < p] = 1` above `ū`, and `Pr[value ≥ ū] = inf_{0<p<ū} 1/(1 + Y(p))`, the atom at the
  top (zero when `Y` is unbounded near `ū`). Because `OddsData u Y` constrains `Y` only on
  `(0, ū)`, an arbitrary value assigned to `Y(ū)` need not determine the top atom; the theorem
  `sellQuantile_curve_top_of_tendsto` gives `1/(1 + Y(ū))` if `Y` tends to the assigned endpoint
  `Y(ū)` from the left (`Tendsto Y (𝓝[<] ū) (𝓝 (Y ū))`).

The premise `Y(0⁺) = 0` cannot be dropped: `Y ≡ 1` is convex, but its left CDF `1/2` near `0`
would need an atom at `0`, and no continuous concave curve with `r(0) ≥ 0, r(1) ≥ 0` has such
a value law (`no_curve_of_half_atom_at_zero` in the tests).

Source for the curve-to-law map: Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of
anonymous pricing*, arXiv:1811.00763, §2.3 and Appendix A (Fact 5); this odds converse is derived
here rather than stated in the source.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.OddsCurve

open RevenueCurveLaw

/-- **Admissible odds data with finite positive top `u`.** `OddsData u Y` records five conditions
on `u : ℝ` and `Y : ℝ → ℝ`: `0 < u`; `0 ≤ Y p` for all `p ∈ Ioo 0 u`; `MonotoneOn Y (Ioo 0 u)`;
`ConvexOn ℝ (Ioo 0 u) Y`; and `Tendsto Y (𝓝[>] 0) (𝓝 0)`. -/
structure OddsData (u : ℝ) (Y : ℝ → ℝ) : Prop where
  pos : 0 < u
  nonneg : ∀ p ∈ Ioo 0 u, 0 ≤ Y p
  mono : MonotoneOn Y (Ioo 0 u)
  convex : ConvexOn ℝ (Ioo 0 u) Y
  lim_zero : Tendsto Y (𝓝[>] 0) (𝓝 0)

/-- `extOdds Y p` extends `Y` by `0` on `(-∞, 0]`: `if p ≤ 0 then 0 else Y p`. -/
noncomputable def extOdds (Y : ℝ → ℝ) (p : ℝ) : ℝ := if p ≤ 0 then 0 else Y p

/-- `admissible u Y q = {p ∈ Ico 0 u | q * (1 + extOdds Y p) ≤ 1}`: the prices `p ∈ [0, u)`
satisfying `q * (1 + Y(p)) ≤ 1`, with `Y` extended by `0` at `p = 0`. -/
def admissible (u : ℝ) (Y : ℝ → ℝ) (q : ℝ) : Set ℝ := {p ∈ Ico 0 u | q * (1 + extOdds Y p) ≤ 1}

/-- The revenue curve `curveOfOdds u Y q = sSup ((fun p => q * p) '' admissible u Y q)`, i.e.
`sup {q * p : 0 ≤ p < u, q * (1 + extOdds Y p) ≤ 1}`. -/
noncomputable def curveOfOdds (u : ℝ) (Y : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup ((fun p => q * p) '' admissible u Y q)

variable {u : ℝ} {Y : ℝ → ℝ}

namespace OddsData

variable (h : OddsData u Y)
include h

omit h in
lemma extOdds_of_pos {p : ℝ} (hp : 0 < p) : extOdds Y p = Y p := by
  simp [extOdds, not_le.2 hp]

omit h in
lemma extOdds_zero : extOdds Y 0 = 0 := by simp [extOdds]


lemma extOdds_nonneg {p : ℝ} (hp : p ∈ Ico 0 u) : 0 ≤ extOdds Y p := by
  rcases eq_or_lt_of_le hp.1 with h0 | h0
  · rw [← h0, extOdds_zero]
  · rw [extOdds_of_pos h0]; exact h.nonneg p ⟨h0, hp.2⟩

lemma extOdds_mono : MonotoneOn (extOdds Y) (Ico 0 u) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0, extOdds_zero]; exact h.extOdds_nonneg hy
  · rw [extOdds_of_pos h0, extOdds_of_pos (lt_of_lt_of_le h0 hxy)]
    exact h.mono ⟨h0, hx.2⟩ ⟨lt_of_lt_of_le h0 hxy, hy.2⟩ hxy

lemma continuousOn : ContinuousOn Y (Ioo 0 u) := h.convex.continuousOn isOpen_Ioo

/-- **Chord bound from the origin.** Under `OddsData u Y` (`0 < u`, `Y` nonnegative,
nondecreasing and convex on `(0, u)`, and `Y(p) → 0` as `p → 0⁺`), for `0 < c ≤ 1` and
`y ∈ Ioo 0 u`, `Y (c * y) ≤ c * Y y`. -/
lemma le_mul_of_chord {c y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hy : y ∈ Ioo 0 u) :
    Y (c * y) ≤ c * Y y := by
  rcases eq_or_lt_of_le hc1 with h1 | h1
  · rw [h1, one_mul, one_mul]
  have hcy : c * y ∈ Ioo 0 u := ⟨mul_pos hc0 hy.1, by nlinarith [hy.2, hy.1]⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Y (c * y) ≤ (1 - c) * Y ε + c * Y y := by
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < y :=
      nhdsWithin_le_nhds (Iio_mem_nhds hy.1)
    filter_upwards [hlt, self_mem_nhdsWithin] with ε hεy (hε : 0 < ε)
    have hεu : ε ∈ Ioo 0 u := ⟨hε, lt_trans hεy hy.2⟩
    have hconv := h.convex.2 hεu hy (by linarith : (0 : ℝ) ≤ 1 - c) hc0.le (by ring)
    simp only [smul_eq_mul] at hconv
    have hmem : (1 - c) * ε + c * y ∈ Ioo 0 u :=
      (convex_Ioo 0 u) hεu hy (by linarith) hc0.le (by ring)
    have hle : c * y ≤ (1 - c) * ε + c * y := by nlinarith
    exact (h.mono hcy hmem hle).trans hconv
  have ht : Tendsto (fun ε => (1 - c) * Y ε + c * Y y) (𝓝[>] 0) (𝓝 ((1 - c) * 0 + c * Y y)) :=
    (h.lim_zero.const_mul _).add_const _
  have := ge_of_tendsto ht hev
  simpa using this

/-- Under `OddsData u Y` (in particular `Y` nonnegative, nondecreasing and convex on `(0, u)`
with `Y(p) → 0` as `p → 0⁺`), the zero-extended odds `extOdds Y` are convex on `[0, u)`. -/
lemma convexOn_extOdds : ConvexOn ℝ (Ico 0 u) (extOdds Y) := by
  refine ⟨convex_Ico 0 u, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hmem : a * x + b * y ∈ Ico 0 u := (convex_Ico 0 u) hx hy ha hb hab
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0 <;> rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · subst hx0; subst hy0; simp [extOdds_zero]
  · subst hx0
    simp only [mul_zero, zero_add, extOdds_zero]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0; simp [extOdds_zero]
    · rw [extOdds_of_pos (mul_pos hb0 hy0), extOdds_of_pos hy0]
      exact h.le_mul_of_chord hb0 (by linarith) ⟨hy0, hy.2⟩
  · subst hy0
    simp only [mul_zero, add_zero, extOdds_zero]
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0; simp [extOdds_zero]
    · rw [extOdds_of_pos (mul_pos ha0 hx0), extOdds_of_pos hx0]
      exact h.le_mul_of_chord ha0 (by linarith) ⟨hx0, hx.2⟩
  · have hpos : 0 < a * x + b * y := by
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hy0
      · nlinarith [mul_pos ha0 hx0, mul_nonneg hb hy0.le]
    rw [extOdds_of_pos hpos, extOdds_of_pos hx0, extOdds_of_pos hy0]
    have := h.convex.2 ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ ha hb hab
    simpa only [smul_eq_mul] using this

lemma zero_mem_admissible {q : ℝ} (hq : q ≤ 1) : (0 : ℝ) ∈ admissible u Y q :=
  ⟨⟨le_rfl, h.pos⟩, by rw [extOdds_zero, add_zero, mul_one]; exact hq⟩

omit h in
lemma bddAbove_image {q : ℝ} (hq : 0 ≤ q) :
    BddAbove ((fun p => q * p) '' admissible u Y q) := by
  refine ⟨q * u, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact mul_le_mul_of_nonneg_left hp.1.2.le hq

lemma curve_le {q c : ℝ} (hq1 : q ≤ 1) (hc : ∀ p ∈ admissible u Y q, q * p ≤ c) :
    curveOfOdds u Y q ≤ c :=
  csSup_le ⟨_, ⟨0, h.zero_mem_admissible hq1, rfl⟩⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hc p hp)

lemma curve_nonneg {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ curveOfOdds u Y q := by
  have : q * 0 ≤ curveOfOdds u Y q :=
    le_csSup (bddAbove_image hq.1) ⟨0, h.zero_mem_admissible hq.2, rfl⟩
  simpa using this

lemma curve_le_mul {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : curveOfOdds u Y q ≤ q * u :=
  h.curve_le hq.2 fun _ hp => mul_le_mul_of_nonneg_left hp.1.2.le hq.1

lemma curve_zero : curveOfOdds u Y 0 = 0 :=
  le_antisymm (by simpa using h.curve_le_mul ⟨le_rfl, zero_le_one⟩)
    (h.curve_nonneg ⟨le_rfl, zero_le_one⟩)

/-- **Perspective combination of admissible prices.** Under `OddsData u Y`, if `0 ≤ q₁`, `0 ≤ q₂`,
`0 ≤ a`, `0 ≤ b`, `a + b = 1`, `0 < a * q₁ + b * q₂`, `p₁ ∈ admissible u Y q₁`, and
`p₂ ∈ admissible u Y q₂`, then
`(a * q₁ * p₁ + b * q₂ * p₂) / (a * q₁ + b * q₂) ∈ admissible u Y (a * q₁ + b * q₂)`. -/
lemma mem_admissible_comb {q₁ q₂ a b p₁ p₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hq : 0 < a * q₁ + b * q₂) (hp₁ : p₁ ∈ admissible u Y q₁)
    (hp₂ : p₂ ∈ admissible u Y q₂) (hab : a + b = 1) :
    (a * q₁ * p₁ + b * q₂ * p₂) / (a * q₁ + b * q₂) ∈ admissible u Y (a * q₁ + b * q₂) := by
  set q := a * q₁ + b * q₂
  set w₁ := a * q₁ / q
  set w₂ := b * q₂ / q
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw : w₁ + w₂ = 1 := by simp only [w₁, w₂]; rw [← add_div]; exact div_self hq.ne'
  have hp : (a * q₁ * p₁ + b * q₂ * p₂) / q = w₁ * p₁ + w₂ * p₂ := by
    simp only [w₁, w₂]; ring
  rw [hp]
  have hmem := (convex_Ico 0 u) hp₁.1 hp₂.1 hw₁ hw₂ hw
  simp only [smul_eq_mul] at hmem
  refine ⟨hmem, ?_⟩
  have hconv := h.convexOn_extOdds.2 hp₁.1 hp₂.1 hw₁ hw₂ hw
  simp only [smul_eq_mul] at hconv
  have hqw₁ : q * w₁ = a * q₁ := by simp only [w₁]; field_simp
  have hqw₂ : q * w₂ = b * q₂ := by simp only [w₂]; field_simp
  have hqdef : q = a * q₁ + b * q₂ := rfl
  have e : q * (1 + (w₁ * extOdds Y p₁ + w₂ * extOdds Y p₂)) =
      a * (q₁ * (1 + extOdds Y p₁)) + b * (q₂ * (1 + extOdds Y p₂)) := by
    linear_combination hqdef + (extOdds Y p₁) * hqw₁ + (extOdds Y p₂) * hqw₂
  calc q * (1 + extOdds Y (w₁ * p₁ + w₂ * p₂))
      ≤ q * (1 + (w₁ * extOdds Y p₁ + w₂ * extOdds Y p₂)) := by gcongr
    _ = a * (q₁ * (1 + extOdds Y p₁)) + b * (q₂ * (1 + extOdds Y p₂)) := e
    _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact hp₁.2
        · exact hp₂.2
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- **Concavity of `curveOfOdds`.** For odds `Y` satisfying `OddsData u Y` (`0 < u`, `Y`
nonnegative, nondecreasing and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`), the constructed
revenue curve `curveOfOdds u Y` is concave on `[0, 1]`. -/
theorem concaveOn_curve : ConcaveOn ℝ (Icc 0 1) (curveOfOdds u Y) := by
  refine ⟨convex_Icc 0 1, fun q₁ hq₁ q₂ hq₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set q := a * q₁ + b * q₂
  have hqI : q ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hq₁ hq₂ ha hb hab
  rcases eq_or_lt_of_le hqI.1 with hq0 | hq0
  · -- `q = 0`: both terms vanish
    have h1 : a * q₁ = 0 := by nlinarith [mul_nonneg ha hq₁.1, mul_nonneg hb hq₂.1]
    have h2 : b * q₂ = 0 := by nlinarith [mul_nonneg ha hq₁.1, mul_nonneg hb hq₂.1]
    have t1 : a * curveOfOdds u Y q₁ = 0 := by
      rcases mul_eq_zero.1 h1 with h' | h'
      · rw [h', zero_mul]
      · rw [h', h.curve_zero, mul_zero]
    have t2 : b * curveOfOdds u Y q₂ = 0 := by
      rcases mul_eq_zero.1 h2 with h' | h'
      · rw [h', zero_mul]
      · rw [h', h.curve_zero, mul_zero]
    rw [t1, t2, add_zero]; exact h.curve_nonneg hqI
  -- every pair of sellable prices gives a lower bound
  have key : ∀ p₁ ∈ admissible u Y q₁, ∀ p₂ ∈ admissible u Y q₂,
      a * (q₁ * p₁) + b * (q₂ * p₂) ≤ curveOfOdds u Y q := by
    intro p₁ hp₁ p₂ hp₂
    have hm := h.mem_admissible_comb hq₁.1 hq₂.1 ha hb hq0 hp₁ hp₂ hab
    have : q * ((a * q₁ * p₁ + b * q₂ * p₂) / q) ≤ curveOfOdds u Y q :=
      le_csSup (bddAbove_image hqI.1) ⟨_, hm, rfl⟩
    have e : q * ((a * q₁ * p₁ + b * q₂ * p₂) / q) = a * (q₁ * p₁) + b * (q₂ * p₂) := by
      field_simp
    linarith
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0; simp only [zero_add] at hab; subst hab
    simp [q]
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0; simp only [add_zero] at hab; subst hab
    simp [q]
  -- take suprema one at a time
  have step : ∀ p₂ ∈ admissible u Y q₂,
      a * curveOfOdds u Y q₁ + b * (q₂ * p₂) ≤ curveOfOdds u Y q := by
    intro p₂ hp₂
    have : curveOfOdds u Y q₁ ≤ (curveOfOdds u Y q - b * (q₂ * p₂)) / a := by
      refine h.curve_le hq₁.2 fun p₁ hp₁ => ?_
      rw [le_div_iff₀ ha0]; linarith [key p₁ hp₁ p₂ hp₂]
    rw [le_div_iff₀ ha0] at this; linarith
  have : curveOfOdds u Y q₂ ≤ (curveOfOdds u Y q - a * curveOfOdds u Y q₁) / b := by
    refine h.curve_le hq₂.2 fun p₂ hp₂ => ?_
    rw [le_div_iff₀ hb0]; linarith [step p₂ hp₂]
  rw [le_div_iff₀ hb0] at this; linarith

omit h in
lemma curve_one_eq : ∀ p ∈ admissible u Y 1, p ≤ curveOfOdds u Y 1 := fun p hp => by
  have : 1 * p ≤ curveOfOdds u Y 1 := le_csSup (bddAbove_image zero_le_one) ⟨p, hp, rfl⟩
  simpa using this

/-- **Continuity of `curveOfOdds`.** For odds `Y` satisfying `OddsData u Y` (`0 < u`, `Y`
nonnegative, nondecreasing and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`), the constructed
revenue curve `curveOfOdds u Y` is continuous on `[0, 1]`. -/
theorem continuousOn_curve : ContinuousOn (curveOfOdds u Y) (Icc 0 1) := by
  intro q hq
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · -- at `0`: squeeze `0 ≤ r(q) ≤ q ū`
    subst hq0
    rw [ContinuousWithinAt, h.curve_zero]
    have hup : Tendsto (fun q : ℝ => q * u) (𝓝[Icc 0 1] 0) (𝓝 0) := by
      have : Tendsto (fun q : ℝ => q * u) (𝓝 0) (𝓝 (0 * u)) := tendsto_id.mul_const u
      rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (eventually_nhdsWithin_of_forall fun q hq => h.curve_nonneg hq)
      (eventually_nhdsWithin_of_forall fun q hq => h.curve_le_mul hq)
  rcases eq_or_lt_of_le hq.2 with hq1 | hq1
  swap
  · have hint : q ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨hq0, hq1⟩
    exact ((ConcaveOn.continuousOn_interior h.concaveOn_curve) q hint).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hint))
  -- at `1`
  subst hq1
  rw [ContinuousWithinAt]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- lower: concavity gives `r(q) ≥ q r(1)`
    have hlin : Tendsto (fun q : ℝ => q * curveOfOdds u Y 1) (𝓝[Icc 0 1] 1)
        (𝓝 (1 * curveOfOdds u Y 1)) :=
      (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlin
    filter_upwards [hlin.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with q hlt hqI
    have hc := h.concaveOn_curve.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by linarith [hqI.2] : (0 : ℝ) ≤ 1 - q)
      hqI.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, h.curve_zero] at hc
    linarith
  · -- upper: the admissible prices shrink to those with zero odds
    set P := curveOfOdds u Y 1
    by_cases hb : u < a
    · exact eventually_nhdsWithin_of_forall fun q hq =>
        lt_of_le_of_lt (h.curve_le_mul hq) (by nlinarith [hq.2, hq.1, h.pos])
    push Not at hb
    set p' := (P + a) / 2
    have hP0 : 0 ≤ P := h.curve_nonneg ⟨zero_le_one, le_rfl⟩
    have hp'u : p' < u := by simp only [p']; linarith
    have hp'0 : 0 < p' := by simp only [p']; linarith
    have hYp' : 0 < Y p' := by
      by_contra hne
      push Not at hne
      have hmem : p' ∈ admissible u Y 1 :=
        ⟨⟨hp'0.le, hp'u⟩, by rw [extOdds_of_pos hp'0, one_mul]; linarith⟩
      have := curve_one_eq p' hmem
      simp only [p'] at this; linarith
    have hthr : 1 / (1 + Y p') < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    filter_upwards [(Ioi_mem_nhds hthr : Ioi (1 / (1 + Y p')) ∈ 𝓝 (1 : ℝ)) |>
      mem_nhdsWithin_of_mem_nhds, self_mem_nhdsWithin] with q (hqt : 1 / (1 + Y p') < q) hqI
    have hq0' : 0 < q := lt_trans (by positivity) hqt
    refine lt_of_le_of_lt (h.curve_le (c := p') hqI.2 fun p hp => ?_) (by simp only [p']; linarith)
    · -- every admissible price is below `p'`
      have hpp : p < p' := by
        by_contra hge
        push Not at hge
        have hmono := h.extOdds_mono ⟨hp'0.le, hp'u⟩ hp.1 hge
        rw [extOdds_of_pos hp'0] at hmono
        have h1 : 1 < q * (1 + Y p') := by
          rw [div_lt_iff₀ (by linarith)] at hqt; linarith
        have h2 : q * (1 + Y p') ≤ q * (1 + extOdds Y p) := by gcongr
        linarith [hp.2]
      calc q * p ≤ 1 * p := mul_le_mul_of_nonneg_right hqI.2 hp.1.1
        _ ≤ p' := by rw [one_mul]; exact hpp.le

lemma curve_one_nonneg : 0 ≤ curveOfOdds u Y 1 := h.curve_nonneg ⟨zero_le_one, le_rfl⟩

/-! ### The value law -/

/-- **Interior selling quantile.** Under `OddsData u Y` (`0 < u`, `Y` nonnegative, nondecreasing
and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`), for every `p ∈ Ioo 0 u`,
`sellQuantile (curveOfOdds u Y) p = 1 / (1 + Y p)`. -/
theorem sellQuantile_curve {p : ℝ} (hp : p ∈ Ioo 0 u) :
    sellQuantile (curveOfOdds u Y) p = 1 / (1 + Y p) := by
  have hY := h.nonneg p hp
  set s := 1 / (1 + Y p)
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hpadm : p ∈ admissible u Y s :=
    ⟨⟨hp.1.le, hp.2⟩, by
      rw [extOdds_of_pos hp.1]; exact le_of_eq (one_div_mul_cancel (by linarith))⟩
  have hmem : s ∈ sellSet (curveOfOdds u Y) p := by
    refine ⟨⟨hs0.le, hs1⟩, ?_⟩
    have : s * p ≤ curveOfOdds u Y s := le_csSup (bddAbove_image hs0.le) ⟨p, hpadm, rfl⟩
    linarith [mul_comm p s]
  refine le_antisymm (csSup_le ⟨s, hmem⟩ fun q hq => ?_) (le_csSup (bddAbove_sellSet p) hmem)
  by_contra hlt
  push Not at hlt
  have hq0 : 0 < q := lt_trans hs0 hlt
  -- `q (1 + Y p) > 1`; by continuity also at some `p' < p`
  have h1 : 1 < q * (1 + Y p) := by
    simp only [s] at hlt; rw [div_lt_iff₀ (by linarith)] at hlt; linarith
  have hcont : ContinuousAt (fun x => q * (1 + Y x)) p :=
    continuousAt_const.mul (continuousAt_const.add
      ((h.continuousOn p hp).continuousAt (isOpen_Ioo.mem_nhds hp)))
  obtain ⟨p', hp'lt, hp'⟩ : ∃ p', p' < p ∧ 0 < p' ∧ 1 < q * (1 + Y p') := by
    have hev : ∀ᶠ x in 𝓝[<] p, 1 < q * (1 + Y x) ∧ 0 < x :=
      (hcont.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds |>.and
        (nhdsWithin_le_nhds (Ioi_mem_nhds hp.1))
    obtain ⟨x, ⟨hx1, hx0⟩, hxp⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨x, hxp, hx0, hx1⟩
  have hbound : curveOfOdds u Y q ≤ q * p' := h.curve_le hq.1.2 fun x hx => by
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    by_contra hgt
    push Not at hgt
    have hmono := h.extOdds_mono ⟨hp'.1.le, lt_trans hp'lt hp.2⟩ hx.1 hgt.le
    rw [extOdds_of_pos hp'.1] at hmono
    have : q * (1 + Y p') ≤ q * (1 + extOdds Y x) := by gcongr
    linarith [hx.2]
  have := hq.2
  nlinarith

/-- Under `OddsData u Y`, for every `p > u`, `sellQuantile (curveOfOdds u Y) p = 0`. -/
theorem sellQuantile_curve_of_lt {p : ℝ} (hp : u < p) : sellQuantile (curveOfOdds u Y) p = 0 := by
  refine le_antisymm (csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
    rw [mul_zero, h.curve_zero]⟩⟩ fun q hq => ?_) (sellQuantile_mem h.continuousOn_curve
      h.curve_zero.ge p).1.1
  by_contra hq0
  push Not at hq0
  have h1 := h.curve_le_mul hq.1
  have h2 := hq.2
  nlinarith

/-- Under `OddsData u Y`, for every `p ≤ 0`, `sellQuantile (curveOfOdds u Y) p = 1`. -/
theorem sellQuantile_curve_of_nonpos {p : ℝ} (hp : p ≤ 0) : sellQuantile (curveOfOdds u Y) p = 1 :=
  le_antisymm (sellQuantile_mem h.continuousOn_curve h.curve_zero.ge p).1.2
    (le_csSup (bddAbove_sellSet p) ⟨⟨zero_le_one, le_rfl⟩, by
      rw [mul_one]; exact le_trans hp h.curve_one_nonneg⟩)

/-- **Top-endpoint selling quantile.** Under `OddsData u Y` (`0 < u`, `Y` nonnegative,
nondecreasing and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`),
`sellQuantile (curveOfOdds u Y) u = sInf ((fun p => 1 / (1 + Y p)) '' Ioo 0 u)`.
See `valueLaw_real_Ici_curve_top` for the `Pr[value ≥ u]` form. -/
theorem sellQuantile_curve_top :
    sellQuantile (curveOfOdds u Y) u = sInf ((fun p => 1 / (1 + Y p)) '' Ioo 0 u) := by
  set m := sInf ((fun p => 1 / (1 + Y p)) '' Ioo 0 u)
  have hne : ((fun p => 1 / (1 + Y p)) '' Ioo 0 u).Nonempty :=
    ⟨_, ⟨u / 2, ⟨by linarith [h.pos], by linarith [h.pos]⟩, rfl⟩⟩
  have hbdd : BddBelow ((fun p => 1 / (1 + Y p)) '' Ioo 0 u) := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩; have := h.nonneg p hp; positivity⟩
  have hm0 : 0 ≤ m := le_csInf hne (by rintro _ ⟨p, hp, rfl⟩; have := h.nonneg p hp; positivity)
  have hmle : ∀ p ∈ Ioo 0 u, m ≤ 1 / (1 + Y p) := fun p hp => csInf_le hbdd ⟨p, hp, rfl⟩
  have hm1 : m ≤ 1 := by
    have := hmle (u / 2) ⟨by linarith [h.pos], by linarith [h.pos]⟩
    have hY := h.nonneg (u / 2) ⟨by linarith [h.pos], by linarith [h.pos]⟩
    exact this.trans (by rw [div_le_one (by linarith)]; linarith)
  have hc := h.continuousOn_curve
  have h0 : 0 ≤ curveOfOdds u Y 0 := h.curve_zero.ge
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    change _ ≤ 1 / (1 + Y p)
    rw [← h.sellQuantile_curve hp]
    exact sellQuantile_antitone hc h0 hp.2.le
  · refine le_csSup (bddAbove_sellSet u) ⟨⟨hm0, hm1⟩, ?_⟩
    -- `m p ≤ r(m)` for every `p < ū`, hence `m ū ≤ r(m)`
    have hall : ∀ p ∈ Ioo 0 u, m * p ≤ curveOfOdds u Y m := fun p hp => by
      have hY := h.nonneg p hp
      refine le_csSup (bddAbove_image hm0) ⟨p, ⟨⟨hp.1.le, hp.2⟩, ?_⟩, rfl⟩
      rw [extOdds_of_pos hp.1]
      have := hmle p hp
      rw [le_div_iff₀ (by linarith)] at this; exact this
    have ht : Tendsto (fun p => m * p) (𝓝[<] u) (𝓝 (m * u)) :=
      ((continuous_const.mul continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ p in 𝓝[<] u, m * p ≤ curveOfOdds u Y m := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h.pos)] with p
        (hpu : p < u) (hp0 : 0 < p)
      exact hall p ⟨hp0, hpu⟩
    have := le_of_tendsto ht hev
    linarith [mul_comm u m]

/-- **Top-endpoint selling quantile under a left limit.** Under `OddsData u Y` and
`Tendsto Y (𝓝[<] u) (𝓝 (Y u))`, `sellQuantile (curveOfOdds u Y) u = 1 / (1 + Y u)`. -/
theorem sellQuantile_curve_top_of_tendsto (hlim : Tendsto Y (𝓝[<] u) (𝓝 (Y u))) :
    sellQuantile (curveOfOdds u Y) u = 1 / (1 + Y u) := by
  rw [h.sellQuantile_curve_top]
  have hYle : ∀ p ∈ Ioo 0 u, Y p ≤ Y u := fun p hp => by
    have hev : ∀ᶠ x in 𝓝[<] u, Y p ≤ Y x := by
      filter_upwards [Ioo_mem_nhdsLT hp.2] with x hx
      exact h.mono hp ⟨lt_of_lt_of_le hp.1 hx.1.le, hx.2⟩ hx.1.le
    exact ge_of_tendsto hlim hev
  have hYu : 0 ≤ Y u := le_trans (h.nonneg (u / 2) ⟨by linarith [h.pos], by linarith [h.pos]⟩)
    (hYle _ ⟨by linarith [h.pos], by linarith [h.pos]⟩)
  have hne : ((fun p => 1 / (1 + Y p)) '' Ioo 0 u).Nonempty :=
    ⟨_, ⟨u / 2, ⟨by linarith [h.pos], by linarith [h.pos]⟩, rfl⟩⟩
  have hbdd : BddBelow ((fun p => 1 / (1 + Y p)) '' Ioo 0 u) := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩; have := h.nonneg p hp; positivity⟩
  apply le_antisymm
  · have ht : Tendsto (fun p => 1 / (1 + Y p)) (𝓝[<] u) (𝓝 (1 / (1 + Y u))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hlim) (by linarith)
    have hev : ∀ᶠ p in 𝓝[<] u, sInf ((fun p => 1 / (1 + Y p)) '' Ioo 0 u) ≤ 1 / (1 + Y p) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h.pos)] with p
        (hpu : p < u) (hp0 : 0 < p)
      exact csInf_le hbdd ⟨p, ⟨hp0, hpu⟩, rfl⟩
    exact ge_of_tendsto ht hev
  · refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    have := h.nonneg p hp
    exact one_div_le_one_div_of_le (by linarith) (by linarith [hYle p hp])

/-! ### The headline statements -/

/-- **Left CDF of the constructed value law on `(0, u)`.** Under `OddsData u Y` (`0 < u`, `Y`
nonnegative, nondecreasing and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`), for every
`p ∈ Ioo 0 u`, `(valueLaw (curveOfOdds u Y)).real (Iio p) = Y p / (1 + Y p)`. -/
theorem valueLaw_real_Iio_curve {p : ℝ} (hp : p ∈ Ioo 0 u) :
    (valueLaw (curveOfOdds u Y)).real (Iio p) = Y p / (1 + Y p) := by
  rw [valueLaw_real_Iio h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge,
    h.sellQuantile_curve hp]
  have := h.nonneg p hp
  field_simp; ring

theorem valueLaw_real_Iio_curve_of_lt {p : ℝ} (hp : u < p) :
    (valueLaw (curveOfOdds u Y)).real (Iio p) = 1 := by
  rw [valueLaw_real_Iio h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge,
    h.sellQuantile_curve_of_lt hp, sub_zero]

theorem valueLaw_real_Ici_curve_top :
    (valueLaw (curveOfOdds u Y)).real (Ici u) = sInf ((fun p => 1 / (1 + Y p)) '' Ioo 0 u) := by
  rw [valueLaw_real_Ici h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge,
    h.sellQuantile_curve_top]

theorem valueLaw_real_Iio_curve_top (hlim : Tendsto Y (𝓝[<] u) (𝓝 (Y u))) :
    (valueLaw (curveOfOdds u Y)).real (Iio u) = Y u / (1 + Y u) := by
  rw [valueLaw_real_Iio h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge,
    h.sellQuantile_curve_top_of_tendsto hlim]
  have hYu : 0 ≤ Y u := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT (show u / 2 < u by linarith [h.pos])] with x hx
    exact h.nonneg x ⟨by linarith [hx.1, h.pos], hx.2⟩)
  field_simp; ring

theorem valueLaw_real_Iio_curve_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    (valueLaw (curveOfOdds u Y)).real (Iio p) = 0 := by
  rw [valueLaw_real_Iio h.concaveOn_curve h.continuousOn_curve h.curve_zero.ge,
    h.sellQuantile_curve_of_nonpos hp, sub_self]

end OddsData

end MathlibExt.GameTheory.MechanismDesign.OddsCurve
