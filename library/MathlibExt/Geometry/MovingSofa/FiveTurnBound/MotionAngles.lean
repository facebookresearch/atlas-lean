/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MovingSofa.FiveTurnBound.CornerEnvelopes
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import MathlibExt.Geometry.MovingSofa.FiveTurnBound.RegionIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Selecting rotations of the corridor

For a continuous rotation starting at one, a final cosine at least `36/85`
makes the exit constraint confine each horizontal slice to a short interval.
Otherwise stop at the first time the cosine reaches `36/85`. The path either
meets the diagonal `s = -c` with positive cosine before then or meets all five
rational orientations for the corner estimate. No monotonicity is needed.
-/

namespace MovingSofa.FiveTurnBound

private lemma firstArc {r s : unitInterval → ℝ} (cr : Continuous r) (cs : Continuous s)
    (h : ∀ t, r t ^ 2 + s t ^ 2 = 1) (hr : r 0 = 1) (hs : s 0 = 0) (hend : r 1 < 36 / 85) :
    (∃ t, 36 / 85 ≤ r t ∧ s t = -r t) ∨
      ∀ c u : ℝ, 36 / 85 ≤ c → 0 < u → c ^ 2 + u ^ 2 = 1 →
        ∃ t, r t = c ∧ s t = u := by
  let Z := {t | r t ≤ 36 / 85}
  have hc : IsCompact Z := (isClosed_le cr continuous_const).isCompact
  obtain ⟨b, hb, hmin⟩ := hc.exists_isMinOn (show Z.Nonempty from ⟨1, hend.le⟩) continuousOn_id
  have hb₀ : 0 ≤ b := b.property.1
  have hsmall : r b ≤ 36 / 85 := hb
  have hlarge (t : unitInterval) (ht : t ∈ Set.Icc 0 b) : 36 / 85 ≤ r t := by
    by_contra! hlt
    obtain ⟨x, hx, hv⟩ := intermediate_value_Icc' ht.1 cr.continuousOn
      (show (36 : ℝ) / 85 ∈ Set.Icc (r t) (r 0) by rw [hr]; exact ⟨hlt.le, by norm_num⟩)
    have hbx : b ≤ x := hmin (show x ∈ Z from hv.le)
    have : x = t := le_antisymm hx.2 (ht.2.trans hbx)
    rw [this] at hv
    exact hlt.ne hv
  have rb := le_antisymm hsmall (hlarge b (Set.right_mem_Icc.mpr hb₀))
  have hunit := h b
  by_cases hn : s b < 0
  · left
    have hsign : s b + r b ≤ 0 := by nlinarith
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hb₀ (cs.add cr).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (s b + r b) (s 0 + r 0) by
        rw [hs, hr]
        exact ⟨hsign, by norm_num⟩)
    exact ⟨t, hlarge t ht, eq_neg_of_add_eq_zero_left he⟩
  right
  intro c u hc' hu he
  have hu' : u ≤ s b := by nlinarith
  obtain ⟨t, ht, hst⟩ := intermediate_value_Icc hb₀ cs.continuousOn
    (show u ∈ Set.Icc (s 0) (s b) by rw [hs]; exact ⟨hu.le, hu'⟩)
  exact ⟨t, by nlinarith [h t, hlarge t ht], hst⟩

private lemma directions (i : Fin 5) :
    ∃ c s : ℝ, 36/85 ≤ c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧
      (rising i.succ).1 = c / s ∧ (rising i.succ).2 = 1 / s ∧
      (falling i.castSucc).1 = s / c ∧ (falling i.castSucc).2 = 1 / c := by
  let turns : Fin 5 → ℚ × ℚ :=
    ![(36/85, 77/85), (3/5, 4/5), (55/73, 48/73), (15/17, 8/17), (221/229, 60/229)]
  have hw : ∀ j : Fin 5,
      let c := (turns j).1
      let s := (turns j).2
      36 / 85 ≤ c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧
        (rising j.succ).1 = c / s ∧ (rising j.succ).2 = 1 / s ∧
        (falling j.castSucc).1 = s / c ∧ (falling j.castSucc).2 = 1 / c := by
    unfold turns
    decide +kernel
  refine ⟨↑(turns i).1, ↑(turns i).2, ?_⟩
  have h := hw i
  dsimp only at h
  refine ⟨?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 h.1
  · exact_mod_cast h.2

private lemma turn {a b c s x y : ℝ} (hc : 0 < c) (hs : 0 < s)
    (h : c * x - s * y + a ≤ 1 ∧ 0 ≤ s * x + c * y + b ∧
      (0 ≤ c * x - s * y + a ∨ s * x + c * y + b ≤ 1)) :
    c / s * x + a / s - 1 / s ≤ y ∧ -(s / c * x) + (1 - b) / c - 1 / c ≤ y ∧
    y ≤ max (c / s * x + a / s) (-(s / c * x) + (1 - b) / c) := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith [h.1]
  · field_simp
    linarith [h.2.1]
  · rcases h.2.2 with he | he
    · apply le_max_of_le_left
      field_simp
      linarith
    · apply le_max_of_le_right
      field_simp
      linarith

private lemma negativeTurn {a b c x y : ℝ} (hc : 0 < c)
    (h : c * x - -c * y + a ≤ 1 ∧ 0 ≤ -c * x + c * y + b ∧
      (0 ≤ c * x - -c * y + a ∨ -c * x + c * y + b ≤ 1)) :
    let r := min ((1 - a) / c - y) (y + b / c)
    r - 1 / c ≤ x ∧ x ≤ r := by
  simp only [le_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · rcases h.2.2 with he | he
    · have hh : (1 - a) / c - y - 1 / c ≤ x := by field_simp; linarith
      linarith [min_le_left ((1 - a) / c - y) (y + b / c)]
    · have hh : y + b / c - 1 / c ≤ x := by field_simp; linarith
      linarith [min_le_right ((1 - a) / c - y) (y + b / c)]
  · field_simp
    linarith [h.1]
  · field_simp
    linarith [h.2.1]

private lemma shortStrip (K : Set (ℝ × ℝ)) (hy : ∀ z ∈ K, z.2 ∈ Set.Icc (0 : ℝ) 1)
    (u : ℝ → ℝ) (hu : Continuous u) (c : ℝ) (hc : 36 / 85 ≤ c)
    (h : ∀ z ∈ K, u z.2 - 1 / c ≤ z.1 ∧ z.1 ≤ u z.2) :
    MeasureTheory.volume K ≤ ENNReal.ofReal (237 / 100) := by
  have hp : 0 < c := by linarith
  refine (volume_le_horizontal K u hu (1 / c) (div_nonneg zero_le_one hp.le)
    (fun z hz => ⟨hy z hz, h z hz⟩)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (div_le_iff₀ hp).mpr (by linarith)

/-- Suppose a connected planar set lies in the strip of heights from zero to
one. Rotate it by a continuous unit pair `(c,s)` starting at `(1,0)` and
translate by arbitrary `(A,B)` at each time in the unit interval.
If the images stay in the unit right-angle corridor and their final first
coordinates lie in `[0,1]`, the original area is at most `237/100`. -/
public theorem volume_le_of_rotations (K : Set (ℝ × ℝ)) (hK : IsConnected K)
    (hy : ∀ z ∈ K, z.2 ∈ Set.Icc (0 : ℝ) 1)
    (c s A B : unitInterval → ℝ) (hc : Continuous c) (hs : Continuous s)
    (hu : ∀ t, c t ^ 2 + s t ^ 2 = 1) (hc₀ : c 0 = 1) (hs₀ : s 0 = 0)
    (hp : ∀ t, ∀ z ∈ K, c t * z.1 - s t * z.2 + A t ≤ 1 ∧
      0 ≤ s t * z.1 + c t * z.2 + B t ∧
      (0 ≤ c t * z.1 - s t * z.2 + A t ∨ s t * z.1 + c t * z.2 + B t ≤ 1))
    (he : ∀ z ∈ K, c 1 * z.1 - s 1 * z.2 + A 1 ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume K ≤ ENNReal.ofReal (237 / 100) := by
  by_cases h : 36 / 85 ≤ c 1
  · have hpos : 0 < c 1 := by linarith
    refine shortStrip K hy (fun y => (1 + s 1 * y - A 1) / c 1)
      (((continuous_const.add (continuous_const.mul continuous_id)).sub
        continuous_const).div_const _) _ h ?_
    intro z hz
    obtain ⟨h₁, h₂⟩ := he z hz
    constructor <;> field_simp <;> linarith
  rcases firstArc hc hs hu hc₀ hs₀ (lt_of_not_ge h) with ⟨t, ht, hst⟩ | hall
  · refine shortStrip K hy (fun y => min ((1 - A t) / c t - y) (y + B t / c t))
      ((continuous_const.sub continuous_id).min (continuous_id.add continuous_const)) _ ht ?_
    intro z hz
    have ht' := hp t z hz
    rw [hst] at ht'
    exact negativeTurn (by linarith) ht'
  choose r u hd using directions
  have times (i : Fin 5) := hall (r i) (u i) (hd i).1 (hd i).2.1 (hd i).2.2.1
  choose t ht using times
  refine volume_le_of_corners K hK hy (fun i => A (t i) / u i)
    (fun i => (1 - B (t i)) / r i) ?_
  intro i z hz
  obtain ⟨hr, hpos, _, h₁, h₂, h₃, h₄⟩ := hd i
  have hcorr := hp (t i) z hz
  rw [(ht i).1, (ht i).2] at hcorr
  dsimp only
  rw [h₁, h₂, h₃, h₄]
  exact turn (by linarith) hpos hcorr

end MovingSofa.FiveTurnBound
