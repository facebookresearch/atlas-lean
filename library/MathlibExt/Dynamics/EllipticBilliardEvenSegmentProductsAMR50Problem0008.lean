/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliardPonceletShared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# Segment-length products for even Poncelet billiard orbits

The theorem `evenSegmentProductsInvariant_holds` formalizes Stachel's segment-length product
invariance for even periods (*On the motion of billiards in ellipses*, Theorem 10).
-/

namespace MathlibExt.Dynamics.EllipticBilliardEvenSegmentProductsAMR50Problem0008Wanted

open MathlibExt.Dynamics.EllipticBilliardPonceletShared
open Real
open Function

section Helpers

/-- The norm of the unit-circle point at angle `t` after diagonal scaling. -/
private noncomputable def radius (k h t : ℝ) : ℝ :=
  √(k ^ 2 * cos t ^ 2 + h ^ 2 * sin t ^ 2)

/-- The diagonally weighted pairing of two unit-circle points. -/
private noncomputable def dot (k h t s : ℝ) : ℝ :=
  k * cos t * cos s + h * sin t * sin s

/-- The angular displacement of a unit-circle point under positive diagonal scaling. -/
private noncomputable def tilt (k h t : ℝ) : ℝ :=
  arctan ((h - k) * sin t * cos t / dot k h t t)

private lemma dot_self_pos {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (t : ℝ) :
    0 < dot k h t t := by
  unfold dot
  nlinarith [sin_sq_add_cos_sq t, mul_nonneg (sub_nonneg.mpr (min_le_left k h))
    (sq_nonneg (cos t)), mul_nonneg (sub_nonneg.mpr (min_le_right k h))
    (sq_nonneg (sin t)), lt_min hk hh]

private lemma dot_self_gt_one {k h : ℝ} (hk : 1 < k) (hh : 1 < h) (t : ℝ) :
    1 < dot k h t t := by
  have he : dot (k - 1) (h - 1) t t = dot k h t t - 1 := by
    unfold dot
    nlinarith [sin_sq_add_cos_sq t]
  linarith [dot_self_pos (sub_pos.mpr hk) (sub_pos.mpr hh) t]

private lemma phase {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (t : ℝ) :
    radius k h t * cos (t + tilt k h t) = k * cos t ∧
      radius k h t * sin (t + tilt k h t) = h * sin t := by
  let d := dot k h t t
  let e := (h - k) * sin t * cos t
  have hd : 0 < d := dot_self_pos hk hh t
  have hrs : radius k h t ^ 2 = k ^ 2 * cos t ^ 2 + h ^ 2 * sin t ^ 2 := by
    exact sq_sqrt (by positivity)
  have he : d ^ 2 + e ^ 2 = radius k h t ^ 2 := by
    rw [hrs]
    dsimp [d, e, dot]
    nlinarith [congrArg (fun x : ℝ => x * (k ^ 2 * cos t ^ 2 + h ^ 2 * sin t ^ 2))
      (sin_sq_add_cos_sq t)]
  have hs : √(1 + (e / d) ^ 2) = radius k h t / d := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg (sqrt_nonneg _) hd.le)).mp
    rw [sq_sqrt (by positivity)]
    field_simp
    exact he
  have hr : 0 < radius k h t := by
    by_contra! hn
    have hz : radius k h t = 0 := le_antisymm hn (sqrt_nonneg _)
    rw [hz] at he
    nlinarith [sq_pos_of_pos hd, sq_nonneg e]
  have hcos : radius k h t * cos (tilt k h t) = d := by
    change radius k h t * cos (arctan (e / d)) = d
    rw [cos_arctan, hs]
    field_simp
  have hsin : radius k h t * sin (tilt k h t) = e := by
    change radius k h t * sin (arctan (e / d)) = e
    rw [sin_arctan, hs]
    field_simp
  constructor
  · rw [cos_add, mul_sub, mul_left_comm _ (cos t), hcos, mul_left_comm _ (sin t), hsin]
    dsimp [d, e, dot]
    nlinarith [congrArg (fun x : ℝ => x * (k * cos t)) (sin_sq_add_cos_sq t)]
  · rw [sin_add, mul_add, mul_left_comm _ (sin t), hcos, mul_left_comm _ (cos t), hsin]
    dsimp [d, e, dot]
    nlinarith [congrArg (fun x : ℝ => x * (h * sin t)) (sin_sq_add_cos_sq t)]

private lemma dot_eq_cos {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (t s : ℝ) :
    dot k h t s = radius k h t * cos (s - (t + tilt k h t)) := by
  rw [cos_sub, mul_add, mul_left_comm _ (cos s), mul_left_comm _ (sin s),
    (phase hk hh t).1, (phase hk hh t).2]
  unfold dot
  ring

/-- The angle between the scaled point and either of its unit-circle partners. -/
private noncomputable def aperture (k h t : ℝ) : ℝ :=
  arccos (1 / radius k h t)

/-- The next angle satisfying the normalized tangency relation. -/
private noncomputable def forward (k h t : ℝ) : ℝ := t + tilt k h t + aperture k h t

/-- The preceding angle satisfying the normalized tangency relation. -/
private noncomputable def backward (k h t : ℝ) : ℝ := t + tilt k h t - aperture k h t

private lemma radius_gt_one {k h : ℝ} (hk : 1 < k) (hh : 1 < h) (t : ℝ) :
    1 < radius k h t := by
  have hd := dot_self_gt_one hk hh t
  rw [dot_eq_cos (by linarith : 0 < k) (by linarith : 0 < h)] at hd
  have hr : 0 ≤ radius k h t := sqrt_nonneg _
  nlinarith [mul_nonneg hr (sub_nonneg.mpr (cos_le_one (t - (t + tilt k h t))))]

private lemma root_data {k h : ℝ} (hk : 1 < k) (hh : 1 < h) (t : ℝ) :
    t - π < backward k h t ∧ backward k h t < t ∧
    t < forward k h t ∧ forward k h t < t + π ∧
    dot k h t (backward k h t) = 1 ∧ dot k h t (forward k h t) = 1 := by
  have hr := radius_gt_one hk hh t
  have hf : 0 < 1 / radius k h t := by positivity
  have hg : 1 / radius k h t < 1 := (div_lt_iff₀ (by linarith : 0 < radius k h t)).2 (by linarith)
  have ha : 0 < aperture k h t := arccos_pos.mpr hg
  have hb : aperture k h t < π / 2 := arccos_lt_pi_div_two.mpr hf
  have hc : cos (aperture k h t) = 1 / radius k h t := cos_arccos (by linarith) hg.le
  have ht : |tilt k h t| < aperture k h t := by
    have hd := dot_self_gt_one hk hh t
    rw [dot_eq_cos (by linarith : 0 < k) (by linarith : 0 < h)] at hd
    have he : t - (t + tilt k h t) = -tilt k h t := by ring
    rw [he, cos_neg, ← cos_abs] at hd
    have hd' : cos (aperture k h t) < cos |tilt k h t| := by
      rw [hc, div_lt_iff₀ (by linarith : 0 < radius k h t), mul_comm]
      exact hd
    have hm := arctan_mem_Ioo ((h - k) * sin t * cos t / dot k h t t)
    have hu : |tilt k h t| < π / 2 := abs_lt.mpr hm
    by_contra! hn
    exact hd'.not_ge (antitoneOn_cos ⟨ha.le, by linarith [pi_pos]⟩
      ⟨abs_nonneg _, by linarith [pi_pos]⟩ hn)
  have he := abs_lt.mp ht
  refine ⟨by unfold backward; linarith, by unfold backward; linarith,
    by unfold forward; linarith, by unfold forward; linarith, ?_, ?_⟩
  · rw [dot_eq_cos (by linarith : 0 < k) (by linarith : 0 < h)]
    rw [show backward k h t - (t + tilt k h t) = -aperture k h t by unfold backward; ring,
      cos_neg, hc]
    field_simp
  · rw [dot_eq_cos (by linarith : 0 < k) (by linarith : 0 < h)]
    rw [show forward k h t - (t + tilt k h t) = aperture k h t by unfold forward; ring, hc]
    field_simp

private lemma root_mod {k h : ℝ} (hk : 1 < k) (hh : 1 < h) {t s : ℝ}
    (hs : dot k h t s = 1) :
    ∃ m : ℤ, s = forward k h t + m * (2 * π) ∨ s = backward k h t + m * (2 * π) := by
  have hr := radius_gt_one hk hh t
  have hp : 0 < 1 / radius k h t := by positivity
  have hq : 1 / radius k h t ≤ 1 := (div_le_iff₀ (by linarith : 0 < radius k h t)).2 (by linarith)
  have he : cos (aperture k h t) = cos (s - (t + tilt k h t)) := by
    rw [aperture, cos_arccos (by linarith) hq, div_eq_iff (by linarith : radius k h t ≠ 0)]
    rw [mul_comm, ← dot_eq_cos (by linarith : 0 < k) (by linarith : 0 < h), hs]
  obtain ⟨m, hm | hm⟩ := cos_eq_cos_iff.mp he
  · exact ⟨m, Or.inl (by unfold forward; linarith)⟩
  · exact ⟨m, Or.inr (by unfold backward; linarith)⟩

private lemma root_in_interval {k h : ℝ} (hk : 1 < k) (hh : 1 < h) {t s : ℝ}
    (hl : t - π < s) (hu : s < t + π) (hs : dot k h t s = 1) :
    s = forward k h t ∨ s = backward k h t := by
  obtain ⟨m, hm⟩ := root_mod hk hh hs
  obtain ⟨hb₁, hb₂, hf₁, hf₂, _, _⟩ := root_data hk hh t
  have hm0 : m = 0 := by
    by_contra hn
    rcases (show m ≤ -1 ∨ 1 ≤ m by omega) with hn | hn
    · have hh' : (m : ℝ) ≤ -1 := by exact_mod_cast hn
      have hh'' := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 2 * π by positivity)
      rcases hm with hm | hm <;> linarith
    · have hh' : 1 ≤ (m : ℝ) := by exact_mod_cast hn
      have hh'' := mul_le_mul_of_nonneg_right hh' (show 0 ≤ 2 * π by positivity)
      rcases hm with hm | hm <;> linarith
  simpa [hm0] using hm

private lemma dot_symm (k h t s : ℝ) : dot k h t s = dot k h s t := by
  unfold dot
  ring

private lemma backward_forward {k h : ℝ} (hk : 1 < k) (hh : 1 < h) (t : ℝ) :
    backward k h (forward k h t) = t := by
  obtain ⟨_, _, hl, hu, _, he⟩ := root_data hk hh t
  have hs := root_in_interval hk hh (t := forward k h t) (s := t) (by linarith)
    (by linarith [pi_pos]) ((dot_symm _ _ _ _).trans he)
  exact (hs.resolve_left (by linarith [(root_data hk hh (forward k h t)).2.2.1])).symm

private lemma forward_backward {k h : ℝ} (hk : 1 < k) (hh : 1 < h) (t : ℝ) :
    forward k h (backward k h t) = t := by
  obtain ⟨hl, hu, _, _, he, _⟩ := root_data hk hh t
  have hs := root_in_interval hk hh (t := backward k h t) (s := t) (by linarith [pi_pos])
    (by linarith) ((dot_symm _ _ _ _).trans he)
  exact (hs.resolve_right (by linarith [(root_data hk hh (backward k h t)).2.1])).symm

private lemma tilt_add_pi (k h t : ℝ) : tilt k h (t + π) = tilt k h t := by
  simp only [tilt, dot, sin_add_pi, cos_add_pi]
  congr 1
  ring

private lemma radius_add_pi (k h t : ℝ) : radius k h (t + π) = radius k h t := by
  simp [radius, sin_add_pi, cos_add_pi]

private lemma forward_add_pi (k h t : ℝ) : forward k h (t + π) = forward k h t + π := by
  unfold forward aperture
  rw [tilt_add_pi, radius_add_pi]
  ring

private lemma continuous_tilt {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    Continuous (tilt k h) := by
  have hd : Continuous fun t => dot k h t t := by unfold dot; fun_prop
  unfold tilt
  exact continuous_arctan.comp ((by fun_prop : Continuous fun t =>
    (h - k) * sin t * cos t).div hd fun t => (dot_self_pos hk hh t).ne')

private lemma continuous_forward {k h : ℝ} (hk : 1 < k) (hh : 1 < h) :
    Continuous (forward k h) := by
  have hr : Continuous (radius k h) := by unfold radius; fun_prop
  have ha : Continuous (aperture k h) :=
    continuous_arccos.comp (continuous_const.div hr fun t => by linarith [radius_gt_one hk hh t])
  exact (continuous_id.add (continuous_tilt (by linarith) (by linarith))).add ha

private lemma forward_strictMono {k h : ℝ} (hk : 1 < k) (hh : 1 < h) :
    StrictMono (forward k h) := by
  refine ((continuous_forward hk hh).strictMono_of_inj (fun x y he => ?_)).resolve_right ?_
  · simpa only [backward_forward hk hh] using congrArg (backward k h) he
  · intro ha
    have ht := ha (add_lt_add_right pi_pos (0 : ℝ))
    rw [forward_add_pi, add_zero] at ht
    linarith [pi_pos]

private lemma angle_eq {x y : ℝ} (hc : cos x = cos y) (hs : sin x = sin y)
    (hl : -(2 * π) < x - y) (hu : x - y < 2 * π) : x = y := by
  have he : cos (x - y) = 1 := by rw [cos_sub, hc, hs]; nlinarith [sin_sq_add_cos_sq y]
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt hl hu).mp he)

/-- The positive lift of a quarter turn following diagonal scaling by `q` and `p`. -/
private noncomputable def quarter (p q t : ℝ) : ℝ := t + tilt q p t + π / 2

private lemma quarter_bounds (p q t : ℝ) : t < quarter p q t ∧ quarter p q t < t + π := by
  have hh := arctan_mem_Ioo ((p - q) * sin t * cos t / dot q p t t)
  change -(π / 2) < tilt q p t ∧ tilt q p t < π / 2 at hh
  unfold quarter
  constructor <;> linarith [hh.1, hh.2]

private lemma quarter_add_pi (p q t : ℝ) : quarter p q (t + π) = quarter p q t + π := by
  unfold quarter
  rw [tilt_add_pi]
  ring

/-- The squared norm of the caustic tangent vector at eccentric anomaly `t`. -/
private noncomputable def weight (p q t : ℝ) : ℝ :=
  p ^ 2 * sin t ^ 2 + q ^ 2 * cos t ^ 2

private lemma radius_sq_weight (p q t : ℝ) : radius q p t ^ 2 = weight p q t := by
  unfold radius weight
  rw [sq_sqrt (by positivity)]
  ring

private lemma radius_pos {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (t : ℝ) :
    0 < radius k h t := by
  have hd := dot_self_pos hk hh t
  rw [dot_eq_cos hk hh] at hd
  by_contra! hz
  rw [le_antisymm hz (sqrt_nonneg _ : 0 ≤ radius k h t), zero_mul] at hd
  exact (lt_irrefl 0) hd

private lemma quarter_trig {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    cos (quarter p q t) = -p * sin t / radius q p t ∧
      sin (quarter p q t) = q * cos t / radius q p t := by
  unfold quarter
  rw [cos_add_pi_div_two, sin_add_pi_div_two]
  have hr := radius_pos hq hp t
  constructor <;> apply (eq_div_iff hr.ne').mpr
  · linarith [(phase hq hp t).2]
  · linarith [(phase hq hp t).1]

private lemma quarter_radius {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    radius q p t * radius q p (quarter p q t) = p * q := by
  have hr := radius_pos hq hp t
  apply (sq_eq_sq₀ (mul_nonneg hr.le (radius_pos hq hp _).le) (by positivity)).mp
  rw [mul_pow, radius_sq_weight p q (quarter p q t)]
  unfold weight
  rw [(quarter_trig hp hq t).1, (quarter_trig hp hq t).2]
  field_simp
  nlinarith [sin_sq_add_cos_sq t]

private lemma quarter_twice {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    quarter p q (quarter p q t) = t + π := by
  have he := quarter_radius hp hq t
  have hr := radius_pos hq hp t
  have hs := radius_pos hq hp (quarter p q t)
  obtain ⟨hl, hu⟩ := quarter_bounds p q t
  obtain ⟨hl', hu'⟩ := quarter_bounds p q (quarter p q t)
  apply angle_eq _ _ (by linarith [pi_pos]) (by linarith [pi_pos])
  · rw [cos_add_pi, (quarter_trig hp hq _).1, (quarter_trig hp hq t).2]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z * cos t) he]
  · rw [sin_add_pi, (quarter_trig hp hq _).2, (quarter_trig hp hq t).1]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z * sin t) he]

private lemma quarter_strictMono {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMono (quarter p q) := by
  have hc : Continuous (quarter p q) :=
    (continuous_id.add (continuous_tilt hq hp)).add continuous_const
  refine (hc.strictMono_of_inj (fun x y h => ?_)).resolve_right ?_
  · simpa [quarter_twice hp hq] using congrArg (quarter p q) h
  · intro ha
    have ht := ha (add_lt_add_right pi_pos (0 : ℝ))
    rw [quarter_add_pi, add_zero] at ht
    linarith [pi_pos]

private lemma quarter_dot_sq {a b p q lam t s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : a ^ 2 = p ^ 2 + lam) (hb : b ^ 2 = q ^ 2 + lam)
    (he : dot (a / p) (b / q) t s = 1) :
    dot (a / p) (b / q) (quarter p q t) (quarter p q s) ^ 2 = 1 := by
  have hr := radius_pos hq hp t
  have hs := radius_pos hq hp s
  have ht1 := sin_sq_add_cos_sq t
  have hs1 := sin_sq_add_cos_sq s
  have hin : a * q * (cos t * cos s) + b * p * (sin t * sin s) = p * q := by
    unfold dot at he
    field_simp at he
    linear_combination he
  have hid : (b * q * (cos t * cos s) + a * p * (sin t * sin s)) ^ 2 =
      weight p q t * weight p q s := by
    unfold weight
    linear_combination
      congrArg (fun z : ℝ => z ^ 2) hin +
      q ^ 2 * (cos t * cos s) ^ 2 * (hb - ha) +
      p ^ 2 * (sin t * sin s) ^ 2 * (ha - hb) -
      p ^ 2 * q ^ 2 * (ht1 * (sin s ^ 2 + cos s ^ 2) + hs1)
  have hh : dot (a / p) (b / q) (quarter p q t) (quarter p q s) =
      (b * q * (cos t * cos s) + a * p * (sin t * sin s)) /
        (radius q p t * radius q p s) := by
    unfold dot
    rw [(quarter_trig hp hq t).1, (quarter_trig hp hq t).2,
      (quarter_trig hp hq s).1, (quarter_trig hp hq s).2]
    field_simp
    ring
  rw [hh, div_pow, hid, mul_pow, radius_sq_weight, radius_sq_weight]
  exact div_self (mul_ne_zero (by rw [← radius_sq_weight]; positivity)
    (by rw [← radius_sq_weight]; positivity))

private lemma quarter_commute {a b p q lam : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : a ^ 2 = p ^ 2 + lam) (hb : b ^ 2 = q ^ 2 + lam)
    (hk : 1 < a / p) (hh : 1 < b / q) :
    Function.Commute (quarter p q) (forward (a / p) (b / q)) := by
  let G := forward (a / p) (b / q)
  let J := quarter p q
  have hc : Continuous J :=
    (continuous_id.add (continuous_tilt hq hp)).add continuous_const
  let D := fun t => dot (a / p) (b / q) (J t) (J (G t))
  have hd : Continuous D := by
    have hg := continuous_forward hk hh
    unfold D dot
    fun_prop
  have he (t : ℝ) : D t ^ 2 = 1 :=
    quarter_dot_sq hp hq ha hb (root_data hk hh t).2.2.2.2.2
  have hzero : 0 < D 0 := by
    have hr := radius_pos hq hp 0
    have hr' := radius_pos hq hp (G 0)
    have hx : 0 < cos (G 0) := by
      have hx := (root_data hk hh 0).2.2.2.2.2
      simp [dot] at hx
      have hk' : 0 < a / p := by linarith
      exact pos_of_mul_pos_right (hx.symm ▸ zero_lt_one) hk'.le
    dsimp [D, J, dot]
    rw [(quarter_trig hp hq 0).1, (quarter_trig hp hq 0).2,
      (quarter_trig hp hq (G 0)).2]
    simp only [sin_zero, mul_zero, zero_div, zero_mul, cos_zero, mul_one, zero_add]
    positivity
  have hpos (t : ℝ) : 0 < D t := by
    by_contra! hn
    have hmem : (0 : ℝ) ∈ Set.uIcc (D 0) (D t) := by
      rw [Set.uIcc_comm, Set.uIcc_of_le (hn.trans hzero.le)]
      exact ⟨hn, hzero.le⟩
    obtain ⟨u, _, hu⟩ := intermediate_value_uIcc hd.continuousOn hmem
    have := he u
    rw [hu] at this
    norm_num at this
  intro t
  have hrel : D t = 1 := (sq_eq_sq₀ (hpos t).le zero_le_one).mp (by simpa using he t)
  have hf := root_data hk hh t
  have hJ := quarter_strictMono hp hq
  have hl : J t < J (G t) := hJ hf.2.2.1
  have hu : J (G t) < J t + π := by
    rw [← quarter_add_pi]
    exact hJ hf.2.2.2.1
  have hy := root_in_interval hk hh (t := J t) (s := J (G t))
    (by linarith [pi_pos]) hu hrel
  exact hy.resolve_right (by linarith [(root_data hk hh (J t)).2.1])

private lemma twice_bounds {k h : ℝ} (hk : 1 < k) (hh : 1 < h) (t : ℝ) :
    (t < forward k h (forward k h t) ∧ forward k h (forward k h t) < t + π) ∧
      (t - π < backward k h (backward k h t) ∧ backward k h (backward k h t) < t) := by
  have hf := (root_data hk hh t).2.2.1
  have hb := (root_data hk hh t).2.1
  have ht (x : ℝ) : forward k h x - backward k h x < π := by
    have ha : aperture k h x < π / 2 :=
      arccos_lt_pi_div_two.mpr (by have := radius_gt_one hk hh x; positivity)
    unfold forward backward
    linarith
  exact ⟨⟨hf.trans (root_data hk hh _).2.2.1, by
      linarith [ht (forward k h t), backward_forward hk hh t]⟩,
    ⟨by linarith [ht (backward k h t), forward_backward hk hh t],
      ((root_data hk hh _).2.1).trans hb⟩⟩

private lemma other_root {k h t s u : ℝ} (hk : 1 < k) (hh : 1 < h)
    (ht : t < u) (hu : u < t + 2 * π) (he : dot k h t s = 1) (he' : dot k h u s = 1) :
    (u = forward k h (forward k h t) ∧
      cos s = cos (forward k h t) ∧ sin s = sin (forward k h t)) ∨
    (u = backward k h (backward k h t) + 2 * π ∧
      cos s = cos (backward k h t) ∧ sin s = sin (backward k h t)) := by
  obtain ⟨m, hm | hm⟩ := root_mod hk hh he
  · have hcos : cos s = cos (forward k h t) := by rw [hm, cos_add_int_mul_two_pi]
    have hsin : sin s = sin (forward k h t) := by rw [hm, sin_add_int_mul_two_pi]
    have he'' : dot k h (forward k h t) u = 1 := by
      rw [dot_symm]
      simpa only [dot, hcos, hsin] using he'
    obtain ⟨n, hn | hn⟩ := root_mod hk hh he''
    · refine Or.inl ⟨?_, hcos, hsin⟩
      have hf := (twice_bounds hk hh t).1
      apply angle_eq _ _ (by linarith [hf.2, pi_pos]) (by linarith [hf.1])
      · rw [hn, cos_add_int_mul_two_pi]
      · rw [hn, sin_add_int_mul_two_pi]
    · rw [backward_forward hk hh] at hn
      have : u = t := angle_eq (by rw [hn, cos_add_int_mul_two_pi])
        (by rw [hn, sin_add_int_mul_two_pi]) (by linarith [pi_pos]) (by linarith)
      linarith
  · have hcos : cos s = cos (backward k h t) := by rw [hm, cos_add_int_mul_two_pi]
    have hsin : sin s = sin (backward k h t) := by rw [hm, sin_add_int_mul_two_pi]
    have he'' : dot k h (backward k h t) u = 1 := by
      rw [dot_symm]
      simpa only [dot, hcos, hsin] using he'
    obtain ⟨n, hn | hn⟩ := root_mod hk hh he''
    · rw [forward_backward hk hh] at hn
      have : u = t := angle_eq (by rw [hn, cos_add_int_mul_two_pi])
        (by rw [hn, sin_add_int_mul_two_pi]) (by linarith [pi_pos]) (by linarith)
      linarith
    · refine Or.inr ⟨?_, hcos, hsin⟩
      have hb := (twice_bounds hk hh t).2
      apply angle_eq _ _ (by linarith [hb.2]) (by linarith [hb.1, pi_pos])
      · rw [hn, cos_add_int_mul_two_pi, cos_add_two_pi]
      · rw [hn, sin_add_int_mul_two_pi, sin_add_two_pi]

private lemma exists_parameter {x y : ℝ} (he : x ^ 2 + y ^ 2 = 1) :
    ∃ s : ℝ, cos s = x ∧ sin s = y := by
  have hx₁ : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx₂ : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, sqrt_sq_eq_abs]
  by_cases h : 0 ≤ y
  · exact ⟨arccos x, cos_arccos hx₁ hx₂, hy.trans (abs_of_nonneg h)⟩
  · exact ⟨-arccos x, by rw [cos_neg, cos_arccos hx₁ hx₂],
      by rw [sin_neg, hy, abs_of_neg (lt_of_not_ge h), neg_neg]⟩

private lemma contact_geometry {a b lam p q : ℝ} {N : ℕ} (O : PonceletOrbit a b lam N)
    (hp : 0 < p) (hq : 0 < q) (ha : a ^ 2 - lam = p ^ 2) (hb : b ^ 2 - lam = q ^ 2)
    (i : ℕ) :
    ∃ s : ℝ, O.contact i = ellipsePoint p q s ∧
      dot (a / p) (b / q) (O.anomaly i) s = 1 ∧
      dot (a / p) (b / q) (O.anomaly (i + 1)) s = 1 := by
  have hc := O.contact_onCaustic i
  unfold OnCaustic at hc
  rw [ha, hb, ← div_pow, ← div_pow] at hc
  obtain ⟨s, hx, hy⟩ := exists_parameter hc
  have hxe : (O.contact i).1 = p * cos s := by
    rw [hx]
    field_simp
  have hye : (O.contact i).2 = q * sin s := by
    rw [hy]
    field_simp
  obtain ⟨c, d, _, _, hsum, hcd⟩ := O.contact_mem_side i
  have he₁ := congrArg Prod.fst hcd
  have he₂ := congrArg Prod.snd hcd
  change c * (a * cos (O.anomaly i)) + d * (a * cos (O.anomaly (i + 1))) =
    (O.contact i).1 at he₁
  change c * (b * sin (O.anomaly i)) + d * (b * sin (O.anomaly (i + 1))) =
    (O.contact i).2 at he₂
  rw [hxe] at he₁
  rw [hye] at he₂
  have ht := O.side_tangent i
  rw [ha, hb, hxe, hye] at ht
  simp only [ellipsePoint] at ht
  let v := O.anomaly i
  let w := O.anomaly (i + 1)
  have hD : dot (a / p) (b / q) w s = dot (a / p) (b / q) v s := by
    dsimp [v, w, dot]
    field_simp at ht ⊢
    linear_combination ht
  have hE : c * dot (a / p) (b / q) v s + d * dot (a / p) (b / q) w s = 1 := by
    dsimp [v, w, dot]
    field_simp
    linear_combination q * cos s * he₁ + p * sin s * he₂ + p * q * sin_sq_add_cos_sq s
  have hF : dot (a / p) (b / q) v s = 1 := by
    rw [hD, ← add_mul, hsum, one_mul] at hE
    exact hE
  exact ⟨s, Prod.ext hxe hye, hF, hD.trans hF⟩

private lemma orbit_step {a b lam p q : ℝ} {N : ℕ} (O : PonceletOrbit a b lam N)
    (hN : 3 ≤ N) (hp : 0 < p) (hq : 0 < q) (ha : a ^ 2 - lam = p ^ 2)
    (hb : b ^ 2 - lam = q ^ 2) (hk : 1 < a / p) (hh : 1 < b / q) (i : ℕ) :
    O.anomaly (i + 1) = forward (a / p) (b / q) (forward (a / p) (b / q) (O.anomaly i)) ∧
      O.contact i = ellipsePoint p q (forward (a / p) (b / q) (O.anomaly i)) := by
  -- A side joins the two solutions around its contact angle. Two successive sides
  -- rule out the backward solution within a single turn.
  let F := forward (a / p) (b / q)
  let B := backward (a / p) (b / q)
  have step (j : ℕ) :
      (O.anomaly (j + 1) = F (F (O.anomaly j)) ∧
        O.contact j = ellipsePoint p q (F (O.anomaly j))) ∨
      O.anomaly (j + 1) = B (B (O.anomaly j)) + 2 * π := by
    obtain ⟨s, hc, hx, hy⟩ := contact_geometry O hp hq ha hb j
    have h₁ := O.anomaly_strictMono (show j < j + 1 by omega)
    have h₂ := O.anomaly_strictMono (show j + 1 < j + N by omega)
    rw [O.anomaly_add_period] at h₂
    obtain ⟨he, hcos, hsin⟩ | ⟨he, _, _⟩ := other_root hk hh h₁ h₂ hx hy
    · exact Or.inl ⟨he, by rw [hc]; simp only [F, ellipsePoint, hcos, hsin]⟩
    · exact Or.inr he
  refine (step i).resolve_right ?_
  intro hback
  have hturn := O.anomaly_strictMono (show i + 1 + 1 < i + N by omega)
  rw [O.anomaly_add_period] at hturn
  rcases step (i + 1) with ⟨hf, _⟩ | hb'
  · rw [hback] at hf
    simp only [F, B, show ∀ x : ℝ, x + 2 * π = x + π + π by intro x; ring,
      forward_add_pi, forward_backward hk hh] at hf
    linarith
  · have h₁ := (twice_bounds hk hh (O.anomaly i)).2.1
    have h₂ := (twice_bounds hk hh (O.anomaly (i + 1))).2.1
    dsimp [B] at hback hb'
    linarith

private lemma segment_sq {a b p q lam t s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : a ^ 2 = p ^ 2 + lam) (hb : b ^ 2 = q ^ 2 + lam)
    (hd : dot (a / p) (b / q) t s = 1) :
    euclidDist (ellipsePoint a b t) (ellipsePoint p q s) ^ 2 =
      (lam / (p ^ 2 * q ^ 2)) * (weight p q t * weight p q s) := by
  let x := a / p * cos t - cos s
  let y := b / q * sin t - sin s
  have hs : cos s * x + sin s * y = 0 := by
    dsimp [x, y]
    unfold dot at hd
    nlinarith [sin_sq_add_cos_sq s]
  have hnorm : x ^ 2 + y ^ 2 = lam / (p ^ 2 * q ^ 2) * weight p q t := by
    have h₁ : (a / p) ^ 2 = 1 + lam / p ^ 2 := by
      field_simp
      linarith
    have h₂ : (b / q) ^ 2 = 1 + lam / q ^ 2 := by
      field_simp
      linarith
    have h₃ : x ^ 2 + y ^ 2 =
        (a / p) ^ 2 * cos t ^ 2 + (b / q) ^ 2 * sin t ^ 2 - 1 := by
      dsimp [x, y]
      unfold dot at hd
      linear_combination -2 * hd + sin_sq_add_cos_sq s
    rw [h₃, h₁, h₂]
    unfold weight
    field_simp
    linear_combination p ^ 2 * q ^ 2 * sin_sq_add_cos_sq t
  have hmetric : p ^ 2 * x ^ 2 + q ^ 2 * y ^ 2 = weight p q s * (x ^ 2 + y ^ 2) := by
    unfold weight
    linear_combination
      (p ^ 2 - q ^ 2) * (cos s * x - sin s * y) * hs -
      (p ^ 2 * x ^ 2 + q ^ 2 * y ^ 2) * sin_sq_add_cos_sq s
  have hx : a * cos t - p * cos s = p * x := by dsimp [x]; field_simp
  have hy : b * sin t - q * sin s = q * y := by dsimp [y]; field_simp
  simp only [euclidDist, ellipsePoint]
  rw [sq_sqrt (by positivity), hx, hy, mul_pow, mul_pow, hmetric, hnorm]
  ring

private lemma euclidDist_comm (x y : ℝ × ℝ) : euclidDist x y = euclidDist y x := by
  unfold euclidDist
  congr 1
  ring

private lemma eq_of_double_comp {f g : ℝ → ℝ} {x : ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hc : Function.Commute f g)
    (he : f (f x) = g (g x)) : f x = g x := by
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · have h₁ := hf h
    have h₂ := hg h
    rw [hc.eq x, he] at h₁
    exact False.elim (lt_asymm h₁ h₂)
  · exact h
  · have h₁ := hf h
    have h₂ := hg h
    rw [hc.eq x, he] at h₁
    exact False.elim (lt_asymm h₁ h₂)

private lemma quarter_eq_iterate {a b p q lam t : ℝ} {m : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha : a ^ 2 = p ^ 2 + lam) (hb : b ^ 2 = q ^ 2 + lam)
    (hk : 1 < a / p) (hh : 1 < b / q)
    (hperiod : (forward (a / p) (b / q))^[m * 4] t = t + 2 * π) :
    (forward (a / p) (b / q))^[m] t = quarter p q t := by
  let F := forward (a / p) (b / q)
  let J := quarter p q
  let G := F^[m]
  have hG : StrictMono G := (forward_strictMono hk hh).iterate _
  have hJ : StrictMono J := quarter_strictMono hp hq
  have hc : Function.Commute G J := ((quarter_commute hp hq ha hb hk hh).iterate_right m).symm
  have h₄ : G (G (G (G t))) = J (J (J (J t))) := by
    change F^[m] (F^[m] (F^[m] (F^[m] t))) = J (J (J (J t)))
    rw [← iterate_add_apply, ← iterate_add_apply, ← iterate_add_apply,
      show m + m + m + m = m * 4 by omega, hperiod]
    change t + 2 * π = quarter p q (quarter p q (quarter p q (quarter p q t)))
    rw [quarter_twice hp hq, quarter_twice hp hq]
    ring
  -- The two commuting increasing maps agree at this point after four applications.
  have hcc : Function.Commute (G ∘ G) (J ∘ J) := (hc.comp_left hc).comp_right (hc.comp_left hc)
  have h₂ := eq_of_double_comp (hG.comp hG) (hJ.comp hJ) hcc h₄
  exact eq_of_double_comp hG hJ hc h₂

private lemma prod_shift {f : ℕ → ℝ} {N : ℕ} (hf : ∀ i, 0 < f i)
    (hN : ∀ i, f (i + N) = f i) (d : ℕ) :
    ∏ i ∈ Finset.range N, f (i + d) = ∏ i ∈ Finset.range N, f i := by
  have he := (Finset.prod_range_add f d N).symm.trans
    ((congrArg (fun n => ∏ i ∈ Finset.range n, f i) (Nat.add_comm d N)).trans
      (Finset.prod_range_add f N d))
  simp_rw [Nat.add_comm N, hN, Nat.add_comm d] at he
  apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (hf i).ne')
  exact he.trans (mul_comm _ _)

private lemma prod_pairs (f : ℕ → ℝ) (N : ℕ) :
    ∏ i ∈ Finset.range (2 * N), f i =
      ∏ i ∈ Finset.range N, (f (2 * i) * f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc]

private lemma orbit_product_sq {a b lam : ℝ} {N : ℕ} (O : PonceletOrbit a b lam N)
    (hb : 0 < b) (hba : b < a) (hl : 0 < lam) (hlb : lam < b ^ 2) (hN : 3 ≤ N)
    (he : Even N) :
    (∏ i ∈ Finset.range N, O.l i) ^ 2 = lam ^ N ∧
      (∏ i ∈ Finset.range N, O.r i) ^ 2 = lam ^ N := by
  let p := √(a ^ 2 - lam)
  let q := √(b ^ 2 - lam)
  have ha₀ : 0 < a := hb.trans hba
  have hpa : 0 < a ^ 2 - lam := by nlinarith [mul_pos (sub_pos.mpr hba) (add_pos ha₀ hb)]
  have hp : 0 < p := sqrt_pos.mpr hpa
  have hq : 0 < q := sqrt_pos.mpr (sub_pos.mpr hlb)
  have ha : a ^ 2 - lam = p ^ 2 := (sq_sqrt hpa.le).symm
  have hb' : b ^ 2 - lam = q ^ 2 := (sq_sqrt (by linarith)).symm
  have hk : 1 < a / p := (lt_div_iff₀ hp).mpr (by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr (show a ≤ p by linarith)) (add_nonneg hp.le ha₀.le)])
  have hh : 1 < b / q := (lt_div_iff₀ hq).mpr (by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr (show b ≤ q by linarith)) (add_nonneg hq.le hb.le)])
  let F := forward (a / p) (b / q)
  let t := O.anomaly 0
  let T := fun n : ℕ => F^[n] t
  have hTsucc (i : ℕ) : T (i + 1) = F (T i) := iterate_succ_apply' F i t
  -- Even indices in the iteration are vertices, and odd indices are contact points.
  let W := fun n : ℕ => weight p q (T n)
  let C := p ^ 2 * q ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hW (i : ℕ) : 0 < W i := by
    dsimp [W]
    rw [← radius_sq_weight]
    exact sq_pos_of_pos (radius_pos hq hp _)
  have hstep := orbit_step O hN hp hq ha hb' hk hh
  have hvertex (i : ℕ) : O.anomaly i = T (2 * i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [(hstep i).1, ih]
      change F (F (F^[2 * i] t)) = F^[2 * (i + 1)] t
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      rw [iterate_succ_apply', iterate_succ_apply']
  have hcontact (i : ℕ) : O.contact i = ellipsePoint p q (T (2 * i + 1)) := by
    rw [(hstep i).2, hvertex, hTsucc]
  have hperiod : T (2 * N) = t + 2 * π := by
    rw [← hvertex]
    simpa [t] using O.anomaly_add_period 0
  obtain ⟨m, hm⟩ := he
  have hquarter : T m = quarter p q t :=
    quarter_eq_iterate (lam := lam) hp hq (by linarith) (by linarith) hk hh
      (by rw [show m * 4 = 2 * N by omega]; exact hperiod)
  have hcomm := quarter_commute hp hq (show a ^ 2 = p ^ 2 + lam by linarith)
    (show b ^ 2 = q ^ 2 + lam by linarith) hk hh
  -- Multiplication by the weight a quarter-period later gives the same constant at every index.
  have hpair (i : ℕ) : W i * W (i + m) = C := by
    have h : T (i + m) = quarter p q (T i) := by
      change F^[i + m] t = quarter p q (F^[i] t)
      rw [iterate_add_apply, show F^[m] t = quarter p q t from hquarter]
      exact ((hcomm.iterate_right i).eq t).symm
    dsimp [W]
    rw [h]
    change weight p q (T i) * weight p q (quarter p q (T i)) = p ^ 2 * q ^ 2
    rw [← radius_sq_weight p q (T i), ← radius_sq_weight p q (quarter p q (T i)),
      ← mul_pow, quarter_radius hp hq, mul_pow]
  have hf : Function.Commute (fun x : ℝ => x + 2 * π) F := by
    intro x
    change F x + 2 * π = F (x + 2 * π)
    rw [show x + 2 * π = x + π + π by ring]
    dsimp only [F]
    rw [forward_add_pi, forward_add_pi]
    ring
  have hT (i : ℕ) : T (i + 2 * N) = T i + 2 * π := by
    change F^[i + 2 * N] t = F^[i] t + 2 * π
    rw [iterate_add_apply, show F^[2 * N] t = t + 2 * π from hperiod]
    exact ((hf.iterate_right i).eq t).symm
  have hWp (i : ℕ) : W (i + 2 * N) = W i := by
    dsimp [W]
    rw [hT]
    simp [weight]
  have hprod : ∏ i ∈ Finset.range (2 * N), W i = C ^ N := by
    have hsq : (∏ i ∈ Finset.range (2 * N), W i) ^ 2 = (C ^ N) ^ 2 := by
      calc
        _ = (∏ i ∈ Finset.range (2 * N), W i) *
            (∏ i ∈ Finset.range (2 * N), W (i + m)) := by rw [prod_shift hW hWp m, sq]
        _ = (C ^ N) ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          simp_rw [hpair]
          simp [← pow_mul, Nat.mul_comm]
    exact (sq_eq_sq₀ (Finset.prod_nonneg fun i _ => (hW i).le) (pow_nonneg hC.le _)).mp hsq
  have hL (i : ℕ) : O.l i ^ 2 = (lam / C) * (W (2 * i) * W (2 * i + 1)) := by
    have hd := (root_data hk hh (T (2 * i))).2.2.2.2.2
    change dot (a / p) (b / q) (T (2 * i)) (F (T (2 * i))) = 1 at hd
    rw [← hTsucc] at hd
    unfold PonceletOrbit.l PonceletOrbit.vertex
    rw [hcontact, hvertex, euclidDist_comm]
    exact segment_sq hp hq (by linarith) (by linarith) hd
  have hR (i : ℕ) : O.r i ^ 2 = (lam / C) * (W (2 * (i + 1)) * W (2 * i + 1)) := by
    have hd := (root_data hk hh (T (2 * i + 1))).2.2.2.2.2
    rw [dot_symm] at hd
    change dot (a / p) (b / q) (F (T (2 * i + 1))) (T (2 * i + 1)) = 1 at hd
    rw [← hTsucc] at hd
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hd
    unfold PonceletOrbit.r PonceletOrbit.vertex
    rw [hcontact, hvertex]
    exact segment_sq hp hq (by linarith) (by linarith) hd
  have hc : (lam / C) ^ N * C ^ N = lam ^ N := by
    rw [← mul_pow, div_mul_cancel₀ _ hC.ne']
  have huv : ∏ i ∈ Finset.range N, (W (2 * (i + 1)) * W (2 * i + 1)) =
      ∏ i ∈ Finset.range N, (W (2 * i) * W (2 * i + 1)) := by
    have hU (i : ℕ) : W (2 * (i + N)) = W (2 * i) := by
      rw [Nat.mul_add, hWp]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_shift (f := fun i => W (2 * i)) (fun i => hW _) hU 1]
  constructor
  · rw [← Finset.prod_pow]
    simp_rw [hL]
    rw [Finset.prod_mul_distrib, ← prod_pairs W, hprod]
    simpa only [Finset.prod_const, Finset.card_range] using hc
  · rw [← Finset.prod_pow]
    simp_rw [hR]
    rw [Finset.prod_mul_distrib, huv, ← prod_pairs W, hprod]
    simpa only [Finset.prod_const, Finset.card_range] using hc

end Helpers

/-- Reznik–Garcia–Koiller, invariant `k₁₁₇`: for even `N`, the products `∏ l_i` and `∏ r_i` of the
segment lengths cut on the sides by the caustic contact points are the same for every orbit of the
Poncelet family of `N`-periodic orbits (turning number one) tangent to a fixed confocal elliptic
caustic. -/
def evenSegmentProductsInvariant : Prop :=
  ∀ (a b lam : ℝ) (N : ℕ), 0 < b → b < a → 0 < lam → lam < b ^ 2 → 3 ≤ N → Even N →
    ∀ O O' : PonceletOrbit a b lam N,
      ∏ i ∈ Finset.range N, O.l i = ∏ i ∈ Finset.range N, O'.l i ∧
        ∏ i ∈ Finset.range N, O.r i = ∏ i ∈ Finset.range N, O'.r i

/--
Resolved true: Stachel (Theorem 10) proves that for even `N` both products equal `k_e^{N/2}` with
`k_e` the constant of the confocal pair, so they are the same for every orbit of the family. Source:
D. Reznik, R. Garcia and J. Koiller, Eighty New Invariants of N-Periodics in the Elliptic Billiard,
arXiv:2004.12497v11 (2020; Arnold Math. J. 7 (2021), 341-355), Table 2, invariant k₁₁₇; resolution:
H. Stachel, On the motion of billiards in ellipses, Eur. J. Math. 8 (2022), 1602-1622;
arXiv:2105.03624, Theorem 10: for even N the products r_1 r_2 ⋯ r_N = l_1 l_2 ⋯ l_N = k_e^{N/2} are
invariant against billiard motions (k_e the constant of the confocal pair); introduced as the proof
of the invariance of k117 in [RGK, Table 2], via Theorem 8 (r_i r_{i+n} = l_i l_{i+n} = k_e for N =
4n, r_i l_{i+n} = l_i r_{i+n+1} = k_e for N = 4n + 2), https://doi.org/10.1007/s40879-021-00524-2.
-/
public theorem evenSegmentProductsInvariant_holds : evenSegmentProductsInvariant
 := by
  intro a b lam N hb hba hlam hlamlt hN he O O'
  have h := orbit_product_sq O hb hba hlam hlamlt hN he
  have h' := orbit_product_sq O' hb hba hlam hlamlt hN he
  constructor
  · exact (sq_eq_sq₀ (Finset.prod_nonneg fun i _ => sqrt_nonneg _)
      (Finset.prod_nonneg fun i _ => sqrt_nonneg _)).mp (h.1.trans h'.1.symm)
  · exact (sq_eq_sq₀ (Finset.prod_nonneg fun i _ => sqrt_nonneg _)
      (Finset.prod_nonneg fun i _ => sqrt_nonneg _)).mp (h.2.trans h'.2.symm)

end MathlibExt.Dynamics.EllipticBilliardEvenSegmentProductsAMR50Problem0008Wanted
