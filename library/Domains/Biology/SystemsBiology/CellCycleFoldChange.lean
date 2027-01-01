/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fold change of mRNA across cell-cycle stages

We work with the stationary first-moment equations, not a construction of the stochastic
process. The two exponentially timed stages have exit rates `x` and `y`. Each stage starts
with all promoters off: one copy before replication, two independent copies afterwards.
Replication preserves the count, and at division each molecule independently goes to the
tracked daughter with probability `1/2`. In each stage `l`, `g`, `v`, `d` denote activation,
inactivation, transcription per active copy and degradation rates, respectively.
-/

@[expose] public section

open Filter Set Topology

namespace CellCycleTranscription

-- The two conditional means and their population average, in that order.
noncomputable def stationaryMeans (x y l₁ g₁ v₁ d₁ l₂ g₂ v₂ d₂ : ℝ) : ℝ × ℝ × ℝ :=
  let A := l₁ + g₁ + x
  let B := l₂ + g₂ + y
  let D := (2 * (d₁ + x) * (d₂ + y) - x * y) * A * B
  let m₁ := (2 * (v₁ * l₁) * (d₂ + y) * B + 2 * (v₂ * l₂) * x * A) / D
  let m₂ := (2 * (v₁ * l₁) * y * B + 4 * (v₂ * l₂) * (d₁ + x) * A) / D
  (m₁, m₂, m₁ * y / (x + y) + m₂ * x / (x + y))

-- The stage-independent ratio, extended to either zero exit rate for the endpoint limits.
noncomputable def ratio (a d x y : ℝ) : ℝ :=
  (2 * (d + x) * (a + x) + y * (a + y)) / (x * (a + x) + (d + y) * (a + y))

private theorem det_pos {d e x y : ℝ} (hd : 0 < d) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    0 < 2 * (d + x) * (e + y) - x * y := by
  rw [show 2 * (d + x) * (e + y) - x * y = 2 * d * (e + y) + 2 * x * e + x * y by ring]
  positivity

private theorem solve_balance {A B X Y x y : ℝ} (P Q m₁ m₂ m : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < 2 * X * Y - x * y) (hs : 0 < x + y) :
    let D := (2 * X * Y - x * y) * A * B
    let u := (2 * P * Y * B + 2 * Q * x * A) / D
    let v := (2 * P * y * B + 4 * Q * X * A) / D
    (A * (2 * X * m₁ - x * m₂) = 2 * P ∧ B * (Y * m₂ - y * m₁) = 2 * Q ∧
      (x + y) * m = y * m₁ + x * m₂) ↔ (m₁, m₂, m) = (u, v, u * y / (x + y) + v * x / (x + y)) := by
  intro D u v
  have h : 0 < D := by unfold D; positivity
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hu : m₁ = u := by
      apply (eq_div_iff h.ne').mpr
      unfold D
      linear_combination Y * B * h₁ + x * A * h₂
    have hv : m₂ = v := by
      apply (eq_div_iff h.ne').mpr
      unfold D
      linear_combination y * B * h₁ + 2 * X * A * h₂
    refine ⟨hu, hv, ?_⟩
    rw [← hu, ← hv, ← add_div, eq_div_iff hs.ne']
    linear_combination h₃
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, by field_simp⟩ <;> unfold u v <;> field_simp <;> unfold D <;> ring

private theorem ratio_eq {x y l g v d : ℝ} (hx : 0 < x) (hy : 0 < y) (hl : 0 < l)
    (hg : 0 < g) (hv : 0 < v) (hd : 0 < d) :
    let m := stationaryMeans x y l g v d l g v d
    m.2.1 / m.1 = ratio (l + g) d x y := by
  have hD := det_pos hd hd hx hy
  dsimp only [stationaryMeans, ratio]
  rw [div_div_div_cancel_right₀ (by positivity)]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

private theorem at_infinity {f : ℝ → ℝ} {b : ℝ} (g : ℝ → ℝ) (hg : ContinuousAt g 0)
    (hb : g 0 = b) (he : ∀ t : ℝ, 0 < t → g t⁻¹ = f t) : Tendsto f atTop (𝓝 b) := by
  rw [← hb]
  refine (hg.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using he t ht

-- A common normal form for the first slice and the negative of the second slice.
private theorem peak {f : ℝ → ℝ} {b q u h z : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hh : 0 < h) (hz : 0 < z)
    (hf : ∀ t : ℝ, 0 ≤ t → f t = b + q * (t - u) / (t * (h + t) + z)) :
    f 0 < b ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ Tendsto f atTop (𝓝 b) ∧
    (∀ t : ℝ, 0 < t → (b < f t ↔ u < t)) ∧
    ∃ p, u < p ∧ StrictMonoOn f (Icc 0 p) ∧ StrictAntiOn f (Ici p) := by
  have den (t : ℝ) (ht : 0 ≤ t) : 0 < t * (h + t) + z := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hf 0 le_rfl]
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hq (sub_neg.mpr hu)) (den 0 le_rfl))
  · have hc : ContinuousAt (fun t : ℝ => b + q * (t - u) / (t * (h + t) + z)) 0 := by
      fun_prop (disch := exact (den 0 le_rfl).ne')
    exact hc.continuousWithinAt.congr (fun t ht => hf t (le_of_lt ht)) (hf 0 le_rfl)
  · apply at_infinity (fun s => b + q * (1 - u * s) * s / (1 + h * s + z * s ^ 2))
    · fun_prop (disch := norm_num)
    · simp
    · intro t ht
      rw [hf t ht.le]
      congr 1
      apply (div_eq_div_iff (by positivity) (den t ht.le).ne').mpr
      field_simp
      ring
  · intro t ht
    rw [hf t ht.le, lt_add_iff_pos_right, div_pos_iff_of_pos_right (den t ht.le),
      mul_pos_iff_of_pos_left hq, sub_pos]
  let r := Real.sqrt (u ^ 2 + h * u + z)
  have hur : u < r := Real.lt_sqrt_of_sq_lt (by linarith [mul_pos hh hu])
  have hr := hu.trans hur
  have hr₂ : r ^ 2 = u ^ 2 + h * u + z := Real.sq_sqrt (by positivity)
  have cmp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      f s < f t ↔ 0 < q * (t - s) * (r ^ 2 - (s - u) * (t - u)) := by
    rw [hf s hs, hf t ht, add_lt_add_iff_left, div_lt_div_iff₀ (den s hs) (den t ht),
      ← sub_pos, hr₂]
    ring_nf
  refine ⟨u + r, lt_add_of_pos_right _ hr, ?_, ?_⟩
  · intro s hs t ht hst
    apply (cmp hs.1 ht.1).mpr
    apply mul_pos (mul_pos hq (sub_pos.mpr hst))
    have h₁ : 0 < (r - (s - u)) * (r + (t - u)) :=
      mul_pos (by linarith [ht.2]) (by linarith [ht.1])
    have h₂ : 0 ≤ (r - (t - u)) * (r + (s - u)) :=
      mul_nonneg (by linarith [ht.2]) (by linarith [hs.1])
    linarith
  · intro s hs t ht hst
    change u + r ≤ s at hs
    apply (cmp (by linarith) (by linarith)).mpr
    apply mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hq (sub_neg.mpr hst))
    rw [sub_neg, sq]
    exact (mul_lt_mul_of_pos_right (show r < t - u by linarith) hr).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

private theorem unique_turn {α : Type*} [Preorder α] {f : ℝ → α} {p : ℝ}
    (hp : 0 < p) (hi : StrictMonoOn f (Icc 0 p)) (hj : StrictAntiOn f (Ici p)) :
    ∃! t, 0 < t ∧ StrictMonoOn f (Icc 0 t) ∧ StrictAntiOn f (Ici t) := by
  refine ⟨p, ⟨hp, hi, hj⟩, ?_⟩
  rintro t ⟨ht, hti, htj⟩
  rcases lt_trichotomy t p with h | h | h
  · exact (hi ⟨ht.le, h.le⟩ ⟨hp.le, le_rfl⟩ h).asymm (htj le_rfl h.le h) |>.elim
  · exact h
  · exact (hti ⟨hp.le, h.le⟩ ⟨ht.le, le_rfl⟩ h).asymm (hj le_rfl h.le h) |>.elim

private theorem second_slice {a d x : ℝ} (ha : 0 < a) (hd : 0 < d) (hx : 0 < x) :
    let f := ratio a d x
    let w := a + 2 * x + x * (a + x) / d
    2 < f 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ Tendsto f atTop (𝓝 1) ∧
    (∀ y, 0 < y → (f y < 1 ↔ w < y)) ∧
    ∃! p, 0 < p ∧ StrictAntiOn f (Icc 0 p) ∧ StrictMonoOn f (Ici p) := by
  intro f w
  have hw : 0 < w := by unfold w; positivity
  have he (y : ℝ) (hy : 0 ≤ y) :
      -f y = -1 + d * (y - w) / (y * (a + d + y) + (x * (a + x) + d * a)) := by
    unfold f ratio w
    field_simp
    ring
  obtain ⟨_, h₀, hlim, hlt, p, hp, hi, hj⟩ := peak hd hw (by positivity) (by positivity) he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold f ratio
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hd hx]
  · simpa only [neg_neg] using h₀.neg
  · simpa only [neg_neg] using hlim.neg
  · simpa only [neg_lt_neg_iff] using hlt
  · simpa only [StrictMonoOn, StrictAntiOn, neg_lt_neg_iff] using unique_turn (hw.trans hp) hi hj

private theorem full_range {C : ℝ} (hC : 0 < C) :
    ∃ a d x y, 0 < a ∧ 0 < d ∧ 0 < x ∧ 0 < y ∧ ratio a d x y = C := by
  rcases le_or_gt C 1 with hc | hc
  · let y := 4 / C
    let d := ((2 - C) * 2 + (1 - C) * y * (1 + y)) / C
    have hy : 0 < y := by unfold y; positivity
    have hd : 0 < d := by
      have : 0 < 2 - C := by linarith
      have : 0 ≤ 1 - C := by linarith
      unfold d
      positivity
    refine ⟨1, d, 1, y, one_pos, hd, one_pos, hy, ?_⟩
    unfold ratio
    rw [div_eq_iff (by positivity)]
    unfold d y
    field_simp
    ring
  · have ha : 0 < 1 / C := by positivity
    have h₀ : C < ratio (1 / C) C 1 0 := by
      unfold ratio
      rw [lt_div_iff₀ (by positivity)]
      field_simp
      linarith
    have hlim := (second_slice ha hC one_pos).2.2.1
    obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const hc)).exists
    have cont : ContinuousOn (ratio (1 / C) C 1) (Icc 0 b) := by
      intro y hy
      have := hy.1
      unfold ratio
      fun_prop (disch := positivity)
    obtain ⟨y, hy, h⟩ := intermediate_value_Ioo' hb.le cont (show C ∈ _ from ⟨hb', h₀⟩)
    exact ⟨1 / C, C, 1, y, ha, hC, one_pos, hy.1, h⟩

private theorem diagonal {a x d : ℝ} (ha : 0 < a) (hx : 0 < x) (hd : 0 < d) :
    ratio a d x x = (2 * d + 3 * x) / (d + 2 * x) := by
  unfold ratio
  field_simp
  ring

private theorem diagonal_limit {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun d => ratio a d x x) atTop (𝓝 2) := by
  apply at_infinity (fun s => (2 + 3 * x * s) / (1 + 2 * x * s))
  · fun_prop (disch := norm_num)
  · simp
  · intro d hd
    rw [diagonal ha hx hd]
    field_simp

private theorem first_slice {a d y : ℝ} (ha : 0 < a) (hd : 0 < d) (hy : 0 < y) :
    let f := fun x => ratio a d x y
    let u := y + y * (y + a) / (2 * d)
    f 0 < 2 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ Tendsto f atTop (𝓝 2) ∧
    (∀ x, 0 < x → (2 < f x ↔ u < x)) ∧
    (∃! p, 0 < p ∧ StrictMonoOn f (Icc 0 p) ∧ StrictAntiOn f (Ici p)) ∧
    (∀ x, 0 < x → x ≤ y → f x < 2) ∧ sSup (f '' Ioc 0 y) < 2 := by
  intro f u
  have hyu : y < u := lt_add_of_pos_right _ (by positivity)
  have he (x : ℝ) (hx : 0 ≤ x) :
      f x = 2 + 2 * d * (x - u) / (x * (a + x) + (d + y) * (a + y)) := by
    unfold f ratio u
    field_simp
    ring
  obtain ⟨h₀, hc, hlim, hgt, p, hp, hi, hj⟩ :=
    peak (by positivity) (hy.trans hyu) ha (by positivity) he
  have hyp := hyu.trans hp
  have hmax : IsGreatest (f '' Ioc 0 y) (f y) := by
    refine ⟨⟨y, ⟨hy, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hi.monotoneOn ⟨hx.1.le, hx.2.trans hyp.le⟩ ⟨hy.le, hyp.le⟩ hx.2
  have hb : f y < 2 := by
    unfold f
    rw [diagonal ha hy hd, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨h₀, hc, hlim, hgt, unique_turn (hy.trans hyp) hi hj, ?_, hmax.csSup_eq ▸ hb⟩
  exact fun x hx hxy => (hmax.2 ⟨x, ⟨hx, hxy⟩, rfl⟩).trans_lt hb

/-- **Fold change of mRNA across cell-cycle stages.** All ten rates are positive reals.
For the two OFF-reset stages, the first two entries of `stationaryMeans` are the conditional
means, the third their average with weights `y / (x + y)` and `x / (x + y)`.
The fold change is the second mean divided by the first.
With common kinetics this is `ratio a d x y`, where `a = l + g`, and every positive fold
change is attained.

For positive `a` and `d`, fixing the other positive exit rate, the ratio as a function of
`x` rises strictly from below two to a unique maximum then falls strictly to two. It exceeds
two exactly for `x > y + y * (y + a) / (2 * d)`. As a function of `y` it falls strictly from
above two to a unique minimum then rises strictly to one. It falls below one exactly for
`y > a + 2 * x + x * (a + x) / d`. Values at zero denote right limits. For `0 < x ≤ y` the
ratio and its supremum over that interval are below two.

Two further results are derived here and proved in `foldChange`. The stationary first-moment
balance equations have `stationaryMeans` as their unique solution; this does not assert
existence of a stationary law. At `x = y` the ratio is `(2 * d + 3 * y) / (d + 2 * y)` and
tends to two as `d` tends to infinity. No upper bound below two is uniform in all parameters.

Source: [Q. Sun, F. Jiao, G. Lin, J. Yu and M. Tang, *The nonlinear dynamics and fluctuations
of mRNA levels in cell cycle coupled transcription* (Results, Eqs. (30)–(32) for the closed
forms of the means, Theorem 3 for the full range, Theorem 4(a) and (b) with (46) and (47)
for the variation and thresholds, and Theorem 4(c) for the upper bound below two when
`x ≤ y`)][sun2019nonlinear]. -/
theorem foldChange :
    (∀ x y l₁ g₁ v₁ d₁ l₂ g₂ v₂ d₂ : ℝ, 0 < x → 0 < y →
      0 < l₁ → 0 < g₁ → 0 < v₁ → 0 < d₁ → 0 < l₂ → 0 < g₂ → 0 < v₂ → 0 < d₂ →
      let M := stationaryMeans x y l₁ g₁ v₁ d₁ l₂ g₂ v₂ d₂
      ∀ m₁ m₂ m r : ℝ,
      (((l₁ + g₁ + x) * (2 * (d₁ + x) * m₁ - x * m₂) = 2 * (v₁ * l₁) ∧
        (l₂ + g₂ + y) * ((d₂ + y) * m₂ - y * m₁) = 2 * (v₂ * l₂) ∧
        (x + y) * m = y * m₁ + x * m₂) ∧ r * m₁ = m₂) ↔
      (m₁, m₂, m) = M ∧ r = M.2.1 / M.1) ∧
    (∀ x y l g v d : ℝ, 0 < x → 0 < y → 0 < l → 0 < g → 0 < v → 0 < d →
      let m := stationaryMeans x y l g v d l g v d
      m.2.1 / m.1 = ratio (l + g) d x y) ∧
    (∀ C : ℝ, 0 < C → ∃ x y l g v d : ℝ,
      0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < g ∧ 0 < v ∧ 0 < d ∧
      let m := stationaryMeans x y l g v d l g v d
      m.2.1 / m.1 = C) ∧
    (∀ a d y : ℝ, 0 < a → 0 < d → 0 < y →
      let f := fun x => ratio a d x y
      f 0 < 2 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ Tendsto f atTop (𝓝 2) ∧
      (∀ x, 0 < x → (2 < f x ↔ y + y * (y + a) / (2 * d) < x)) ∧
      (∃! p, 0 < p ∧ StrictMonoOn f (Icc 0 p) ∧ StrictAntiOn f (Ici p)) ∧
      (∀ x, 0 < x → x ≤ y → f x < 2) ∧ sSup (f '' Ioc 0 y) < 2) ∧
    (∀ a d x : ℝ, 0 < a → 0 < d → 0 < x →
      let f := ratio a d x
      2 < f 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ Tendsto f atTop (𝓝 1) ∧
      (∀ y, 0 < y → (f y < 1 ↔ a + 2 * x + x * (a + x) / d < y)) ∧
      ∃! p, 0 < p ∧ StrictAntiOn f (Icc 0 p) ∧ StrictMonoOn f (Ici p)) ∧
    (∀ a k : ℝ, 0 < a → 0 < k →
      (∀ d, 0 < d → ratio a d k k = (2 * d + 3 * k) / (d + 2 * k)) ∧
      Tendsto (fun d => ratio a d k k) atTop (𝓝 2) ∧
      ∀ b : ℝ, b < 2 → ∃ d, 0 < d ∧ b < ratio a d k k) := by
  refine ⟨?_, fun _ _ _ _ _ _ => ratio_eq, ?_, fun _ _ _ => first_slice,
    fun _ _ _ => second_slice, ?_⟩
  · intro x y l₁ g₁ v₁ d₁ l₂ g₂ v₂ d₂ hx hy hl₁ hg₁ hv₁ hd₁ hl₂ hg₂ hv₂ hd₂ M m₁ m₂ m r
    have hD := det_pos hd₁ hd₂ hx hy
    have hM : 0 < M.1 := by dsimp only [M, stationaryMeans]; positivity
    refine (and_congr (solve_balance (v₁ * l₁) (v₂ * l₂) m₁ m₂ m
      (by positivity) (by positivity) hD (add_pos hx hy)) Iff.rfl).trans ?_
    apply and_congr_right
    intro hm
    change (m₁, m₂, m) = M at hm
    rw [eq_div_iff hM.ne', ← hm]
  · intro C hC
    obtain ⟨a, d, x, y, ha, hd, hx, hy, h⟩ := full_range hC
    have hl : 0 < a / 2 := by positivity
    refine ⟨x, y, a / 2, a / 2, 1, d, hx, hy, hl, hl, one_pos, hd, ?_⟩
    exact (ratio_eq hx hy hl hl one_pos hd).trans (by rw [add_halves, h])
  · intro a k ha hk
    have h := diagonal_limit ha hk
    refine ⟨fun _ => diagonal ha hk, h, fun b hb => ?_⟩
    exact ((eventually_gt_atTop 0).and (h.eventually_const_lt hb)).exists

end CellCycleTranscription
