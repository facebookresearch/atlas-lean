/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRectangles.Sampling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reference link at a horizontal level

The reference core is the circle of radius `R` in the first two coordinates. The second
curve makes one meridional turn around it, with arbitrary longitude. Its two crossings
of height zero occur outside and inside the circle, respectively. The strict comparisons
in the crossing sum specify which grid edges count when a sample is on an axis.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.InscribedRectangles.Linking.Cylinder

open Finset Real

/-- Angular position at tick `k`, with `m` samples per half turn. -/
def tick (m k : ℕ) : ℝ := π * k / m

private lemma tick_step {m : ℕ} (hm : 0 < m) (k : ℕ) :
    |tick m (k + 1) - tick m k| = π / m := by
  unfold tick
  rw [Nat.cast_succ, mul_add, mul_one, add_div, add_sub_cancel_left, abs_of_pos (by positivity)]

private lemma tick_end {m : ℕ} (hm : 0 < m) : tick m m = π :=
  mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hm).ne'

private lemma tick_sign {m k : ℕ} (hm : 0 < m) (hk : k ≤ m + m) :
    0 < sin (tick m k) ↔ 0 < k ∧ k < m := by
  have p : 0 ≤ tick m k := by unfold tick; positivity
  have hπ : tick m k < π ↔ k < m := by
    rw [tick, div_lt_iff₀ (Nat.cast_pos.mpr hm), mul_lt_mul_iff_right₀ pi_pos, Nat.cast_lt]
  by_cases e : k < m
  · rw [and_iff_left e]
    constructor
    · intro h
      by_contra! h'
      simp [tick, Nat.eq_zero_of_le_zero h'] at h
    · intro h
      exact sin_pos_of_pos_of_lt_pi (by unfold tick; positivity) (hπ.mpr e)
  have h₁ : π ≤ tick m k := not_lt.mp (mt hπ.mp e)
  have h₂ : tick m k ≤ π + π := by
    rw [tick, div_le_iff₀ (Nat.cast_pos.mpr hm), add_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) pi_pos.le
  have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h₁)
    (show tick m k - π ≤ π by linarith)
  rw [sin_sub_pi] at hs
  simp [e, not_lt.mpr (neg_nonneg.mp hs)]

variable {R : ℝ} {m : ℕ} {a : ℕ → Space}

/-- In the first three coordinates the samples are `(-R sin θ, R cos θ, 0)` at the
tick angles. The fourth coordinate is unrestricted. -/
def CircleSamples (R : ℝ) (m : ℕ) (a : ℕ → Space) : Prop :=
  ∀ k, a k 0 = -R * sin (tick m k) ∧ a k 1 = R * cos (tick m k) ∧ a k 2 = 0

/-- At tick angle `θ`, the first two coordinates have squared radius `(R + cos θ)²`
and the third is `sin θ`. The longitude and height are unrestricted. -/
def Meridian (R : ℝ) (m : ℕ) (p : ℕ → Space) : Prop :=
  ∀ j, (p j 0) ^ 2 + (p j 1) ^ 2 = (R + cos (tick m j)) ^ 2 ∧ p j 2 = sin (tick m j)

private def ray (a : ℕ → Space) (q : Space) (k : ℕ) :=
  cut (a k - q) 0 * (cut (a (k + 1) - q) 1 - cut (a k - q) 1)

private lemma ray_near (hr : 2 ≤ R) (hm : 0 < m) (h : R * (π / m) < 1 / 4)
    (ha : CircleSamples R m a) (q : Space) (k : ℕ)
    (he : cut (a (k + 1) - q) 1 ≠ cut (a k - q) 1) :
    |a k 1 - q 1| < 1 / 4 := by
  have hd := mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le (tick m (k + 1)) (tick m k))
    (show 0 ≤ R by linarith)
  rw [tick_step hm] at hd
  have e : |a (k + 1) 1 - a k 1| < 1 / 4 := by
    rw [(ha _).2.1, (ha _).2.1, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ R by linarith)]
    exact hd.trans_lt h
  simp only [cut, Pi.sub_apply, sub_neg] at he
  rw [abs_lt] at e ⊢
  split_ifs at he <;> first | contradiction | constructor <;> linarith

private lemma ray_gap (hr : 2 ≤ R) (ha : CircleSamples R m a) (q : Space) (k : ℕ)
    (he : |a k 1 - q 1| < 1 / 4) :
    |(a k 1) ^ 2 - (q 1) ^ 2| < (2 * R + 1) / 4 ∧
      (a k 0) ^ 2 + (a k 1) ^ 2 = R ^ 2 := by
  have hy : |a k 1| ≤ R := by
    rw [(ha _).2.1, abs_mul, abs_of_nonneg (show 0 ≤ R by linarith)]
    exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
  constructor
  · have hs : |a k 1 + q 1| < 2 * R + 1 := by
      rw [abs_lt] at he ⊢
      rw [abs_le] at hy
      constructor <;> linarith
    rw [sq_sub_sq, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hs.le (abs_nonneg (a k 1 - q 1))]
  · rw [(ha _).1, (ha _).2.1, mul_pow, mul_pow, neg_sq, ← mul_add, sin_sq_add_cos_sq, mul_one]

private lemma ray_outside (hr : 2 ≤ R) (hm : 0 < m) (h : R * (π / m) < 1 / 4)
    (ha : CircleSamples R m a) (q : Space) (hq : (q 0) ^ 2 + (q 1) ^ 2 = (R + 1) ^ 2) :
    ∑ k ∈ range (m + m), ray a q k = 0 := by
  let f := fun k ↦ cut (a k - q) 1
  let b : ℤ := if 0 < q 0 then 1 else 0
  have e : ∑ k ∈ range (m + m), ray a q k =
      ∑ k ∈ range (m + m), b * (f (k + 1) - f k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases ht : cut (a (k + 1) - q) 1 = cut (a k - q) 1
    · simp [ray, f, ht]
    obtain ⟨hd, hs⟩ := ray_gap hr ha q k (ray_near hr hm h ha q k ht)
    rw [abs_lt] at hd
    have hlt : (a k 0) ^ 2 < (q 0) ^ 2 := by nlinarith
    have iff : a k 0 < q 0 ↔ 0 < q 0 := by constructor <;> intro h' <;> by_contra! e <;> nlinarith
    unfold ray
    rw [show cut (a k - q) 0 = b by simp [cut, b, sub_neg, iff]]
  have hfull : tick m (m + m) = 2*π := by
    unfold tick
    rw [Nat.cast_add, mul_add, add_div, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hm).ne', two_mul]
  have hf : f (m + m) = f 0 := by simp [f, cut, (ha _).2.1, hfull, show tick m 0 = 0 by simp [tick]]
  rw [e, ← mul_sum, sum_range_sub, hf, sub_self, mul_zero]

private lemma ray_inside (hr : 2 ≤ R) (hm : 0 < m) (h : R * (π / m) < 1 / 4)
    (ha : CircleSamples R m a) (q : Space) (hq : (q 0) ^ 2 + (q 1) ^ 2 ≤ (R - 1 / 2) ^ 2) :
    ∑ k ∈ range (m + m), ray a q k = 1 := by
  let f := fun k ↦ cut (a k - q) 1
  have he (k : ℕ) (hk : k < m + m) : ray a q k =
      if k < m then f (k + 1) - f k else 0 := by
    by_cases ht : cut (a (k + 1) - q) 1 = cut (a k - q) 1
    · simp [ray, f, ht]
    obtain ⟨hd, hs⟩ := ray_gap hr ha q k (ray_near hr hm h ha q k ht)
    rw [abs_lt] at hd
    have hlt : (q 0) ^ 2 < (a k 0) ^ 2 := by nlinarith
    have hne : k ≠ 0 := by
      rintro rfl
      simp [ha 0 |>.1, tick] at hlt
      nlinarith [sq_nonneg (q 0)]
    have e : a k 0 < q 0 ↔ k < m := by
      rw [show a k 0 < q 0 ↔ a k 0 < 0 by
        constructor <;> intro h' <;> by_contra! e <;> nlinarith,
        (ha k).1, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left (by linarith : 0 < R),
        tick_sign hm hk.le, and_iff_right (Nat.pos_of_ne_zero hne)]
    simp only [ray, f, show cut (a k - q) 0 = (if k < m then 1 else 0 : ℤ) by
      simp [cut, sub_neg, e]]
    split <;> simp
  have h₀ : f 0 = 0 := by
    have hy : q 1 ≤ R := by nlinarith [sq_nonneg (q 0)]
    simp [f, cut, (ha 0).2.1, tick, sub_neg, hy.not_gt]
  have h₁ : f m = 1 := by
    have hy : -R < q 1 := by nlinarith [sq_nonneg (q 0)]
    simp [f, cut, (ha m).2.1, tick_end hm, sub_neg, hy]
  rw [sum_range_add, show (∑ k ∈ range m, ray a q (m+k)) = 0 by
    exact sum_eq_zero fun k hk ↦ by rw [he _ (by have := mem_range.mp hk; omega),
      ite_eq_right (by omega)], add_zero]
  refine Eq.trans ?_ ((sum_range_sub f m).trans (by rw [h₁, h₀, sub_zero]))
  exact sum_congr rfl fun k hk ↦ by
    rw [he k ((mem_range.mp hk).trans_le (by omega)), ite_eq_left (mem_range.mp hk)]

/-- The projected contour sum is one when the lower core has `m` samples per half turn
on the circle of radius `R ≥ 2`, the other row has `2m` such samples on a meridian, and
`Rπ/m < 1/4`. No longitudinal spacing condition is needed. -/
private theorem contour_one (P Q : Cylinder) (l : ℕ) (hr : 2 ≤ R) (hm : 0 < m)
    (h : R * (π / m) < 1 / 4) (hp : P.m = m + m) (hq : Q.m = m + m)
    (ha : CircleSamples R m (P.pt 0)) (hb : Meridian R (m + m) (Q.pt l)) :
    P.contour Q l = 1 := by
  let n := m + m
  have hn : 1 < n := by unfold n; omega
  have hn' : 0 < n := by omega
  let z := fun j : ℕ ↦ if 0 < j ∧ j < n then (1:ℤ) else 0
  have hz (j : ℕ) (hj : j ≤ n+n) (k : ℕ) : cut (P.pt 0 k - Q.pt l j) 2 = z j := by
    simp only [cut, Pi.sub_apply, sub_neg, (ha k).2.2, (hb j).2, z]
    exact if_congr (tick_sign hn' hj) rfl rfl
  have e (j : ℕ) (hj : j < n+n) :
      (∑ k ∈ range n, square (P.pt 0 k) (P.pt 0 (k + 1)) (Q.pt l j) (Q.pt l (j+1))) =
      (∑ k ∈ range n, ray (P.pt 0) (Q.pt l j) k) * (z (j+1) - z j) := by
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [square, planar, hz j hj.le, hz (j+1) hj, sub_self, mul_zero, sub_zero, ray]
  have hs : (∑ k ∈ range n, ray (P.pt 0) (Q.pt l 0) k) = 0 := by
    apply ray_outside hr hm h ha
    simpa only [tick, Nat.cast_zero, mul_zero, zero_div, cos_zero] using (hb 0).1
  have ht : (∑ k ∈ range n, ray (P.pt 0) (Q.pt l (n-1)) k) = 1 := by
    apply ray_inside hr hm h ha
    rw [(hb _).1]
    have hsmall : π / (n : ℝ) < 1 / 2 := by
      have hm' : π / (m : ℝ) < 1 / 2 := by nlinarith [show 0 < π / (m : ℝ) by positivity]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left pi_pos.le (by positivity)
        (Nat.cast_le.mpr (by unfold n; omega))) hm'
    have he := (abs_cos_sub_cos_le (tick n ((n-1)+1)) (tick n (n-1))).trans_lt
      ((tick_step hn' (n-1)).trans_lt hsmall)
    rw [Nat.sub_add_cancel hn', tick_end hn', cos_pi, abs_lt] at he
    nlinarith [neg_one_le_cos (tick n (n-1))]
  unfold contour
  rw [hp, hq, sum_comm]
  change Int.cast (∑ j ∈ range (n+n), ∑ k ∈ range n,
    square (P.pt 0 k) (P.pt 0 (k + 1)) (Q.pt l j) (Q.pt l (j+1))) = (1 : ZMod 2)
  rw [sum_eq_single (n-1)]
  · rw [e (n-1) (by omega), ht, Nat.sub_add_cancel hn']
    unfold z
    rw [ite_eq_right (by omega : ¬(0 < n ∧ n < n)),
      ite_eq_left (by omega : 0 < n-1 ∧ n-1 < n), zero_sub, one_mul, Int.cast_neg,
      Int.cast_one, ZMod.neg_eq_self_mod_two]
  · intro j hj hjn
    rw [e j (mem_range.mp hj)]
    by_cases hj' : j = 0
    · rw [hj', hs, zero_mul]
    · rw [show z (j+1) = z j by unfold z; split_ifs <;> omega, sub_self, mul_zero]
  · exact fun hj ↦ (hj (mem_range.mpr (by omega))).elim

end MathlibExt.Geometry.InscribedRectangles.Linking.Cylinder

namespace MathlibExt.Geometry.InscribedRectangles.Linking.Track

open Cylinder Real Set Filter

/-- A horizontal cap at level `-h` followed by a meridional collar. The part above `-1`
need only satisfy the two height inequalities in this definition. -/
structure Reference (P : Track) (R h : ℝ) : Prop where
  base : ∀ t, P.atPoint (0, t) 0 = -R * sin (4 * π * t) ∧
    P.atPoint (0, t) 1 = R * cos (4 * π * t) ∧ P.atPoint (0, t) 2 = 0 ∧
    P.atPoint (0, t) 3 = -h
  bound : ∀ u ∈ Icc (0 : ℝ) 2, ∀ t, -h ≤ P.atPoint (u, t) 3
  level : ∀ u ∈ Icc (0 : ℝ) (5 / 8), ∀ t, P.atPoint (u, t) 3 = max (-h) (8 * u - 6)
  upper : ∀ u ∈ Icc (5 / 8 : ℝ) 2, ∀ t, -1 ≤ P.atPoint (u, t) 3
  meridian : ∀ u ∈ Icc (0 : ℝ) (5 / 8), -h < 8 * u - 6 → ∀ t,
    (P.atPoint (u, t) 0) ^ 2 + (P.atPoint (u, t) 1) ^ 2 = (R + cos (2 * π * t)) ^ 2 ∧
    P.atPoint (u, t) 2 = sin (2 * π * t)

variable {P Q : Track} {R h d : ℝ}

private lemma depth_mem {n i : ℕ} (hn : 0 < n) (hi : i ≤ n + n) :
    (i : ℝ) / n ∈ Icc (0 : ℝ) 2 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), two_mul]
  exact_mod_cast hi

/-- The deeper of two horizontal caps has zero link with the shallower track. -/
theorem Reference.deep (hp : P.Reference R h) (hq : Q.Reference R d) (hd : d < h)
    {n : ℕ} (hn : 0 < n) : (P.grid n hn).period 0 (Q.grid n hn).flux = 0 := by
  apply lower_period_zero
  intro i hi j _ k _
  simp only [grid, vertex, Nat.cast_zero, zero_div, (hp.base _).2.2.2]
  exact lt_of_lt_of_le (neg_lt_neg hd) (hq.bound _ (depth_mem hn hi.le) _)

/-- For reference tracks of common radius `R ≥ 2`, the cap at depth `h ∈ [2,4]`
links the track of depth `d > h` once on a grid of size `2m`, provided `m ≥ 4` and
`Rπ/m < 1/4`. -/
theorem Reference.shallow (hp : P.Reference R h) (hq : Q.Reference R d) (hr : 2 ≤ R)
    (hh : h ∈ Icc (2 : ℝ) 4) (hd : h < d) {m : ℕ} (hm : 4 ≤ m)
    (hmesh : R * (π / m) < 1 / 4) (hn : 0 < m + m) :
    (P.grid (m + m) hn).period 0 (Q.grid (m + m) hn).flux = 1 := by
  let n := m + m
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by unfold n; omega)
  let t := (6 - h) / 8 * n
  have ht : 0 ≤ t := mul_nonneg (by linarith [hh.2]) hpos.le
  let l := ⌊t⌋₊ + 1
  have hl (i : ℕ) : l ≤ i ↔ -h < 8 * ((i : ℝ) / n) - 6 := by
    change ⌊t⌋₊ < i ↔ _
    rw [Nat.floor_lt ht, show -h < 8 * ((i : ℝ) / n) - 6 ↔
      (6 - h) / 8 < (i : ℝ) / n by constructor <;> intro e <;> linarith,
      lt_div_iff₀ hpos]
  have hsmall : (l : ℝ) / n ≤ 5 / 8 := by
    rw [div_le_iff₀ hpos]
    have e := Nat.floor_le ht
    unfold l t at *
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hh.1 hpos.le]
  have hln : l ≤ n := by
    have e : (l : ℝ) / n ≤ 1 := by linarith
    exact Nat.cast_le.mp ((div_le_one hpos).mp e)
  have hgate : ∀ i < n + n, ∀ j < n + n, ∀ k < n,
      (P.grid n hn).pt 0 k 3 < (Q.grid n hn).pt i j 3 ↔ l ≤ i := by
    intro i hi j _ k _
    simp only [grid, vertex, Nat.cast_zero, zero_div, (hp.base _).2.2.2]
    have hu := depth_mem hn hi.le
    rw [hl]
    rcases le_total ((i : ℝ) / n) (5/8) with hu' | hu'
    · rw [hq.level _ ⟨hu.1, hu'⟩, lt_max_iff, or_iff_right (not_lt.mpr (neg_le_neg hd.le))]
    · exact iff_of_true ((show -h < -1 by linarith [hh.1]).trans_le
        (hq.upper _ ⟨hu', hu.2⟩ _)) (by linarith [hh.1])
  rw [lower_period_at _ _ (hln.trans (Nat.le_add_right n n)) hgate]
  apply contour_one _ _ _ hr (by omega : 0 < m) hmesh rfl rfl
  · intro k
    have e : 4 * π * ((k : ℝ) / ((n+n : ℕ) : ℝ)) = tick m k := by
      simp only [n, tick, Nat.cast_add]
      have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      field_simp
      ring
    unfold n at e
    simp only [grid, vertex, Nat.cast_zero, zero_div, (hp.base _).1, (hp.base _).2.1,
      (hp.base _).2.2.1, e, and_self]
  · intro j
    have e : 2 * π * ((j : ℝ) / ((n+n : ℕ) : ℝ)) = tick n j := by
      rw [tick, Nat.cast_add]
      field_simp
      ring
    have hc := hq.meridian _ ⟨div_nonneg (Nat.cast_nonneg l) hpos.le, hsmall⟩
      ((neg_lt_neg hd).trans ((hl l).mp le_rfl)) ((j : ℝ) / ((n+n : ℕ) : ℝ))
    rw [e] at hc
    exact hc

end MathlibExt.Geometry.InscribedRectangles.Linking.Track
