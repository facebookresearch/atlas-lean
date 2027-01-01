/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Problem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing arbitrary open rays by signed integer arithmetic

For a nonzero first direction the nonparallel test requires both parameters to be positive.
The parallel case first checks that the second origin lies on the first supporting line.
On that line the second ray has parameter `u + s c`.
It meets the positive half-line exactly when the intercept or the direction is positive.
It equals the positive half-line exactly when the intercept vanishes and the direction is
positive. These tests do not require unique codes for integers or normalized directions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Test

private def Hit (a b c d u v t s : ℝ) := t * a - s * c = u ∧ t * b - s * d = v

private theorem solve {a b c d u v t s : ℝ} (h : Hit a b c d u v t s) :
    t * (a * d - b * c) = u * d - v * c ∧ s * (a * d - b * c) = u * b - v * a := by
  rw [← h.1, ← h.2]
  constructor <;> ring

private theorem multiple {a b c d : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (he : a * d - b * c = 0) :
    ∃ k, c = k * a ∧ d = k * b := by
  rcases h with h | h
  · refine ⟨c / a, (div_mul_cancel₀ _ h).symm, ?_⟩
    field_simp
    linarith
  · refine ⟨d / b, ?_, (div_mul_cancel₀ _ h).symm⟩
    field_simp
    linarith

private theorem aligned {a b c d u v : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hd : a * d - b * c = 0) (hu : u * b - v * a = 0) :
    ∃ k z : ℝ, (∀ t s, Hit a b c d u v t s ↔ t = z + s * k) ∧
      (0 < a * c + b * d ↔ 0 < k) ∧ (0 < u * a + v * b ↔ 0 < z) ∧
      (u = 0 ∧ v = 0 ↔ z = 0) := by
  obtain ⟨k, rfl, rfl⟩ := multiple h hd
  obtain ⟨z, rfl, rfl⟩ := multiple (c := u) (d := v) h (by linarith)
  have hp : 0 < a ^ 2 + b ^ 2 := by
    rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h]
  refine ⟨k, z, ?_, ?_, ?_, ?_⟩
  · intro t s
    constructor
    · intro hh
      rcases h with h | h
      · apply mul_right_cancel₀ h
        linear_combination hh.1
      · apply mul_right_cancel₀ h
        linear_combination hh.2
    · rintro rfl
      unfold Hit
      constructor <;> ring
  · rw [show a * (k * a) + b * (k * b) = k * (a ^ 2 + b ^ 2) by ring,
      mul_pos_iff_of_pos_right hp]
  · rw [show z * a * a + z * b * b = z * (a ^ 2 + b ^ 2) by ring,
      mul_pos_iff_of_pos_right hp]
  · simp only [mul_eq_zero]
    tauto

private theorem positive_image (k z : ℝ) :
    (∃ s : ℝ, 0 < s ∧ 0 < z + s * k) ↔ 0 < k ∨ 0 < z := by
  constructor
  · rintro ⟨s, hs, ht⟩
    by_cases h : 0 < k
    · exact .inl h
    exact .inr (by linarith [mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt h)])
  · rintro (hk | hz)
    · refine ⟨max 1 ((1 - z) / k), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
      have := (div_le_iff₀ hk).mp (le_max_right (1 : ℝ) ((1 - z) / k))
      linarith
    · rcases lt_trichotomy k 0 with hk | hk | hk
      · have h : 0 < -k := by linarith
        refine ⟨(z / 2) / (-k), div_pos (by linarith) h, ?_⟩
        linarith [div_mul_cancel₀ (z / 2) h.ne']
      · exact ⟨1, zero_lt_one, by simp [hk, hz]⟩
      · exact ⟨1, zero_lt_one, by linarith⟩

private theorem meet_real (a b c d u v : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ ∃ s : ℝ, 0 < s ∧ Hit a b c d u v t s) ↔
      if a * d - b * c = 0 then u * b - v * a = 0 ∧ (0 < a * c + b * d ∨ 0 < u * a + v * b)
      else 0 < (u * d - v * c) * (a * d - b * c) ∧ 0 < (u * b - v * a) * (a * d - b * c) := by
  split <;> rename_i hd
  · by_cases hu : u * b - v * a = 0
    · obtain ⟨k, z, he, hk, hz, _⟩ := aligned h hd hu
      rw [hk, hz, ← positive_image, and_iff_right hu]
      constructor
      · rintro ⟨t, ht, s, hs, h'⟩
        exact ⟨s, hs, (he _ _).mp h' ▸ ht⟩
      · rintro ⟨s, hs, ht⟩
        exact ⟨_, ht, s, hs, (he _ _).mpr rfl⟩
    · refine iff_of_false ?_ (fun h' => hu h'.1)
      rintro ⟨t, _, s, _, h'⟩
      exact hu (by rw [← (solve h').2, hd, mul_zero])
  · constructor
    · rintro ⟨t, ht, s, hs, h'⟩
      obtain ⟨h₁, h₂⟩ := solve h'
      rw [← h₁, ← h₂, mul_assoc, mul_assoc s]
      exact ⟨mul_pos ht (mul_self_pos.mpr hd), mul_pos hs (mul_self_pos.mpr hd)⟩
    · rintro ⟨ht, hs⟩
      refine ⟨(u * d - v * c) / (a * d - b * c), div_pos_iff.mpr (mul_pos_iff.mp ht),
        (u * b - v * a) / (a * d - b * c), div_pos_iff.mpr (mul_pos_iff.mp hs), ?_⟩
      unfold Hit
      constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hd] <;> ring

private def Same (a b c d u v : ℝ) :=
  (∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ Hit a b c d u v t s) ∧
  (∀ s : ℝ, 0 < s → ∃ t : ℝ, 0 < t ∧ Hit a b c d u v t s)

private theorem same_real (a b c d u v : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Same a b c d u v ↔ (u = 0 ∧ v = 0) ∧ a * d - b * c = 0 ∧ 0 < a * c + b * d := by
  constructor
  · intro hh
    obtain ⟨s, hs, h₁⟩ := hh.1 1 zero_lt_one
    obtain ⟨r, _, h₂⟩ := hh.1 2 (by norm_num)
    have hd : a * d - b * c = 0 := by linarith [(solve h₁).1, (solve h₂).1]
    have hu : u * b - v * a = 0 := by rw [← (solve h₁).2, hd, mul_zero]
    obtain ⟨k, z, he, hk, _, hz⟩ := aligned h hd hu
    have kp : 0 < k := by
      by_contra! hn
      have zp : 1 ≤ z := by
        linarith [(he _ _).mp h₁, mul_nonpos_of_nonneg_of_nonpos hs.le hn]
      obtain ⟨q, hq, h'⟩ := hh.1 (z + 1) (by linarith)
      linarith [(he _ _).mp h', mul_nonpos_of_nonneg_of_nonpos hq.le hn]
    refine ⟨hz.mpr ?_, hd, hk.mpr kp⟩
    rcases lt_trichotomy z 0 with h' | h' | h'
    · obtain ⟨t, ht, h''⟩ := hh.2 (-z / k) (div_pos (by linarith) kp)
      linarith [(he _ _).mp h'', div_mul_cancel₀ (-z) kp.ne']
    · exact h'
    · obtain ⟨q, hq, h''⟩ := hh.1 (z / 2) (by linarith)
      linarith [(he _ _).mp h'', mul_pos hq kp]
  · rintro ⟨h₀, hd, hp⟩
    obtain ⟨k, z, he, hk, _, hz⟩ := aligned (u := u) (v := v) h hd (by simp [h₀])
    have h' := hk.mp hp
    have h'' := hz.mp h₀
    exact ⟨fun t ht => ⟨t / k, div_pos ht h', (he _ _).mpr (by simp [h'', h'.ne'])⟩,
      fun s hs => ⟨s * k, mul_pos hs h', (he _ _).mpr (by simp [h''])⟩⟩

/-- A pair of naturals denoting their signed difference. -/
abbrev Z := ℕ × ℕ

/-- A point or displacement vector. -/
abbrev Vec := Z × Z

/-- Add differences of naturals componentwise. -/
def plus (x y : Z) : Z := (x.1 + y.1, x.2 + y.2)

/-- Subtract by reversing the second pair. -/
def minus (x y : Z) : Z := (x.1 + y.2, x.2 + y.1)

/-- Signed product without a choice of normal form. -/
def times (x y : Z) : Z := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The represented integer is zero. -/
def zero (x : Z) := decide (x.1 = x.2)

/-- The represented integer is strictly positive. -/
def positive (x : Z) := decide (x.2 < x.1)

/-- Vector from `p` to `q`. -/
def diff (p q : Vec) : Vec := (minus q.1 p.1, minus q.2 p.2)

/-- Signed area of the parallelogram with sides `x` and `y`. -/
def det (x y : Vec) := minus (times x.1 y.2) (times x.2 y.1)

/-- Dot product of two encoded vectors. -/
def dot (x y : Vec) := plus (times x.1 y.1) (times x.2 y.2)

/-- Direction is not the zero vector. -/
def proper (ρ : Ray) := !(zero ρ.2.1 && zero ρ.2.2)

/-- Test equality of two ray point sets when the first direction is nonzero. -/
def same (ρ τ : Ray) :=
  let w := diff ρ.1 τ.1
  (zero w.1 && zero w.2) && (zero (det ρ.2 τ.2) && positive (dot ρ.2 τ.2))

/-- Test intersection when the first direction is nonzero. The first branch covers parallel
directions. -/
def meets (ρ τ : Ray) :=
  let w := diff ρ.1 τ.1
  let d := det ρ.2 τ.2
  let j := det w ρ.2
  if zero d then zero j && (positive (dot ρ.2 τ.2) || positive (dot w ρ.2))
  else positive (times (det w τ.2) d) && positive (times j d)

private noncomputable def val (x : Z) : ℝ := toInt x

private theorem val_zero (x : Z) : zero x = true ↔ val x = 0 := by
  simp [zero, val, toInt, sub_eq_zero]

private theorem val_pos (x : Z) : positive x = true ↔ 0 < val x := by
  simp [positive, val, toInt, sub_pos]

private theorem val_plus (x y : Z) : val (plus x y) = val x + val y := by
  simp [val, plus, toInt]
  ring

private theorem val_minus (x y : Z) : val (minus x y) = val x - val y := by
  simp [val, minus, toInt]
  ring

private theorem val_times (x y : Z) : val (times x y) = val x * val y := by
  simp [val, times, toInt]
  ring

private noncomputable def atParam (ρ : Ray) (t : ℝ) : ℝ × ℝ :=
  (val ρ.1.1 + t * val ρ.2.1, val ρ.1.2 + t * val ρ.2.2)

private theorem param_eq (ρ τ : Ray) (t s : ℝ) : atParam ρ t = atParam τ s ↔
    Hit (val ρ.2.1) (val ρ.2.2) (val τ.2.1) (val τ.2.2)
      (val τ.1.1 - val ρ.1.1) (val τ.1.2 - val ρ.1.2) t s := by
  simp only [atParam, Prod.mk.injEq, Hit]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem params (ρ : Ray) (z : ℝ × ℝ) :
    z ∈ rayPoints ρ ↔ ∃ t, 0 < t ∧ z = atParam ρ t := Iff.rfl

private theorem set_eq (ρ τ : Ray) : rayPoints ρ = rayPoints τ ↔
    Same (val ρ.2.1) (val ρ.2.2) (val τ.2.1) (val τ.2.2)
      (val τ.1.1 - val ρ.1.1) (val τ.1.2 - val ρ.1.2) := by
  unfold Same
  simp only [← param_eq]
  constructor
  · intro he
    constructor
    · intro t ht
      rw [← params, ← he]
      exact ⟨t, ht, rfl⟩
    · intro s hs
      have h : atParam τ s ∈ rayPoints ρ := he.symm ▸
        (show atParam τ s ∈ rayPoints τ from ⟨s, hs, rfl⟩)
      obtain ⟨t, ht, h⟩ := (params _ _).mp h
      exact ⟨t, ht, h.symm⟩
  · rintro ⟨h₁, h₂⟩
    ext z
    rw [params, params]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact h₁ t ht
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht, h⟩ := h₂ s hs
      exact ⟨t, ht, h.symm⟩

/-- Correctness of the nonzero direction test, including noncanonical signed encodings. -/
theorem proper_iff (ρ : Ray) : proper ρ = true ↔ toInt ρ.2.1 ≠ 0 ∨ toInt ρ.2.2 ≠ 0 := by
  simp [proper, zero, toInt, sub_eq_zero]

private theorem valid {ρ : Ray} (h : proper ρ = true) : val ρ.2.1 ≠ 0 ∨ val ρ.2.2 ≠ 0 := by
  simpa [val] using (proper_iff ρ).mp h

/-- When the first direction is nonzero, `same` characterizes equality as sets of real points. -/
theorem same_iff {ρ : Ray} (h : proper ρ = true) (τ : Ray) :
    same ρ τ = true ↔ rayPoints ρ = rayPoints τ := by
  rw [set_eq, same_real _ _ _ _ _ _ (valid h)]
  simp only [same, Bool.and_eq_true, val_zero, val_pos, diff, det, dot, val_minus, val_plus,
    val_times]

/-- When the first direction is nonzero, `meets` tests intersection with the exact strict
parameter inequalities used by `rayPoints`. -/
theorem meets_iff {ρ : Ray} (h : proper ρ = true) (τ : Ray) :
    meets ρ τ = true ↔ (rayPoints ρ ∩ rayPoints τ).Nonempty := by
  have h' := meet_real _ _ (val τ.2.1) (val τ.2.2) (val τ.1.1 - val ρ.1.1)
    (val τ.1.2 - val ρ.1.2) (valid h)
  simp only [← param_eq] at h'
  have he : (rayPoints ρ ∩ rayPoints τ).Nonempty ↔
      ∃ t : ℝ, 0 < t ∧ ∃ s : ℝ, 0 < s ∧ atParam ρ t = atParam τ s := by
    constructor
    · rintro ⟨z, h₁, h₂⟩
      obtain ⟨t, ht, rfl⟩ := (params _ _).mp h₁
      exact ⟨t, ht, (params _ _).mp h₂⟩
    · rintro ⟨t, ht, hs⟩
      exact ⟨atParam ρ t, ⟨t, ht, rfl⟩, (params _ _).mpr hs⟩
  rw [he, h']
  simp only [meets, val_zero, diff, det, dot, val_minus, val_times]
  split <;> simp only [Bool.and_eq_true, Bool.or_eq_true, val_zero, val_pos, val_plus,
    val_minus, val_times]

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Test
