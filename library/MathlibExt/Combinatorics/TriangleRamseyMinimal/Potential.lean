/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous estimates by finite weighted choice

Each test charges an exponential of its excess over a moving threshold. A one-sided
jump bound and two moments control an upper test. A lower test for the number of
hits needs only a lower bound on the weight of a hit. Both estimates bound the
weighted mean of the next charge, so the same choice works for their sum.

`Weights.guarded` handles tests which may be switched off. For example, a test of
a cut may be needed only while a predicate on its two blocks holds. All such tests
can participate in `iterate_choice` from the beginning, including those whose
charges eventually vanish.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

/-- Nonnegative weights of total mass one on a finite type of moves. -/
structure Weights (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

variable {Ω : Type*} [Fintype Ω] {ι : Type*}

/-- Exponential charge for a score `x` with slope `θ` and threshold `b`. -/
def charge (θ b x : ℝ) : ℝ := Real.exp (θ * (x - b))

/-- At positive slope, charge below one gives a strict upper bound. -/
theorem lt_of_charge_lt_one {θ b x : ℝ} (hθ : 0 < θ) (h : charge θ b x < 1) : x < b := by
  exact sub_neg.mp (neg_of_mul_neg_right (Real.exp_lt_one_iff.mp h) hθ.le)

namespace Weights

variable (w : Weights Ω)

/-- Weighted mean over all moves at a single step. -/
def mean (f : Ω → ℝ) : ℝ := ∑ a, w.mass a * f a

theorem mean_mono {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) : w.mean f ≤ w.mean g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (w.nonneg a)

@[simp] theorem mean_const (c : ℝ) : w.mean (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, w.total, one_mul]

theorem mean_add (f g : Ω → ℝ) :
    w.mean (fun a ↦ f a + g a) = w.mean f + w.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) :
    w.mean (fun a ↦ f a - g a) = w.mean f - w.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul (c : ℝ) (f : Ω → ℝ) :
    w.mean (fun a ↦ c * f a) = c * w.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm c]

theorem mean_div (f : Ω → ℝ) (c : ℝ) :
    w.mean (fun a ↦ f a / c) = w.mean f / c := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem mean_sum (s : Finset ι) (f : ι → Ω → ℝ) :
    w.mean (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, w.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- Restrict `Finset.exists_le_of_sum_le` to moves of nonzero mass. If a weighted
mean is at most `b`, some move of positive mass gives a value at most `b`. -/
theorem exists_le {f : Ω → ℝ} {b : ℝ} (h : w.mean f ≤ b) :
    ∃ a, 0 < w.mass a ∧ f a ≤ b := by
  let s := Finset.univ.filter fun a ↦ w.mass a ≠ 0
  have hs : ∑ a ∈ s, w.mass a = 1 := (Finset.sum_filter_ne_zero _).trans w.total
  have hl : ∑ a ∈ s, w.mass a * f a ≤ ∑ a ∈ s, w.mass a * b := by
    rw [← Finset.sum_mul, hs, one_mul]
    exact (Finset.sum_filter_of_ne fun a _ ha ↦ left_ne_zero_of_mul ha).le.trans h
  obtain ⟨a, ha, he⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)) hl
  have hp := (w.nonneg a).lt_of_ne (Finset.mem_filter.mp ha).2.symm
  exact ⟨a, hp, le_of_mul_le_mul_left he hp⟩

/-- Given finitely many tests, each with next mean charge at most its present
charge, one move of positive mass does not increase the sum of all charges. -/
theorem simultaneous (s : Finset ι) (now : ι → ℝ) (after : ι → Ω → ℝ)
    (h : ∀ i ∈ s, w.mean (after i) ≤ now i) :
    ∃ a, 0 < w.mass a ∧ ∑ i ∈ s, after i a ≤ ∑ i ∈ s, now i := by
  apply w.exists_le
  rw [mean_sum]
  exact Finset.sum_le_sum h

-- Real.abs_exp_sub_one_sub_id_le handles the central interval. Large negative
-- jumps need no truncation.
private theorem quadratic {x : ℝ} (h : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  by_cases hl : x < -1
  · nlinarith [Real.exp_le_one_iff.mpr (show x ≤ 0 by linarith)]
  have hq := Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨le_of_not_gt hl, h⟩)
  linarith [(le_abs_self _).trans hq]

/-- For nonnegative `θ`, if `θ * D` is at most one on every move, and the first
and second moments of `D` are at most `u` and `v`, the exponential mean is at most
`exp (θ * u + θ ^ 2 * v)`. -/
theorem mean_exp_le (D : Ω → ℝ) {θ u v : ℝ} (hθ : 0 ≤ θ)
    (hj : ∀ a, θ * D a ≤ 1) (hu : w.mean D ≤ u) (hv : w.mean (fun a ↦ D a ^ 2) ≤ v) :
    w.mean (fun a ↦ Real.exp (θ * D a)) ≤ Real.exp (θ * u + θ ^ 2 * v) := by
  calc
    _ ≤ w.mean (fun a ↦ 1 + θ * D a + θ ^ 2 * D a ^ 2) := by
      apply w.mean_mono
      intro a
      rw [← mul_pow]
      exact quadratic (hj a)
    _ = 1 + θ * w.mean D + θ ^ 2 * w.mean (fun a ↦ D a ^ 2) := by
      rw [mean_add, mean_add, mean_const, mean_mul, mean_mul]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hu hθ, mul_le_mul_of_nonneg_left hv (sq_nonneg θ),
        Real.add_one_le_exp (θ * u + θ ^ 2 * v)]

/-- A charge with nonnegative slope has nonincreasing mean if its score increment
is bounded above by `D`, the scaled jump is at most one, the first two moments of
`D` are bounded by `u` and `v`, and the threshold rises by at least `u + θ * v`. -/
theorem upper (D : Ω → ℝ) {θ u v b b' x : ℝ} {y : Ω → ℝ} (hθ : 0 ≤ θ)
    (hj : ∀ a, θ * D a ≤ 1) (hu : w.mean D ≤ u) (hv : w.mean (fun a ↦ D a ^ 2) ≤ v)
    (hb : b + (u + θ * v) ≤ b') (hy : ∀ a, y a - x ≤ D a) :
    w.mean (fun a ↦ charge θ b' (y a)) ≤ charge θ b x := by
  calc
    _ ≤ w.mean (fun a ↦ Real.exp (θ * (x - b) - (θ * u + θ ^ 2 * v)) *
          Real.exp (θ * D a)) := by
      apply w.mean_mono
      intro a
      rw [charge, ← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hb hθ, mul_le_mul_of_nonneg_left (hy a) hθ]
    _ ≤ _ := by
      rw [mean_mul]
      refine (mul_le_mul_of_nonneg_left (w.mean_exp_le D hθ hj hu hv)
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, sub_add_cancel, charge]

/-- An upper test may be disabled permanently. The bound on the actual increment
is needed only for moves on which the test stays active. As in `Weights.upper`,
the slope is nonnegative, the scaled comparison increment is at most one, its
first two moments are bounded by `u` and `v`, and the threshold rises by at least
`u + θ * v`. If activity after the move implies activity before it, the mean charge
does not increase, counting an inactive test as zero. -/
theorem guarded (D : Ω → ℝ) {θ u v b b' x : ℝ} {y : Ω → ℝ} (hθ : 0 ≤ θ)
    (hj : ∀ a, θ * D a ≤ 1) (hu : w.mean D ≤ u) (hv : w.mean (fun a ↦ D a ^ 2) ≤ v)
    (hb : b + (u + θ * v) ≤ b') {P : Prop} [Decidable P] {Q : Ω → Prop} [DecidablePred Q]
    (hq : ∀ a, Q a → P) (hy : ∀ a, Q a → y a - x ≤ D a) :
    w.mean (fun a ↦ if Q a then charge θ b' (y a) else 0) ≤
      if P then charge θ b x else 0 := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte]
    refine le_trans ?_ (w.upper D (y := fun a ↦ x + D a) hθ hj hu hv hb
      (fun a ↦ by simp))
    apply w.mean_mono
    intro a
    split
    next ha =>
      rw [charge, charge, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (by linarith [hy a ha]) hθ
    next => exact (Real.exp_pos _).le
  · have hn (a : Ω) : ¬ Q a := mt (hq a) hp
    simp [hp, hn]

/-- A hit adds one to the count. If its total weight is at least twice the
threshold increment `a`, the mean charge of the negative count, at slope one
and threshold `-(b + a)`, is at most the old charge at threshold `-b`. -/
theorem fresh (H : Ω → ℝ) (a b x : ℝ) (hH : ∀ i, H i = 0 ∨ H i = 1)
    (hw : 2 * a ≤ w.mean H) :
    w.mean (fun i ↦ charge 1 (-(b + a)) (-(x + H i))) ≤ charge 1 (-b) (-x) := by
  have hn : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  have he : w.mean (fun i ↦ Real.exp (-H i)) ≤ Real.exp (-a) := by
    calc
      _ ≤ w.mean (fun i ↦ 1 - (1 / 2) * H i) := by
        apply w.mean_mono
        intro i
        rcases hH i with h | h
        · simp [h]
        · rw [h]
          linarith
      _ ≤ _ := by
        rw [mean_sub, mean_const, mean_mul]
        linarith [Real.add_one_le_exp (-a)]
  calc
    _ = w.mean (fun i ↦ Real.exp (-x + b + a) * Real.exp (-H i)) := by
      congr 1
      funext i
      rw [charge, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      rw [mean_mul]
      refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, charge]
      congr 1
      ring

end Weights

/-- Suppose the start is admissible and its total charge is below one.
At every time before `T`, for
each admissible state of charge below one, let there be a system of weights and
successors. Suppose every positive-mass successor is admissible and each test
has next mean charge at most its present charge. At time `T` there is then an
admissible state of total charge below one. -/
theorem iterate_choice {S : Type*} (Ω : Type*) [Fintype Ω] (T : ℕ) (s : Finset ι)
    (ok : ℕ → S → Prop) (cost : ℕ → S → ι → ℝ) (start : S) (h0 : ok 0 start)
    (hc : ∑ j ∈ s, cost 0 start j < 1)
    (step : ∀ i < T, ∀ x, ok i x → ∑ j ∈ s, cost i x j < 1 →
      ∃ (w : Weights Ω) (next : Ω → S), (∀ a, 0 < w.mass a → ok (i + 1) (next a)) ∧
        ∀ j ∈ s, w.mean (fun a ↦ cost (i + 1) (next a) j) ≤ cost i x j) :
    ∃ x, ok T x ∧ ∑ j ∈ s, cost T x j < 1 := by
  suffices ∀ t ≤ T, ∃ x, ok t x ∧ ∑ j ∈ s, cost t x j < 1 from this T le_rfl
  intro t
  induction t with
  | zero => exact fun _ ↦ ⟨start, h0, hc⟩
  | succ t ih =>
    intro ht
    obtain ⟨x, hx, h⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨w, f, hf, hw⟩ := step t ht x hx h
    obtain ⟨a, ha, he⟩ := w.simultaneous s (cost t x)
      (fun j a ↦ cost (t + 1) (f a) j) hw
    exact ⟨f a, hf a ha, he.trans_lt h⟩

/-- At the end of a run, a nonnegative target and a fresh-hit charge below one
force a positive hit count. -/
theorem hit_pos {b x : ℝ} (hb : 0 ≤ b) (h : charge 1 (-b) (-x) < 1) : 0 < x :=
  hb.trans_lt (neg_lt_neg_iff.mp (lt_of_charge_lt_one zero_lt_one h))

end MathlibExt.Combinatorics.TriangleRamseyMinimal
