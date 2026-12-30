/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Distortion
import Mathlib.Tactic.LinearCombination

/-!
# Two families of itineraries

The forcings of the half line problems used on the two sides of a tangency. To the right the
offsets alternate between a fixed one and one of a hundred digits, whose hulls tile an interval up
to gaps which are small compared with the Jacobian; to the left they take two values. This file
gives the estimates on the position of the solutions at the digits.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- The multiplier `mult ^ 2 - 2 * jac` of the two-step recurrence `two_step`. -/
def multSq : ℝ := mult ^ 2 - 2 * jac

/-- The offset of the affine branch between two digits. -/
def offsetO : ℝ := 3 * mult

/-- The position of the digit `j` for the two-step recurrence `two_step`. The positions of the
digits `0, …, 99` are equally spaced between `-(multSq - 1 - jac ^ 2)` and
`multSq - 1 - jac ^ 2`. -/
def digit (j : ℕ) : ℝ := (2 * j - 99) * (multSq - 1 - jac ^ 2) / 99

/-- The offset of the affine branch of the digit `j`. -/
def offsetA (j : ℕ) : ℝ := (digit j - (1 + jac) * offsetO) / mult

/-- The offsets of the affine branches of the two letters used before a tangency. -/
def offsetB (e : Bool) : ℝ := if e then 49 / 10 * mult - 99 / 20 else 43 / 10 * mult - 99 / 20

/-- The forcing after a tangency given by a sequence `ω` of digits: `offsetO` at the even sites and
the offset of the digit `ω i` at the site `2 * i + 1`. -/
def rightForcing (ω : ℕ → ℕ) (n : ℕ) : ℝ := if n % 2 = 0 then offsetO else offsetA (ω (n / 2))

/-- The forcing before a tangency given by a sequence `χ` of letters. -/
def leftForcing (χ : ℕ → Bool) (n : ℕ) : ℝ := offsetB (χ n)

/-- The multiplier `multSq` lies between `100 + 2 / 10 ^ 18` and `100 + 21 / 10 ^ 19`. -/
theorem multSq_bounds : 100 + 2 / 10 ^ 18 ≤ multSq ∧ multSq ≤ 100 + 21 / 10 ^ 19 := by
  constructor <;> norm_num [multSq, mult, jac]

/-- The multiplier `multSq` is positive. -/
theorem multSq_pos : 0 < multSq := by linarith [multSq_bounds.1]

/-- The positions of the digits `j ≤ 99` are at most `multSq - 1 - jac ^ 2` in absolute value. -/
theorem abs_digit_le {j : ℕ} (hj : j ≤ 99) : |digit j| ≤ multSq - 1 - jac ^ 2 := by
  have h1 : (j : ℝ) ≤ 99 := by exact_mod_cast hj
  have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h3 : 0 ≤ multSq - 1 - jac ^ 2 := by
    have := multSq_bounds.1
    norm_num [jac] at *
    linarith
  rw [digit, abs_le, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  constructor <;> nlinarith

private theorem digit_zero : digit 0 = -(multSq - 1 - jac ^ 2) := by
  rw [digit]; push_cast; ring

private theorem digit_last : digit 99 = multSq - 1 - jac ^ 2 := by
  rw [digit]; push_cast; ring

private theorem digit_mono {j k : ℕ} (h : j ≤ k) : digit j ≤ digit k := by
  have h1 : (j : ℝ) ≤ k := by exact_mod_cast h
  have h3 : 0 ≤ multSq - 1 - jac ^ 2 := by
    have := multSq_bounds.1
    norm_num [jac] at *
    linarith
  rw [digit, digit]
  gcongr

private theorem offsetA_mono {j k : ℕ} (h : j ≤ k) : offsetA j ≤ offsetA k := by
  have := mult_pos
  rw [offsetA, offsetA]
  gcongr
  exact digit_mono h

private theorem offsetB_mono {e e' : Bool} (h : e ≤ e') : offsetB e ≤ offsetB e' := by
  have := mult_pos
  cases e <;> cases e'
  · exact le_rfl
  · simp only [offsetB]; norm_num; linarith
  · exact absurd h (by decide)
  · exact le_rfl

private theorem abs_offsetO_le : |offsetO| ≤ 50 := by
  rw [offsetO, abs_of_pos (by linarith [mult_pos])]
  linarith [mult_le]

private theorem abs_offsetA_le {j : ℕ} (hj : j ≤ 99) : |offsetA j| ≤ 50 := by
  have h1 := abs_le.mp (abs_digit_le hj)
  have h2 := mult_pos
  have h3 := ten_le_mult
  have h4 := mult_le
  have h5 := multSq_bounds.2
  have h6 : (1 + jac) * offsetO ≤ 40 := by
    rw [offsetO]; norm_num [jac, mult]
  have h7 : 0 ≤ (1 + jac) * offsetO := by
    have := jac_pos
    rw [offsetO]; positivity
  have h8 : 0 ≤ jac ^ 2 := sq_nonneg _
  rw [offsetA, abs_le, le_div_iff₀ h2, div_le_iff₀ h2]
  constructor <;> linarith

/-- The offsets of the two letters are at most `50` in absolute value. -/
theorem abs_offsetB_le (e : Bool) : |offsetB e| ≤ 50 := by
  cases e <;> norm_num [offsetB, mult]

/-- The forcing after a tangency given by digits `ω i ≤ 99` is at most `50` in absolute value. -/
theorem abs_rightForcing_le {ω : ℕ → ℕ} (hω : ∀ i, ω i ≤ 99) (n : ℕ) :
    |rightForcing ω n| ≤ 50 := by
  rw [rightForcing]
  split_ifs
  · exact abs_offsetO_le
  · exact abs_offsetA_le (hω _)

/-- The forcing before a tangency is at most `50` in absolute value. -/
theorem abs_leftForcing_le (χ : ℕ → Bool) (n : ℕ) : |leftForcing χ n| ≤ 50 := abs_offsetB_le _

/-- The forcing after a tangency is monotone in the digits. -/
theorem rightForcing_mono {ω ω' : ℕ → ℕ} (h : ∀ i, ω i ≤ ω' i) (n : ℕ) :
    rightForcing ω n ≤ rightForcing ω' n := by
  rw [rightForcing, rightForcing]
  split_ifs
  · exact le_rfl
  · exact offsetA_mono (h _)

/-- The forcing before a tangency is monotone in the letters, for the order `false ≤ true`. -/
theorem leftForcing_mono {χ χ' : ℕ → Bool} (h : ∀ i, χ i ≤ χ' i) (n : ℕ) :
    leftForcing χ n ≤ leftForcing χ' n := offsetB_mono (h n)

/-- The forcing after a tangency at an even site is `offsetO`. -/
theorem rightForcing_even (ω : ℕ → ℕ) (i : ℕ) : rightForcing ω (2 * i) = offsetO := by
  simp [rightForcing]

/-- The forcing after a tangency at the site `2 * i + 1` is the offset of the digit `ω i`. -/
theorem rightForcing_odd (ω : ℕ → ℕ) (i : ℕ) : rightForcing ω (2 * i + 1) = offsetA (ω i) := by
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [rightForcing, h2]

/-- The two-step recurrence at a digit. Let `E` be a perturbation with derivative `E'`. If
`u₀, …, u₄` satisfy the three consecutive equations of the recurrence with coefficients `1`, `jac`
and the offsets `offsetO`, `offsetA j`, `offsetO`, then `multSq * u₂` is equal to
`u₄ + jac ^ 2 * u₀ + digit j` up to `13 * tiny`. -/
theorem two_step {E E' : ℝ → ℝ} (hE : IsPerturbation E E') {u₀ u₁ u₂ u₃ u₄ : ℝ} {j : ℕ}
    (h1 : mult * u₁ + E u₁ = 1 * u₂ + jac * u₀ + offsetO)
    (h2 : mult * u₂ + E u₂ = 1 * u₃ + jac * u₁ + offsetA j)
    (h3 : mult * u₃ + E u₃ = 1 * u₄ + jac * u₂ + offsetO) :
    |multSq * u₂ - (u₄ + jac ^ 2 * u₀ + digit j)| ≤ 13 * tiny := by
  have h4 : mult * offsetA j = digit j - (1 + jac) * offsetO := by
    rw [offsetA, mul_div_cancel₀ _ mult_pos.ne']
  have e1 : multSq * u₂ - (u₄ + jac ^ 2 * u₀ + digit j) =
      -(mult * E u₂ + E u₃ + jac * E u₁) := by
    rw [multSq]
    linear_combination mult * h2 + h3 + jac * h1 + h4
  have h5 := hE.bound u₁
  have h6 := hE.bound u₂
  have h7 := hE.bound u₃
  have h8 := mult_le
  have h9 := mult_pos
  have h10 := jac_pos
  have h11 := tiny_pos
  rw [e1, abs_neg]
  calc _ ≤ |mult * E u₂| + |E u₃| + |jac * E u₁| := abs_add_three _ _ _
    _ = mult * |E u₂| + |E u₃| + jac * |E u₁| := by
        rw [abs_mul, abs_mul, abs_of_pos h9, abs_of_pos h10]
    _ ≤ 11 * tiny + tiny + 1 * tiny := by
        have : jac ≤ 1 := by norm_num [jac]
        gcongr
    _ = _ := by ring

private theorem scalar_bound {q J y y₄ y₀ W r t : ℝ} (hq : 100 ≤ q) (hJ : J = 1 / 10 ^ 24)
    (h1 : q * y - (y₄ + J * y₀ + W) ≤ 13 * t) (h2 : y₄ ≤ 1 + J + 10 * r) (h3 : y₀ ≤ 10)
    (h4 : W ≤ q - 1 - J) (ht : t ≤ 1 / 10 ^ 30) (hr : 0 ≤ r) : y ≤ 1 + J + 10 * r / 50 := by
  by_contra hcon
  push Not at hcon
  have h5 : q * (1 + J + 10 * r / 50) < q * y := by
    have : 0 < q := by linarith
    gcongr
  have h6 : 100 * r ≤ q * r := by gcongr
  subst hJ
  linarith

private theorem scalar_tail {q J y y₄ y₀ r t : ℝ} (hq : 100 ≤ q) (hJ : J = 1 / 10 ^ 24)
    (h1 : q * y - (y₄ + J * y₀ + -(q - 1 - J)) ≤ 13 * t) (h2 : y₄ ≤ -1 + 2 * J + 20 * r)
    (h3 : y₀ ≤ 10) (ht : t ≤ 1 / 10 ^ 30) (hr : 0 ≤ r) : y ≤ -1 + 2 * J + 20 * r / 50 := by
  by_contra hcon
  push Not at hcon
  have h5 : q * (-1 + 2 * J + 20 * r / 50) < q * y := by
    have : 0 < q := by linarith
    gcongr
  have h6 : 100 * r ≤ q * r := by gcongr
  subst hJ
  linarith

/-- The square of the Jacobian `jac` is `1 / 10 ^ 24`. -/
theorem jac_sq : jac ^ 2 = 1 / 10 ^ 24 := by norm_num [jac]

namespace IsHalfSolution

variable {E E' : ℝ → ℝ} {x : ℝ} {ω : ℕ → ℕ} {u : ℕ → ℝ}

/-- Let `E` be a perturbation with derivative `E'`. A solution of the half line problem with
coefficients `1`, `jac`, perturbation `E` and forcing `rightForcing ω` satisfies the two-step
recurrence at the site `2 * i + 2` of the digit `ω i`, up to `13 * tiny`. -/
theorem digit_step (hE : IsPerturbation E E')
    (hu : IsHalfSolution 1 jac E x (rightForcing ω) u) (i : ℕ) :
    |multSq * u (2 * i + 2) - (u (2 * i + 4) + jac ^ 2 * u (2 * i) + digit (ω i))| ≤
      13 * tiny := by
  have h1 := hu.eq (2 * i)
  have h2 := hu.eq (2 * i + 1)
  have h3 := hu.eq (2 * i + 2)
  rw [rightForcing_even] at h1
  rw [rightForcing_odd] at h2
  rw [show 2 * i + 2 = 2 * (i + 1) by ring, rightForcing_even] at h3
  exact two_step hE h1 h2 h3

/-- Let `E` be a perturbation with derivative `E'` and let `ω i ≤ 99` for all `i`. A solution of the
half line problem with coefficients `1`, `jac`, perturbation `E` and forcing `rightForcing ω` is at
most `1 + jac ^ 2` in absolute value at the sites `2 * i + 2` of the digits. -/
theorem abs_digit_le (hE : IsPerturbation E E') (hω : ∀ i, ω i ≤ 99)
    (hu : IsHalfSolution 1 jac E x (rightForcing ω) u) (i : ℕ) :
    |u (2 * i + 2)| ≤ 1 + jac ^ 2 := by
  have key : ∀ k : ℕ, ∀ i, |u (2 * i + 2)| ≤ 1 + jac ^ 2 + 10 * (1 / 50 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i
      have := hu.bound (2 * i + 2)
      have := sq_nonneg jac
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      intro i
      have h1 := abs_le.mp (digit_step hE hu i)
      have h2 := abs_le.mp (ih (i + 1))
      have h3 := abs_le.mp (hu.bound (2 * i))
      have h4 := abs_le.mp (HenonWanderingDomain.abs_digit_le (hω i))
      have h5 : 100 ≤ multSq := by linarith [multSq_bounds.1]
      have h6 : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ k := by positivity
      have h7 : (10 * (1 / 50 : ℝ) ^ (k + 1)) = (10 * (1 / 50 : ℝ) ^ k) / 50 := by ring
      rw [show 2 * (i + 1) + 2 = 2 * i + 4 by ring] at h2
      rw [h7, abs_le]
      constructor
      · have := scalar_bound (y := -u (2 * i + 2)) (y₄ := -u (2 * i + 4)) (y₀ := -u (2 * i))
          (W := -digit (ω i)) h5 jac_sq (by linarith) (by linarith) (by linarith) (by linarith)
          tiny_le h6
        linarith
      · exact scalar_bound h5 jac_sq h1.2 h2.2 h3.2 h4.2 tiny_le h6
  exact le_of_forall_le_add_geom (by norm_num) (by norm_num) fun k => key k i

/-- Let `E` be a perturbation with derivative `E'` and let `u` be a solution of the half line
problem with coefficients `1`, `jac`, perturbation `E` and forcing `rightForcing ω`. If the digits
`ω i` with `i ≥ l` are all `0`, then `u` is at most `-1 + 2 * jac ^ 2` at the sites of these
digits. -/
theorem digit_tail_zero (hE : IsPerturbation E E')
    (hu : IsHalfSolution 1 jac E x (rightForcing ω) u) {l : ℕ} (hl : ∀ i, l ≤ i → ω i = 0)
    {i : ℕ} (hi : l ≤ i) : u (2 * i + 2) ≤ -1 + 2 * jac ^ 2 := by
  have key : ∀ k : ℕ, ∀ i, l ≤ i → u (2 * i + 2) ≤ -1 + 2 * jac ^ 2 + 20 * (1 / 50 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i _
      have := (abs_le.mp (hu.bound (2 * i + 2))).2
      have := sq_nonneg jac
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      intro i hi
      have h1 := abs_le.mp (digit_step hE hu i)
      have h2 := ih (i + 1) (by omega)
      have h3 := abs_le.mp (hu.bound (2 * i))
      have h4 := digit_zero
      rw [hl i hi, h4] at h1
      have h5 : 100 ≤ multSq := by linarith [multSq_bounds.1]
      have h6 : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ k := by positivity
      have h7 : (20 * (1 / 50 : ℝ) ^ (k + 1)) = (20 * (1 / 50 : ℝ) ^ k) / 50 := by ring
      rw [show 2 * (i + 1) + 2 = 2 * i + 4 by ring] at h2
      rw [h7]
      exact scalar_tail h5 jac_sq h1.2 h2 h3.2 tiny_le h6
  exact le_of_forall_le_add_geom (by norm_num) (by norm_num) fun k => key k i hi

/-- Let `E` be a perturbation with derivative `E'` and let `u` be a solution of the half line
problem with coefficients `1`, `jac`, perturbation `E` and forcing `rightForcing ω`. If the digits
`ω i` with `i ≥ l` are all `99`, then `u` is at least `1 - 2 * jac ^ 2` at the sites of these
digits. -/
theorem digit_tail_last (hE : IsPerturbation E E')
    (hu : IsHalfSolution 1 jac E x (rightForcing ω) u) {l : ℕ} (hl : ∀ i, l ≤ i → ω i = 99)
    {i : ℕ} (hi : l ≤ i) : 1 - 2 * jac ^ 2 ≤ u (2 * i + 2) := by
  have key : ∀ k : ℕ, ∀ i, l ≤ i → -u (2 * i + 2) ≤ -1 + 2 * jac ^ 2 + 20 * (1 / 50 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i _
      have := (abs_le.mp (hu.bound (2 * i + 2))).1
      have := sq_nonneg jac
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      intro i hi
      have h1 := abs_le.mp (digit_step hE hu i)
      have h2 := ih (i + 1) (by omega)
      have h3 := abs_le.mp (hu.bound (2 * i))
      have h4 := digit_last
      rw [hl i hi, h4] at h1
      have h5 : 100 ≤ multSq := by linarith [multSq_bounds.1]
      have h6 : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ k := by positivity
      have h7 : (20 * (1 / 50 : ℝ) ^ (k + 1)) = (20 * (1 / 50 : ℝ) ^ k) / 50 := by ring
      rw [show 2 * (i + 1) + 2 = 2 * i + 4 by ring] at h2
      rw [h7]
      exact scalar_tail (y₄ := -u (2 * i + 4)) (y₀ := -u (2 * i)) h5 jac_sq (by linarith) h2
        (by linarith) tiny_le h6
  have := le_of_forall_le_add_geom (by norm_num) (by norm_num) fun k => key k i hi
  linarith

end IsHalfSolution

end MathlibExt.Dynamics.HenonWanderingDomain
