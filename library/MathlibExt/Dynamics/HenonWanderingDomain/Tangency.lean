/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Words
import Mathlib.Tactic.LinearCombination

/-!
# Robust tangencies

For every critical value in an interval there are arbitrarily long itineraries before and after the
critical time whose hulls are linked (`Linked.exists_long`): for the smallest continuation of the
two itineraries the defect of the recurrence at the critical time is nonnegative for every
position between `5` and `13 / 2`, and for the largest continuation it is nonpositive for some
position in this interval.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- A solution of the half line problem with coefficients `A`, `B`, perturbation `E`, boundary value
`x` and forcing `β`, bounded by `10` and chosen once and for all; an unspecified sequence if there
is none. -/
def halfSol (A B : ℝ) (E : ℝ → ℝ) (x : ℝ) (β : ℕ → ℝ) : ℕ → ℝ :=
  Classical.epsilon (IsHalfSolution A B E x β)

/-- If `A`, `B` satisfy `IsCoeff`, `E` is a perturbation with derivative `E'`, `|x| ≤ 10` and
`|β n| ≤ 50` for all `n`, then `halfSol A B E x β` solves its half line problem. -/
theorem halfSol_spec {A B : ℝ} (hAB : IsCoeff A B) {E E' : ℝ → ℝ} (hE : IsPerturbation E E')
    {x : ℝ} (hx : |x| ≤ 10) {β : ℕ → ℝ} (hβ : ∀ n, |β n| ≤ 50) :
    IsHalfSolution A B E x β (halfSol A B E x β) :=
  Classical.epsilon_spec (exists_isHalfSolution hAB hE hx hβ)

/-- The first `l` terms of the sequence `ω`, continued by the constant `d`. -/
def cut {α : Type*} (l : ℕ) (ω : ℕ → α) (d : α) (i : ℕ) : α := if i < l then ω i else d

/-- The first `l` terms of `cut l ω d` are those of `ω`. -/
theorem cut_of_lt {α : Type*} {l i : ℕ} (h : i < l) (ω : ℕ → α) (d : α) : cut l ω d i = ω i :=
  ite_eq_left h

private theorem cut_of_le {α : Type*} {l i : ℕ} (h : l ≤ i) (ω : ℕ → α) (d : α) : cut l ω d i = d :=
  ite_eq_right (by omega)

/-- If `d` and all terms of `ω` are at most `99`, so are all terms of `cut l ω d`. -/
theorem cut_le {ω : ℕ → ℕ} (hω : ∀ i, ω i ≤ 99) {d : ℕ} (hd : d ≤ 99) (l i : ℕ) :
    cut l ω d i ≤ 99 := by
  rw [cut]
  split_ifs
  · exact hω i
  · exact hd

private theorem cut_update_succ {α : Type*} (l : ℕ) (ω : ℕ → α) (d : α) :
    cut (l + 1) (Function.update ω l d) d = cut l ω d := by
  funext i
  rcases lt_trichotomy i l with h | rfl | h
  · rw [cut_of_lt (by omega), cut_of_lt h, Function.update_of_ne h.ne]
  · rw [cut_of_lt (by omega), cut_of_le le_rfl, Function.update_self]
  · rw [cut_of_le (by omega), cut_of_le h.le]

/-- The position after the critical time, for the position `x` at the critical time and the digits
`ω`: the value at the site `1` of the chosen solution of the half line problem to the right. -/
def rightVal (E : ℝ → ℝ) (x : ℝ) (ω : ℕ → ℕ) : ℝ := halfSol 1 jac E x (rightForcing ω) 1

/-- The position before the critical time, for the position `x` at the critical time and the letters
`χ`: the value at the site `1` of the chosen solution of the half line problem to the left. -/
def leftVal (E : ℝ → ℝ) (x : ℝ) (χ : ℕ → Bool) : ℝ := halfSol jac 1 E x (leftForcing χ) 1

/-- The uncertainty of the position after the critical time left by the first `l` digits of `ω`: the
difference of its values for the continuations by the digits `99` and `0`. -/
def rightHull (E : ℝ → ℝ) (x : ℝ) (ω : ℕ → ℕ) (l : ℕ) : ℝ :=
  rightVal E x (cut l ω 99) - rightVal E x (cut l ω 0)

/-- The uncertainty left by the first `h` letters of `χ`: `jac` times the difference of the
positions before the critical time for the continuations by `true` and `false`. -/
def leftHull (E : ℝ → ℝ) (x : ℝ) (χ : ℕ → Bool) (h : ℕ) : ℝ :=
  jac * (leftVal E x (cut h χ true) - leftVal E x (cut h χ false))

section Estimates

variable {E E' : ℝ → ℝ} {x x' : ℝ} {ω ω' : ℕ → ℕ} {χ χ' : ℕ → Bool}

/-- If `E` is a perturbation with derivative `E'`, `|x| ≤ 10` and `ω i ≤ 99` for all `i`, the chosen
solution to the right with forcing `rightForcing ω` solves its half line problem. -/
theorem right_spec (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99) :
    IsHalfSolution 1 jac E x (rightForcing ω) (halfSol 1 jac E x (rightForcing ω)) :=
  halfSol_spec isCoeff_right hE hx (abs_rightForcing_le hω)

/-- If `E` is a perturbation with derivative `E'` and `|x| ≤ 10`, the chosen solution to the left
with forcing `leftForcing χ` solves its half line problem. -/
theorem left_spec (hE : IsPerturbation E E') (hx : |x| ≤ 10) (χ : ℕ → Bool) :
    IsHalfSolution jac 1 E x (leftForcing χ) (halfSol jac 1 E x (leftForcing χ)) :=
  halfSol_spec isCoeff_left hE hx (abs_leftForcing_le χ)

/-- If the first `l` digits of `ω` and `ω'` agree, the forcings which they give after a tangency
agree at the sites `n < 2 * l + 1`. -/
theorem rightForcing_congr {l n : ℕ} (h : ∀ i < l, ω i = ω' i) (hn : n < 2 * l + 1) :
    rightForcing ω n = rightForcing ω' n := by
  rw [rightForcing, rightForcing]
  split_ifs with h1
  · rfl
  · rw [h (n / 2) (by omega)]

/-- If the first `l` letters of `χ` and `χ'` agree, the forcings which they give before a tangency
agree at the sites `n < l`. -/
theorem leftForcing_congr {l n : ℕ} (h : ∀ i < l, χ i = χ' i) (hn : n < l) :
    leftForcing χ n = leftForcing χ' n := by
  rw [leftForcing, leftForcing, h n hn]

private theorem rightVal_mono (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99)
    (hω' : ∀ i, ω' i ≤ 99) (h : ∀ i, ω i ≤ ω' i) : rightVal E x ω ≤ rightVal E x ω' :=
  (right_spec hE hx hω).le_of_le isCoeff_right hE (right_spec hE hx hω') le_rfl
    (rightForcing_mono h) 1

private theorem leftVal_mono (hE : IsPerturbation E E') (hx : |x| ≤ 10) (h : ∀ i, χ i ≤ χ' i) :
    leftVal E x χ ≤ leftVal E x χ' :=
  (left_spec hE hx χ).le_of_le isCoeff_left hE (left_spec hE hx χ') le_rfl
    (leftForcing_mono h) 1

-- The sites of the last common digit: the full hull.
private theorem site_hull (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99) (l : ℕ) :
    19 / 10 ≤ halfSol 1 jac E x (rightForcing (cut l ω 99)) (2 * l + 1 + 1) -
        halfSol 1 jac E x (rightForcing (cut l ω 0)) (2 * l + 1 + 1) ∧
      halfSol 1 jac E x (rightForcing (cut l ω 99)) (2 * l + 1 + 1) -
        halfSol 1 jac E x (rightForcing (cut l ω 0)) (2 * l + 1 + 1) ≤ 21 / 10 := by
  have hv := right_spec hE hx (cut_le hω le_rfl l)
  have hu := right_spec hE hx (cut_le hω (Nat.zero_le 99) l)
  have h1 := hu.digit_tail_zero hE (fun i hi => cut_of_le hi ω 0) (le_refl l)
  have h2 := hv.digit_tail_last hE (fun i hi => cut_of_le hi ω 99) (le_refl l)
  have h3 := abs_le.mp (hu.abs_digit_le hE (cut_le hω (Nat.zero_le 99) l) l)
  have h4 := abs_le.mp (hv.abs_digit_le hE (cut_le hω le_rfl l) l)
  rw [jac_sq] at h1 h2 h3 h4
  constructor <;> linarith

-- The sites of the last common digit: one more digit is known.
private theorem site_sub (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99) (l : ℕ) :
    18 / 1000 ≤ halfSol 1 jac E x (rightForcing (cut (l + 1) ω 99)) (2 * l + 1 + 1) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) ω 0)) (2 * l + 1 + 1) := by
  have hv := right_spec hE hx (cut_le hω le_rfl (l + 1))
  have hu := right_spec hE hx (cut_le hω (Nat.zero_le 99) (l + 1))
  have h1 := (site_hull hE hx hω (l + 1)).1
  have h2 := abs_le.mp (hu.digit_step hE l)
  have h3 := abs_le.mp (hv.digit_step hE l)
  rw [cut_of_lt (by omega)] at h2 h3
  have h4 := abs_le.mp (hu.bound (2 * l))
  have h5 := abs_le.mp (hv.bound (2 * l))
  have h6 := jac_sq
  have h7 := tiny_le
  have h8 := multSq_bounds.2
  rw [show 2 * (l + 1) + 1 + 1 = 2 * l + 4 by ring] at h1
  rw [h6] at h2 h3
  change 18 / 1000 ≤ halfSol 1 jac E x (rightForcing (cut (l + 1) ω 99)) (2 * l + 2) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) ω 0)) (2 * l + 2)
  by_contra hcon
  push Not at hcon
  have h9 := multSq_pos
  have h10 : multSq * (halfSol 1 jac E x (rightForcing (cut (l + 1) ω 99)) (2 * l + 2) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) ω 0)) (2 * l + 2)) <
      multSq * (18 / 1000) := by gcongr
  linarith

-- The sites of the last common digit: the gap between two consecutive digits.
private theorem site_gap (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99) (l : ℕ)
    {a : ℕ} (ha : a + 1 ≤ 99) :
    0 ≤ halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l (a + 1)) 0))
          (2 * l + 1 + 1) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l a) 99)) (2 * l + 1 + 1) ∧
      halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l (a + 1)) 0))
          (2 * l + 1 + 1) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l a) 99)) (2 * l + 1 + 1) ≤
        5 / 10 ^ 22 := by
  have hω1 : ∀ i, Function.update ω l (a + 1) i ≤ 99 := by
    intro i
    rcases eq_or_ne i l with rfl | h
    · simpa using ha
    · rw [Function.update_of_ne h]; exact hω i
  have hω2 : ∀ i, Function.update ω l a i ≤ 99 := by
    intro i
    rcases eq_or_ne i l with rfl | h
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne h]; exact hω i
  have hv := right_spec hE hx (cut_le hω1 (Nat.zero_le 99) (l + 1))
  have hu := right_spec hE hx (cut_le hω2 le_rfl (l + 1))
  have h1 := hv.digit_tail_zero hE (fun i hi => cut_of_le hi _ 0) (le_refl (l + 1))
  have h2 := hu.digit_tail_last hE (fun i hi => cut_of_le hi _ 99) (le_refl (l + 1))
  have h1' := abs_le.mp (hv.abs_digit_le hE (cut_le hω1 (Nat.zero_le 99) (l + 1)) (l + 1))
  have h2' := abs_le.mp (hu.abs_digit_le hE (cut_le hω2 le_rfl (l + 1)) (l + 1))
  have h3 := abs_le.mp (hv.digit_step hE l)
  have h4 := abs_le.mp (hu.digit_step hE l)
  rw [cut_of_lt (by omega), Function.update_self] at h3 h4
  have h5 := abs_le.mp (hv.bound (2 * l))
  have h6 := abs_le.mp (hu.bound (2 * l))
  have h7 : digit (a + 1) - digit a = 2 * (multSq - 1 - jac ^ 2) / 99 := by
    rw [digit, digit]; push_cast; ring
  rw [show 2 * (l + 1) + 2 = 2 * l + 4 by ring] at h1 h2 h1' h2'
  have h9 := tiny_le
  have h9' := tiny_pos
  have h10 := multSq_bounds
  have h11 := multSq_pos
  rw [jac_sq] at h1 h2 h1' h2' h3 h4 h7
  change 0 ≤ halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l (a + 1)) 0))
          (2 * l + 2) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l a) 99)) (2 * l + 2) ∧
      halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l (a + 1)) 0)) (2 * l + 2) -
        halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l a) 99)) (2 * l + 2) ≤
        5 / 10 ^ 22
  generalize halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l (a + 1)) 0)) = v at *
  generalize halfSol 1 jac E x (rightForcing (cut (l + 1) (Function.update ω l a) 99)) = u at *
  constructor
  · by_contra hcon
    push Not at hcon
    have : multSq * (v (2 * l + 2) - u (2 * l + 2)) < multSq * 0 := by gcongr
    linarith
  · by_contra hcon
    push Not at hcon
    have h12 : multSq * (5 / 10 ^ 22) < multSq * (v (2 * l + 2) - u (2 * l + 2)) := by gcongr
    linarith

private theorem ratio_le {a a' s s' lo hi : ℝ} (key : a * s' ≤ 2 * (a' * s)) (hlo : lo ≤ s')
    (hhi : s ≤ hi) (ha : 0 ≤ a) (ha' : 0 ≤ a') : a * lo ≤ 2 * hi * a' := by
  calc a * lo ≤ a * s' := by gcongr
    _ ≤ 2 * (a' * s) := key
    _ ≤ 2 * (a' * hi) := by gcongr
    _ = _ := by ring

private theorem rightHull_nonneg (hE : IsPerturbation E E') (hx : |x| ≤ 10)
    (hω : ∀ i, ω i ≤ 99) (l : ℕ) : 0 ≤ rightHull E x ω l := by
  refine sub_nonneg.mpr (rightVal_mono hE hx (cut_le hω (Nat.zero_le 99) l) (cut_le hω le_rfl l) ?_)
  intro i
  rw [cut, cut]
  split_ifs
  · exact le_rfl
  · omega

private theorem cut_congr {α : Type*} {ω ω' : ℕ → α} {l m m' : ℕ} (h : ∀ i < l, ω i = ω' i)
    (hm : l ≤ m) (hm' : l ≤ m') (d d' : α) : ∀ i < l, cut m ω d i = cut m' ω' d' i := by
  intro i hi
  rw [cut_of_lt (by omega), cut_of_lt (by omega), h i hi]

-- The hull at another boundary value is comparable.
private theorem rightHull_le (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hx' : |x'| ≤ 10)
    (hω : ∀ i, ω i ≤ 99) (l : ℕ) : rightHull E x ω l ≤ 3 * rightHull E x' ω l := by
  have h0 := cut_le hω (Nat.zero_le 99) l
  have h9 := cut_le hω le_rfl l
  have s := site_hull hE hx hω l
  have s' := site_hull hE hx' hω l
  have key := IsHalfSolution.distortion isCoeff_right hE (right_spec hE hx h0) (right_spec hE hx h9)
    (right_spec hE hx' h0) (right_spec hE hx' h9) (N := 2 * l + 1)
    (fun n hn => rightForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn)
    (fun n hn => rfl)
    (fun n hn => rightForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn)
    (by linarith [s.1]) (by linarith [s'.1])
  have n1 := rightHull_nonneg hE hx hω l
  have n2 := rightHull_nonneg hE hx' hω l
  have := ratio_le key s'.1 s.2 n1 n2
  change rightHull E x ω l * _ ≤ _ * rightHull E x' ω l at this
  linarith

-- One more digit reduces the hull at most by a constant factor.
private theorem rightHull_succ (hE : IsPerturbation E E') (hx : |x| ≤ 10)
    (hω : ∀ i, ω i ≤ 99) (l : ℕ) : rightHull E x ω l ≤ 240 * rightHull E x ω (l + 1) := by
  have s := site_hull hE hx hω l
  have s' := site_sub hE hx hω l
  have key := IsHalfSolution.distortion isCoeff_right hE
    (right_spec hE hx (cut_le hω (Nat.zero_le 99) l)) (right_spec hE hx (cut_le hω le_rfl l))
    (right_spec hE hx (cut_le hω (Nat.zero_le 99) (l + 1)))
    (right_spec hE hx (cut_le hω le_rfl (l + 1))) (N := 2 * l + 1)
    (fun n hn => rightForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn)
    (fun n hn => rightForcing_congr (cut_congr (fun _ _ => rfl) le_rfl (Nat.le_succ l) _ _) hn)
    (fun n hn => rightForcing_congr (cut_congr (fun _ _ => rfl) le_rfl (Nat.le_succ l) _ _) hn)
    (by linarith [s.1]) (by linarith [s'])
  have n1 := rightHull_nonneg hE hx hω l
  have n2 := rightHull_nonneg hE hx hω (l + 1)
  have := ratio_le key s' s.2 n1 n2
  change rightHull E x ω l * _ ≤ _ * rightHull E x ω (l + 1) at this
  linarith

-- The effect of a gap between two consecutive digits, compared with the hull.
private theorem right_gap (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99) (l : ℕ)
    {a : ℕ} (ha : a + 1 ≤ 99) :
    rightVal E x (cut (l + 1) (Function.update ω l (a + 1)) 0) -
        rightVal E x (cut (l + 1) (Function.update ω l a) 99) ≤
      6 / 10 ^ 22 * rightHull E x ω l := by
  have hup : ∀ b ≤ 99, ∀ i, Function.update ω l b i ≤ 99 := by
    intro b hb i
    rcases eq_or_ne i l with rfl | h
    · simpa using hb
    · rw [Function.update_of_ne h]; exact hω i
  have hup' : ∀ b, ∀ i < l, Function.update ω l b i = ω i := fun b i hi =>
    Function.update_of_ne hi.ne _ _
  have s := site_hull hE hx hω l
  have s' := site_gap hE hx hω l ha
  have key := IsHalfSolution.distortion isCoeff_right hE
    (right_spec hE hx (cut_le (hup a (by omega)) le_rfl (l + 1)))
    (right_spec hE hx (cut_le (hup (a + 1) ha) (Nat.zero_le 99) (l + 1)))
    (right_spec hE hx (cut_le hω (Nat.zero_le 99) l)) (right_spec hE hx (cut_le hω le_rfl l))
    (N := 2 * l + 1)
    (fun n hn => rightForcing_congr (cut_congr (fun i hi => by rw [hup' _ i hi, hup' _ i hi])
      (Nat.le_succ l) (Nat.le_succ l) _ _) hn)
    (fun n hn => rightForcing_congr (cut_congr (fun i hi => hup' _ i hi) (Nat.le_succ l) le_rfl _ _)
      hn)
    (fun n hn => rightForcing_congr (cut_congr (fun i hi => hup' _ i hi) (Nat.le_succ l) le_rfl _ _)
      hn)
    (by linarith [s'.1]) (by linarith [s.1])
  have n1 := rightHull_nonneg hE hx hω l
  by_contra hcon
  push Not at hcon
  have n0 : 0 ≤ 6 / 10 ^ 22 * rightHull E x ω l := by positivity
  have := ratio_le key s.1 s'.2 (n0.trans hcon.le) n1
  change (rightVal E x _ - rightVal E x _) * _ ≤ _ * rightHull E x ω l at this
  linarith

-- The first hull is large.
private theorem le_rightHull_zero (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hω : ∀ i, ω i ≤ 99) :
    17 / 100 ≤ rightHull E x ω 0 := by
  have hv := right_spec hE hx (cut_le hω le_rfl 0)
  have hu := right_spec hE hx (cut_le hω (Nat.zero_le 99) 0)
  have s := (site_hull hE hx hω 0).1
  obtain ⟨c, -, -, hc⟩ := IsHalfSolution.sub_eq hE hu hv 0
  have e1 : ∀ ω, rightForcing ω 0 = offsetO := fun ω => rightForcing_even ω 0
  rw [hu.zero, hv.zero, e1, e1] at hc
  have h1 := (abs_le.mp (hE.abs_deriv_le c)).2
  have h2 := mult_le
  have h3 := tiny_le
  have n1 := rightHull_nonneg hE hx hω 0
  rw [rightHull, rightVal, rightVal] at *
  simp only [mul_zero, zero_add] at *
  norm_num at s hc
  nlinarith

-- The hull decreases exponentially with the number of digits.
private theorem rightHull_le_pow (hE : IsPerturbation E E') (hx : |x| ≤ 10)
    (hω : ∀ i, ω i ≤ 99) (l : ℕ) : rightHull E x ω l ≤ 20 * (1 / 8 : ℝ) ^ l := by
  have h1 := IsHalfSolution.abs_sub_le_decay_right isCoeff_right hE
    (right_spec hE hx (cut_le hω (Nat.zero_le 99) l)) (right_spec hE hx (cut_le hω le_rfl l))
    (N := 2 * l + 1)
    (fun n hn => rightForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn) l 1
    (by omega)
  exact (le_abs_self _).trans h1

private theorem left_site_hull (hE : IsPerturbation E E') (hx : |x| ≤ 10) (h : ℕ) :
    59 / 100 ≤ halfSol jac 1 E x (leftForcing (cut h χ true)) (h + 1) -
        halfSol jac 1 E x (leftForcing (cut h χ false)) (h + 1) ∧
      halfSol jac 1 E x (leftForcing (cut h χ true)) (h + 1) -
        halfSol jac 1 E x (leftForcing (cut h χ false)) (h + 1) ≤ 3 := by
  have hv := left_spec hE hx (cut h χ true)
  have hu := left_spec hE hx (cut h χ false)
  have hmono : ∀ i, cut h χ false i ≤ cut h χ true i := by
    intro i
    rw [cut, cut]
    split_ifs
    · exact le_rfl
    · exact Bool.false_le _
  have hle := hu.le_of_le isCoeff_left hE hv le_rfl (leftForcing_mono hmono)
  obtain ⟨c, -, -, hc⟩ := IsHalfSolution.sub_eq hE hu hv h
  have e1 : leftForcing (cut h χ true) h - leftForcing (cut h χ false) h = 6 / 10 * mult := by
    rw [leftForcing, leftForcing, cut_of_le le_rfl, cut_of_le le_rfl, offsetB, offsetB]
    norm_num
    ring
  rw [e1] at hc
  have h1 := abs_le.mp (hE.abs_deriv_le c)
  have h2 := mult_le
  have h2' := ten_le_mult
  have h3 := tiny_le
  have h4 := hle (h + 2)
  have h5 := hle h
  have h6 := abs_le.mp (IsHalfSolution.abs_sub_le hu hv (h + 2))
  have h7 := abs_le.mp (IsHalfSolution.abs_sub_le hu hv h)
  have h8 := jac_pos
  have h9 : jac ≤ 1 / 100 := by norm_num [jac]
  have h10 := hle (h + 1)
  generalize halfSol jac 1 E x (leftForcing (cut h χ true)) = v at *
  generalize halfSol jac 1 E x (leftForcing (cut h χ false)) = u at *
  have h11 : 0 ≤ jac * (v (h + 2) - u (h + 2)) := mul_nonneg h8.le (by linarith)
  have h12 : jac * (v (h + 2) - u (h + 2)) ≤ 1 / 100 * 20 :=
    mul_le_mul h9 h6.2 (by linarith) (by norm_num)
  constructor
  · by_contra hcon
    push Not at hcon
    have : (mult + E' c) * (v (h + 1) - u (h + 1)) ≤ (mult + E' c) * (59 / 100) := by
      gcongr
      linarith
    linarith
  · by_contra hcon
    push Not at hcon
    have : (mult + E' c) * 3 ≤ (mult + E' c) * (v (h + 1) - u (h + 1)) := by
      gcongr
      linarith
    linarith

private theorem left_site_sub (hE : IsPerturbation E E') (hx : |x| ≤ 10) (h : ℕ) :
    jac / 20 ≤ halfSol jac 1 E x (leftForcing (cut (h + 1) χ true)) (h + 1) -
        halfSol jac 1 E x (leftForcing (cut (h + 1) χ false)) (h + 1) := by
  have hv := left_spec hE hx (cut (h + 1) χ true)
  have hu := left_spec hE hx (cut (h + 1) χ false)
  have hmono : ∀ i, cut (h + 1) χ false i ≤ cut (h + 1) χ true i := by
    intro i
    rw [cut, cut]
    split_ifs
    · exact le_rfl
    · exact Bool.false_le _
  have hle := hu.le_of_le isCoeff_left hE hv le_rfl (leftForcing_mono hmono)
  obtain ⟨c, -, -, hc⟩ := IsHalfSolution.sub_eq hE hu hv h
  have e1 : leftForcing (cut (h + 1) χ true) h - leftForcing (cut (h + 1) χ false) h = 0 := by
    rw [leftForcing, leftForcing, cut_of_lt (by omega), cut_of_lt (by omega), sub_self]
  rw [e1, add_zero] at hc
  have s := (left_site_hull (χ := χ) hE hx (h + 1)).1
  have h1 := abs_le.mp (hE.abs_deriv_le c)
  have h2 := mult_le
  have h3 := tiny_le
  have h5 := hle h
  have h8 := jac_pos
  change 59 / 100 ≤ halfSol jac 1 E x (leftForcing (cut (h + 1) χ true)) (h + 2) -
        halfSol jac 1 E x (leftForcing (cut (h + 1) χ false)) (h + 2) at s
  have h10 := hle (h + 1)
  generalize halfSol jac 1 E x (leftForcing (cut (h + 1) χ true)) = v at *
  generalize halfSol jac 1 E x (leftForcing (cut (h + 1) χ false)) = u at *
  have h11 : jac * (59 / 100) ≤ jac * (v (h + 2) - u (h + 2)) := by gcongr
  have h12 : (mult + E' c) * (v (h + 1) - u (h + 1)) ≤ 115 / 10 * (v (h + 1) - u (h + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

private theorem leftHull_nonneg (hE : IsPerturbation E E') (hx : |x| ≤ 10) (h : ℕ) :
    0 ≤ leftHull E x χ h := by
  refine mul_nonneg jac_pos.le (sub_nonneg.mpr (leftVal_mono hE hx ?_))
  intro i
  rw [cut, cut]
  split_ifs
  · exact le_rfl
  · exact Bool.false_le _

-- The hull at another boundary value is comparable.
private theorem leftHull_le (hE : IsPerturbation E E') (hx : |x| ≤ 10) (hx' : |x'| ≤ 10) (h : ℕ) :
    leftHull E x χ h ≤ 11 * leftHull E x' χ h := by
  have s := left_site_hull (χ := χ) hE hx h
  have s' := left_site_hull (χ := χ) hE hx' h
  have key := IsHalfSolution.distortion isCoeff_left hE
    (left_spec hE hx (cut h χ false)) (left_spec hE hx (cut h χ true))
    (left_spec hE hx' (cut h χ false)) (left_spec hE hx' (cut h χ true)) (N := h)
    (fun n hn => leftForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn)
    (fun n hn => rfl)
    (fun n hn => leftForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn)
    (by linarith [s.1]) (by linarith [s'.1])
  have n1 := leftHull_nonneg (χ := χ) hE hx h
  have n2 := leftHull_nonneg (χ := χ) hE hx' h
  have hj := jac_pos
  simp only [leftHull, leftVal] at *
  have n1' := nonneg_of_mul_nonneg_right n1 hj
  have n2' := nonneg_of_mul_nonneg_right n2 hj
  rw [← mul_assoc, mul_comm 11 jac, mul_assoc]
  gcongr
  have := ratio_le key s'.1 s.2 n1' n2'
  linarith

-- One more letter reduces the hull at most by a constant factor.
private theorem leftHull_succ (hE : IsPerturbation E E') (hx : |x| ≤ 10) (h : ℕ) :
    jac / 120 * leftHull E x χ h ≤ leftHull E x χ (h + 1) := by
  have s := left_site_hull (χ := χ) hE hx h
  have s' := left_site_sub (χ := χ) hE hx h
  have hj := jac_pos
  have key := IsHalfSolution.distortion isCoeff_left hE
    (left_spec hE hx (cut h χ false)) (left_spec hE hx (cut h χ true))
    (left_spec hE hx (cut (h + 1) χ false)) (left_spec hE hx (cut (h + 1) χ true)) (N := h)
    (fun n hn => leftForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn)
    (fun n hn => leftForcing_congr (cut_congr (fun _ _ => rfl) le_rfl (Nat.le_succ h) _ _) hn)
    (fun n hn => leftForcing_congr (cut_congr (fun _ _ => rfl) le_rfl (Nat.le_succ h) _ _) hn)
    (by linarith [s.1]) (by linarith [s'])
  have n1 := leftHull_nonneg (χ := χ) hE hx h
  have n2 := leftHull_nonneg (χ := χ) hE hx (h + 1)
  simp only [leftHull, leftVal] at *
  have n1' := nonneg_of_mul_nonneg_right n1 hj
  have n2' := nonneg_of_mul_nonneg_right n2 hj
  rw [← mul_assoc, mul_comm (jac / 120) jac, mul_assoc]
  gcongr
  have := ratio_le key s' s.2 n1' n2'
  linarith

private theorem le_leftHull_zero (hE : IsPerturbation E E') (hx : |x| ≤ 10) :
    jac * (59 / 100) ≤ leftHull E x χ 0 := by
  have := (left_site_hull (χ := χ) hE hx 0).1
  have hj := jac_pos
  rw [leftHull, leftVal, leftVal]
  gcongr

private theorem leftHull_le_pow (hE : IsPerturbation E E') (hx : |x| ≤ 10) (h : ℕ) :
    leftHull E x χ h ≤ jac * (20 * (1 / 8 : ℝ) ^ h) := by
  have h1 := IsHalfSolution.abs_sub_le_decay_right isCoeff_left hE
    (left_spec hE hx (cut h χ false)) (left_spec hE hx (cut h χ true)) (N := h)
    (fun n hn => leftForcing_congr (cut_congr (fun _ _ => rfl) le_rfl le_rfl _ _) hn) h 1
    (by omega)
  have hj := jac_pos
  rw [leftHull]
  gcongr
  exact (le_abs_self _).trans h1

end Estimates

private theorem cut_update {α : Type*} (l : ℕ) (ω : ℕ → α) (a d : α) :
    cut l (Function.update ω l a) d = cut l ω d := by
  funext i
  rcases lt_or_ge i l with h | h
  · rw [cut_of_lt h, cut_of_lt h, Function.update_of_ne h.ne]
  · rw [cut_of_le h, cut_of_le h]

private theorem rightHull_anti {E E' : ℝ → ℝ} (hE : IsPerturbation E E') {x : ℝ} (hx : |x| ≤ 10)
    {ω : ℕ → ℕ} (hω : ∀ i, ω i ≤ 99) (l : ℕ) : rightHull E x ω (l + 1) ≤ rightHull E x ω l := by
  have h1 : rightVal E x (cut (l + 1) ω 99) ≤ rightVal E x (cut l ω 99) := by
    refine rightVal_mono hE hx (cut_le hω le_rfl _) (cut_le hω le_rfl _) fun i => ?_
    rcases lt_or_ge i l with h | h
    · rw [cut_of_lt h, cut_of_lt (by omega)]
    · rw [cut_of_le h]; exact cut_le hω le_rfl _ _
  have h2 : rightVal E x (cut l ω 0) ≤ rightVal E x (cut (l + 1) ω 0) := by
    refine rightVal_mono hE hx (cut_le hω (Nat.zero_le _) _) (cut_le hω (Nat.zero_le _) _)
      fun i => ?_
    rcases lt_or_ge i l with h | h
    · rw [cut_of_lt h, cut_of_lt (by omega)]
    · rw [cut_of_le h]; exact Nat.zero_le _
  rw [rightHull, rightHull]
  linarith

private theorem leftHull_anti {E E' : ℝ → ℝ} (hE : IsPerturbation E E') {x : ℝ} (hx : |x| ≤ 10)
    (χ : ℕ → Bool) (h : ℕ) : leftHull E x χ (h + 1) ≤ leftHull E x χ h := by
  have h1 : leftVal E x (cut (h + 1) χ true) ≤ leftVal E x (cut h χ true) := by
    refine leftVal_mono hE hx fun i => ?_
    rcases lt_or_ge i h with h' | h'
    · rw [cut_of_lt h', cut_of_lt (by omega)]
    · rw [cut_of_le h']; exact Bool.le_true _
  have h2 : leftVal E x (cut h χ false) ≤ leftVal E x (cut (h + 1) χ false) := by
    refine leftVal_mono hE hx fun i => ?_
    rcases lt_or_ge i h with h' | h'
    · rw [cut_of_lt h', cut_of_lt (by omega)]
    · rw [cut_of_le h']; exact Bool.false_le _
  have := jac_pos
  rw [leftHull, leftHull]
  gcongr

/-- The defect of the recurrence at a critical point `c` with critical value `v`, if the position at
the critical time is `x` and the itineraries before and after it are `χ` and `ω`. -/
def defectAt (E : ℝ → ℝ) (v c x : ℝ) (χ : ℕ → Bool) (ω : ℕ → ℕ) : ℝ :=
  v + 10 * (x - c) ^ 2 + E x - rightVal E x ω - jac * leftVal E x χ

/-- The hulls of the first `h` letters of `χ` and the first `l` digits of `ω` are linked at the
critical point `c` with critical value `v`, and their sizes are comparable, for the positions
between `5` and `13 / 2` at the critical time. -/
structure Linked (E : ℝ → ℝ) (v c : ℝ) (χ : ℕ → Bool) (h : ℕ) (ω : ℕ → ℕ) (l : ℕ) : Prop where
  /-- The digits are at most `99`. -/
  digits : ∀ i, ω i ≤ 99
  /-- For the largest continuation of the two itineraries the defect is nonpositive for some
  position between `5` and `13 / 2`. -/
  low : ∃ x ∈ Set.Icc (5 : ℝ) (13 / 2), defectAt E v c x (cut h χ true) (cut l ω 99) ≤ 0
  /-- For the smallest continuation of the two itineraries the defect is nonnegative for every
  position between `5` and `13 / 2`. -/
  high : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), 0 ≤ defectAt E v c x (cut h χ false) (cut l ω 0)
  /-- For every position between `5` and `13 / 2` the hull before the critical time is at most as
  large as the hull after it. -/
  left_le : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), leftHull E x χ h ≤ rightHull E x ω l
  /-- For every position between `5` and `13 / 2` the hull before the critical time is at least
  `6 / 10 ^ 22` times as large as the hull after it. -/
  right_le : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), 6 / 10 ^ 22 * rightHull E x ω l ≤ leftHull E x χ h

namespace Linked

variable {E E' : ℝ → ℝ} {v c : ℝ} {χ : ℕ → Bool} {h : ℕ} {ω : ℕ → ℕ} {l : ℕ}

private theorem abs_le_ten {x : ℝ} (hx : x ∈ Set.Icc (5 : ℝ) (13 / 2)) : |x| ≤ 10 := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

private theorem six_mem : (6 : ℝ) ∈ Set.Icc (5 : ℝ) (13 / 2) := by norm_num

-- One more digit after the critical time.
private theorem step_right (hE : IsPerturbation E E') (H : Linked E v c χ h ω l)
    (hab : 8000 * leftHull E 6 χ h ≤ rightHull E 6 ω l) :
    ∃ a, Linked E v c χ h (Function.update ω l a) (l + 1) := by
  classical
  have hP : ∃ a, ∃ x ∈ Set.Icc (5 : ℝ) (13 / 2),
      defectAt E v c x (cut h χ true) (cut (l + 1) (Function.update ω l a) 99) ≤ 0 :=
    ⟨99, by simpa only [cut_update_succ] using H.low⟩
  have hle : Nat.find hP ≤ 99 := Nat.find_min' hP (by simpa only [cut_update_succ] using H.low)
  have hdig : ∀ i, Function.update ω l (Nat.find hP) i ≤ 99 := by
    intro i
    rcases eq_or_ne i l with rfl | h
    · simpa using hle
    · rw [Function.update_of_ne h]; exact H.digits i
  have hsame : ∀ x, rightHull E x (Function.update ω l (Nat.find hP)) l = rightHull E x ω l := by
    intro x
    rw [rightHull, rightHull, cut_update, cut_update]
  refine ⟨Nat.find hP, hdig, Nat.find_spec hP, ?_, ?_, ?_⟩
  · intro x hx
    rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | h0
    · rw [h0, cut_update_succ]
      exact H.high x hx
    · obtain ⟨a, ha⟩ : ∃ a, Nat.find hP = a + 1 := ⟨Nat.find hP - 1, by omega⟩
      have h1 := Nat.find_min hP (m := a) (by omega)
      push Not at h1
      have h2 := h1 x hx
      have h3 := right_gap hE (abs_le_ten hx) H.digits l (a := a) (by omega)
      have h4 := H.right_le x hx
      rw [ha]
      rw [defectAt] at h2 ⊢
      have h5 : leftHull E x χ h = jac * leftVal E x (cut h χ true) -
        jac * leftVal E x (cut h χ false) := by rw [leftHull, mul_sub]
      linarith
  · intro x hx
    have h1 := leftHull_le (χ := χ) hE (abs_le_ten hx) (abs_le_ten six_mem) h
    have h2 := rightHull_le hE (abs_le_ten six_mem) (abs_le_ten hx) H.digits l
    have h3 := rightHull_succ hE (abs_le_ten hx) hdig l
    rw [hsame] at h3
    have h4 := leftHull_nonneg (χ := χ) hE (abs_le_ten hx) h
    linarith
  · intro x hx
    have h1 := rightHull_anti hE (abs_le_ten hx) hdig l
    rw [hsame] at h1
    have h2 := H.right_le x hx
    linarith

-- One more letter before the critical time.
private theorem step_left (hE : IsPerturbation E E') (H : Linked E v c χ h ω l)
    (hab : rightHull E 6 ω l ≤ 8000 * leftHull E 6 χ h) :
    ∃ a, Linked E v c (Function.update χ h a) (h + 1) ω l := by
  have hsame : ∀ x a, leftHull E x (Function.update χ h a) h = leftHull E x χ h := by
    intro x a
    rw [leftHull, leftHull, cut_update, cut_update]
  have hleft : ∀ a, ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2),
      leftHull E x (Function.update χ h a) (h + 1) ≤ rightHull E x ω l := by
    intro a x hx
    have h1 := leftHull_anti hE (abs_le_ten hx) (Function.update χ h a) h
    rw [hsame] at h1
    exact h1.trans (H.left_le x hx)
  have hright : ∀ a, ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2),
      6 / 10 ^ 22 * rightHull E x ω l ≤ leftHull E x (Function.update χ h a) (h + 1) := by
    intro a x hx
    have h1 := rightHull_le hE (abs_le_ten hx) (abs_le_ten six_mem) H.digits l
    have h2 := leftHull_le (χ := χ) hE (abs_le_ten six_mem) (abs_le_ten hx) h
    have h3 := leftHull_succ (χ := Function.update χ h a) hE (abs_le_ten hx) h
    rw [hsame, jac] at h3
    have h4 := leftHull_nonneg (χ := χ) hE (abs_le_ten hx) h
    linarith
  by_cases hQ : ∃ x ∈ Set.Icc (5 : ℝ) (13 / 2),
      defectAt E v c x (cut (h + 1) (Function.update χ h false) true) (cut l ω 99) ≤ 0
  · refine ⟨false, H.digits, hQ, ?_, hleft false, hright false⟩
    intro x hx
    rw [cut_update_succ]
    exact H.high x hx
  · push Not at hQ
    refine ⟨true, H.digits, ?_, ?_, hleft true, hright true⟩
    · rw [cut_update_succ]
      exact H.low
    · intro x hx
      have h1 := hQ x hx
      have hx' := abs_le_ten hx
      have h2 : leftVal E x (cut (h + 1) (Function.update χ h true) false) ≤
          leftVal E x (cut h χ true) := by
        refine leftVal_mono hE hx' fun i => ?_
        rcases lt_or_ge i h with h' | h'
        · rw [cut_of_lt h', cut_of_lt (by omega), Function.update_of_ne h'.ne]
        · rw [cut_of_le h']; exact Bool.le_true _
      have h3 : leftVal E x (cut h χ false) ≤
          leftVal E x (cut (h + 1) (Function.update χ h false) true) := by
        refine leftVal_mono hE hx' fun i => ?_
        rcases lt_or_ge i h with h' | h'
        · rw [cut_of_lt h', cut_of_lt (by omega), Function.update_of_ne h'.ne]
        · rw [cut_of_le h']; exact Bool.false_le _
      have h4 := H.left_le x hx
      have h5 : leftHull E x χ h = jac * (leftVal E x (cut h χ true) -
        leftVal E x (cut h χ false)) := rfl
      have h6 : jac * (leftVal E x (cut (h + 1) (Function.update χ h true) false) -
          leftVal E x (cut (h + 1) (Function.update χ h false) true)) ≤ leftHull E x χ h := by
        have := jac_pos
        rw [h5]
        gcongr
      rw [rightHull] at h4
      rw [defectAt] at h1 ⊢
      linarith

private theorem exists_succ (hE : IsPerturbation E E') (H : Linked E v c χ h ω l) :
    ∃ χ' h' ω' l', Linked E v c χ' h' ω' l' ∧ h' + l' = h + l + 1 := by
  rcases le_total (8000 * leftHull E 6 χ h) (rightHull E 6 ω l) with hab | hab
  · obtain ⟨a, ha⟩ := H.step_right hE hab
    exact ⟨_, _, _, _, ha, by ring⟩
  · obtain ⟨a, ha⟩ := H.step_left hE hab
    exact ⟨_, _, _, _, ha, by ring⟩

-- The initial state.
private theorem init (hE : IsPerturbation E E') (hv : |v - 3| ≤ 1 / 20)
    (hc : c ∈ Set.Icc (5 : ℝ) (13 / 2)) : Linked E v c (fun _ => false) 0 (fun _ => 0) 0 := by
  have hv' := abs_le.mp hv
  have hd0 : ∀ i : ℕ, (fun _ => 0 : ℕ → ℕ) i ≤ 99 := fun _ => Nat.zero_le _
  have hj : jac ≤ 1 / 10 ^ 12 := jac_le
  have hj0 := jac_pos
  have ht := tiny_le
  have hm := ten_le_mult
  have hm' := mult_le
  have hm0 := mult_pos
  have hleft : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), ∀ χ : ℕ → Bool,
      |jac * leftVal E x χ| ≤ 1 / 1000 := by
    intro x hx χ
    have h1 := (left_spec hE (abs_le_ten hx) χ).bound 1
    rw [abs_mul, abs_of_pos hj0]
    calc jac * |leftVal E x χ| ≤ 1 / 10 ^ 12 * 10 := by
          gcongr
          exact h1
      _ ≤ _ := by norm_num
  have hbound : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2),
      309 / 100 ≤ rightVal E x (cut 0 (fun _ => 0) 99) ∧
        rightVal E x (cut 0 (fun _ => 0) 0) ≤ 291 / 100 := by
    intro x hx
    have h9 := right_spec hE (abs_le_ten hx) (cut_le hd0 le_rfl 0)
    have h0 := right_spec hE (abs_le_ten hx) (cut_le hd0 (Nat.zero_le 99) 0)
    have k9 := h9.digit_tail_last hE (fun i hi => cut_of_le hi _ 99) (le_refl 0)
    have k0 := h0.digit_tail_zero hE (fun i hi => cut_of_le hi _ 0) (le_refl 0)
    have e9 := h9.eq 0
    have e0 := h0.eq 0
    have f : ∀ ω, rightForcing ω 0 = offsetO := fun ω => rightForcing_even ω 0
    rw [f, offsetO] at e9 e0
    rw [jac_sq] at k9 k0
    have b9 := abs_le.mp
      (hE.bound (halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 99)) (0 + 1)))
    have b0 := abs_le.mp
      (hE.bound (halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 0)) (0 + 1)))
    have b9' := abs_le.mp (h9.bound 0)
    have b0' := abs_le.mp (h0.bound 0)
    have j9 : -(1 / 1000) ≤ jac * halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 99)) 0 := by
      nlinarith
    have j0 : jac * halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 0)) 0 ≤ 1 / 1000 := by
      nlinarith
    simp only [mul_zero, zero_add] at *
    change 309 / 100 ≤ halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 99)) 1 ∧
      halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 0)) 1 ≤ 291 / 100
    constructor
    · by_contra hcon
      push Not at hcon
      have : mult * halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 99)) 1 <
        mult * (309 / 100) := by gcongr
      linarith
    · by_contra hcon
      push Not at hcon
      have : mult * (291 / 100) <
        mult * halfSol 1 jac E x (rightForcing (cut 0 (fun _ => 0) 0)) 1 := by gcongr
      linarith
  refine ⟨hd0, ⟨c, hc, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := (hbound c hc).1
    have h2 := abs_le.mp (hleft c hc (cut 0 (fun _ => false) true))
    have h3 := abs_le.mp (hE.bound c)
    rw [defectAt, sub_self]
    norm_num
    linarith
  · have h1 := (hbound x hx).2
    have h2 := abs_le.mp (hleft x hx (cut 0 (fun _ => false) false))
    have h3 := abs_le.mp (hE.bound x)
    have h4 := sq_nonneg (x - c)
    rw [defectAt]
    linarith
  · have h1 := le_rightHull_zero (ω := fun _ => 0) hE (abs_le_ten hx) hd0
    have h2 := leftHull_le_pow (χ := fun _ => false) hE (abs_le_ten hx) 0
    simp only [pow_zero, mul_one] at h2
    linarith
  · have h1 := le_leftHull_zero (χ := fun _ => false) hE (abs_le_ten hx)
    have h2 := rightHull_le_pow (ω := fun _ => 0) hE (abs_le_ten hx) hd0 0
    simp only [pow_zero, mul_one] at h2
    have h3 : jac = 1 / 10 ^ 12 := rfl
    rw [h3] at h1
    linarith

private theorem exists_length (hE : IsPerturbation E E') (hv : |v - 3| ≤ 1 / 20)
    (hc : c ∈ Set.Icc (5 : ℝ) (13 / 2)) (n : ℕ) :
    ∃ χ h ω l, Linked E v c χ h ω l ∧ h + l = n := by
  induction n with
  | zero => exact ⟨_, _, _, _, init hE hv hc, rfl⟩
  | succ n ih =>
    obtain ⟨χ, h, ω, l, H, rfl⟩ := ih
    exact H.exists_succ hE

private theorem le_rightHull (hE : IsPerturbation E E') (hω : ∀ i, ω i ≤ 99) (l : ℕ) :
    17 / 100 * (1 / 240 : ℝ) ^ l ≤ rightHull E 6 ω l := by
  induction l with
  | zero => simpa using le_rightHull_zero hE (abs_le_ten six_mem) hω
  | succ l ih =>
    have h1 := rightHull_succ hE (abs_le_ten six_mem) hω l
    rw [pow_succ]
    linarith

private theorem le_leftHull (hE : IsPerturbation E E') (χ : ℕ → Bool) (h : ℕ) :
    jac * (59 / 100) * (jac / 120) ^ h ≤ leftHull E 6 χ h := by
  induction h with
  | zero => simpa using le_leftHull_zero (χ := χ) hE (abs_le_ten six_mem)
  | succ h ih =>
    have h1 := leftHull_succ (χ := χ) hE (abs_le_ten six_mem) h
    have hj := jac_pos
    calc jac * (59 / 100) * (jac / 120) ^ (h + 1) =
          jac / 120 * (jac * (59 / 100) * (jac / 120) ^ h) := by ring
      _ ≤ jac / 120 * leftHull E 6 χ h := by gcongr
      _ ≤ _ := h1

/-- Robust tangencies. Let `E` be a perturbation with derivative `E'`, let `|v - 3| ≤ 1 / 20` and
let `c` lie between `5` and `13 / 2`. For every `L` there are itineraries `χ`, `ω` and lengths `h`,
`l` at least `L` such that the hulls of the first `h` letters and the first `l` digits are linked at
the critical point `c` with critical value `v`. -/
theorem exists_long (hE : IsPerturbation E E') (hv : |v - 3| ≤ 1 / 20)
    (hc : c ∈ Set.Icc (5 : ℝ) (13 / 2)) (L : ℕ) :
    ∃ χ h ω l, Linked E v c χ h ω l ∧ L ≤ h ∧ L ≤ l := by
  have hj := jac_pos
  have hlim : Tendsto (fun n : ℕ => (20 : ℝ) * (1 / 8 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num)).const_mul 20
  have hA : 0 < 6 / 10 ^ 22 * (17 / 100 * (1 / 240 : ℝ) ^ L) / jac := by positivity
  have hB : 0 < jac * (59 / 100) * (jac / 120) ^ L := by positivity
  obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually_lt_const hA).and (hlim.eventually_lt_const hB)).exists
  obtain ⟨χ, h, ω, l, H, hl⟩ := exists_length hE hv hc (n + L)
  have hmono : ∀ m, n ≤ m → (20 : ℝ) * (1 / 8 : ℝ) ^ m ≤ 20 * (1 / 8 : ℝ) ^ n := by
    intro m hm
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) hm
    linarith
  refine ⟨χ, h, ω, l, H, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 := le_leftHull hE χ h
    have h2 := H.left_le 6 six_mem
    have h3 := rightHull_le_pow hE (abs_le_ten six_mem) H.digits l
    have h4 := hmono l (by omega)
    have h5 : jac * (59 / 100) * (jac / 120) ^ L ≤ jac * (59 / 100) * (jac / 120) ^ h := by
      have : jac / 120 ≤ 1 := by norm_num [jac]
      have := pow_le_pow_of_le_one (by positivity : 0 ≤ jac / 120) this hcon.le
      gcongr
    linarith
  · by_contra hcon
    push Not at hcon
    have h1 := le_rightHull hE H.digits l
    have h2 := H.right_le 6 six_mem
    have h3 := leftHull_le_pow (χ := χ) hE (abs_le_ten six_mem) h
    have h4 := hmono h (by omega)
    have h5 : (17 / 100 * (1 / 240 : ℝ) ^ L) ≤ 17 / 100 * (1 / 240 : ℝ) ^ l := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 240) (by norm_num) hcon.le
      linarith
    rw [lt_div_iff₀ hj] at hn1
    have h6 : jac * (20 * (1 / 8 : ℝ) ^ h) ≤ jac * (20 * (1 / 8 : ℝ) ^ n) := by gcongr
    linarith

end Linked

end MathlibExt.Dynamics.HenonWanderingDomain
