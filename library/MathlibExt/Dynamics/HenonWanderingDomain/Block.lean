/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HenonWanderingDomain.Chain
import Mathlib.Tactic.LinearCombination

/-!
# The itinerary around one tangency

The itineraries used in the construction are made of blocks around the critical times. This file
defines a block and shows that the defect of the pseudo-orbit at its critical time is
exponentially small in the length of the block if the words of the block come from linked hulls.
-/

@[expose] public noncomputable section

open Filter Topology

namespace MathlibExt.Dynamics.HenonWanderingDomain

/-- Half the width of the gaps between the intervals of radius `1` around the positions of
consecutive digits: the distance `digit (j + 1) - digit j` is `2 * (1 + gapWidth)`. -/
def gapWidth : ℝ := (multSq - 100 - jac ^ 2) / 99

/-- The fixed point of the affine branch with offset `offsetB false`, that is, the constant solution
of the recurrence with this offset and coefficients `1`, `jac`. -/
def restPoint : ℝ := offsetB false / (mult - 1 - jac)

/-- The offset of the affine branch leading from the digits to the affine branch with offset
`offsetB false`. -/
def offsetX : ℝ :=
  mult * (1 + gapWidth / 2) - restPoint - jac * (1 - restPoint) / mult - jac * (3 + 1 / mult)

/-- The itinerary around the critical time `0`, with critical point `c`: the first `L` letters of
`χ` before it, in reverse order and preceded by letters `false`, and the first `L` digits of `ω`
after it, followed by the offset `offsetX` and by offsets `offsetB false`. -/
def block (c : ℝ) (χ : ℕ → Bool) (ω : ℕ → ℕ) (L : ℕ) (d : ℤ) : Site :=
  if d < 0 then .reg (leftForcing (cut L χ false) (-d - 1).toNat)
  else if d = 0 then .crit c
  else if d ≤ 2 * L + 1 then .reg (rightForcing ω (d - 1).toNat)
  else if d = 2 * L + 2 then .reg offsetX
  else .reg (offsetB false)

-- The offset of a site; the value at a critical site is irrelevant.
private def Site.offset : Site → ℝ
  | .reg β => β
  | .crit _ => 0

variable {c : ℝ} {χ : ℕ → Bool} {ω : ℕ → ℕ} {L : ℕ}

/-- The site of a block at the time `0` is its critical point. -/
theorem block_zero : block c χ ω L 0 = .crit c := by simp [block]

/-- The sites of a block at negative times are the affine branches of its first `L` letters, in
reverse order and preceded by letters `false`. -/
theorem block_neg {d : ℤ} (hd : d < 0) :
    block c χ ω L d = .reg (leftForcing (cut L χ false) (-d - 1).toNat) := by
  simp [block, hd]

/-- The sites of a block at the times from `1` to `2 * L + 1` are the affine branches of the forcing
given by its digits. -/
theorem block_right {d : ℤ} (hd : 0 < d) (hd' : d ≤ 2 * L + 1) :
    block c χ ω L d = .reg (rightForcing ω (d - 1).toNat) := by
  have h1 : ¬ d < 0 := by omega
  have h2 : d ≠ 0 := by omega
  simp [block, h1, h2, hd']

/-- The site of a block at the time `2 * L + 2` is the affine branch with offset `offsetX`. -/
theorem block_exit : block c χ ω L (2 * L + 2) = .reg offsetX := by
  have h1 : ¬ (2 * (L : ℤ) + 2) < 0 := by omega
  have h2 : (2 * (L : ℤ) + 2) ≠ 0 := by omega
  have h3 : ¬ (2 * (L : ℤ) + 2) ≤ 2 * L + 1 := by omega
  simp [block, h1, h2]

/-- The sites of a block at the times after `2 * L + 2` are the affine branch with offset
`offsetB false`. -/
theorem block_rest {d : ℤ} (hd : 2 * (L : ℤ) + 2 < d) :
    block c χ ω L d = .reg (offsetB false) := by
  have h1 : ¬ d < 0 := by omega
  have h2 : d ≠ 0 := by omega
  have h3 : ¬ d ≤ 2 * L + 1 := by omega
  have h4 : d ≠ 2 * L + 2 := by omega
  simp [block, h1, h2, h3, h4]

/-- The number `gapWidth` lies between `2 / 10 ^ 20` and `3 / 10 ^ 20`. -/
theorem gapWidth_bounds : 2 / 10 ^ 20 ≤ gapWidth ∧ gapWidth ≤ 3 / 10 ^ 20 := by
  have h := multSq_bounds
  have h1 := jac_sq
  rw [gapWidth, h1]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- The fixed point `restPoint` lies between `42 / 10` and `43 / 10`. -/
theorem restPoint_bounds : 42 / 10 ≤ restPoint ∧ restPoint ≤ 43 / 10 := by
  have h1 : (0 : ℝ) < mult - 1 - jac := by norm_num [mult, jac]
  rw [restPoint, le_div_iff₀ h1, div_le_iff₀ h1]
  constructor <;> norm_num [offsetB, mult, jac]

private theorem abs_offsetX_le : |offsetX| ≤ 50 := by
  have h1 := gapWidth_bounds
  have h2 := restPoint_bounds
  have h3 := jac_pos
  have h4 := jac_le
  have h5 := ten_le_mult
  have h6 := mult_le
  have h7 : |jac * (1 - restPoint) / mult| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos h3, abs_of_pos mult_pos, div_le_iff₀ mult_pos]
    have : |1 - restPoint| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have h8 : 0 ≤ jac * (3 + 1 / mult) := by
    have := mult_pos
    positivity
  have h9 : jac * (3 + 1 / mult) ≤ 1 := by
    have : 1 / mult ≤ 1 := by
      rw [div_le_iff₀ mult_pos]; linarith
    nlinarith
  have h7' := abs_le.mp h7
  rw [offsetX, abs_le]
  constructor <;> nlinarith

/-- If the critical point `c` lies between `51 / 10` and `64 / 10` and all digits `ω i` are at most
`99`, all sites of the block are admissible. -/
theorem block_bounded (hc : c ∈ Set.Icc (51 / 10 : ℝ) (64 / 10)) (hω : ∀ i, ω i ≤ 99) (d : ℤ) :
    (block c χ ω L d).Bounded := by
  rcases lt_trichotomy d 0 with h | rfl | h
  · rw [block_neg h]
    exact abs_leftForcing_le _ _
  · rw [block_zero]
    exact hc
  · rcases le_or_gt d (2 * L + 1) with h1 | h1
    · rw [block_right h h1]
      exact abs_rightForcing_le hω _
    · rcases eq_or_ne d (2 * L + 2) with rfl | h2
      · rw [block_exit]
        exact abs_offsetX_le
      · rw [block_rest (by omega)]
        exact abs_offsetB_le _

private theorem block_offset {d : ℤ} (hd : d ≠ 0) :
    block c χ ω L d = .reg (block c χ ω L d).offset := by
  rcases lt_or_gt_of_ne hd with h | h
  · rw [block_neg h]; rfl
  · rcases le_or_gt d (2 * L + 1) with h1 | h1
    · rw [block_right h h1]; rfl
    · rcases eq_or_ne d (2 * L + 2) with rfl | h2
      · rw [block_exit]; rfl
      · rw [block_rest (by omega)]; rfl

private theorem abs_block_offset_le (hω : ∀ i, ω i ≤ 99) (hc : c ∈ Set.Icc (51 / 10 : ℝ) (64 / 10))
    {d : ℤ} (hd : d ≠ 0) : |(block c χ ω L d).offset| ≤ 50 := by
  have h := block_bounded (χ := χ) (L := L) hc hω d
  rw [block_offset hd] at h
  exact h

variable {E E' : ℝ → ℝ}

-- Uniqueness for the half line problem.
private theorem IsHalfSolution.eq_of {A B : ℝ} (hAB : IsCoeff A B) (hE : IsPerturbation E E')
    {x : ℝ} {β u v : ℕ → ℝ} (hu : IsHalfSolution A B E x β u) (hv : IsHalfSolution A B E x β v) :
    u = v :=
  funext fun n => le_antisymm (hu.le_of_le hAB hE hv le_rfl (fun _ => le_rfl) n)
    (hv.le_of_le hAB hE hu le_rfl (fun _ => le_rfl) n)

/-- The defect at a tangency with linked hulls. Let `E` be a perturbation with derivative `E'`, let
the hulls of the first `h` letters of `χ` and the first `l` digits of `ω` be linked at the critical
point `c` with critical value `v`, let `c` lie between `51 / 10` and `64 / 10`, and let `L ≤ h` and
`L ≤ l`. For every pseudo-orbit `z` whose itinerary is the block of `c`, `χ`, `ω` with words of
length `L`, the defect at the time `0` is at most `21 * (1 / 8) ^ L` in absolute value. -/
theorem abs_block_defect_le (hE : IsPerturbation E E') {v : ℝ} {h l : ℕ}
    (H : Linked E v c χ h ω l) (hc : c ∈ Set.Icc (51 / 10 : ℝ) (64 / 10)) (hh : L ≤ h)
    (hl : L ≤ l) {z s r : ℤ → ℝ} (hz : IsChain E E' (block c χ ω L) z s r) :
    |v + 10 * (z 0 - c) ^ 2 + E (z 0) - z 1 - jac * z (-1)| ≤ 21 * (1 / 8 : ℝ) ^ L := by
  have hj := jac_pos
  have hj' := jac_le
  have ht := tiny_pos
  have ht' := tiny_le
  have hω := H.digits
  set βR : ℕ → ℝ := fun n => (block c χ ω L (n + 1)).offset with hβR
  set βL : ℕ → ℝ := fun n => (block c χ ω L (-(n + 1))).offset with hβL
  have hβR' : ∀ n, |βR n| ≤ 50 := fun n => abs_block_offset_le hω hc (by omega)
  have hβL' : ∀ n, |βL n| ≤ 50 := fun n => abs_block_offset_le hω hc (by omega)
  have hR : IsHalfSolution 1 jac E (z 0) βR (fun n => z n) := by
    refine ⟨rfl, fun n => hz.pos_le n, fun n => ?_⟩
    have := hz.pos_reg (n + 1) (βR n) (block_offset (by omega))
    push_cast
    rw [add_sub_cancel_right, show (n : ℤ) + 1 + 1 = n + 2 by ring] at this
    rw [one_mul]
    exact this
  have hL : IsHalfSolution jac 1 E (z 0) βL (fun n => z (-n)) := by
    refine ⟨by simp, fun n => hz.pos_le _, fun n => ?_⟩
    have := hz.pos_reg (-(n + 1)) (βL n) (block_offset (by omega))
    push_cast
    rw [show -((n : ℤ) + 1) + 1 = -n by ring, show -((n : ℤ) + 1) - 1 = -(n + 2) by ring] at this
    linarith
  have hσR : ∀ n : ℕ, s ((n + 1 : ℕ) : ℤ) * (mult + E' (z ((n + 1 : ℕ) : ℤ)) -
      1 * s ((n + 2 : ℕ) : ℤ)) = jac := by
    intro n
    have := hz.stable_reg (n + 1) (βR n) (block_offset (by omega))
    push_cast
    rw [show (n : ℤ) + 1 + 1 = n + 2 by ring] at this
    rw [one_mul]
    exact this
  have hσL : ∀ n : ℕ, r (1 - ((n + 1 : ℕ) : ℤ)) * (mult + E' (z (-((n + 1 : ℕ) : ℤ))) -
      jac * r (1 - ((n + 2 : ℕ) : ℤ))) = 1 := by
    intro n
    have := hz.unstable_reg (-(n + 1)) (βL n) (block_offset (by omega))
    push_cast
    rw [show -((n : ℤ) + 1) + 1 = 1 - (n + 1) by ring] at this
    rw [show 1 - ((n : ℤ) + 2) = -(n + 1) by ring]
    exact this
  have htan := hz.pos_crit 0 c block_zero
  rw [zero_add] at htan
  have hs1 := abs_le.mp (hz.stable_le 1)
  have hr1 := abs_le.mp (hz.unstable_le 0)
  have hE1 := abs_le.mp (hE.abs_deriv_le (z 0))
  have hjr : |jac * r 0| ≤ jac * 1 := by
    rw [abs_mul, abs_of_pos hj]
    gcongr
    exact (hz.unstable_le 0).trans (by norm_num)
  have hjr' := abs_le.mp hjr
  have hz0 : z 0 ∈ Set.Icc (5 : ℝ) (13 / 2) := by
    constructor <;> linarith [hc.1, hc.2]
  have h10 : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), |x| ≤ 10 := by
    intro x hx
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  -- the defect as a function of the position at the critical time
  set D : ℝ → ℝ := fun x => v + 10 * (x - c) ^ 2 + E x - halfSol 1 jac E x βR 1 -
    jac * halfSol jac 1 E x βL 1 with hD
  have hDz : v + 10 * (z 0 - c) ^ 2 + E (z 0) - z 1 - jac * z (-1) = D (z 0) := by
    have e1 := hR.eq_of isCoeff_right hE (halfSol_spec isCoeff_right hE (h10 _ hz0) hβR')
    have e2 := hL.eq_of isCoeff_left hE (halfSol_spec isCoeff_left hE (h10 _ hz0) hβL')
    have e1' := congrFun e1 1
    have e2' := congrFun e2 1
    simp only [Nat.cast_one] at e1' e2'
    simp only [hD]
    rw [← e1', ← e2']
  -- tangency: the critical time is the minimum
  have hmin : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), D (z 0) ≤ D x := by
    intro x hx
    have hR' := halfSol_spec isCoeff_right hE (h10 _ hx) hβR'
    have hL' := halfSol_spec isCoeff_left hE (h10 _ hx) hβL'
    have k1 := IsHalfSolution.abs_sub_slope_le isCoeff_right hE hR hR'
      (σ := fun n => s (n : ℤ)) hσR
      (fun n => (hz.stable_le _).trans (by linarith))
    have k2 := IsHalfSolution.abs_sub_slope_le isCoeff_left hE hL hL'
      (σ := fun n => r (1 - (n : ℤ))) hσL
      (fun n => (hz.unstable_le _).trans (by norm_num))
    simp only [Nat.cast_one, sub_self] at k1 k2
    obtain ⟨e, he1, he2, he⟩ := hE.exists_deriv_eq (z 0) x
    have k3 : |(E' e - E' (z 0)) * (x - z 0)| ≤ tiny * (x - z 0) ^ 2 := by
      have h2 : |e - z 0| ≤ |x - z 0| := by
        rcases le_total (z 0) x with h | h
        · rw [min_eq_left h] at he1
          rw [max_eq_right h] at he2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right h] at he1
          rw [max_eq_left h] at he2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
      rw [abs_mul, ← sq_abs (x - z 0)]
      calc _ ≤ (tiny * |e - z 0|) * |x - z 0| := by
            gcongr
            exact hE.deriv_lipschitz _ _
        _ ≤ (tiny * |x - z 0|) * |x - z 0| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left h2 ht.le
        _ = _ := by ring
    have k1' := abs_le.mp k1
    have k2' := abs_le.mp k2
    have k3' := abs_le.mp k3
    simp only [hD] at hDz ⊢
    rw [← hDz]
    have e1 : v + 10 * (x - c) ^ 2 + E x - halfSol 1 jac E x βR 1 - jac * halfSol jac 1 E x βL 1 -
        (v + 10 * (z 0 - c) ^ 2 + E (z 0) - z 1 - jac * z (-1)) =
        10 * (x - z 0) ^ 2 + (E' e - E' (z 0)) * (x - z 0) -
          (halfSol 1 jac E x βR 1 - z 1 - s 1 * (x - z 0)) -
          jac * (halfSol jac 1 E x βL 1 - z (-1) - r 0 * (x - z 0)) := by
      linear_combination he + (x - z 0) * htan
    have h3 := sq_nonneg (x - z 0)
    have h4 : jac * (halfSol jac 1 E x βL 1 - z (-1) - r 0 * (x - z 0)) ≤
        1 * (tiny * (x - z 0) ^ 2) := by
      calc _ ≤ jac * (tiny * (x - z 0) ^ 2) := by
            gcongr
            exact k2'.2
        _ ≤ _ := by gcongr; linarith
    have h5 : tiny * (x - z 0) ^ 2 ≤ 1 * (x - z 0) ^ 2 := by gcongr; linarith
    have h6 := k1'.2
    have h7 := k3'.1
    linarith
  -- comparison with the hulls
  have hcomp : ∀ x ∈ Set.Icc (5 : ℝ) (13 / 2), ∀ a b, b ≤ 99 →
      |D x - defectAt E v c x (cut h χ a) (cut l ω b)| ≤ 21 * (1 / 8 : ℝ) ^ L := by
    intro x hx a b hb
    have k1 := IsHalfSolution.abs_sub_le_decay_right isCoeff_right hE
      (right_spec hE (h10 _ hx) (cut_le hω hb l)) (halfSol_spec isCoeff_right hE (h10 _ hx) hβR')
      (N := L) (by
        intro n hn
        simp only [hβR]
        rw [block_right (by omega) (by omega), Site.offset, add_sub_cancel_right, Int.toNat_natCast]
        exact rightForcing_congr (l := L) (fun i hi => cut_of_lt (by omega) ω b) (by omega)) L 1
      (by omega)
    have k2 := IsHalfSolution.abs_sub_le_decay_right isCoeff_left hE
      (left_spec hE (h10 _ hx) (cut h χ a)) (halfSol_spec isCoeff_left hE (h10 _ hx) hβL')
      (N := L) (by
        intro n hn
        simp only [hβL]
        rw [block_neg (by omega), Site.offset, show (- -((n : ℤ) + 1) - 1).toNat = n by omega]
        refine leftForcing_congr (l := L) (fun i hi => ?_) hn
        rw [cut_of_lt (by omega), cut_of_lt hi]) L 1 (by omega)
    have e1 : D x - defectAt E v c x (cut h χ a) (cut l ω b) =
        -(halfSol 1 jac E x βR 1 - halfSol 1 jac E x (rightForcing (cut l ω b)) 1) -
          jac * (halfSol jac 1 E x βL 1 - halfSol jac 1 E x (leftForcing (cut h χ a)) 1) := by
      simp only [hD, defectAt, rightVal, leftVal]
      ring
    have h2 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ L := by positivity
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hj]
    calc _ ≤ 20 * (1 / 8 : ℝ) ^ L + (1 / 20) * (20 * (1 / 8 : ℝ) ^ L) := by
          gcongr
          linarith
      _ = _ := by ring
  rw [hDz]
  obtain ⟨x, hx, hlow⟩ := H.low
  have h1 := abs_le.mp (hcomp x hx true 99 le_rfl)
  have h2 := abs_le.mp (hcomp _ hz0 false 0 (Nat.zero_le _))
  have h3 := H.high _ hz0
  have h4 := hmin x hx
  rw [abs_le]
  constructor <;> linarith

end MathlibExt.Dynamics.HenonWanderingDomain
