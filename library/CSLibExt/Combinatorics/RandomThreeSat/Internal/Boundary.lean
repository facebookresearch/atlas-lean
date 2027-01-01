/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Poisson
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bounds for the incoming boundary of the finite degree table
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

open Finset

-- The real scale denominator is positive.
theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

-- The real clock denominator is positive.
theorem clock_pos : (0 : ℝ) < clock := by norm_num [clock]

/-- Convert an integer clock reading to a real value. -/
def time (a : ℕ) : ℝ := a / (clock : ℝ)

/-- Exponential factor of the uncontrolled profile. -/
def gaussian (x : ℝ) : ℝ := Real.exp (-(q * x ^ 2))

/-- Factorial weight of a signed degree pair. -/
def factor (i j : ℕ) : ℝ := mu ^ (i + j) / ((i.factorial : ℝ) * j.factorial)

/-- Degree profile used outside the stored square before density rescaling. -/
def uncut (x : ℝ) (i j : ℕ) : ℝ := gaussian x * factor i j

-- The factorial weight of each degree pair is positive.
theorem factor_pos (i j : ℕ) : 0 < factor i j := by
  have := mu_pos
  unfold factor
  positivity

-- The uncontrolled profile starts at the product Poisson law.
theorem uncut_one (i j : ℕ) : uncut 1 i j = freq i * freq j := by
  simp only [uncut, gaussian, one_pow, mul_one, q_eq, two_mul, Real.exp_neg, Real.exp_add,
    freq, factor, pow_add]
  ring

private theorem expTerms_bounds (a n : ℕ) :
    ((expTerms a n).1 : ℝ) ≤ scale * ((q * time a ^ 2) ^ n / n.factorial) ∧
    ((expTerms a n).2 : ℝ) ≤ scale *
      ∑ i ∈ range (n + 1), (q * time a ^ 2) ^ i / i.factorial := by
  induction n with
  | zero => simp [expTerms]
  | succ n ih =>
    have hclock := clock_pos
    have hf : 0 < (n.factorial : ℝ) := by positivity
    have he : ((expTerms a (n + 1)).1 : ℝ) ≤
        scale * ((q * time a ^ 2) ^ (n + 1) / (n + 1).factorial) := by
      rw [expTerms]
      dsimp only
      refine Nat.cast_div_le.trans ?_
      push_cast
      calc
        _ ≤ (scale * ((q * time a ^ 2) ^ n / n.factorial) * 264 * (a : ℝ) ^ 2) /
            (25 * ((n : ℝ) + 1) * (clock : ℝ) ^ 2) := by
          gcongr
          exact ih.1
        _ = _ := by
          rw [pow_succ (q * time a ^ 2), Nat.factorial_succ]
          push_cast
          generalize (q * time a ^ 2) ^ n = z
          unfold q time
          rw [div_pow]
          field_simp
    refine ⟨he, ?_⟩
    have hh : (expTerms a (n + 1)).2 = (expTerms a n).2 + (expTerms a (n + 1)).1 := by
      rw [expTerms]
    rw [hh, Nat.cast_add, sum_range_succ, mul_add]
    exact add_le_add ih.2 he

-- The rounded exponential computation dominates the Gaussian factor.
theorem upper_poissonBase (a : ℕ) : gaussian (time a) ≤ (poissonBase a : ℝ) / scale := by
  have hs := scale_pos
  have ht : 0 < (expTerms a 64).2 := by
    have hp (n : ℕ) : 0 < (expTerms a n).2 := by
      induction n with
      | zero => exact_mod_cast hs
      | succ n ih => rw [expTerms]; exact Nat.add_pos_left ih _
    exact hp _
  have hu := (expTerms_bounds a 64).2.trans (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (mul_nonneg q_pos.le (sq_nonneg (time a))) _) hs.le)
  have hround : (scale : ℝ)^2 ≤ ((expTerms a 64).2 : ℝ) * (poissonBase a : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (scale^2) ht).le
  unfold gaussian
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := hround.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, one_mul, mul_comm (poissonBase a : ℝ)]
  apply le_of_mul_le_mul_left _ hs
  simpa only [sq, mul_assoc] using h

-- The initial integer entry bounds the uncontrolled profile at a knot.
theorem initial_upper (a i j : ℕ) :
    uncut (time a) i j ≤ (initial (poissonBase a) i j : ℝ) / scale := by
  have hs := scale_pos
  have hi : 0 < (i.factorial : ℝ) := by positivity
  have hj : 0 < (j.factorial : ℝ) := by positivity
  have h : (poissonBase a : ℝ) * 132 ^ (i+j) ≤
      (25 ^ (i+j) * i.factorial * j.factorial : ℝ) * (initial (poissonBase a) i j : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (poissonBase a * 132 ^ (i+j))
      (by positivity : 0 < 25^(i+j) * i.factorial * j.factorial)).le
  refine (mul_le_mul_of_nonneg_right (upper_poissonBase a) (factor_pos i j).le).trans ?_
  unfold factor mu
  rw [div_pow]
  field_simp
  linarith

-- Derivative of the Gaussian factor at an arbitrary clock value.
theorem hasDerivAt_gaussian (x : ℝ) :
    HasDerivAt gaussian (gaussian x * (-2 * q * x)) x := by
  convert ((hasDerivAt_pow 2 x).const_mul q).neg.exp using 1
  · rfl
  · simp [gaussian]
    ring

private theorem gaussian_convex : ConvexOn ℝ (Set.Ici (1/4 : ℝ)) gaussian := by
  have hd : deriv gaussian = fun x => gaussian x * (-2 * q * x) :=
    funext fun x => (hasDerivAt_gaussian x).deriv
  have hdd (x : ℝ) : HasDerivAt (deriv gaussian)
      (gaussian x * ((-2 * q * x)^2 - 2 * q)) x := by
    rw [hd]
    convert (hasDerivAt_gaussian x).mul ((hasDerivAt_id' x).const_mul (-2 * q)) using 1
    simp
    ring
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
    (fun x _ => (hasDerivAt_gaussian x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hdd x).differentiableAt.differentiableWithinAt)
  intro x hx
  change 0 ≤ deriv (deriv gaussian) x
  rw [(hdd x).deriv]
  apply mul_nonneg (Real.exp_pos _).le
  have hx' : (1/4 : ℝ) ≤ x := hx
  unfold q
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hx' 2]

-- For `max i j > 16` and both knots at least `1/4`, the scaled chord bounds the profile at
-- convex combinations of the knots.
theorem uncut_le_entry {s : Slab} (ha : 1 / 4 ≤ time s.a) (hb : 1 / 4 ≤ time s.b)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    {i j : ℕ} (hij : 16 < max i j) :
    uncut (u * time s.a + v * time s.b) i j ≤ (s.entry i j).eval u v / scale := by
  have h := gaussian_convex.2 (show time s.a ∈ Set.Ici (1/4 : ℝ) from ha)
    (show time s.b ∈ Set.Ici (1/4 : ℝ) from hb) hu hv huv
  simp only [smul_eq_mul] at h
  calc
    _ ≤ u * uncut (time s.a) i j + v * uncut (time s.b) i j := by
      unfold uncut
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right h (factor_pos i j).le
    _ ≤ u * ((initial (poissonBase s.a) i j : ℝ) / scale) +
        v * ((initial (poissonBase s.b) i j : ℝ) / scale) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (initial_upper _ _ _) hu)
        (mul_le_mul_of_nonneg_left (initial_upper _ _ _) hv)
    _ = _ := by
      simp only [Slab.entry, show max i j > 16 from hij, ↓reduceIte]
      unfold Curve.eval
      push_cast
      conv_lhs => rw [← mul_one (_ + _), ← one_pow 3, ← huv]
      ring

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
