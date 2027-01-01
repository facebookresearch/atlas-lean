/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Boundedness of the pending prices
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Filter Topology Occupancy Finset

variable {n : ℕ} {x : Census n} {L : Toll} {m M B : ℝ}

-- The value of an affine charge at quiet states does not use its pending prices.
private theorem eval_quiet (x : Census n) (h : x.Quiet) (L : Toll) :
    L.eval x = L.base + L.two*x.a + L.three*x.b + x.score L.test := by
  obtain ⟨ha,hb,hc⟩ := h.zero
  simp [Toll.eval,ha,hb,hc]

-- Setting the pending prices does not change any value at a quiet census.
theorem priced_eval (y : Census n) (h : x.Quiet) (L : Toll) :
    (y.priced L).eval x = L.eval x := by rw [eval_quiet _ h,eval_quiet _ h]; rfl

-- At an interior census with positive `m` and population, mass is positive and the branching
-- inequality is strict.
theorem Interior.subcritical (hi : x.Interior m M) (hm : 0 < m) (hn : 0 < (n : ℝ)) :
    0 < (x.mass:ℝ) ∧ 2*(x.a:ℝ)*x.score opp < (x.mass:ℝ)^2 := by
  have h := (mul_pos hm hn).trans_le hi.lower
  exact ⟨h,hi.gap.trans_lt (by nlinarith only [mul_pos hm (pow_pos h 2)])⟩

/-- Coefficients prescribed independently of pending prices. -/
structure InputBound (L : Toll) (B : ℝ) : Prop where
  /-- Bound for the binary charge. -/
  two : |L.two| ≤ B
  /-- Bound for the ternary charge. -/
  three : |L.three| ≤ B
  /-- Uniform bound for every free degree pair. -/
  test : ∀ i j, |L.test i j| ≤ B

/-- Price allowance in terms of interior parameters and the input coefficient bound. -/
def priceBound (m M B : ℝ) := 1 + 5*B + (4*B + 5*B*(M/m))/m

private theorem mass_real (h : x.Quiet) : (x.mass:ℝ) = 2*(x.a:ℝ)+3*x.b := by simp [mass,h.2]

private theorem sum_abs {f : TestFn} {b : ℝ} (x : Census n)
    (hf : ∀ i j, |f i j| ≤ ((i : ℝ) + j) * b) : |x.score f| ≤ x.volume*b := by
  rw [score,volume,score,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hf _ _)

private theorem price_dust (hb : x.Balanced) (hq : x.Quiet) (he : x.Equilibrium L)
    (hL : InputBound L B) (h : 0 < (x.mass : ℝ)) : |L.dust| ≤ 2*B := by
  have hv : x.volume = (x.mass:ℝ) := by rw [hb,supply_real,hq.1,Nat.cast_zero,zero_add]
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h,← abs_mul,he.dust, abs_of_pos h,← hv]
  apply sum_abs
  intro i j
  have hd (a b : ℕ) : |L.test a b - L.test i j| ≤ 2*B := by
    rw [two_mul]; exact (abs_sub _ _).trans (add_le_add (hL.test _ _) (hL.test _ _))
  unfold transfer
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (hd _ _) (Nat.cast_nonneg _))

private theorem price_good (hq : x.Quiet) (he : x.Equilibrium L) (hL : InputBound L B)
    (h : 0 < (x.mass : ℝ)) (hd : |L.dust| ≤ 2 * B) : |L.good| ≤ 5*B := by
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h,← abs_mul,he.good,abs_of_pos h,mass_real hq]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul (2*(x.a:ℝ)),abs_mul (3*(x.b:ℝ)),abs_of_nonneg (show 0 ≤ 2*(x.a:ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ 3*(x.b:ℝ) by positivity),add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (abs_sub _ _).trans (by linarith [hL.two,abs_nonneg L.two])
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [hL.three]

private theorem same_bound (hi : x.Interior m M) (hm : 0 < m) (hM : 0 < M) :
    |x.score same| ≤ M/m * x.mass := by
  have ht : |x.score same| ≤ x.score (fun i j => ((i:ℝ)+j)^5) := by
    unfold score
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    generalize x.d v true = i
    generalize x.d v false = j
    unfold same
    split
    · rw [abs_zero]; positivity
    · rename_i h
      have ha : (1:ℝ) ≤ (i:ℝ)+j := by exact_mod_cast (by omega : 1 ≤ i+j)
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (pow_le_pow_right₀ ha (by decide : 2 ≤ 5))
      have hi' : ((i-1:ℕ):ℝ) ≤ i := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hj' : ((j-1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  refine ht.trans (hi.moment.trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_left hi.lower hM.le]

private theorem price_bad (hb : x.Balanced) (hq : x.Quiet) (he : x.Equilibrium L)
    (hL : InputBound L B) (hi : x.Interior m M) (hm : 0 < m) (hM : 0 < M)
    (h : 0 < (x.mass : ℝ)) (hg : |L.good| ≤ 5 * B) : |L.bad| ≤ (4*B + 5*B*(M/m))/m := by
  have hv : x.volume = (x.mass:ℝ) := by rw [hb,supply_real,hq.1,Nat.cast_zero,zero_add]
  have hr : |x.score (removal L.test)| ≤ (x.mass:ℝ)*B := by
    rw [← hv]
    apply sum_abs
    intro i j; rw [removal,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+j)]
    exact mul_le_mul_of_nonneg_left (hL.test _ _) (by positivity)
  have hb₀ := (abs_nonneg _).trans hL.two
  have ha : 2*(x.a:ℝ) ≤ x.mass := by rw [mass_real hq]; exact le_add_of_nonneg_right (by positivity)
  have hc : 3*(x.b:ℝ) ≤ x.mass := by rw [mass_real hq]; exact le_add_of_nonneg_left (by positivity)
  have he' : ((x.mass:ℝ)^2 - 2*x.a*x.score opp)*L.bad =
      3*x.b*x.mass*(L.two-L.three) + 2*x.a*(-(x.mass:ℝ)*L.two + x.score same*L.good -
        x.score (removal L.test)) := by linarith only [he.bad]
  have hd : m*(x.mass:ℝ)^2 ≤ (x.mass:ℝ)^2 - 2*x.a*x.score opp := by linarith only [hi.gap]
  have h₁ : |3*x.b*x.mass*(L.two-L.three)| ≤ (x.mass:ℝ)*x.mass*(2*B) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3*x.b*x.mass)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc h.le)
      ((abs_sub _ _).trans (by linarith [hL.two,hL.three])) (abs_nonneg _) (by positivity)
  have h₂ : |-(x.mass:ℝ)*L.two + x.score same*L.good - x.score (removal L.test)| ≤
      (x.mass:ℝ)*B + M/m*x.mass*(5*B) + x.mass*B := by
    apply le_trans (abs_sub _ _)
    refine add_le_add ((abs_add_le _ _).trans ?_) hr
    rw [abs_mul,abs_neg,abs_of_pos h,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hL.two h.le)
      (mul_le_mul (same_bound hi hm hM) hg (abs_nonneg _) (by positivity))
  have h₃ := mul_le_mul ha h₂ (abs_nonneg _) h.le
  have hf := congrArg abs he'
  rw [abs_mul,abs_of_nonneg ((show 0 ≤ m*(x.mass:ℝ)^2 by positivity).trans hd)] at hf
  have hh := hf.trans_le (abs_add_le _ _)
  rw [abs_mul (2*(x.a:ℝ)),abs_of_nonneg (show 0 ≤ 2*(x.a:ℝ) by positivity)] at hh
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ (pow_pos h 2)
  linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg L.bad),hh,h₁,h₃]

-- For a balanced quiet interior census with positive `m`, `M` and population, the input bound
-- gives bounded equilibrium prices.
theorem Interior.prices (hi : x.Interior m M) (hb : x.Balanced) (hq : x.Quiet)
    (hm : 0 < m) (hM : 0 < M) (hn : 0 < (n : ℝ)) (hL : InputBound L B) :
    x.Equilibrium (x.priced L) ∧ (x.priced L).Bounded (priceBound m M B) := by
  obtain ⟨h,hh⟩ := hi.subcritical hm hn
  have he := priced_equilibrium L h hh
  have hl : InputBound (x.priced L) B := ⟨hL.two,hL.three,hL.test⟩
  have hd := price_dust hb hq he hl h
  have hg := price_good hq he hl h hd
  have hn' := price_bad hb hq he hl hi hm hM h hg
  have hB := (abs_nonneg _).trans hL.two
  have h₀ : 0 ≤ (4*B+5*B*(M/m))/m := by positivity
  have h₁ : 5*B ≤ priceBound m M B := by unfold priceBound; linarith
  have h₂ : B ≤ priceBound m M B := by linarith
  refine ⟨he,?_,hl.two.trans h₂,hl.three.trans h₂,hg.trans h₁,hn'.trans ?_,hd.trans ?_,
    fun i j => (hl.test i j).trans h₂⟩
  all_goals unfold priceBound; linarith

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
