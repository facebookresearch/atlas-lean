/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import MathlibExt.Probability.MarkovChain.FiniteJumpObservables
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-time moments for stochastic jump kinetics

`StochasticCRN.path` uses the jump–hold law. At a positive total rate `q`, the successive
mark intervals have lengths given by the propensities divided by `q`. These are the masses
of `reactionPMF`, independently of the unit exponential clock divided by `q`. At zero total
rate the chain stays put. In the convention that a firing subtracts a stoichiometric column,
that column is the source minus the product.

## References

The ATLAS page *Finite-time p-th moment bound for jump kinetics* credits Stefan Engblom,
"On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239,
<https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Assumption 4.1,
Proposition 4.1, Theorem 4.5 and Example 4.2 (not read; unverified).
-/

open Finset MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace Domains.Biology.SystemsBiology.FiniteTimeJumpMoments

variable {S I : Type*} [Fintype I]

-- The product term in L(W^(n+1) * W) costs only a second moment of the jumps.
private lemma product_bound (N : StochasticCRN S I) (W : (S → ℕ) → ℝ) (hW : ∀ x, 0 ≤ W x)
    {J E : ℝ} (hJ : 0 ≤ J) (x : S → ℕ)
    (hj : ∀ j, N.propensity j x ≠ 0 → |W (N.jump j x) - W x| ≤ J)
    (he : (∑ j, N.propensity j x * (W (N.jump j x) - W x) ^ 2) ≤ E * max 1 (W x) ^ 2)
    (n : ℕ) :
    (∑ j, N.propensity j x * (W (N.jump j x) ^ (n + 1) - W x ^ (n + 1)) *
      (W (N.jump j x) - W x)) ≤
      ((n + 1 : ℝ) * (1 + J) ^ n * E) * max 1 (W x) ^ (n + 2) := by
  let u := max 1 (W x)
  have hu : 1 ≤ u := le_max_left _ _
  have hu₀ := zero_le_one.trans hu
  let D := (n + 1 : ℝ) * ((1 + J) * u) ^ n
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ D * (∑ j, N.propensity j x * (W (N.jump j x) - W x) ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      by_cases h : N.propensity j x = 0
      · simp [h]
      have hm : max |W (N.jump j x)| |W x| ≤ (1 + J) * u := by
        rw [abs_of_nonneg (hW _), abs_of_nonneg (hW _), add_mul, one_mul]
        have hw : W x ≤ u := le_max_right _ _
        have hz := (le_abs_self _).trans (hj j h)
        have hb := le_mul_of_one_le_right hJ hu
        exact max_le (by linarith) (by linarith)
      have hh := abs_pow_sub_pow_le (W (N.jump j x)) (W x) (n + 1)
      rw [Nat.add_sub_cancel, Nat.cast_succ] at hh
      have hmax := pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hm n
      have hi := hh.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (N.propensity_nonneg j x)]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
        (N.propensity_nonneg j x)) (abs_nonneg _)).trans_eq ?_
      rw [← sq_abs (W (N.jump j x) - W x)]
      unfold D
      ring
    _ ≤ D * (E * u ^ 2) := mul_le_mul_of_nonneg_left he hD
    _ = _ := by unfold D u; rw [mul_pow, pow_add]; ring

-- Choose the coefficient before the rate functions, the state and the time. The majorant
-- max(1,W)^p avoids changing the initial factor to (1+W)^p.
private lemma power_bound (p : ℕ) (hp : 1 ≤ p) {D E J : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : StochasticCRN S I) (W : (S → ℕ) → ℝ),
      (∀ x, 0 ≤ W x) →
      (∀ x j, N.propensity j x ≠ 0 → |W (N.jump j x) - W x| ≤ J) →
      (∀ x, N.generator W x ≤ D * max 1 (W x)) →
      (∀ x, (∑ j, N.propensity j x * (W (N.jump j x) - W x) ^ 2) ≤ E * max 1 (W x) ^ 2) →
      ∀ x, N.generator (fun y => W y ^ p) x ≤ C * max 1 (W x) ^ p := by
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨D, hD, fun N W _ _ hd _ x => ?_⟩
    simpa using hd x
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨C, hC, hi⟩ := ih
    refine ⟨D + C + (n + 1 : ℝ) * (1 + J) ^ n * E, by positivity, fun N W hW hj hd he x => ?_⟩
    let u := max 1 (W x)
    have hu : W x ≤ u := le_max_right _ _
    have hu₀ := (hW x).trans hu
    have h1 := mul_le_mul (pow_le_pow_left₀ (hW x) hu (n + 1)) le_rfl
      (mul_nonneg hD hu₀) (pow_nonneg hu₀ (n + 1))
    have h2 := mul_le_mul hu le_rfl (mul_nonneg hC (pow_nonneg hu₀ (n + 1))) hu₀
    have hl := (mul_le_mul_of_nonneg_left (hd x) (pow_nonneg (hW x) (n + 1))).trans h1
    have hr := (mul_le_mul_of_nonneg_left (hi N W hW hj hd he x) (hW x)).trans h2
    have heq := FiniteJump.generator_mul_sub (fun y j => N.propensity j y)
      (fun y j => N.jump j y) (fun y => W y ^ (n + 1)) W x
    change N.generator (fun y => W y ^ (n + 1) * W y) x - W x ^ (n + 1) * N.generator W x -
      W x * N.generator (fun y => W y ^ (n + 1)) x = _ at heq
    have hc := heq.le.trans (product_bound N W hW hJ x (hj x) (he x) n)
    simp only [u, pow_succ] at hc hl hr ⊢
    linarith only [hc, hl, hr]

variable [Fintype S]

private lemma path_bound (N : StochasticCRN S I) (W : (S → ℕ) → ℝ)
    (hw : ∀ x, (∑ i, (x i : ℝ)) ≤ W x) {p : ℕ} (hp : 1 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, N.generator (fun y => W y ^ p) x ≤ C * max 1 (W x) ^ p)
    (x : S → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ ω, ENNReal.ofReal (W (N.path x ω t) ^ p) ∂N.inputMeasure) ≤
      ENNReal.ofReal ((W x ^ p + 1) * Real.exp (C * t) - 1) := by
  have h0 (y) : 0 ≤ W y := (sum_nonneg fun _ _ => Nat.cast_nonneg _).trans (hw y)
  have hm (y) : max 1 (W y) ^ p ≤ W y ^ p + 1 := by
    rw [max_pow_of_nonneg zero_le_one (h0 y), one_pow, add_comm]
    exact max_le_add_of_nonneg zero_le_one (pow_nonneg (h0 y) _)
  let V : (S → ℕ) → ℝ≥0 := fun y => ⟨W y ^ p + 1, add_nonneg (pow_nonneg (h0 y) p) zero_le_one⟩
  have hco (y) : (∑ i, (y i : ℝ)) ≤ (V y : ℝ) := by
    have hle : max 1 (W y) ≤ max 1 (W y) ^ p := by
      simpa using pow_le_pow_right₀ (le_max_left 1 (W y)) hp
    exact (hw y).trans ((le_max_right _ _).trans (hle.trans (hm y)))
  have hg (y) : N.generator (fun z => (V z : ℝ)) y ≤ C * V y := by
    change N.generator (fun z => W z ^ p + 1) y ≤ C * (W y ^ p + 1)
    rw [N.generator_add_const]
    exact (hd y).trans (mul_le_mul_of_nonneg_left (hm y) hC)
  have he := N.lintegral_path_le V hC hg (N.bddRate_of_coercive _ hco) x ht
  have hv (y) : (V y : ℝ≥0∞) = ENNReal.ofReal (W y ^ p) + 1 := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (W y ^ p + 1) = _
    rw [ENNReal.ofReal_add (pow_nonneg (h0 y) p) zero_le_one, ENNReal.ofReal_one]
  have h1 : 1 ≤ (W x ^ p + 1) * Real.exp (C * t) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (pow_nonneg (h0 x) p))
      (Real.one_le_exp (mul_nonneg hC ht))
  simp_rw [hv] at he
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at he
  apply ENNReal.le_of_add_le_add_right (ENNReal.one_ne_top)
  refine he.trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (pow_nonneg (h0 x) p) zero_le_one,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) zero_le_one,
    sub_add_cancel, mul_comm]

/-- For a finite reaction network with positive weights `l` of minimum one, write `W` for
its weighted count and `z` for its signed weighted jumps (product minus source). Assume
that the weighted drift is at most `A + αW` and half the rate of squared weighted jumps
is at most `B + β₁W + β₂W²` at every state, with `A,B,β₁ > 0`, `β₂ ≥ 0` and arbitrary `α`.

For each integer `p ≥ 1`, the expected `p`-th power of the weighted count from `x` at
`t ≥ 0` is at most `(W(x)^p + 1) exp(Ct) - 1`. The constant `C` may depend on the five
growth constants, `p` and the fixed weighted jumps `z`, not on the rates, `x` or `t`.
The jump dependence matters for `p > 2`: a jump of size `m ≥ 1` at rate `1/m²` has bounded
drift and squared jump rate but contributes `m^(p-2)` to the generator of `W^p` at zero.

Source: Stefan Engblom, *On the Stability of Stochastic Jump Kinetics*, Applied Mathematics
05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in
arXiv:1202.3892: Assumption 4.1 and Theorem 4.5 (not read; unverified). -/
public theorem finite_time_moment_bound (l : S → ℝ) (hl : IsLeast (Set.range l) 1) (z : I → ℝ)
    (A α B β₁ β₂ : ℝ) (hA : 0 < A) (hB : 0 < B) (h₁ : 0 < β₁) (h₂ : 0 ≤ β₂)
    (p : ℕ) (hp : 1 ≤ p) :
    let W := fun x : S → ℕ => ∑ i, l i * (x i : ℝ)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : StochasticCRN S I,
      (∀ j, (∑ i, l i * ((N.network.prod j i : ℝ) - N.network.src j i)) = z j) →
      (∀ y, (∑ j, N.propensity j y * z j) ≤ A + α * W y) →
      (∀ y, (∑ j, N.propensity j y * z j ^ 2) / 2 ≤ B + β₁ * W y + β₂ * W y ^ 2) →
      ∀ x t, 0 ≤ t → (∫⁻ ω, ENNReal.ofReal (W (N.path x ω t) ^ p) ∂N.inputMeasure) ≤
        ENNReal.ofReal ((W x ^ p + 1) * Real.exp (C * t) - 1) := by
  intro W
  have hw (x) : (∑ i, (x i : ℝ)) ≤ W x :=
    sum_le_sum fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (hl.2 (Set.mem_range_self i))
  have h0 (x) : 0 ≤ W x := (sum_nonneg fun _ _ => Nat.cast_nonneg _).trans (hw x)
  obtain ⟨J, hj⟩ := Finite.bddAbove_range (fun j => |z j|)
  obtain ⟨C, hC, hgen⟩ := power_bound (S := S) (I := I) p hp
    (show 0 ≤ A + |α| by positivity) (show 0 ≤ 2 * (B + β₁ + β₂) by positivity)
    (le_max_right J 0)
  refine ⟨C, hC, fun N hz hd hs x t ht => path_bound N W hw hp hC ?_ x ht⟩
  -- Cast natural subtraction only on channels with enough reactants.
  have hjump (y) (j) (h : N.propensity j y ≠ 0) : W (N.jump j y) - W y = z j := by
    have hy : N.network.src j ≤ y := by_contra fun hn => h (N.propensity_eq_zero j y hn)
    unfold W
    rw [← sum_sub_distrib, ← hz j]
    refine sum_congr rfl fun i _ => ?_
    simp only [StochasticCRN.jump, Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub (hy i)]
    ring
  have hsum (y) (f : ℝ → ℝ) : (∑ j, N.propensity j y * f (W (N.jump j y) - W y)) =
      ∑ j, N.propensity j y * f (z j) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : N.propensity j y = 0
    · simp [h]
    · rw [hjump y j h]
  apply hgen N W h0
  · intro y j h
    rw [hjump y j h]
    exact (hj (Set.mem_range_self j)).trans (le_max_left _ _)
  · intro y
    refine (hsum y id).le.trans ((hd y).trans ?_)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hA.le (le_max_left _ _))
      (mul_le_mul (le_abs_self _) (le_max_right _ _) (h0 y) (abs_nonneg _))
  · intro y
    refine (hsum y (fun u => u ^ 2)).le.trans ?_
    have hu : 1 ≤ max 1 (W y) := le_max_left _ _
    have hsq := one_le_pow₀ hu (n := 2)
    have hlin : W y ≤ max 1 (W y) ^ 2 := (le_max_right 1 (W y)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ 2))
    linarith only [hs y, le_mul_of_one_le_right hB.le hsq, mul_le_mul_of_nonneg_left hlin h₁.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 y) (le_max_right 1 (W y)) 2) h₂]

end Domains.Biology.SystemsBiology.FiniteTimeJumpMoments
