/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathlibExt.Data.Nat.Choose.CentralBinomWallisBounds
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
open scoped Topology

/-- **An explicit Wallis bound controls each odd weight of the normalized arcsine series.**
For $j \ge 0$ let $k = 2j+1$ and $a_j = (2/\pi)\binom{2j}{j}/(4^j k)$. For every real $t$ with
$-1 < t < 1$, $\sum_{j \ge 0} a_j t^{2j+1} = (2/\pi)\arcsin t$. For every $j$, the scaled weight
$k\sqrt{k}\,a_j$ lies between $C = (2/\pi)^{3/2}$ and $C\sqrt{1+1/k}$, and it tends to $C$ as
$j \to \infty$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.27(a), p. 137, with the coefficient formula in (5.9)–(5.10),
p. 122. The exercise asks for the sharp leading constant and a relative O(1/k) bound. The finite
upper factor √(1+1/k) at every odd k and the normalized limit are derived here; finite-
dimensional majority weights are not identified by this result. -/
theorem arcsine_weight_wallis_bounds :
    let k := fun j : ℕ => (2*j+1:ℝ)
    let a := fun j : ℕ => (2/π)*centralBinomialCoeff j/k j
    let C := (2/π)*sqrt (2/π)
    (∀ t ∈ Set.Ioo (-1:ℝ) 1, (∑' j : ℕ, a j*t^(2*j+1)) = (2/π)*arcsin t) ∧
      (∀ j, C ≤ k j*sqrt (k j)*a j ∧ k j*sqrt (k j)*a j ≤ C*sqrt (1+1/k j)) ∧
        Tendsto (fun j => k j*sqrt (k j)*a j) atTop (𝓝 C) := by
  intro k a C
  have kp j : 0<k j := by dsimp [k]; positivity
  -- Wallis bounds on the central binomial coefficient, normalized by `4 ^ j`.
  have wb j : 2 < k j*centralBinomialCoeff j^2*π ∧
      k j*centralBinomialCoeff j^2*π*(2*k j-1) < 4*k j := by
    obtain ⟨lo,hi⟩ := Nat.two_mul_sixteen_pow_lt_centralBinom_sq_mul_pi_and_lt j
    rw [Nat.centralBinom_eq_two_mul_choose] at lo hi
    have e : centralBinomialCoeff j=((2*j).choose j:ℝ)/4^j := by
      rw [centralBinomialCoeff,pow_mul]; norm_num
    have s16 : (16:ℝ)^j=(4^j)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    have p4 : (0:ℝ)<(4^j)^2 := by positivity
    rw [e,div_pow]; dsimp only [k]
    constructor
    · rw [s16] at lo
      have := (lt_div_iff₀ p4).mpr (by linarith [lo] : 2*(4^j)^2<((2*j).choose j:ℝ)^2*(2*j+1)*π)
      calc (2:ℝ)<((2*j).choose j:ℝ)^2*(2*j+1)*π/(4^j)^2 := this
        _ = _ := by ring
    · rw [s16] at hi
      have hk : (0:ℝ)<2*j+1 := by positivity
      have h' : ((2*j).choose j:ℝ)^2/(4^j)^2*π*(4*j+1)<4 := by
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ p4]; linarith [hi]
      nlinarith [h']
  have key j : k j*sqrt (k j)*a j=(2/π)*sqrt (k j*centralBinomialCoeff j^2) := by
    rw [sqrt_mul (kp j).le,sqrt_sq (centralBinomialCoeff_nonneg j)]; dsimp only [a]
    field_simp [(kp j).ne']
  have pp := pi_pos
  have bnd j : C ≤ k j*sqrt (k j)*a j ∧ k j*sqrt (k j)*a j ≤ C*sqrt (1+1/k j) := by
    obtain ⟨lo,hi⟩ := wb j; have p := kp j
    rw [key]; constructor
    · dsimp only [C]; gcongr; rw [div_le_iff₀ pp]; linarith
    · have ub : k j*centralBinomialCoeff j^2 ≤ (2/π)*(1+1/k j) := by
        rw [show (2/π)*(1+1/k j)=2*(k j+1)/(π*k j) by field_simp,le_div_iff₀ (by positivity)]
        have one : 1 ≤ k j := by dsimp only [k]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        have X0 : 0 ≤ k j*centralBinomialCoeff j^2*π := by positivity
        nlinarith [mul_lt_mul_of_pos_right hi p,X0,(by linarith : 0<2*k j-1)]
      dsimp only [C]; rw [mul_assoc,← sqrt_mul (by positivity : 0≤2/π)]; gcongr
  refine ⟨?_,bnd,?_⟩
  · intro t ht; rw [← arcsinSeries_eq_arcsin ht,arcsinSeries,← tsum_mul_left]
    congr 1; funext j; dsimp [a,k]; push_cast; ring
  · have hk : Tendsto k atTop atTop := by
      dsimp only [k]
      exact tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have t : Tendsto (fun j => 1/k j) atTop (𝓝 0) := by
      simp only [one_div]; exact hk.inv_tendsto_atTop
    have up : Tendsto (fun j => C*sqrt (1+1/k j)) atTop (𝓝 C) := by
      simpa using ((t.const_add 1).sqrt).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun j => (bnd j).1) (fun j => (bnd j).2)

end MathlibExt.Complexity
