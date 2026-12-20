/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open scoped BigOperators
open Finset Real Filter
open scoped Topology

/-- **The singleton Walsh energy of an indicator is at most twice its logarithmic cost.**
Let $a$ be the uniform probability of a Boolean cube event and $W$ the sum of squared
singleton coefficients of its zero-one indicator. For $0<r\le1$ one has
$rW\le a^{2/(1+r)}-a^2$. Consequently $W\le2a^2\log(1/a)$ over the whole range of
probabilities, with the zero-density right side interpreted as zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.18(a–b), p. 273, which asks for a bound at each correlation
and the constant-two Level-1 inequality for Boolean indicators. Both estimates, including
densities zero and one, are proved here from the existing small-set expansion inequality; no
asymptotic example establishing optimality is claimed. -/
theorem sharp_indicator_singleton_energy {n : ℕ} (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    let a := 𝔼 x, f x
    let W := ∑ S with S.card = 1, (boolFourierCoeff n f S)^2
    (∀ r ∈ Set.Ioc (0:ℝ) 1, r*W ≤ a^(2/(1+r))-a^2) ∧ W ≤ 2*a^2*log (1/a) := by
  classical
  intro a W
  have nonneg x : 0≤f x := by rcases hf x with h|h <;> simp [h]
  have ha : 0≤a := expect_nonneg fun x _ => nonneg x
  have finite (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) : r*W ≤ a^(2/(1+r))-a^2 := by
    have upper := boolNoiseStab_le_rpow_of_indicator hr.1.le hr.2 hf
    rw [boolNoiseStab_eq_sum] at upper
    let u (S : Finset (Fin n)) := r^S.card*(boolFourierCoeff n f S)^2
    have part := sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => S.card=1) u
    have first : (∑ S with S.card=1,u S)=r*W := by
      dsimp only [W]; rw [mul_sum]; apply sum_congr rfl; intro S h; simp [u,(mem_filter.mp h).2]
    have rest := single_le_sum (f := u) (fun S _ => mul_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _))
      (a := ∅)
      (s := univ.filter (fun S : Finset (Fin n) => ¬S.card=1)) (by simp)
    change (∑ S,u S) ≤ _ at upper
    have emp : u ∅=a^2 := by simp [u,a,boolFourierCoeff_empty,expect_eq_sum_div_two_pow]
    rw [emp] at rest; linarith only [first,rest,part,upper]
  refine ⟨finite,?_⟩
  rcases ha.eq_or_lt with hz|hp
  · have t := finite 1 ⟨by norm_num,le_rfl⟩; rw [← hz] at t ⊢; norm_num at t ⊢; exact t
  · let g (r : ℝ) := a^(2/(1+r))
    have d : HasDerivAt g (-(2*a^2*log a)) 0 := by
      have ex := (hasDerivAt_const (0:ℝ) (2:ℝ)).div ((hasDerivAt_id (0:ℝ)).const_add 1)
        (by norm_num)
      convert ex.const_rpow hp using 1 <;> norm_num [g]; ring
    have sub : Set.Ioi (0:ℝ) ⊆ {0}ᶜ := fun _ h => ne_of_gt h
    have lim := d.tendsto_slope.mono_left (nhdsWithin_mono _ sub)
    have bound : ∀ᶠ r in 𝓝[>] (0:ℝ), W ≤ slope g 0 r := by
      have lt1 := gt_mem_nhds (by norm_num : (0:ℝ)<1)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds lt1] with r hr hi
      rw [slope_def_field]; simp only [sub_zero]; apply (le_div_iff₀ hr).mpr
      have t := finite r ⟨hr,hi.le⟩; simpa [g,mul_comm] using t
    simpa only [one_div,log_inv,mul_neg] using le_of_tendsto_of_tendsto tendsto_const_nhds lim bound

end BooleanCube
