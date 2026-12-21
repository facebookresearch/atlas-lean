/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private lemma regret {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (hs : v ≠ 0 → u ≠ 0) :
    v * (log u - log v) ≤ u - v := by
  rcases hv.eq_or_lt with z | h
  · simpa [← z] using hu
  have e := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos
    (div_pos (lt_of_le_of_ne hu (Ne.symm (hs h.ne'))) h)) h.le
  rw [log_div (hs h.ne') h.ne',sub_mul (u/v) 1,div_mul_cancel₀ _ h.ne',one_mul] at e; linarith

/-- **Discriminator representation of Jensen–Shannon divergence.** For two probability laws
$p,q$ on a finite alphabet let $J$ be the sum, in nats, of their divergences to their midpoint.
Score a discriminator $h$ by $\sum_x[p_x\log h_x+q_x\log(1-h_x)]$. Its predictions must lie
in $[0,1]$, with $h_x>0$ wherever $p_x>0$ and $h_x<1$ wherever $q_x>0$. The greatest score is
$J-2\log2$. It is attained by $h_x=p_x/(p_x+q_x)$ at every positive-mass atom; on a common
zero atom the prediction does not matter. Zero-weight terms are counted as zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.13, Example 7.5, pp. 149–150, gives the variational score for
open-interval predictions. With the sum normalization (7.8), p. 117, substituting $g=\log(2h)$ in
the first display gives two copies of $\log 2$, not one as in the reparametrized display. This
formalization proves the exact maximum and exhibits an optimizer allowing supported boundary
predictions.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem variational_bernoulli_discriminator {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let valid := fun h : X → ℝ => ∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧
      (p x ≠ 0 → h x ≠ 0) ∧ (q x ≠ 0 → 1 - h x ≠ 0)
    let score := fun h : X → ℝ => ∑ x, (p x * log (h x) + q x * log (1 - h x))
    let J := ∑ x, (p x * log (2*p x/(p x+q x)) + q x * log (2*q x/(p x+q x)))
    let opt := fun x => p x/(p x+q x)
    valid opt ∧ score opt = J - 2*log 2 ∧ IsGreatest (score '' {h | valid h}) (J - 2*log 2) := by
  classical
  intro valid score J opt
  have pair (x) (hs : p x+q x ≠ 0) : 1-opt x = q x/(p x+q x) := by dsimp [opt]; field_simp; ring
  have zero (x) (h : p x+q x = 0) : p x = 0 ∧ q x = 0 := by constructor <;> linarith [hp x,hq x]
  have vo : valid opt := by
    intro x; by_cases h : p x+q x = 0
    · simp [opt,(zero x h).1,(zero x h).2]
    have pos := lt_of_le_of_ne (add_nonneg (hp x) (hq x)) (Ne.symm h)
    exact ⟨div_nonneg (hp x) pos.le, (div_le_one pos).mpr (le_add_of_nonneg_right (hq x)),
      fun z => div_ne_zero z h,fun z => by rw [pair x h]; exact div_ne_zero z h⟩
  have val : J = score opt + 2*log 2 := by
    have eq x : p x*log (2*p x/(p x+q x)) + q x*log (2*q x/(p x+q x)) =
        p x*log (opt x) + q x*log (1-opt x) + (p x+q x)*log 2 := by
      by_cases h : p x+q x = 0
      · simp [(zero x h).1,(zero x h).2]
      have log2 (u : ℝ) : u*log (2*u/(p x+q x)) = u*log (u/(p x+q x))+u*log 2 := by
        by_cases z : u = 0
        · simp [z]
        · rw [mul_div_assoc,log_mul (by norm_num) (div_ne_zero z h)]; ring
      rw [log2,log2,pair x h]; dsimp only [opt]; ring
    dsimp only [J]; simp_rw [eq]; dsimp only [score]
    simp only [sum_add_distrib,← sum_mul,pn,qn]; ring
  have best (h) (vh : valid h) : score h ≤ score opt := by
    apply sum_le_sum; intro x _; by_cases z : p x+q x = 0
    · simp [(zero x z).1,(zero x z).2]
    have hs := lt_of_le_of_ne (add_nonneg (hp x) (hq x)) (Ne.symm z)
    obtain ⟨h0,h1,ap,aq⟩ := vh x
    have p' := regret (vo x).1 h0 (fun t => ap (fun e => t (by simp [opt,e])))
    have q' := regret (sub_nonneg.mpr (vo x).2.1) (sub_nonneg.mpr h1)
      (fun t => aq (fun e => t (by rw [pair x z,e,zero_div])))
    have lhs : (p x+q x)*opt x = p x := mul_div_cancel₀ _ z
    have rhs : (p x+q x)*(1-opt x) = q x := by rw [pair x z,mul_div_cancel₀ _ z]
    have a := mul_le_mul_of_nonneg_left (add_le_add p' q') hs.le
    simp only [mul_add,← mul_assoc,lhs,rhs] at a; linarith
  have e : score opt = J-2*log 2 := by linarith
  exact ⟨vo,e,⟨⟨opt,vo,e⟩,fun _ ⟨h,vh,eq⟩ => eq ▸ (best h vh).trans_eq e⟩⟩

end InformationTheory
