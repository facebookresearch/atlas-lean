/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Exact summability of the p-adic factorial exponential series

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Example 7.29.
-/

namespace Padic
open Filter
open scoped Topology

/-- **The exact convergence domain of the factorial exponential over $\mathbb Q_p$.**
Normalize the additive valuation on $\mathbb Q_p$ by $v_p(p)=1$. The series with terms
$x^n/n!$ is summable precisely at zero and at nonzero $x$ with $(p-1)v_p(x)>1$. For nonzero
$x$ and every $n$, writing $s_p(n)$ for the sum of the base-$p$ digits of $n$, the terms satisfy
$(p-1)\,v_p(x^n/n!)=n\big((p-1)v_p(x)-1\big)+s_p(n)$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Example 7.29, pp. 118–119. The subsequence of indices used here to exclude the boundary is derived here. -/
public theorem padic_factorial_exponential_summable_iff (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    let t := fun n : ℕ => x ^ n / (n.factorial : ℚ_[p])
    (x ≠ 0 → ∀ n, ((p : ℤ)-1)*(t n).valuation =
      (n : ℤ)*(((p : ℤ)-1)*x.valuation-1)+(p.digits n).sum) ∧
      (Summable t ↔ x=0 ∨ 1<((p : ℤ)-1)*x.valuation) := by
  intro t
  have prime := (Fact.out : p.Prime)
  have hp : (1:ℤ)<p := by exact_mod_cast prime.one_lt
  have pr : (1:ℝ)<p := by exact_mod_cast prime.one_lt
  have val (hx : x≠0) (n : ℕ) : ((p : ℤ)-1)*(t n).valuation =
      (n : ℤ)*(((p : ℤ)-1)*x.valuation-1)+(p.digits n).sum := by
    have fn : (n.factorial : ℚ_[p])≠0 := by exact_mod_cast n.factorial_ne_zero
    have H := prime.sub_one_mul_multiplicity_factorial (n := n)
    have I := congrArg (fun m : ℕ => (m:ℤ)) H
    rw [Nat.cast_mul,Nat.cast_sub prime.one_le,Nat.cast_one,
      Nat.cast_sub (Nat.digit_sum_le _ _)] at I
    dsimp [t]; rw [div_eq_mul_inv,valuation_mul (pow_ne_zero _ hx) (inv_ne_zero fn),
      valuation_pow,valuation_inv,valuation_natCast]; linarith only [I]
  refine ⟨val,?_⟩
  by_cases hx : x=0
  · simp only [hx,true_or,iff_true]; apply summable_of_ne_finset_zero (s := {0})
    intro n hn; have h : n≠0 := by simpa using hn
    simp [t,hx,zero_pow h]
  have nz (n : ℕ) : t n ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hx) (by exact_mod_cast n.factorial_ne_zero)
  rw [or_iff_right hx,NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    Nat.cofinite_eq_atTop,tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro H; by_contra! bad
    have H' := H.comp (tendsto_pow_atTop_atTop_of_one_lt prime.one_lt)
    have bnd := H'.eventually_lt_const (show 0<(p:ℝ)⁻¹ by positivity)
    obtain ⟨k,hk⟩ := bnd.exists; change ‖t (p^k)‖<(p:ℝ)⁻¹ at hk
    have dsum : (p.digits (p^k)).sum=1 := by
      have d := Nat.digits_base_pow_mul (k := k) prime.one_lt (by decide : 0<1)
      simpa [Nat.digits_of_lt p 1 (by decide) prime.one_lt] using congrArg List.sum d
    have V := val hx (p^k); rw [dsum] at V
    have hval : (t (p^k)).valuation≤1 := by
      have nneg : (0:ℤ) ≤ (p^k : ℕ) := by positivity
      have nm := mul_nonpos_of_nonneg_of_nonpos nneg (show ((p:ℤ)-1)*x.valuation-1≤0 by omega)
      by_contra! contra
      have hgt := mul_lt_mul_of_pos_left contra (show (0:ℤ)<p-1 by omega)
      omega
    rw [norm_eq_zpow_neg_valuation (nz _),←zpow_neg_one] at hk
    exact (not_lt_of_ge (zpow_le_zpow_right₀ pr.le (by omega))) hk
  · intro good
    have large : Tendsto (fun n => (t n).valuation) atTop atTop := by
      apply tendsto_atTop.2; intro b
      filter_upwards [eventually_ge_atTop (((p:ℤ)-1)*b).toNat] with n hn
      have hi : ((p:ℤ)-1)*b ≤ (n:ℤ) := by omega
      have V := val hx n
      have bound := mul_le_mul_of_nonneg_left (show (1:ℤ)≤((p:ℤ)-1)*x.valuation-1 by omega)
        (show (0:ℤ)≤n by positivity)
      by_contra! no
      have smaller := mul_lt_mul_of_pos_left no (show 0<(p:ℤ)-1 by omega)
      nlinarith only [V,hi,bound,smaller,show (0:ℤ)≤(p.digits n).sum by positivity]
    have H : Tendsto (fun n : ℕ => ((p:ℝ)⁻¹)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ pr)
    have tn : Tendsto Int.toNat atTop atTop := by
      apply tendsto_atTop.2; intro b; filter_upwards [eventually_ge_atTop (b:ℤ)] with z hz
      omega
    have L := H.comp (tn.comp large)
    apply L.congr'; filter_upwards [large.eventually_ge_atTop 0] with n hn
    rw [Function.comp_apply,Function.comp_apply,norm_eq_zpow_neg_valuation (nz _),zpow_neg,inv_pow,
      ←zpow_natCast,Int.toNat_of_nonneg hn]

end Padic
