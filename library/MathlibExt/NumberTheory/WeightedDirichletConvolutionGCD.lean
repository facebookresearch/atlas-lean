/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WeightedDirichletConvolution

/-!
# Gcd expansion of Dirichlet convolution at a product

We group the terms of `convolution_product` by the common divisor of the two factors.
-/

namespace MetaMathlibExt

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- **Gcd expansion of a convolution of completely multiplicative functions at a product.** Let
$u$ and $v$ be complex-valued completely multiplicative arithmetic functions, meaning
$u(mn) = u(m) u(n)$ and $v(mn) = v(m) v(n)$ for all natural numbers $m$ and $n$. Let $u * v$ be
their Dirichlet convolution and $\mu$ the Möbius function. Then for all natural numbers $r$ and
$s$,

$$(u * v)(rs) = \sum_{m \mid \gcd(r, s)} \mu(m) u(m) v(m) (u * v)(r/m) (u * v)(s/m),$$

the sum running over the positive divisors $m$ of $\gcd(r, s)$ (it is empty when $r = s = 0$).

The paper takes $r, s$ positive; the identity also holds (both sides vanish) when $r$ or $s$
is $0$, so no positivity hypothesis is imposed.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Lemma 2, Equation (17) (`integers-2024-A75-lem-2`). -/
public theorem dirichletConvolution_mul_eq_sum_gcd {u v : ArithmeticFunction ℂ}
    (hu : u.IsCompletelyMultiplicative) (hv : v.IsCompletelyMultiplicative) (r s : ℕ) :
    (u * v) (r * s) = ∑ m ∈ (Nat.gcd r s).divisors,
      (μ m : ℂ) * u m * v m * (u * v) (r / m) * (u * v) (s / m) := by
  classical
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  have hg := (Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero hr)).ne'
  rw [convolution_product hu hv (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hs)]
  simp_rw [mul_divisorPart_apply, mul_sum]
  calc
    _ = ∑ m ∈ (Nat.gcd r s).divisors, ∑ d ∈ r.divisors with m ∣ d,
        u d * v (r / d) * ((μ m : ℂ) * v m * (u * v) (s / m)) := by
      apply sum_comm'
      intro d m
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hr, hs, hg, ne_eq,
        not_false_eq_true, and_true]
      exact ⟨fun ⟨hd, hms, hmd⟩ ↦ ⟨⟨hd, hmd⟩, hmd.trans hd, hms⟩,
        fun ⟨⟨hd, hmd⟩, _, hms⟩ ↦ ⟨hd, hms, hmd⟩⟩
    _ = _ := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hm₀ := Nat.pos_of_mem_divisors hm
      have hmr := (Nat.dvd_of_mem_divisors hm).trans (Nat.gcd_dvd_left r s)
      -- Write each divisor of r that is a multiple of m uniquely as m * k.
      have hconv : (u * v) (r / m) = ∑ k ∈ (r / m).divisors, u k * v (r / m / k) := by
        rw [ArithmeticFunction.mul_apply]
        exact Nat.sum_divisorsAntidiagonal (fun a b ↦ u a * v b)
      rw [hconv, mul_sum, sum_mul]
      symm
      apply sum_nbij (m * ·)
      · intro k hk
        have hmk := Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hk)
        rw [Nat.mul_div_cancel' hmr] at hmk
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmk, hr⟩, dvd_mul_right m k⟩
      · exact (mul_right_injective₀ hm₀.ne').injOn
      · intro d hd
        obtain ⟨hd, k, rfl⟩ := mem_filter.mp hd
        refine ⟨k, Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd
          (Nat.pos_of_ne_zero hr) hmr) hm₀).ne'⟩, rfl⟩
        rw [← Nat.mul_dvd_mul_iff_left hm₀, Nat.mul_div_cancel' hmr]
        exact Nat.dvd_of_mem_divisors hd
      · intro k _
        rw [hu.map_mul, Nat.div_div_eq_div_mul]
        ac_rfl

end MetaMathlibExt
