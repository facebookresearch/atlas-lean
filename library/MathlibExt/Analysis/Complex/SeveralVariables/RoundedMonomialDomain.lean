/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Series.RiemannRearrangement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rounded monomial exponents realize a prescribed convergence domain

For nonnegative weights `α₁, …, αₙ` and a real number `β`, the series of complex monomials
`∑ₖ e^{-kβ} ∏ⱼ zⱼ ^ ⌈k αⱼ⌉` has the convergence domain `{z ∈ ℂⁿ : ∏ⱼ |zⱼ| ^ αⱼ < e^β}`, where the
convergence domain is the interior of the set of points at which the series of moduli converges.

## Implementation notes

Points of `ℂⁿ` are functions `Fin n → ℂ`, with the product topology. The exponent `⌈k αⱼ⌉` is
written with the natural-number ceiling `⌈·⌉₊`; it agrees with the integer ceiling, because
`k αⱼ ≥ 0`. The weights enter the domain through real powers `|zⱼ| ^ αⱼ`, with `0 ^ 0 = 1`.

Write `T(z) = e^{-β} ∏ⱼ |zⱼ| ^ αⱼ`. Since `0 ≤ ⌈k αⱼ⌉ - k αⱼ < 1`, the modulus of the `k`-th term is
at most `T(z) ^ k ∏ⱼ max(1, |zⱼ|)`. It is at least `T(z) ^ k ∏ⱼ cⱼ`, with `cⱼ = 1` when `αⱼ = 0`
and `cⱼ = min(1, |zⱼ|)` otherwise. So the series of moduli converges exactly when `T(z) < 1`: by
comparison with a geometric series when `T(z) < 1`, and because the terms stay above a positive
constant when `T(z) ≥ 1`, in which case no coordinate of positive weight vanishes. The set where
`T(z) < 1` is open, so it is its own interior.

## Main results

* `MathlibExt.SeveralComplexVariables.interior_setOf_orderedHasSum_norm_roundedMonomial`: the
  convergence domain.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.6, Exercise 2.6.19, p. 102)
  (not read; unverified)][lebl2026scv]
-/

public section

open Filter Topology
open MathlibExt.Analysis.Series.RiemannRearrangementWanted
  (OrderedHasSum orderedHasSum_tendsto_zero)

namespace MathlibExt.SeveralComplexVariables

-- One factor of a term, from above: `x ^ ⌈k a⌉ ≤ (x ^ a) ^ k * max 1 x`.
private theorem pow_ceil_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (k : ℕ) :
    x ^ ⌈(k : ℝ) * a⌉₊ ≤ (x ^ a) ^ k * max 1 x := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  rcases eq_or_lt_of_le hx with rfl | hx'
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hm : 1 ≤ ⌈(k : ℝ) * a⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
      rw [zero_pow (by omega)]
      positivity
  have hka : (0 : ℝ) ≤ k * a := by positivity
  rw [← Real.rpow_mul_natCast hx, mul_comm a, ← Real.rpow_natCast]
  rcases le_or_gt 1 x with h1 | h1
  · rw [max_eq_right h1]
    calc x ^ (⌈(k : ℝ) * a⌉₊ : ℝ) ≤ x ^ ((k : ℝ) * a + 1) :=
          Real.rpow_le_rpow_of_exponent_le h1 (Nat.ceil_lt_add_one hka).le
      _ = x ^ ((k : ℝ) * a) * x := Real.rpow_add_one hx'.ne' _
  · rw [max_eq_left h1.le, mul_one]
    exact Real.rpow_le_rpow_of_exponent_ge hx' h1.le (Nat.le_ceil _)

-- One factor of a term of positive weight at a nonzero coordinate, from below:
-- `(x ^ a) ^ k * min 1 x ≤ x ^ ⌈k a⌉`.
private theorem le_pow_ceil {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (k : ℕ) :
    (x ^ a) ^ k * min 1 x ≤ x ^ ⌈(k : ℝ) * a⌉₊ := by
  have hka : (0 : ℝ) ≤ k * a := by positivity
  rw [← Real.rpow_mul_natCast hx.le, mul_comm a, ← Real.rpow_natCast]
  rcases le_or_gt 1 x with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  · rw [min_eq_right h1.le]
    calc x ^ ((k : ℝ) * a) * x = x ^ ((k : ℝ) * a + 1) := (Real.rpow_add_one hx.ne' _).symm
      _ ≤ x ^ (⌈(k : ℝ) * a⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx h1.le (Nat.ceil_lt_add_one hka).le

variable {n : ℕ}

/-- **Rounded monomial exponents realize a prescribed convergence domain.** Let $n \ge 0$, let
$\alpha_1, \dots, \alpha_n \ge 0$ be real weights and let $\beta$ be a real number. For an integer
$k \ge 0$ write $m_j(k) = \lceil k\alpha_j \rceil$ for the least integer not below $k\alpha_j$. A
point $z \in \mathbb{C}^n$ is in the absolute-convergence set of the series of complex monomials
$\sum_{k=0}^{\infty} e^{-k\beta} \prod_{j=1}^{n} z_j^{m_j(k)}$ when the partial sums
$\sum_{k=0}^{N-1} \bigl| e^{-k\beta} \prod_{j=1}^{n} z_j^{m_j(k)} \bigr|$ of the moduli of its terms
have a finite limit as $N \to \infty$. The interior of the absolute-convergence set, in the
ordinary topology of $\mathbb{C}^n$, is exactly
$\{z \in \mathbb{C}^n : \prod_{j=1}^{n} |z_j|^{\alpha_j} < e^\beta\}$. Here $0^0 = 1$, both for the
powers $z_j^{m_j(k)}$ and for the real powers $|z_j|^{\alpha_j}$, so that a coordinate of weight
zero imposes no restriction, and $0^{\alpha_j} = 0$ when $\alpha_j > 0$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §2.6, Exercise 2.6.19, p. 102)
(not read; unverified)][lebl2026scv]. -/
public theorem interior_setOf_orderedHasSum_norm_roundedMonomial (α : Fin n → ℝ)
    (hα : ∀ j, 0 ≤ α j) (β : ℝ) :
    interior {z : Fin n → ℂ | ∃ s : ℝ, OrderedHasSum
      (fun k : ℕ => ‖(Real.exp (-(k * β)) : ℂ) * ∏ j, z j ^ ⌈(k : ℝ) * α j⌉₊‖) s} =
      {z : Fin n → ℂ | ∏ j, ‖z j‖ ^ α j < Real.exp β} := by
  -- The absolute-convergence set is the open set itself.
  have hset : {z : Fin n → ℂ | ∃ s : ℝ, OrderedHasSum
      (fun k : ℕ => ‖(Real.exp (-(k * β)) : ℂ) * ∏ j, z j ^ ⌈(k : ℝ) * α j⌉₊‖) s} =
      {z : Fin n → ℂ | ∏ j, ‖z j‖ ^ α j < Real.exp β} := by
    ext z
    -- The modulus of the `k`-th term.
    have hnorm : ∀ k : ℕ, ‖(Real.exp (-(k * β)) : ℂ) * ∏ j, z j ^ ⌈(k : ℝ) * α j⌉₊‖ =
        Real.exp (-β) ^ k * ∏ j, ‖z j‖ ^ ⌈(k : ℝ) * α j⌉₊ := fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_prod,
        show -((k : ℝ) * β) = k * -β by ring, Real.exp_nat_mul]
      simp only [norm_pow]
    simp only [Set.mem_ofPred_eq, hnorm]
    set R := ∏ j, ‖z j‖ ^ α j with hR
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
    set T := Real.exp (-β) * R with hT
    have hT0 : 0 ≤ T := mul_nonneg (Real.exp_pos _).le hR0
    -- `T < 1` exactly when `R < e^β`.
    have hTR : T < 1 ↔ R < Real.exp β := by
      rw [hT, Real.exp_neg, ← div_eq_inv_mul, div_lt_one (Real.exp_pos _)]
    -- The bound from above.
    have hup : ∀ k : ℕ, Real.exp (-β) ^ k * ∏ j, ‖z j‖ ^ ⌈(k : ℝ) * α j⌉₊ ≤
        T ^ k * ∏ j, max 1 ‖z j‖ := by
      intro k
      calc Real.exp (-β) ^ k * ∏ j, ‖z j‖ ^ ⌈(k : ℝ) * α j⌉₊
          ≤ Real.exp (-β) ^ k * ∏ j, ((‖z j‖ ^ α j) ^ k * max 1 ‖z j‖) := by
            gcongr with j
            exact pow_ceil_le (norm_nonneg _) (hα j) k
        _ = T ^ k * ∏ j, max 1 ‖z j‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow, hT, mul_pow, mul_assoc]
    constructor
    · -- A positive lower bound on the terms rules out convergence when `T ≥ 1`.
      rintro ⟨s, hs⟩
      rw [← hTR]
      by_contra hT1
      push Not at hT1
      -- No coordinate of positive weight vanishes.
      have hpos : ∀ j, α j = 0 ∨ 0 < ‖z j‖ := by
        intro j
        by_contra h
        push Not at h
        have hzj : ‖z j‖ = 0 := le_antisymm (h.2) (norm_nonneg _)
        have hR' : R = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
          (by rw [hzj, Real.zero_rpow h.1])
        have : T = 0 := by rw [hT, hR', mul_zero]
        linarith
      set c := ∏ j, (if α j = 0 then 1 else min 1 ‖z j‖) with hc
      have hcpos : 0 < c := Finset.prod_pos fun j _ => by
        split_ifs with h
        · exact one_pos
        · exact lt_min one_pos ((hpos j).resolve_left h)
      have hlow : ∀ k : ℕ, c ≤ Real.exp (-β) ^ k * ∏ j, ‖z j‖ ^ ⌈(k : ℝ) * α j⌉₊ := by
        intro k
        calc c ≤ T ^ k * c := le_mul_of_one_le_left hcpos.le (one_le_pow₀ hT1)
          _ = Real.exp (-β) ^ k * ∏ j, ((‖z j‖ ^ α j) ^ k *
              (if α j = 0 then 1 else min 1 ‖z j‖)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow, hT, mul_pow, mul_assoc]
          _ ≤ Real.exp (-β) ^ k * ∏ j, ‖z j‖ ^ ⌈(k : ℝ) * α j⌉₊ := by
            gcongr with j
            split_ifs with h
            · simp [h]
            · exact le_pow_ceil ((hpos j).resolve_left h) (hα j) k
      obtain ⟨k, hk⟩ := ((orderedHasSum_tendsto_zero _ s hs).eventually (gt_mem_nhds hcpos)).exists
      exact absurd (hlow k) (not_le.mpr hk)
    · -- Comparison with a geometric series when `T < 1`.
      intro hlt
      have hT1 : T < 1 := hTR.mpr hlt
      have hsum : Summable fun k : ℕ =>
          Real.exp (-β) ^ k * ∏ j, ‖z j‖ ^ ⌈(k : ℝ) * α j⌉₊ :=
        ((summable_geometric_of_lt_one hT0 hT1).mul_right (∏ j, max 1 ‖z j‖)).of_nonneg_of_le
          (fun k => by positivity) hup
      exact ⟨_, hsum.hasSum.tendsto_sum_nat⟩
  have hopen : IsOpen {z : Fin n → ℂ | ∏ j, ‖z j‖ ^ α j < Real.exp β} :=
    isOpen_lt (continuous_finsetProd _ fun j _ =>
      (Real.continuous_rpow_const (hα j)).comp (continuous_apply j).norm) continuous_const
  rw [hset, hopen.interior_eq]

end MathlibExt.SeveralComplexVariables
