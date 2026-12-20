/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.Expansion
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Spreading the digits of a p-adic integer

## References

* Keith Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf), §5, Example 5.10, p. 20.
-/

open Filter
open scoped Topology

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

private def spreadDigits (b : ℕ → Fin p) (n : ℕ) : Fin p := if n % 2 = 0 then b (n / 2) else 0

/-- **Spreading $p$-adic digits.** If $x=\sum_{n\ge0}a_n p ^ n$ with $0\le a_n<p$, its digit
spread is $\sum_{n\ge0}a_n p^{2n}$. The odd digit positions are filled with zeros.

Source: Keith Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
§5, Example 5.10, p. 20. -/
public noncomputable def digitSpread (x : ℤ_[p]) : ℤ_[p] :=
  (Equiv.ofBijective padicExpansion padicExpansion_bijective).symm (spreadDigits (padicExpansion x))

private lemma spread_spec (x : ℤ_[p]) (k : ℕ) :
    padicExpansion (digitSpread x) k = spreadDigits (padicExpansion x) k :=
  congrFun ((Equiv.ofBijective padicExpansion padicExpansion_bijective).apply_symm_apply _) k

private lemma red_eq (x y : ℤ_[p]) (n : ℕ) :
    toZModPow n x = toZModPow n y ↔ x.appr n = y.appr n := by
  change ((x.appr n : ℕ) : ZMod (p ^ n)) = y.appr n ↔ _
  rw [ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h ↦ h.eq_of_lt_of_lt (appr_lt _ _) (appr_lt _ _), fun h ↦ h ▸ Nat.ModEq.refl _⟩

private lemma agree (x y : ℤ_[p]) (n : ℕ) :
    toZModPow n x = toZModPow n y ↔ ∀ j < n, padicExpansion x j = padicExpansion y j := by
  constructor
  · intro h j hj
    have he (k : ℕ) (hk : k ≤ n) : x.appr k = y.appr k := by
      apply (red_eq x y k).1
      rw [← cast_toZModPow k n hk x, ← cast_toZModPow k n hk y, h]
    apply Fin.ext
    change (x.appr (j + 1) - x.appr j) / p ^ j = (y.appr (j + 1) - y.appr j) / p ^ j
    rw [he j hj.le, he (j + 1) hj]
  · intro h
    apply (red_eq x y n).2
    rw [appr_eq_sum_expansion_val, appr_eq_sum_expansion_val]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

private lemma val_prefix {x y : ℤ_[p]} (hne : x ≠ y) (n : ℕ) :
    n ≤ (x - y).valuation ↔ ∀ j < n, padicExpansion x j = padicExpansion y j := by
  rw [← agree, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow,
    mem_span_pow_iff_le_valuation _ (sub_ne_zero.mpr hne)]

private lemma spread_inj : Function.Injective (digitSpread (p := p)) := by
  intro x y he; apply padicExpansion_injective; funext k
  have H := congrArg (fun z ↦ padicExpansion z (2 * k)) he
  simpa [spread_spec, spreadDigits] using H

/-- **Squared distance under digit spreading.** For all $x,y\in\mathbb Z_p$, the distance
between the two digit spreads is the square of $|x - y|_p$.

Source: Keith Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
§5, Example 5.10, p. 20. -/
public theorem norm_digitSpread_sub (x y : ℤ_[p]) :
    ‖digitSpread x - digitSpread y‖ = ‖x - y‖ ^ 2 := by
  by_cases hxy : x = y
  · simp [hxy]
  have hdiff := spread_inj.ne hxy
  let n := (x - y).valuation
  have hlo := (val_prefix hxy n).1 le_rfl
  have hne : padicExpansion x n ≠ padicExpansion y n := by
    intro he
    have H := (val_prefix hxy (n + 1)).2 fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hlo j h
      · exact he
    omega
  have low : 2 * n ≤ (digitSpread x - digitSpread y).valuation := by
    apply (val_prefix hdiff _).2
    intro j hj
    rw [spread_spec, spread_spec]; unfold spreadDigits; split_ifs
    · exact hlo _ (by omega)
    · rfl
  have high : (digitSpread x - digitSpread y).valuation ≤ 2 * n := by
    by_contra! H
    have he := (val_prefix hdiff (2 * n + 1)).1 H (2 * n) (by omega)
    exact hne (by simpa [spread_spec, spreadDigits] using he)
  rw [norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hdiff), norm_eq_zpow_neg_valuation
    (sub_ne_zero.mpr hxy), le_antisymm high low]
  change (p : ℝ) ^ (-(↑(2 * n) : ℤ)) = ((p : ℝ) ^ (-(n : ℤ))) ^ 2
  rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring

/-- **Zero derivative without local constancy.** At every $x\in\mathbb Z_p$ the difference
quotient of the digit-spreading function tends to zero, so any extension to $\mathbb Q_p$ has
derivative zero there. Nevertheless,
every positive-radius ball about $x$ contains a point where the function differs from its value at
$x$.

Source: Keith Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
§5, Example 5.10, p. 20. -/
public theorem digitSpread_zero_derivative_not_locally_constant (x : ℤ_[p]) :
    (∀ g : ℚ_[p] → ℚ_[p], (∀ z : ℤ_[p], g z = digitSpread z) → HasDerivAt g 0 (x : ℚ_[p])) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y : ℤ_[p], ‖y - x‖ < ε ∧ digitSpread y ≠ digitSpread x := by
  constructor
  · intro g hg
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : ℚ_[p] ↦ ‖y - (x : ℚ_[p])‖) (𝓝[≠] (x : ℚ_[p])) (𝓝 0) := by
      have h : ContinuousAt (fun y : ℚ_[p] ↦ ‖y - (x : ℚ_[p])‖) (x : ℚ_[p]) := by fun_prop
      simpa only [sub_self, norm_zero] using h.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (x : ℚ_[p]) ≤ 𝓝 (x : ℚ_[p]))
    apply hlim.congr'
    filter_upwards [hlim.eventually_lt_const zero_lt_one] with y hy
    have hy' : ‖y‖ ≤ 1 := by
      simpa only [sub_add_cancel] using
        (Padic.nonarchimedean (y - (x : ℚ_[p])) (x : ℚ_[p])).trans (max_le hy.le x.2)
    let z : ℤ_[p] := ⟨y, hy'⟩
    change ‖(z : ℚ_[p]) - x‖ = ‖slope g (x : ℚ_[p]) z‖
    rw [slope_def_module, smul_eq_mul, norm_mul, norm_inv, hg x, hg z, ← coe_sub, ← coe_sub,
      norm_coe, norm_coe, norm_digitSpread_sub]
    by_cases he : z = x
    · simp [he]
    · field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)]
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_neg_lt p hε
    refine ⟨x + (p : ℤ_[p]) ^ n, ?_, spread_inj.ne ?_⟩
    · rw [add_sub_cancel_left, norm_pow, norm_p]
      simpa [zpow_neg, inv_pow] using hn
    · simp [(Fact.out : p.Prime).ne_zero]

end PadicInt
