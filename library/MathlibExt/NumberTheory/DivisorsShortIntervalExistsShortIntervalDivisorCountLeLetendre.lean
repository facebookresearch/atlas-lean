/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.DivisorsShortInterval
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.Algebra.BigOperators.PrefixSumReordering
import MathlibExt.NumberTheory.CohenLcmGcd

/-!
# Letendre's bound for divisors in short intervals

For an integer $n \ge 2$ and real numbers $0 < \eta < \theta < 1$, this module bounds the number
$D_n(n^\theta, n^\eta)$ of divisors of $n$ in $[n^\theta, n^\theta + n^\eta]$:
`exists_shortIntervalDivisorCount_le_letendre` is Letendre's Theorem 1 and
`exists_shortIntervalDivisorCount_le_sqrt_letendre` is his Corollary 1.

## References

* [P. Letendre, *Divisors of an Integer in a Short Interval* (Theorem 1 and Corollary 1,
  pp. 2–3; proof of Theorem 1, pp. 8–9)][letendre2026divisors]
-/

namespace MetaMathlibExt

open Finset

/-- Cohen's inequality bounds the number `k` of divisors of `a` in
`[a ^ x, a ^ x + a ^ (x ^ 2 - ε)]` by `ε k (k - 1) ≤ x (1 - x) k + 2`. -/
private theorem card_window_cohen {a : ℕ} (ha : 2 ≤ a) {x ε : ℝ} (hx : 0 ≤ x) :
    ε * (shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ) *
        ((shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ) - 1) ≤
      x * (1 - x) * (shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ) +
        2 := by
  set S := a.divisors.filter
    (fun d : ℕ => (a : ℝ) ^ x ≤ (d : ℝ) ∧ (d : ℝ) ≤ (a : ℝ) ^ x + (a : ℝ) ^ (x ^ 2 - ε)) with hS
  have hcount : shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) = #S := rfl
  rw [hcount]
  set k := #S with hk
  set d : Fin k → ℕ := fun i => S.orderEmbOfFin hk.symm i with hd
  have hdS : ∀ i, d i ∈ S := fun i => S.orderEmbOfFin_mem hk.symm i
  have hdmem : ∀ i, d i ∣ a ∧ (a : ℝ) ^ x ≤ (d i : ℝ) ∧
      (d i : ℝ) ≤ (a : ℝ) ^ x + (a : ℝ) ^ (x ^ 2 - ε) := by
    intro i
    have h := hdS i
    rw [hS, mem_filter, Nat.mem_divisors] at h
    exact ⟨h.1.1, h.2⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hdpos : ∀ i, 0 < d i := fun i => Nat.pos_of_dvd_of_pos (hdmem i).1 (by omega)
  have hmono : StrictMono d := (S.orderEmbOfFin hk.symm).strictMono
  -- Cohen's inequality at `t = ⌈x k⌉`.
  set t := ⌈x * (k : ℝ)⌉₊ with ht
  set m := t * (t + 1) / 2 with hm
  have h2m : 2 * m = t * (t + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self t)
  have hL1 := prod_zpow_le_lcm_zpow_mul_prod_gcd d hdpos (t : ℤ)
  have hexpZ : (t : ℤ) * ((t : ℤ) + 1) / 2 = ((m : ℕ) : ℤ) := by
    rw [hm]
    push_cast
    rfl
  rw [hexpZ] at hL1
  simp only [zpow_natCast] at hL1
  have hN : ∏ i, d i ^ t ≤ (univ.lcm d) ^ m * ∏ i, ∏ j ∈ Ioi i, Nat.gcd (d i) (d j) := by
    exact_mod_cast hL1
  have hR : ∏ i, ((d i : ℕ) : ℝ) ^ t ≤
      ((univ.lcm d : ℕ) : ℝ) ^ m * ∏ i, ∏ j ∈ Ioi i, ((Nat.gcd (d i) (d j) : ℕ) : ℝ) := by
    exact_mod_cast hN
  -- Lower bound for the product of the divisors.
  have hlow : (((a : ℝ) ^ x) ^ t) ^ k ≤ ∏ i, ((d i : ℕ) : ℝ) ^ t := by
    have h := prod_le_prod₀ (s := (univ : Finset (Fin k))) (f := fun _ => ((a : ℝ) ^ x) ^ t)
      (g := fun i => ((d i : ℕ) : ℝ) ^ t)
      (fun i _ => pow_nonneg (Real.rpow_nonneg ha0.le x) t)
      (fun i _ => pow_le_pow_left₀ (Real.rpow_nonneg ha0.le x) (hdmem i).2.1 t)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h
  -- The lcm divides `a`.
  have hlcm : ((univ.lcm d : ℕ) : ℝ) ^ m ≤ (a : ℝ) ^ m := by
    have hdvd : univ.lcm d ∣ a := lcm_dvd fun i _ => (hdmem i).1
    have hle : univ.lcm d ≤ a := Nat.le_of_dvd (by omega) hdvd
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) m
  -- Each gcd divides a difference of two divisors in the window.
  have hgcd : ∏ i, ∏ j ∈ Ioi i, ((Nat.gcd (d i) (d j) : ℕ) : ℝ) ≤
      ((a : ℝ) ^ (x ^ 2 - ε)) ^ (∑ i : Fin k, #(Ioi i)) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => Nat.cast_nonneg _) fun i _ => ?_
    rw [← prod_const]
    refine prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) fun j hj => ?_
    have hij : i < j := mem_Ioi.mp hj
    have hlt : d i < d j := hmono hij
    have hdvd : Nat.gcd (d i) (d j) ∣ d j - d i :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hle : Nat.gcd (d i) (d j) ≤ d j - d i := Nat.le_of_dvd (by omega) hdvd
    have hcast : ((d j - d i : ℕ) : ℝ) = (d j : ℝ) - (d i : ℝ) := Nat.cast_sub hlt.le
    calc ((Nat.gcd (d i) (d j) : ℕ) : ℝ) ≤ ((d j - d i : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (d j : ℝ) - (d i : ℝ) := hcast
      _ ≤ (a : ℝ) ^ (x ^ 2 - ε) := by linarith [(hdmem j).2.2, (hdmem i).2.1]
  have hmain : (((a : ℝ) ^ x) ^ t) ^ k ≤
      (a : ℝ) ^ m * ((a : ℝ) ^ (x ^ 2 - ε)) ^ (∑ i : Fin k, #(Ioi i)) :=
    hlow.trans (hR.trans (mul_le_mul hlcm hgcd (prod_nonneg fun i _ => prod_nonneg fun j _ =>
      Nat.cast_nonneg _) (pow_nonneg ha0.le m)))
  -- Compare exponents of `a`.
  set P := ∑ i : Fin k, #(Ioi i) with hP
  have hrpow : (a : ℝ) ^ (x * t * k) ≤ (a : ℝ) ^ ((m : ℝ) + (x ^ 2 - ε) * P) := by
    simpa only [Real.rpow_add ha0, Real.rpow_natCast, Real.rpow_mul_natCast ha0.le] using hmain
  have hexp := (Real.rpow_le_rpow_left_iff ha1).mp hrpow
  have h2mR : 2 * (m : ℝ) = (t : ℝ) * ((t : ℝ) + 1) := by exact_mod_cast h2m
  have h2P : 2 * (P : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    -- Count the pairs `i < j` in `Fin k` before casting to avoid truncated subtraction.
    have hpairs : P = k.choose 2 := by
      simp only [hP, Fin.card_Ioi]
      rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k, sum_range_reflect (fun i => i) k,
        sum_range_id, Nat.choose_two_right]
    rw [hpairs, Nat.cast_choose_two, mul_div_cancel₀ _ two_ne_zero]
  have hxk : 0 ≤ x * (k : ℝ) := mul_nonneg hx (Nat.cast_nonneg _)
  have htle : x * (k : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have htlt : (t : ℝ) < x * (k : ℝ) + 1 := Nat.ceil_lt_add_one hxk
  set ζ := (t : ℝ) - x * (k : ℝ) with hζ
  have hζ0 : 0 ≤ ζ := by linarith
  have hζ1 : ζ < 1 := by linarith
  have htζ : (t : ℝ) = x * (k : ℝ) + ζ := by rw [hζ]; ring
  have hζ2 : ζ * (ζ + 1) ≤ 2 := by nlinarith
  have key : ε * (k : ℝ) * ((k : ℝ) - 1) ≤ x * (1 - x) * (k : ℝ) + ζ * (ζ + 1) := by
    rw [htζ] at hexp h2mR
    linear_combination 2 * hexp + h2mR + (x ^ 2 - ε) * h2P
  linarith

/-- For any real `X` and `Y`, at most one divisor of `1` lies in `[X, X + Y]`. -/
private theorem shortIntervalDivisorCount_one_le_one (X Y : ℝ) :
    (shortIntervalDivisorCount 1 X Y : ℝ) ≤ 1 :=
  Nat.cast_le_one.mpr ((shortIntervalDivisorCount_le_card_divisors 1 X Y).trans
    (Nat.card_divisors_le_self 1))

/-- **Sharper count for a short window.** For `a ≥ 1`, `0 ≤ x ≤ 1` and `ε > 0`, the number of
divisors of `a` in `[a ^ x, a ^ x + a ^ (x ^ 2 - ε)]` is at most `1 + x (1 - x) / ε + √(2 / ε)`. -/
private theorem shortIntervalDivisorCount_window_le {a : ℕ} (ha : 1 ≤ a) {x ε : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    (shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ) ≤
      1 + x * (1 - x) / ε + Real.sqrt (2 / ε) := by
  have hc : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hcε : 0 ≤ x * (1 - x) / ε := div_nonneg hc hε.le
  have hs0 : 0 ≤ Real.sqrt (2 / ε) := Real.sqrt_nonneg _
  rcases ha.eq_or_lt with rfl | ha2
  · exact (shortIntervalDivisorCount_one_le_one _ _).trans (by linarith)
  · have hineq := card_window_cohen (ε := ε) ha2 hx0
    set k := (shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ)
    set s := Real.sqrt (2 / ε) with hs
    have hs2 : ε * (s * s) = 2 := by
      rw [← pow_two, hs, Real.sq_sqrt (by positivity)]
      field_simp
    by_contra hcon
    have hcon := not_le.mp hcon
    have h1 : x * (1 - x) / ε + s < k - 1 := by linarith
    have h2 : s < k := by linarith
    have hk0 : 0 < k := lt_of_le_of_lt hs0 h2
    have h3 : ε * k * (x * (1 - x) / ε + s) < ε * k * (k - 1) :=
      mul_lt_mul_of_pos_left h1 (mul_pos hε hk0)
    have h4 : ε * k * (x * (1 - x) / ε + s) = x * (1 - x) * k + ε * k * s := by
      field_simp
    have h5 : ε * (s * s) ≤ ε * (k * s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2.le hs0) hε.le
    nlinarith

/-- For `θ ∈ (0, 1)`, `p ∈ [0, 1]` and `0 < α ≤ 1`, with `θ' = (θ - p) / α + p`:
`θ (1 - θ) θ' (1 - θ') ≤ 2 ((θ - p) ^ 2 / α + p (1 - p))`. -/
private theorem prod_le_weight {θ p α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    θ * (1 - θ) * (((θ - p) / α + p) * (1 - ((θ - p) / α + p))) ≤
      2 * ((θ - p) ^ 2 / α + p * (1 - p)) := by
  set u := θ - p with hu
  set v := u / α with hv
  set θ' := v + p with hθ'
  have huv : u ^ 2 / α = u * v := by rw [hv]; ring
  rw [huv]
  have hq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have huv0 : 0 ≤ u * v := by
    rw [hv, ← huv]
    exact div_nonneg (sq_nonneg _) hα0.le
  by_cases hθ'01 : 0 ≤ θ' ∧ θ' ≤ 1
  · obtain ⟨hθ'0, hθ'1⟩ := hθ'01
    have hsplit : θ * (1 - θ) * (θ' * (1 - θ')) = (θ * θ') * ((1 - θ) * (1 - θ')) := by ring
    rw [hsplit]
    rcases le_total 0 u with hu0 | hu0
    · -- `θ ≤ θ'`, both on the right of `p`.
      have hvu : u ≤ v := by
        rw [hv, le_div_iff₀ hα0]
        nlinarith
      have hA : θ * θ' ≤ 2 * p + u * v := by
        have : p + u + v ≤ 2 := by linarith
        nlinarith
      have hB : (1 - θ) * (1 - θ') ≤ 1 - p := by
        have h1 : (1 - θ) * (1 - θ') ≤ (1 - θ) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have hB0 : 0 ≤ (1 - θ) * (1 - θ') := mul_nonneg (by linarith) (by linarith)
      calc θ * θ' * ((1 - θ) * (1 - θ')) ≤ (2 * p + u * v) * (1 - p) :=
            mul_le_mul hA hB hB0 (by linarith)
        _ ≤ 2 * (u * v + p * (1 - p)) := by nlinarith
    · -- `θ' ≤ θ`, both on the left of `p`.
      have hA : θ * θ' ≤ p := by
        have h1 : θ * θ' ≤ θ * 1 := mul_le_mul_of_nonneg_left hθ'1 hθ0.le
        linarith
      have hB : (1 - θ) * (1 - θ') ≤ 2 * (1 - p) + u * v := by
        nlinarith
      have hB0 : 0 ≤ (1 - θ) * (1 - θ') := mul_nonneg (by linarith) (by linarith)
      calc θ * θ' * ((1 - θ) * (1 - θ')) ≤ p * (2 * (1 - p) + u * v) :=
            mul_le_mul hA hB hB0 hp0
        _ ≤ 2 * (u * v + p * (1 - p)) := by nlinarith
  · have hneg : θ' * (1 - θ') ≤ 0 := by
      rcases not_and_or.mp hθ'01 with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hθθ : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0.le (by linarith)
    have : θ * (1 - θ) * (θ' * (1 - θ')) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθθ hneg
    linarith

/-- The quadratic at a relative position, compared between interval lengths `1 - α` and `1 - β`. -/
private theorem quadratic_rescale (θ η p α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ((θ - (1 - α) * p) / α) ^ 2 - (η - (1 - α) * p) / α =
      ((θ - p) ^ 2 / (α * β) + p * (1 - p)) * (β / α - 1) +
        β / α * (((θ - (1 - β) * p) / β) ^ 2 - (η - (1 - β) * p) / β) := by
  field_simp
  ring

/-- Proposition 2 at `max η (θ ^ 2)`: for `0 < θ < 1` and `η < θ`, `0 < ξ(θ, η) ≤ 1` and the
quadratic `((θ - t) / α) ^ 2 - (η - t) / α` is nonnegative for `0 < α ≤ ξ(θ, η)` and
`0 ≤ t ≤ 1 - α`. -/
private theorem letendreXi_spec {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : η < θ) :
    0 < letendreXi θ η ∧ letendreXi θ η ≤ 1 ∧ ∀ α : ℝ, 0 < α → α ≤ letendreXi θ η →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 - α → 0 ≤ ((θ - t) / α) ^ 2 - (η - t) / α := by
  have hsq : θ ^ 2 < θ := by nlinarith
  have hξ : letendreXi θ (max η (θ ^ 2)) = letendreXi θ η := by
    rcases le_total η (θ ^ 2) with h | h
    · rw [max_eq_right h, letendreXi_of_le_sq le_rfl, letendreXi_of_le_sq h]
    · rw [max_eq_left h]
  have hcut := (isGreatest_letendreXi (le_max_right η (θ ^ 2)) (max_lt hη hsq)).1
  rw [hξ] at hcut
  obtain ⟨hβ0, hβ1, hquad⟩ := hcut
  refine ⟨hβ0, hβ1, fun α hα hαξ t ht ht1 => ?_⟩
  have h := hquad α hα hαξ t ht ht1
  have hle : (η - t) / α ≤ (max η (θ ^ 2) - t) / α :=
    div_le_div_of_nonneg_right (by linarith [le_max_left η (θ ^ 2)]) hα.le
  linarith

/-- **Finer margin.** Let `0 < θ < 1`, `η < θ` and `δ > 0`, and let `0 < α` with
`α (1 + δ) ≤ ξ(θ, η)`. For `t ∈ [0, 1 - α]`, with `θ' = (θ - t) / α`, the quadratic
`F = θ' ^ 2 - (η - t) / α` satisfies `(θ (1 - θ)) ^ 2 δ ≤ F` and
`θ (1 - θ) θ' (1 - θ') δ ≤ 2 F`. -/
private theorem fine_margin {θ η δ α t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : η < θ)
    (hδ : 0 < δ) (hα : 0 < α) (hαξ : α * (1 + δ) ≤ letendreXi θ η) (ht : 0 ≤ t)
    (ht1 : t ≤ 1 - α) :
    (θ * (1 - θ)) ^ 2 * δ ≤ ((θ - t) / α) ^ 2 - (η - t) / α ∧
      θ * (1 - θ) * ((θ - t) / α * (1 - (θ - t) / α)) * δ ≤
        2 * (((θ - t) / α) ^ 2 - (η - t) / α) := by
  obtain ⟨hβ0, hβ1, hquad⟩ := letendreXi_spec hθ0 hθ1 hη
  set β := letendreXi θ η with hβ
  have hαβ : α < β := by nlinarith
  have hα1 : α < 1 := lt_of_lt_of_le hαβ hβ1
  have h1α : 0 < 1 - α := by linarith
  set p := t / (1 - α) with hp
  have hp0 : 0 ≤ p := div_nonneg ht h1α.le
  have hp1 : p ≤ 1 := (div_le_one h1α).mpr ht1
  have htp : t = (1 - α) * p := by rw [hp]; field_simp
  set s := (1 - β) * p with hs
  have hs0 : 0 ≤ s := mul_nonneg (by linarith) hp0
  have hs1 : s ≤ 1 - β := mul_le_of_le_one_right (by linarith) hp1
  have hFβ : 0 ≤ ((θ - s) / β) ^ 2 - (η - s) / β := hquad β hβ0 le_rfl s hs0 hs1
  have hid := quadratic_rescale θ η p α β hα hβ0
  rw [← htp, ← hs] at hid
  set B := (θ - p) ^ 2 / (α * β) + p * (1 - p) with hB
  have hαβ0 : 0 < α * β := mul_pos hα hβ0
  have hB2 : (θ - p) ^ 2 / α + p * (1 - p) ≤ B := by
    have : (θ - p) ^ 2 / α ≤ (θ - p) ^ 2 / (α * β) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hαβ0 (mul_le_of_le_one_right hα.le hβ1)
    linarith
  have hB0 : 0 ≤ B := by
    have := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    have := div_nonneg (sq_nonneg (θ - p)) hαβ0.le
    linarith
  have hδle : δ ≤ β / α - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hα]
    linarith
  have hFα : B * δ ≤ ((θ - t) / α) ^ 2 - (η - t) / α := by
    rw [hid]
    have h1 : B * δ ≤ B * (β / α - 1) := mul_le_mul_of_nonneg_left hδle hB0
    have h2 : 0 ≤ β / α * (((θ - s) / β) ^ 2 - (η - s) / β) :=
      mul_nonneg (div_nonneg hβ0.le hα.le) hFβ
    linarith
  have hθ' : (θ - t) / α = (θ - p) / α + p := by
    rw [htp]
    field_simp
    ring
  refine ⟨letendre_margin_le_quadratic_of_le_div hθ0.le hθ1.le hδ.le hα hβ0 hβ1
    ((le_div_iff₀ hα).2 (by linarith [mul_comm α (1 + δ)]))
    (fun s hs hs1 => hquad β hβ0 le_rfl s hs hs1) ht ht1, ?_⟩
  · have hpw := prod_le_weight hθ0 hθ1 hp0 hp1 hα hα1.le
    rw [← hθ'] at hpw
    have h1 := mul_le_mul_of_nonneg_right hpw hδ.le
    have h2 := mul_le_mul_of_nonneg_right hB2 hδ.le
    linarith [hFα]

/-- An integer `n ≥ 2` has at least the two divisors `1` and `n`. -/
private theorem two_le_card_divisors {n : ℕ} (hn : 2 ≤ n) : 2 ≤ n.divisors.card := by
  have hn0 : n ≠ 0 := by omega
  exact one_lt_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn0, n, Nat.mem_divisors_self n hn0,
    (show 1 < n from hn).ne⟩

/-- An integer `n ≥ 2` has a prime factor, so its largest exponent is at least `1`. -/
private theorem one_le_sup_factorization {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n.primeFactors.sup n.factorization := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  exact hpos.trans_le (le_sup hp)

/-- Splitting along `e = gcd(d, b)`: every divisor `d` of `a b` in `[X, X + Y]` is `e (d / e)` with
`e ∣ b` and `d / e` a divisor of `a` in `[X / e, X / e + Y / e]`. -/
private theorem shortIntervalDivisorCount_mul_le_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (X Y : ℝ) :
    shortIntervalDivisorCount (a * b) X Y ≤
      ∑ e ∈ b.divisors, shortIntervalDivisorCount a (X / e) (Y / e) := by
  classical
  unfold shortIntervalDivisorCount
  have hmaps : Set.MapsTo (fun d => Nat.gcd d b)
      ((a * b).divisors.filter fun d : ℕ => X ≤ (d : ℝ) ∧ (d : ℝ) ≤ X + Y) b.divisors :=
    fun d _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun e he => ?_
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have he0' : (0 : ℝ) < e := by exact_mod_cast he0
  refine card_le_card_of_injOn (fun d => d / e) ?_ ?_
  · intro d hd
    rw [mem_coe, mem_filter, mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨hdab, -⟩, hX, hXY⟩, hde⟩ := hd
    have hed : e ∣ d := hde ▸ Nat.gcd_dvd_left d b
    have hcast : ((d / e : ℕ) : ℝ) = (d : ℝ) / e := Nat.cast_div hed he0'.ne'
    rw [mem_coe, mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, ha.ne'⟩, ?_, ?_⟩
    · rw [Nat.div_dvd_iff_dvd_mul hed he0, mul_comm, ← hde]
      exact Nat.dvd_mul_gcd_iff_dvd_mul.mpr hdab
    · rw [hcast]
      exact div_le_div_of_nonneg_right hX he0'.le
    · rw [hcast, ← add_div]
      exact div_le_div_of_nonneg_right hXY he0'.le
  · intro d hd d' hd' h
    rw [mem_coe, mem_filter] at hd hd'
    exact (Nat.div_left_inj (hd.2 ▸ Nat.gcd_dvd_left d b) (hd'.2 ▸ Nat.gcd_dvd_left d' b)).mp h

/-- If finitely many naturals have product `n > 1`, their base-`n` logarithms sum to `1`. -/
private theorem sum_logb_eq_one_of_prod_eq {ι : Type*} {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hn : 1 < n) (hf : ∏ i ∈ s, f i = n) : (∑ i ∈ s, Real.logb n (f i)) = 1 := by
  have hn' : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hprod : ∏ i ∈ s, (f i : ℝ) = n := by rw [← Nat.cast_prod, hf]
  have hne : ∏ i ∈ s, (f i : ℝ) ≠ 0 := by rw [hprod]; positivity
  rw [← Real.logb_prod _ _ (prod_ne_zero_iff.mp hne), hprod, Real.logb_self_eq_one hn']

/-- **Choice of the factor `b`.** For `n ≥ 2` and `0 ≤ α < 1` there is a divisor `b` of `n` with
`b ≥ n ^ (1 - α)` and `τ(b) ≤ (V(n) + 1) τ(n) ^ (1 - α)`: order the prime powers of `n` by
Lemma 2 and take the shortest prefix whose product reaches `n ^ (1 - α)`. -/
private theorem exists_dvd_card_divisors_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ b : ℕ, b ∣ n ∧ (1 - α) * Real.log n ≤ Real.log b ∧
      (b.divisors.card : ℝ) ≤ ((n.primeFactors.sup n.factorization : ℕ) + 1 : ℝ) *
        (n.divisors.card : ℝ) ^ (1 - α) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hτ1 : 1 < n.divisors.card := two_le_card_divisors hn
  have hN : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr hn)
  set k := n.primeFactors.card with hk
  set e := n.primeFactors.orderEmbOfFin hk.symm with he
  have heP : ∀ i, e i ∈ n.primeFactors := fun i => n.primeFactors.orderEmbOfFin_mem hk.symm i
  have hprime : ∀ i, (e i).Prime := fun i => Nat.prime_of_mem_primeFactors (heP i)
  have hinj : Set.InjOn e (univ : Finset (Fin k)) := fun i _ j _ h => e.injective h
  have himg : univ.image e = n.primeFactors := image_orderEmbOfFin_univ _ hk.symm
  -- Normalize each prime power and its divisor count by the corresponding full product.
  let P (i : Fin k) := e i ^ n.factorization (e i)
  let T (i : Fin k) := n.factorization (e i) + 1
  have hP : ∏ i, P i = n := by
    rw [← prod_image (f := fun p => p ^ n.factorization p) hinj, himg]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hT : ∏ i, T i = n.divisors.card := by
    rw [Nat.card_divisors hn0, ← himg, prod_image hinj]
  let x (i : Fin k) := Real.logb n.divisors.card (T i)
  let y (i : Fin k) := Real.logb n (P i)
  have hsx : ∑ i, x i = 1 := sum_logb_eq_one_of_prod_eq hτ1 hT
  have hsy : ∑ i, y i = 1 := sum_logb_eq_one_of_prod_eq hn hP
  obtain ⟨σ, hσ⟩ := exists_perm_prefix_sum_le x y (by rw [hsx, hsy])
  let pre : ℕ → Finset (Fin k) := fun s => univ.filter fun i : Fin k => i.val < s
  let F : ℕ → ℝ := fun s => ∑ i ∈ pre s, y (σ i)
  have hFk : F k = 1 := by
    have hpre : pre k = univ := by
      ext i
      simp [pre]
    simp only [F, hpre]
    rw [Equiv.sum_comp σ y, hsy]
  have hF0 : F 0 = 0 := by simp [F, pre]
  have hex : ∃ s, 1 - α ≤ F s := ⟨k, by rw [hFk]; linarith⟩
  have hs1 : 1 - α ≤ F (Nat.find hex) := Nat.find_spec hex
  have hsk : Nat.find hex ≤ k := Nat.find_min' hex (by rw [hFk]; linarith)
  have hs0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, hF0] at hs1
    linarith
  obtain ⟨s', hs'⟩ : ∃ s', Nat.find hex = s' + 1 := Nat.exists_eq_succ_of_ne_zero hs0
  have hFs' : F s' < 1 - α := not_le.mp (Nat.find_min hex (by omega))
  have hs'k : s' < k := by omega
  rw [hs'] at hs1
  have hpre : pre (s' + 1) = insert ⟨s', hs'k⟩ (pre s') := by
    ext i
    simp only [pre, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨s', hs'k⟩ : Fin k) ∉ pre s' := by simp [pre]
  have hrinj : Function.Injective fun i => e (σ i) := e.injective.comp σ.injective
  refine ⟨∏ i ∈ pre (s' + 1), P (σ i), ?_, ?_, ?_⟩
  · calc ∏ i ∈ pre (s' + 1), P (σ i) ∣ ∏ i, P (σ i) :=
          prod_dvd_prod_of_subset _ _ _ (subset_univ _)
      _ = n := (Equiv.prod_comp σ P).trans hP
  · rw [← le_div_iff₀ hN, Real.log_div_log, Nat.cast_prod, Real.logb_prod]
    · exact hs1
    · intro i _
      exact_mod_cast pow_ne_zero _ (hprime (σ i)).ne_zero
  · have hτb : (∏ i ∈ pre (s' + 1), P (σ i)).divisors.card = ∏ i ∈ pre (s' + 1), T (σ i) := by
      rw [← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
      · exact prod_congr rfl fun i _ =>
          ArithmeticFunction.sigma_zero_apply_prime_pow (hprime (σ i))
      · intro i _ j _ hij
        exact Nat.Coprime.pow _ _
          ((Nat.coprime_primes (hprime (σ i)) (hprime (σ j))).mpr (hrinj.ne hij))
    rw [hτb, hpre, prod_insert hnotmem, Nat.cast_mul, Nat.cast_prod]
    have hQpos : 0 < ∏ i ∈ pre s', (T (σ i) : ℝ) :=
      prod_pos fun i _ => by unfold T; positivity
    refine mul_le_mul ?_ ?_ hQpos.le (by positivity)
    · unfold T
      push_cast
      exact add_le_add_left (Nat.cast_le.mpr (le_sup (heP _))) _
    · rw [← Real.logb_le_iff_le_rpow (Nat.one_lt_cast.mpr hτ1) hQpos,
        Real.logb_prod _ _ (prod_ne_zero_iff.mp hQpos.ne')]
      exact (hσ s' hs'k.le).trans hFs'.le

/-- Two divisors with the same part prime to `p` and different `p`-adic orders differ by a
factor at least `2`. -/
private theorem two_mul_le_of_ordCompl_eq {p d d' : ℕ} (hp : p.Prime)
    (h : d / p ^ d.factorization p = d' / p ^ d'.factorization p)
    (hj : d.factorization p < d'.factorization p) : 2 * d ≤ d' := by
  have hsd := Nat.ordProj_mul_ordCompl_eq_self d p
  have hsd' := Nat.ordProj_mul_ordCompl_eq_self d' p
  rw [← h] at hsd'
  have hpow : 2 * p ^ d.factorization p ≤ p ^ d'.factorization p :=
    calc 2 * p ^ d.factorization p ≤ p * p ^ d.factorization p :=
          Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (d.factorization p + 1) := by ring
      _ ≤ p ^ d'.factorization p := Nat.pow_le_pow_right hp.pos hj
  calc 2 * d = 2 * p ^ d.factorization p * (d / p ^ d.factorization p) := by
        rw [mul_assoc, hsd]
    _ ≤ p ^ d'.factorization p * (d / p ^ d.factorization p) := Nat.mul_le_mul_right _ hpow
    _ = d' := hsd'

/-- **Trivial bound.** For `n ≥ 2` and `η < θ`, the window `[n ^ θ, n ^ θ + n ^ η]` lies in
`[n ^ θ, 2 n ^ θ)`, so it contains at most one divisor `p ^ j m` of `n` for each part `m` prime
to a prime `p` of largest exponent: `D (V + 1) ≤ τ(n)`. -/
private theorem shortIntervalDivisorCount_mul_succ_le {n : ℕ} (hn : 2 ≤ n) {θ η : ℝ}
    (hη : η < θ) :
    shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) *
        (n.primeFactors.sup n.factorization + 1) ≤ n.divisors.card := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hpP, hpV⟩ := exists_mem_eq_sup _ hne n.factorization
  have hp := Nat.prime_of_mem_primeFactors hpP
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn0).pow_left _
  have hτ : n.divisors.card =
      (n.primeFactors.sup n.factorization + 1) * (n / p ^ n.factorization p).divisors.card := by
    calc n.divisors.card
        = (p ^ n.factorization p * (n / p ^ n.factorization p)).divisors.card := by
          rw [Nat.ordProj_mul_ordCompl_eq_self n p]
      _ = (p ^ n.factorization p).divisors.card * (n / p ^ n.factorization p).divisors.card :=
          Nat.Coprime.card_divisors_mul hcop
      _ = _ := by rw [Nat.divisors_prime_pow hp, card_map, card_range, hpV]
  have hlt : (n : ℝ) ^ η < (n : ℝ) ^ θ :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) hη
  have hS : shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) ≤
      (n / p ^ n.factorization p).divisors.card := by
    unfold shortIntervalDivisorCount
    refine card_le_card_of_injOn (fun d => d / p ^ d.factorization p) ?_ ?_
    · intro d hd
      rw [mem_coe, mem_filter, Nat.mem_divisors] at hd
      rw [mem_coe, Nat.mem_divisors]
      exact ⟨Nat.ordCompl_dvd_ordCompl_of_dvd hd.1.1 p, (Nat.ordCompl_pos p hn0).ne'⟩
    · intro d hd d' hd' h
      rw [mem_coe, mem_filter] at hd hd'
      have hwin : ∀ {u w : ℕ}, (n : ℝ) ^ θ ≤ u → (w : ℝ) ≤ (n : ℝ) ^ θ + (n : ℝ) ^ η →
          ¬ 2 * u ≤ w := by
        intro u w hu hw h2
        have : (2 : ℝ) * u ≤ w := by exact_mod_cast h2
        linarith
      rcases lt_trichotomy (d.factorization p) (d'.factorization p) with hj | hj | hj
      · exact absurd (two_mul_le_of_ordCompl_eq hp h hj) (hwin hd.2.1 hd'.2.2)
      · calc d = p ^ d.factorization p * (d / p ^ d.factorization p) :=
              (Nat.ordProj_mul_ordCompl_eq_self d p).symm
          _ = p ^ d'.factorization p * (d' / p ^ d'.factorization p) := by
              simp only at h
              rw [h, hj]
          _ = d' := Nat.ordProj_mul_ordCompl_eq_self d' p
      · exact absurd (two_mul_le_of_ordCompl_eq hp h.symm hj) (hwin hd'.2.1 hd.2.2)
  rw [hτ, mul_comm]
  exact Nat.mul_le_mul_left _ hS

-- Every divisor $d$ of $n = a b$ in the window is $e c$ with $e = \gcd(d, b)$ and $c$ a divisor of
-- $a$ in the window scaled by $1/e$; with $e = n^t$ and $a = n^{\alpha'}$, that scaled window is
-- $[a^{\theta'}, a^{\theta'} + a^{\eta'}]$, where $\theta' = (\theta - t)/\alpha'$ and
-- $\eta' = (\eta - t)/\alpha'$.
--
-- The source's proof bounds the count in each scaled window by its Proposition 1 at $\theta'$, a
-- constant times $\theta'(1 - \theta')/\varepsilon' + 1/(\theta'(1 - \theta'))$ with
-- $\varepsilon' = \theta'^2 - \eta'$, and then writes $\theta$ in place of $\theta'$ (p. 9, last
-- display). That second term is unbounded as $\theta'$ tends to $0$ or $1$, so this module derives
-- its own uniform bound $5 L / (\theta(1 - \theta))$ for each scaled window. It combines a sharper
-- count from Cohen's inequality (`prod_zpow_le_lcm_zpow_mul_prod_gcd`, Lemma 1), at most
-- $1 + x(1 - x)/\varepsilon + \sqrt{2/\varepsilon}$ divisors of $a$ in
-- $[a^x, a^x + a^{x^2 - \varepsilon}]$, with a finer form of the margin of Proposition 3:
-- $\varepsilon' \ge (\theta(1 - \theta))^2 / L$, from Proposition 2 (`isGreatest_letendreXi`) and
-- `letendre_margin_le_quadratic_of_le_div`, the rescaling lemma behind
-- `exists_alpha_with_margin` (which in turn uses `letendre_margin_le_weight`), and
-- $\theta'(1 - \theta') \le 2 L \varepsilon' / (\theta(1 - \theta))$. (Proposition 3,
-- `exists_alpha_with_margin`, gives the first bound only when
-- $\eta \ge \theta^2 - (\theta(1 - \theta))^2 / L$, and only up to an unspecified $\alpha$.)
/-- **Per-divisor bound.** Let `n = a b ≥ 2` with `a e ≤ n`, `1 ≤ e`, `0 < θ < 1`, `η < θ`,
`L ≥ 1 / 2`, and `log a (1 + 1 / L) ≤ ξ(θ, η) log n`. Then at most `5 L / (θ (1 - θ))` divisors of
`a` lie in `[n ^ θ / e, n ^ θ / e + n ^ η / e]`. In base `a` the window is
`[a ^ θ', a ^ θ' + a ^ η']`; the fine margin and the sharper count bound it uniformly in `θ'`. -/
private theorem shortIntervalDivisorCount_scaled_le {n a e : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a)
    (he : 1 ≤ e) (hae : a * e ≤ n) {θ η L : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : η < θ)
    (hL : 1 / 2 ≤ L) (hα : Real.log a * (1 + 1 / L) ≤ letendreXi θ η * Real.log n) :
    (shortIntervalDivisorCount a ((n : ℝ) ^ θ / e) ((n : ℝ) ^ η / e) : ℝ) ≤
      5 * (L / (θ * (1 - θ))) := by
  have hc : 0 < θ * (1 - θ) := mul_pos hθ0 (by linarith)
  have hc4 : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have hL0 : 0 < L := by linarith
  have hK : 2 ≤ L / (θ * (1 - θ)) := by
    rw [le_div_iff₀ hc]
    linarith
  rcases ha.eq_or_lt with rfl | ha2
  · exact (shortIntervalDivisorCount_one_le_one _ _).trans (by linarith)
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have ha1 : (1 : ℝ) < a := Nat.one_lt_cast.mpr ha2
  have hn0 : (0 : ℝ) < n := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  set α := Real.logb n a with hαdef
  set t := Real.logb n e with htdef
  have hαpos : 0 < α := Real.logb_pos hn1 ha1
  have ht0 : 0 ≤ t := Real.logb_nonneg hn1 (by exact_mod_cast he)
  have ht1 : t ≤ 1 - α := by
    rw [le_sub_iff_add_le, add_comm, hαdef, htdef, ← Real.logb_mul ha0.ne' he0.ne']
    exact (Real.logb_le_logb_of_le hn1 (mul_pos ha0 he0) (by exact_mod_cast hae)).trans_eq
      (Real.logb_self_eq_one hn1)
  have hαξ : α * (1 + 1 / L) ≤ letendreXi θ η := by
    rwa [hαdef, Real.logb, div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos hn1)]
  obtain ⟨hF1, hF2⟩ := fine_margin hθ0 hθ1 hη (by positivity : (0 : ℝ) < 1 / L) hαpos hαξ ht0 ht1
  have hscale (x : ℝ) : (n : ℝ) ^ x / e = (a : ℝ) ^ ((x - t) / α) := by
    have haPow : (n : ℝ) ^ α = a := Real.rpow_logb hn0 hn1.ne' ha0
    have hePow : (n : ℝ) ^ t = e := Real.rpow_logb hn0 hn1.ne' he0
    rw [← haPow, ← hePow, ← Real.rpow_sub hn0, ← Real.rpow_mul hn0.le,
      mul_div_cancel₀ _ hαpos.ne']
  rw [hscale θ, hscale η]
  set θ' := (θ - t) / α with hθ'
  set η' := (η - t) / α with hη'
  have hηθ' : η' < θ' := by
    rw [hη', hθ']
    exact div_lt_div_of_pos_right (by linarith) hαpos
  rcases lt_or_ge θ' 0 with hneg | hnonneg
  · -- The window lies in `(0, 2)`: at most the divisor `1`.
    have hXa : (a : ℝ) ^ θ' < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 hneg
    have hYa : (a : ℝ) ^ η' < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 (hηθ'.trans hneg)
    refine le_trans (b := (1 : ℝ)) (Nat.cast_le_one.mpr ?_) (by linarith)
    unfold shortIntervalDivisorCount
    refine card_le_one_iff_subset_singleton.mpr ⟨1, fun d hd => ?_⟩
    obtain ⟨hd, _, hle⟩ := mem_filter.mp hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hd2 : (d : ℝ) < 2 := by linarith
    have : d < 2 := by exact_mod_cast hd2
    exact mem_singleton.mpr (by omega)
  rcases le_or_gt θ' 1 with hle1 | hgt1
  · -- The sharper count with `x = θ'` and `ε = θ' ^ 2 - η'`.
    have hFpos : 0 < θ' ^ 2 - η' := lt_of_lt_of_le (by positivity) hF1
    have hR1 := shortIntervalDivisorCount_window_le ha hnonneg hle1 hFpos
    rw [sub_sub_cancel] at hR1
    have hterm1 : θ' * (1 - θ') / (θ' ^ 2 - η') ≤ 2 * (L / (θ * (1 - θ))) := by
      rw [div_le_iff₀ hFpos]
      calc θ' * (1 - θ') = θ * (1 - θ) * (θ' * (1 - θ')) * (1 / L) * (L / (θ * (1 - θ))) := by
            field_simp
        _ ≤ 2 * (θ' ^ 2 - η') * (L / (θ * (1 - θ))) :=
            mul_le_mul_of_nonneg_right hF2 (by positivity)
        _ = 2 * (L / (θ * (1 - θ))) * (θ' ^ 2 - η') := by ring
    have hterm2 : Real.sqrt (2 / (θ' ^ 2 - η')) ≤ 2 * (L / (θ * (1 - θ))) := by
      have hc2 : 0 < (θ * (1 - θ)) ^ 2 * (1 / L) := by positivity
      rw [Real.sqrt_le_left (by positivity)]
      calc 2 / (θ' ^ 2 - η') ≤ 2 / ((θ * (1 - θ)) ^ 2 * (1 / L)) :=
            div_le_div_of_nonneg_left (by norm_num) hc2 hF1
        _ = 2 * L / (θ * (1 - θ)) ^ 2 := by field_simp
        _ ≤ (2 * (L / (θ * (1 - θ)))) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            field_simp
            nlinarith
    linarith
  · -- The window starts above `a`: no divisors.
    have hgt : (a : ℝ) < (a : ℝ) ^ θ' := Real.self_lt_rpow_of_one_lt ha1 hgt1
    have h0 : shortIntervalDivisorCount a ((a : ℝ) ^ θ') ((a : ℝ) ^ η') = 0 := by
      unfold shortIntervalDivisorCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro d hd hwin
      have : (d : ℝ) ≤ a := by exact_mod_cast Nat.divisor_le hd
      linarith [hwin.1]
    rw [h0, Nat.cast_zero]
    positivity

-- Write $\tau = \tau(n)$, $V = V(n)$, $L = \log \tau$, $\xi = \xi(\theta, \eta)$ and
-- $\alpha = \xi / (1 + 1/L)$. Ordering the prime powers of $n$ by `exists_perm_prefix_sum_le`
-- (Lemma 2) and taking the shortest prefix whose product $b$ reaches $n^{1 - \alpha}$ gives
-- $n / b \le n^\alpha$ and $\tau(b) \le (V + 1) \tau^{1 - \alpha} \le 2 \exp(1) V \tau^{1 - \xi}$.
-- The constant $C = 10 \exp(1)$ of Theorem 1 is derived here.
/-- Theorem 1 with the explicit constant `10 e`, derived here. -/
private theorem shortIntervalDivisorCount_le_letendre_aux {θ η : ℝ} (hη0 : 0 < η) (hηθ : η < θ)
    (hθ1 : θ < 1) {n : ℕ} (hn : 2 ≤ n) :
    (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
      10 * Real.exp 1 * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
        ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card /
          (θ * (1 - θ))) := by
  have hθ0 : 0 < θ := hη0.trans hηθ
  have hτ2 := two_le_card_divisors hn
  have hτ1 : (1 : ℝ) ≤ n.divisors.card := by exact_mod_cast (by omega : 1 ≤ n.divisors.card)
  have hτ0 : (0 : ℝ) < n.divisors.card := by linarith
  have hV1 : (1 : ℝ) ≤ ((n.primeFactors.sup n.factorization : ℕ) : ℝ) := by
    exact_mod_cast one_le_sup_factorization hn
  set L := Real.log n.divisors.card with hLdef
  have hL2 : 1 / 2 ≤ L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hτ2)
    have h12 : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hξ0, hξ1, -⟩ := letendreXi_spec hθ0 hθ1 hηθ
  set ξ := letendreXi θ η with hξ
  have hd : 0 < 1 + 1 / L := by positivity
  set α := ξ / (1 + 1 / L) with hαdef
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α < 1 := by
    rw [hαdef, div_lt_one hd]
    have : 0 < 1 / L := by positivity
    linarith
  obtain ⟨b, ⟨a, hab⟩, hlogb, hτb⟩ := exists_dvd_card_divisors_le hn hα0 hα1
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; omega
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by subst h; omega
  have hnR : (n : ℝ) = (b : ℝ) * a := by exact_mod_cast hab
  have hloga : Real.log a * (1 + 1 / L) ≤ ξ * Real.log n := by
    have hlog : Real.log n = Real.log b + Real.log a := by
      rw [hnR, Real.log_mul (by positivity) (by positivity)]
    have : Real.log a ≤ α * Real.log n := by linarith
    calc Real.log a * (1 + 1 / L) ≤ α * Real.log n * (1 + 1 / L) :=
          mul_le_mul_of_nonneg_right this hd.le
      _ = ξ * Real.log n := by rw [hαdef]; field_simp
  have hsplit := shortIntervalDivisorCount_mul_le_sum ha0 hb0 ((n : ℝ) ^ θ) ((n : ℝ) ^ η)
  rw [show a * b = n by rw [hab]; ring] at hsplit
  have hper : ∀ e ∈ b.divisors,
      (shortIntervalDivisorCount a ((n : ℝ) ^ θ / e) ((n : ℝ) ^ η / e) : ℝ) ≤
        5 * (L / (θ * (1 - θ))) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hae : a * e ≤ n := by
      rw [hab, mul_comm b a]
      exact Nat.mul_le_mul_left a (Nat.divisor_le he)
    exact shortIntervalDivisorCount_scaled_le hn (by omega) he1 hae hθ0 hθ1 hηθ hL2 hloga
  have hD : (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
      (b.divisors.card : ℝ) * (5 * (L / (θ * (1 - θ)))) := by
    refine (Nat.cast_le.mpr hsplit).trans ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hper
  -- `τ ^ (1 - α) ≤ e τ ^ (1 - ξ)`, since `ξ - α ≤ 1 / L`.
  have hgap : ξ - α ≤ 1 / L := by
    have h : ξ - 1 / L ≤ α := by
      rw [hαdef, le_div_iff₀ hd]
      have : 0 < 1 / L := by positivity
      nlinarith
    linarith
  have hpow : (n.divisors.card : ℝ) ^ (1 - α) ≤
      Real.exp 1 * (n.divisors.card : ℝ) ^ (1 - ξ) := by
    rw [← sub_add_sub_cancel 1 ξ α, Real.rpow_add hτ0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le hτ1 hgap).trans ?_
    rw [one_div, hLdef]
    exact Real.rpow_inv_log_le_exp_one
  have hVV : ((n.primeFactors.sup n.factorization : ℕ) : ℝ) + 1 ≤
      2 * ((n.primeFactors.sup n.factorization : ℕ) : ℝ) := by linarith
  calc (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ)
      ≤ (b.divisors.card : ℝ) * (5 * (L / (θ * (1 - θ)))) := hD
    _ ≤ (((n.primeFactors.sup n.factorization : ℕ) : ℝ) + 1) *
          (n.divisors.card : ℝ) ^ (1 - α) * (5 * (L / (θ * (1 - θ)))) :=
        mul_le_mul_of_nonneg_right hτb (by positivity)
    _ ≤ (2 * ((n.primeFactors.sup n.factorization : ℕ) : ℝ)) *
          (Real.exp 1 * (n.divisors.card : ℝ) ^ (1 - ξ)) * (5 * (L / (θ * (1 - θ)))) := by
        gcongr
    _ = 10 * Real.exp 1 * (n.divisors.card : ℝ) ^ (1 - ξ) *
          ((n.primeFactors.sup n.factorization : ℕ) * L / (θ * (1 - θ))) := by ring

@[expose] public section

/-- **Letendre's bound for divisors in short intervals.** For a natural number $n$ and real numbers
$X$, $Y$, let $D_n(X, Y)$ be the number of divisors $d$ of $n$ with $X \le d \le X + Y$, let
$\tau(n)$ be the number of divisors of $n$, let $V(n)$ be the largest exponent in the prime
factorization of $n$, and let $\xi(\theta, \eta)$ be Letendre's saving exponent. There is an
absolute constant $C$ such that for all real numbers $\theta$, $\eta$ with $0 < \eta < \theta < 1$
and every integer $n \ge 2$,
$D_n(n^\theta, n^\eta) \le C \tau(n)^{1 - \xi(\theta, \eta)} V(n) \log \tau(n) /
(\theta(1 - \theta))$.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Theorem 1 (`integers-2026-A115-thm-1`). -/
public theorem exists_shortIntervalDivisorCount_le_letendre :
    ∃ C : ℝ, ∀ θ η : ℝ, 0 < η → η < θ → θ < 1 → ∀ n : ℕ, 2 ≤ n →
      (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
        C * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card /
            (θ * (1 - θ))) :=
  ⟨10 * Real.exp 1, fun _ _ hη0 hηθ hθ1 _ hn =>
    shortIntervalDivisorCount_le_letendre_aux hη0 hηθ hθ1 hn⟩

/-- **Letendre's square-root bound for divisors in short intervals.** For a natural number $n$
and real numbers $X$, $Y$, let $D_n(X, Y)$ be the number of divisors $d$ of $n$ with
$X \le d \le X + Y$, let $\tau(n)$ be the number of divisors of $n$, and let $\xi(\theta, \eta)$
be Letendre's saving exponent. There is an absolute constant $C$ such that for all real numbers
$\theta$, $\eta$ with $0 < \eta < \theta < 1$ and every integer $n \ge 2$,
$D_n(n^\theta, n^\eta) \le C \tau(n)^{1 - \xi(\theta, \eta)/2}
\sqrt{\log \tau(n) / (\theta(1 - \theta))}$.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Corollary 1 (`integers-2026-A115-cor-1`, journal version). -/
public theorem exists_shortIntervalDivisorCount_le_sqrt_letendre :
    ∃ C : ℝ, ∀ θ η : ℝ, 0 < η → η < θ → θ < 1 → ∀ n : ℕ, 2 ≤ n →
      (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
        C * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η / 2) *
          Real.sqrt (Real.log n.divisors.card / (θ * (1 - θ))) := by
  -- Corollary 1 follows from Theorem 1 and the bound $D_n(n^\theta, n^\eta) (V + 1) \le \tau$,
  -- which the source observes before Corollary 1, by taking the geometric mean of the two bounds.
  obtain ⟨C, hC⟩ := exists_shortIntervalDivisorCount_le_letendre
  refine ⟨Real.sqrt (max C 0), fun θ η hη0 hηθ hθ1 n hn => ?_⟩
  have hθ0 : 0 < θ := hη0.trans hηθ
  have hc : 0 < θ * (1 - θ) := mul_pos hθ0 (by linarith)
  have hτ1 : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (two_le_card_divisors hn).trans' one_le_two
  have hτ0 : (0 : ℝ) < n.divisors.card := by linarith
  have hL0 : 0 ≤ Real.log n.divisors.card := Real.log_nonneg hτ1
  have hV1 : (1 : ℝ) ≤ ((n.primeFactors.sup n.factorization : ℕ) : ℝ) := by
    exact_mod_cast one_le_sup_factorization hn
  have hK0 : 0 ≤ Real.log n.divisors.card / (θ * (1 - θ)) := div_nonneg hL0 hc.le
  have hD0 : (0 : ℝ) ≤ shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) :=
    Nat.cast_nonneg _
  -- Theorem 1, with `max C 0` for `C`.
  have h1 : (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
      max C 0 * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
        (((n.primeFactors.sup n.factorization : ℕ) : ℝ) *
          (Real.log n.divisors.card / (θ * (1 - θ)))) := by
    have hT : 0 ≤ (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
        (((n.primeFactors.sup n.factorization : ℕ) : ℝ) *
          (Real.log n.divisors.card / (θ * (1 - θ)))) := by positivity
    calc (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ)
        ≤ C * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card /
            (θ * (1 - θ))) := hC θ η hη0 hηθ hθ1 n hn
      _ = C * ((n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          (((n.primeFactors.sup n.factorization : ℕ) : ℝ) *
            (Real.log n.divisors.card / (θ * (1 - θ))))) := by ring
      _ ≤ max C 0 * ((n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          (((n.primeFactors.sup n.factorization : ℕ) : ℝ) *
            (Real.log n.divisors.card / (θ * (1 - θ))))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hT
      _ = _ := by ring
  -- The trivial bound `D (V + 1) ≤ τ`.
  have h2 : (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) *
      (((n.primeFactors.sup n.factorization : ℕ) : ℝ) + 1) ≤ n.divisors.card := by
    exact_mod_cast shortIntervalDivisorCount_mul_succ_le hn hηθ
  have hDV : (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) *
      ((n.primeFactors.sup n.factorization : ℕ) : ℝ) ≤ n.divisors.card := by nlinarith
  have hτsplit : (n.divisors.card : ℝ) ^ (2 - letendreXi θ η) =
      (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) * n.divisors.card := by
    rw [show 2 - letendreXi θ η = (1 - letendreXi θ η) + 1 by ring, Real.rpow_add hτ0,
      Real.rpow_one]
  -- The geometric mean of the two bounds.
  have hD2 : (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ^ 2 ≤
      max C 0 * (n.divisors.card : ℝ) ^ (2 - letendreXi θ η) *
        (Real.log n.divisors.card / (θ * (1 - θ))) := by
    have hM : 0 ≤ max C 0 * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
        (Real.log n.divisors.card / (θ * (1 - θ))) := by positivity
    calc (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ^ 2
        = (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) *
          shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) := sq _
      _ ≤ (max C 0 * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          (((n.primeFactors.sup n.factorization : ℕ) : ℝ) *
            (Real.log n.divisors.card / (θ * (1 - θ))))) *
          shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_right h1 hD0
      _ = max C 0 * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          (Real.log n.divisors.card / (θ * (1 - θ))) *
          ((shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) *
            ((n.primeFactors.sup n.factorization : ℕ) : ℝ)) := by ring
      _ ≤ max C 0 * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          (Real.log n.divisors.card / (θ * (1 - θ))) * n.divisors.card :=
          mul_le_mul_of_nonneg_left hDV hM
      _ = _ := by rw [hτsplit]; ring
  have hsq : ((n.divisors.card : ℝ) ^ (1 - letendreXi θ η / 2)) ^ 2 =
      (n.divisors.card : ℝ) ^ (2 - letendreXi θ η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
    congr 1
    push_cast
    ring
  have hR0 : 0 ≤ Real.sqrt (max C 0) * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η / 2) *
      Real.sqrt (Real.log n.divisors.card / (θ * (1 - θ))) := by positivity
  have hR2 : (Real.sqrt (max C 0) * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η / 2) *
      Real.sqrt (Real.log n.divisors.card / (θ * (1 - θ)))) ^ 2 =
      max C 0 * (n.divisors.card : ℝ) ^ (2 - letendreXi θ η) *
        (Real.log n.divisors.card / (θ * (1 - θ))) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt hK0, hsq]
  rw [← hR2] at hD2
  exact (pow_le_pow_iff_left₀ hD0 hR0 two_ne_zero).mp hD2

end

end MetaMathlibExt
