/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.DivisorsShortInterval
import Mathlib.Analysis.SpecialFunctions.Sqrt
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
    have h1 : (((a : ℝ) ^ x) ^ t) ^ k = (a : ℝ) ^ (x * t * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le,
        ← Real.rpow_mul ha0.le]
    have h2 : (a : ℝ) ^ m * ((a : ℝ) ^ (x ^ 2 - ε)) ^ P =
        (a : ℝ) ^ ((m : ℝ) + (x ^ 2 - ε) * P) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le,
        ← Real.rpow_add ha0]
    rw [← h1, ← h2]
    exact hmain
  have hexp := (Real.rpow_le_rpow_left_iff ha1).mp hrpow
  have h2mR : 2 * (m : ℝ) = (t : ℝ) * ((t : ℝ) + 1) := by exact_mod_cast h2m
  have h2P : 2 * (P : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    -- Twice the number of pairs `i < j` in `Fin k` is `k (k - 1)`.
    have h : 2 * ∑ i : Fin k, #(Ioi i) = k * (k - 1) := by
      simp only [Fin.card_Ioi]
      rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k, sum_range_reflect (fun i => i) k,
        mul_comm, sum_range_id_mul_two]
    rw [← hP] at h
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0] at h ⊢
      simp only [Nat.cast_zero, zero_mul]
      have : P = 0 := by omega
      simp [this]
    · have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have h' := congrArg (fun z : ℕ => (z : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_ofNat, hsub] at h'
      exact h'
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

/-- **Sharper count for a short window.** For `a ≥ 1`, `0 ≤ x ≤ 1` and `ε > 0`, the number of
divisors of `a` in `[a ^ x, a ^ x + a ^ (x ^ 2 - ε)]` is at most `1 + x (1 - x) / ε + √(2 / ε)`. -/
private theorem shortIntervalDivisorCount_window_le {a : ℕ} (ha : 1 ≤ a) {x ε : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    (shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ) ≤
      1 + x * (1 - x) / ε + Real.sqrt (2 / ε) := by
  have hc : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hcε : 0 ≤ x * (1 - x) / ε := div_nonneg hc hε.le
  have hs0 : 0 ≤ Real.sqrt (2 / ε) := Real.sqrt_nonneg _
  rcases (show a = 1 ∨ 2 ≤ a by omega) with ha1 | ha2
  · have h1 : shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) ≤ 1 :=
      (shortIntervalDivisorCount_le_card_divisors a _ _).trans (by subst ha1; simp)
    have h1' : (shortIntervalDivisorCount a ((a : ℝ) ^ x) ((a : ℝ) ^ (x ^ 2 - ε)) : ℝ) ≤ 1 := by
      exact_mod_cast h1
    linarith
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
  have h : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rw [mem_singleton.mp hd]
      exact Nat.mem_divisors_self n (by omega)
  calc 2 = ({1, n} : Finset ℕ).card := (card_pair (by omega)).symm
    _ ≤ n.divisors.card := card_le_card h

/-- An integer `n ≥ 2` has a prime factor, so its largest exponent is at least `1`. -/
private theorem one_le_sup_factorization {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n.primeFactors.sup n.factorization := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩
  exact (hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)).trans_le (le_sup hmem)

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
    have heb : e ∣ b := hde ▸ Nat.gcd_dvd_right d b
    have hcast : ((d / e : ℕ) : ℝ) = (d : ℝ) / e := Nat.cast_div hed he0'.ne'
    rw [mem_coe, mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, ha.ne'⟩, ?_, ?_⟩
    · have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d hb)
      rw [hde] at hcop
      apply hcop.dvd_of_dvd_mul_right
      obtain ⟨c, rfl⟩ := hed
      obtain ⟨b', rfl⟩ := heb
      rw [Nat.mul_div_cancel_left c he0, Nat.mul_div_cancel_left b' he0]
      refine Nat.dvd_of_mul_dvd_mul_left he0 ?_
      rw [show e * (a * b') = a * (e * b') by ring]
      exact hdab
    · rw [hcast]
      exact div_le_div_of_nonneg_right hX he0'.le
    · rw [hcast, ← add_div]
      exact div_le_div_of_nonneg_right hXY he0'.le
  · intro d hd d' hd' h
    rw [mem_coe, mem_filter] at hd hd'
    exact (Nat.div_left_inj (hd.2 ▸ Nat.gcd_dvd_left d b) (hd'.2 ▸ Nat.gcd_dvd_left d' b)).mp h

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
  have hτ1 : (1 : ℝ) < n.divisors.card := by
    exact_mod_cast (two_le_card_divisors hn).trans_lt' one_lt_two
  have hL : 0 < Real.log n.divisors.card := Real.log_pos hτ1
  have hN : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set k := n.primeFactors.card with hk
  set e := n.primeFactors.orderEmbOfFin hk.symm with he
  have heP : ∀ i, e i ∈ n.primeFactors := fun i => n.primeFactors.orderEmbOfFin_mem hk.symm i
  have hprime : ∀ i, (e i).Prime := fun i => Nat.prime_of_mem_primeFactors (heP i)
  have hinj : Set.InjOn e (univ : Finset (Fin k)) := fun i _ j _ h => e.injective h
  have himg : univ.image e = n.primeFactors := image_orderEmbOfFin_univ _ hk.symm
  let x : Fin k → ℝ := fun i =>
    Real.log ((n.factorization (e i) : ℝ) + 1) / Real.log n.divisors.card
  let y : Fin k → ℝ := fun i => n.factorization (e i) * Real.log (e i) / Real.log n
  have hsx : ∑ i, x i = 1 := by
    have h : Real.log n.divisors.card = ∑ i, Real.log ((n.factorization (e i) : ℝ) + 1) := by
      rw [Nat.card_divisors hn0, ← himg, prod_image hinj, Nat.cast_prod, Real.log_prod]
      · push_cast
        rfl
      · intro i _
        positivity
    simp only [x, div_eq_mul_inv, ← sum_mul, ← h]
    exact mul_inv_cancel₀ hL.ne'
  have hsy : ∑ i, y i = 1 := by
    have h : Real.log n = ∑ i, n.factorization (e i) * Real.log (e i) := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
      rw [← himg, prod_image hinj, Nat.cast_prod, Real.log_prod]
      · simp only [Nat.cast_pow, Real.log_pow]
      · intro i _
        exact_mod_cast pow_ne_zero _ (hprime i).ne_zero
    simp only [y, div_eq_mul_inv, ← sum_mul, ← h]
    exact mul_inv_cancel₀ hN.ne'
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
  refine ⟨∏ i ∈ pre (s' + 1), e (σ i) ^ n.factorization (e (σ i)), ?_, ?_, ?_⟩
  · have hn' : ∏ i, e (σ i) ^ n.factorization (e (σ i)) = n := by
      rw [Equiv.prod_comp σ (fun i => e i ^ n.factorization (e i)),
        ← prod_image (f := fun p => p ^ n.factorization p) hinj, himg]
      exact (Nat.prod_primeFactors_pow_factorization hn0).symm
    calc ∏ i ∈ pre (s' + 1), e (σ i) ^ n.factorization (e (σ i))
        ∣ ∏ i, e (σ i) ^ n.factorization (e (σ i)) :=
          prod_dvd_prod_of_subset _ _ _ (subset_univ _)
      _ = n := hn'
  · have hb : Real.log (∏ i ∈ pre (s' + 1), e (σ i) ^ n.factorization (e (σ i)) : ℕ) =
        Real.log n * F (s' + 1) := by
      rw [Nat.cast_prod, Real.log_prod, mul_sum]
      · refine sum_congr rfl fun i _ => ?_
        simp only [y]
        rw [Nat.cast_pow, Real.log_pow]
        field_simp
      · intro i _
        exact_mod_cast pow_ne_zero _ (hprime (σ i)).ne_zero
    rw [hb]
    nlinarith
  · have hτb : (∏ i ∈ pre (s' + 1), e (σ i) ^ n.factorization (e (σ i))).divisors.card =
        ∏ i ∈ pre (s' + 1), (n.factorization (e (σ i)) + 1) := by
      rw [← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
      · exact prod_congr rfl fun i _ =>
          ArithmeticFunction.sigma_zero_apply_prime_pow (hprime (σ i))
      · intro i _ j _ hij
        exact Nat.Coprime.pow _ _
          ((Nat.coprime_primes (hprime (σ i)) (hprime (σ j))).mpr (hrinj.ne hij))
    rw [hτb, hpre, prod_insert hnotmem, Nat.cast_mul]
    have hG : ∑ i ∈ pre s', x (σ i) ≤ F s' := hσ s' hs'k.le
    have hQpos : 0 < ∏ i ∈ pre s', ((n.factorization (e (σ i)) : ℝ) + 1) :=
      prod_pos fun i _ => by positivity
    have hlogQ : Real.log (∏ i ∈ pre s', ((n.factorization (e (σ i)) : ℝ) + 1)) =
        Real.log n.divisors.card * ∑ i ∈ pre s', x (σ i) := by
      rw [Real.log_prod (fun i _ => by positivity), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [x]
      field_simp
    have hQ : ∏ i ∈ pre s', ((n.factorization (e (σ i)) : ℝ) + 1) ≤
        (n.divisors.card : ℝ) ^ (1 - α) := by
      have hle : Real.log (∏ i ∈ pre s', ((n.factorization (e (σ i)) : ℝ) + 1)) ≤
          Real.log n.divisors.card * (1 - α) := by
        rw [hlogQ]
        exact mul_le_mul_of_nonneg_left (hG.trans hFs'.le) hL.le
      calc ∏ i ∈ pre s', ((n.factorization (e (σ i)) : ℝ) + 1)
          = Real.exp (Real.log (∏ i ∈ pre s', ((n.factorization (e (σ i)) : ℝ) + 1))) :=
            (Real.exp_log hQpos).symm
        _ ≤ Real.exp (Real.log n.divisors.card * (1 - α)) := Real.exp_le_exp.mpr hle
        _ = (n.divisors.card : ℝ) ^ (1 - α) :=
            (Real.rpow_def_of_pos (by linarith) _).symm
    have hv : (n.factorization (e (σ ⟨s', hs'k⟩)) : ℝ) + 1 ≤
        ((n.primeFactors.sup n.factorization : ℕ) : ℝ) + 1 := by
      have : n.factorization (e (σ ⟨s', hs'k⟩)) ≤ n.primeFactors.sup n.factorization :=
        le_sup (heP _)
      exact_mod_cast (by omega : n.factorization (e (σ ⟨s', hs'k⟩)) + 1 ≤
        n.primeFactors.sup n.factorization + 1)
    push_cast
    exact mul_le_mul hv hQ hQpos.le (by positivity)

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
  rcases (show a = 1 ∨ 2 ≤ a by omega) with ha1 | ha2
  · have h1 : shortIntervalDivisorCount a ((n : ℝ) ^ θ / e) ((n : ℝ) ^ η / e) ≤ 1 :=
      (shortIntervalDivisorCount_le_card_divisors a _ _).trans (by subst ha1; simp)
    have h1' : (shortIntervalDivisorCount a ((n : ℝ) ^ θ / e) ((n : ℝ) ^ η / e) : ℝ) ≤ 1 := by
      exact_mod_cast h1
    linarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hn0 : (0 : ℝ) < n := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hNpos : 0 < Real.log n := Real.log_pos hn1
  have hApos : 0 < Real.log a := Real.log_pos ha1
  have hlogE : 0 ≤ Real.log e := Real.log_nonneg (by exact_mod_cast he)
  have hAe : Real.log a + Real.log e ≤ Real.log n := by
    rw [← Real.log_mul ha0.ne' he0.ne']
    exact Real.log_le_log (mul_pos ha0 he0) (by exact_mod_cast hae)
  set α := Real.log a / Real.log n with hαdef
  have hαpos : 0 < α := div_pos hApos hNpos
  set t := Real.log e / Real.log n with htdef
  have ht0 : 0 ≤ t := div_nonneg hlogE hNpos.le
  have ht1 : t ≤ 1 - α := by
    rw [htdef, hαdef, le_sub_iff_add_le, ← add_div, div_le_one hNpos]
    linarith
  have hαξ : α * (1 + 1 / L) ≤ letendreXi θ η := by
    rw [hαdef, div_mul_eq_mul_div, div_le_iff₀ hNpos]
    exact hα
  obtain ⟨hF1, hF2⟩ := fine_margin hθ0 hθ1 hη (by positivity : (0 : ℝ) < 1 / L) hαpos hαξ ht0 ht1
  have hX : (n : ℝ) ^ θ / e = (a : ℝ) ^ ((θ - t) / α) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos ha0, ← Real.exp_log he0, ← Real.exp_sub]
    congr 1
    rw [htdef, hαdef]
    field_simp
  have hY : (n : ℝ) ^ η / e = (a : ℝ) ^ ((η - t) / α) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos ha0, ← Real.exp_log he0, ← Real.exp_sub]
    congr 1
    rw [htdef, hαdef]
    field_simp
  rw [hX, hY]
  set θ' := (θ - t) / α with hθ'
  set η' := (η - t) / α with hη'
  have hηθ' : η' < θ' := by
    rw [hη', hθ']
    exact div_lt_div_of_pos_right (by linarith) hαpos
  rcases lt_or_ge θ' 0 with hneg | hnonneg
  · -- The window lies in `(0, 2)`: at most the divisor `1`.
    have hXa : (a : ℝ) ^ θ' < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 hneg
    have hYa : (a : ℝ) ^ η' < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 (hηθ'.trans hneg)
    have hle1 : shortIntervalDivisorCount a ((a : ℝ) ^ θ') ((a : ℝ) ^ η') ≤ 1 := by
      unfold shortIntervalDivisorCount
      rw [card_le_one]
      intro d hd d' hd'
      simp only [mem_filter, Nat.mem_divisors] at hd hd'
      have hone : ∀ {u : ℕ}, u ∣ a → (u : ℝ) ≤ (a : ℝ) ^ θ' + (a : ℝ) ^ η' → u = 1 := by
        intro u hu hle
        have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hu (by omega)
        have : (u : ℝ) < 2 := by linarith
        have : u < 2 := by exact_mod_cast this
        omega
      rw [hone hd.1.1 hd.2.2, hone hd'.1.1 hd'.2.2]
    have h1' : (shortIntervalDivisorCount a ((a : ℝ) ^ θ') ((a : ℝ) ^ η') : ℝ) ≤ 1 := by
      exact_mod_cast hle1
    linarith
  rcases le_or_gt θ' 1 with hle1 | hgt1
  · -- The sharper count with `x = θ'` and `ε = θ' ^ 2 - η'`.
    have hFpos : 0 < θ' ^ 2 - η' := lt_of_lt_of_le (by positivity) hF1
    have hwin : (a : ℝ) ^ η' = (a : ℝ) ^ (θ' ^ 2 - (θ' ^ 2 - η')) := by
      congr 1
      ring
    rw [hwin]
    have hR1 := shortIntervalDivisorCount_window_le ha hnonneg hle1 hFpos
    have hterm1 : θ' * (1 - θ') / (θ' ^ 2 - η') ≤ 2 * (L / (θ * (1 - θ))) := by
      rw [div_le_iff₀ hFpos]
      calc θ' * (1 - θ') = θ * (1 - θ) * (θ' * (1 - θ')) * (1 / L) * (L / (θ * (1 - θ))) := by
            field_simp
        _ ≤ 2 * (θ' ^ 2 - η') * (L / (θ * (1 - θ))) :=
            mul_le_mul_of_nonneg_right hF2 (by positivity)
        _ = 2 * (L / (θ * (1 - θ))) * (θ' ^ 2 - η') := by ring
    have hterm2 : Real.sqrt (2 / (θ' ^ 2 - η')) ≤ 2 * (L / (θ * (1 - θ))) := by
      have hc2 : 0 < (θ * (1 - θ)) ^ 2 * (1 / L) := by positivity
      have h2F : 2 / (θ' ^ 2 - η') ≤ (2 * (L / (θ * (1 - θ)))) ^ 2 := by
        calc 2 / (θ' ^ 2 - η') ≤ 2 / ((θ * (1 - θ)) ^ 2 * (1 / L)) :=
              div_le_div_of_nonneg_left (by norm_num) hc2 hF1
          _ = 2 * L / (θ * (1 - θ)) ^ 2 := by field_simp
          _ ≤ (2 * (L / (θ * (1 - θ)))) ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              field_simp
              nlinarith
      calc Real.sqrt (2 / (θ' ^ 2 - η')) ≤ Real.sqrt ((2 * (L / (θ * (1 - θ)))) ^ 2) :=
            Real.sqrt_le_sqrt h2F
        _ = 2 * (L / (θ * (1 - θ))) := Real.sqrt_sq (by positivity)
    linarith
  · -- The window starts above `a`: no divisors.
    have hgt : (a : ℝ) < (a : ℝ) ^ θ' := by
      calc (a : ℝ) = (a : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < (a : ℝ) ^ θ' := Real.rpow_lt_rpow_of_exponent_lt ha1 hgt1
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
    calc (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ)
        ≤ ((∑ e ∈ b.divisors, shortIntervalDivisorCount a ((n : ℝ) ^ θ / e)
            ((n : ℝ) ^ η / e) : ℕ) : ℝ) := by exact_mod_cast hsplit
      _ = ∑ e ∈ b.divisors, (shortIntervalDivisorCount a ((n : ℝ) ^ θ / e)
            ((n : ℝ) ^ η / e) : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _e ∈ b.divisors, 5 * (L / (θ * (1 - θ))) := sum_le_sum hper
      _ = (b.divisors.card : ℝ) * (5 * (L / (θ * (1 - θ)))) := by
          rw [sum_const, nsmul_eq_mul]
  -- `τ ^ (1 - α) ≤ e τ ^ (1 - ξ)`, since `ξ - α ≤ 1 / L`.
  have hgap : ξ - α ≤ 1 / L := by
    have h : ξ - 1 / L ≤ α := by
      rw [hαdef, le_div_iff₀ hd]
      have : 0 < 1 / L := by positivity
      nlinarith
    linarith
  have hpow : (n.divisors.card : ℝ) ^ (1 - α) ≤
      Real.exp 1 * (n.divisors.card : ℝ) ^ (1 - ξ) := by
    have hsplit' : (n.divisors.card : ℝ) ^ (1 - α) =
        (n.divisors.card : ℝ) ^ (1 - ξ) * (n.divisors.card : ℝ) ^ (ξ - α) := by
      rw [← Real.rpow_add hτ0]
      ring_nf
    have he1 : (n.divisors.card : ℝ) ^ (ξ - α) ≤ Real.exp 1 := by
      calc (n.divisors.card : ℝ) ^ (ξ - α) ≤ (n.divisors.card : ℝ) ^ (1 / L) :=
            Real.rpow_le_rpow_of_exponent_le hτ1 hgap
        _ = Real.exp 1 := by
            rw [Real.rpow_def_of_pos hτ0, ← hLdef]
            congr 1
            field_simp
    rw [hsplit', mul_comm]
    exact mul_le_mul_of_nonneg_right he1 (by positivity)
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
