/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.LocalTwists
import MathlibExt.NumberTheory.LSeries.Burgess.QuadraticRoots
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Complete four-shift correlations at prime powers

Average the complete sum along shifts by the largest power of the prime
whose square divides the modulus. The quadratic expansion gives cancellation
off the stationary classes. At odd exponents it gives a square-root saving
unless the stationary congruence holds at the next power as well.
-/

open Finset
open scoped ComplexConjugate

namespace DirichletCharacter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

omit [NeZero q] in
private lemma quad_shift_unit {P u : ZMod q} (hu : u ^ 3 = 0) (b : ZMod q) :
    IsUnit (P + b * u + u ^ 2) ↔ IsUnit P := by
  have hn : IsNilpotent (b * u + u ^ 2) := by
    rw [sq, ← add_mul]
    exact ⟨3, by rw [mul_pow, hu, mul_zero]⟩
  rw [add_assoc]
  refine ⟨fun h => ?_, fun h => hn.isUnit_add_left_of_commute h (Commute.all _ _)⟩
  simpa only [add_neg_cancel_right] using hn.neg.isUnit_add_left_of_commute h (Commute.all _ _)

omit [NeZero q] in
private lemma quad_shift_expansion (χ : DirichletCharacter ℂ q)
    {P Q b e L M u : ZMod q} (hu : u ^ 3 = 0) (hQ : IsUnit Q)
    (h₁ : P * e + L * (P * Q) = b * Q) (h₂ : P + L * P * e + M * (P * Q) = Q) :
    χ (P + b * u + u ^ 2) * conj (χ (Q + e * u + u ^ 2)) =
      χ P * conj (χ Q) * χ (1 + L * u + M * u ^ 2) := by
  have he : (P + b * u + u ^ 2) * Q =
      P * (Q + e * u + u ^ 2) * (1 + L * u + M * u ^ 2) := by
    linear_combination -u * h₁ - u ^ 2 * h₂ - (L * P + M * P * e + M * P * u) * hu
  have hv := (quad_shift_unit hu e).mpr hQ
  have hc {x : ZMod q} (hx : IsUnit x) : conj (χ x) * χ x = 1 := by
    rw [mul_comm, Complex.mul_conj', show ‖χ x‖ = 1 from χ.unit_norm_eq_one hx.unit]
    simp
  apply mul_right_cancel₀ (show χ Q * χ (Q + e * u + u ^ 2) ≠ 0 from
    mul_ne_zero (MulChar.apply_ne_zero_iff.mpr hQ) (MulChar.apply_ne_zero_iff.mpr hv))
  have h := congrArg χ he
  simp only [map_mul] at h
  have hb := hc hQ
  have hd := hc hv
  generalize χ (P + b * u + u ^ 2) = A, χ Q = B, χ (Q + e * u + u ^ 2) = D,
    χ P = C, χ (1 + L * u + M * u ^ 2) = E at h hb hd ⊢
  linear_combination h + A * B * hd - C * D * E * hb

private lemma quadratic_average (hχ : χ.IsPrimitive) {s : ℕ} (hs : s = 1 ∨ s.Prime)
    {a b : ZMod q} (h₂ : (s : ZMod q) ∣ a)
    (hbb : b ^ 2 = 0) (ha : (s : ZMod q) * a ^ 2 = 0) (hb : (s : ZMod q) * b = 0) :
    ‖∑ t : ZMod q, χ (1 + a * t + b * t ^ 2)‖ ≤
      q * ((if (s : ZMod q) * a = 0 then 2 / Real.sqrt s else 0) +
        if a = 0 then 1 else 0) := by
  have ht : ‖∑ t : ZMod q, χ (1 + a * t + b * t ^ 2)‖ ≤ q := by
    apply (norm_sum_le _ _).trans
    simpa [ZMod.card] using sum_le_card_nsmul univ _ 1
      (fun t _ => χ.norm_le_one (1 + a * t + b * t ^ 2))
  by_cases hv : (s : ZMod q) * a = 0
  · rw [ite_eq_left hv]
    by_cases ha₀ : a = 0
    · rw [ite_eq_left ha₀]
      exact ht.trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_left (by positivity)))
    rw [ite_eq_right ha₀, add_zero]
    have hs₀ : 0 < s := hs.elim (fun h => by omega) Nat.Prime.pos
    by_cases hsmall : s ≤ 2
    · apply ht.trans
      apply le_mul_of_one_le_right (by positivity)
      rw [one_le_div (by positivity : 0 < Real.sqrt s), Real.sqrt_le_iff]
      exact ⟨by norm_num, by exact_mod_cast (show s ≤ 2 ^ 2 by omega)⟩
    have hp := hs.resolve_left (by omega)
    by_cases hb₀ : b = 0
    · simp only [hb₀, zero_mul, add_zero, hχ.sum_add_mul_eq_zero ha₀, norm_zero]
      positivity
    have hne : 2 * b ≠ 0 := by
      have := Fact.mk hp
      have ho : addOrderOf b = s := addOrderOf_eq_prime (by rw [nsmul_eq_mul, hb]) hb₀
      intro h
      have hd : addOrderOf b ∣ 2 :=
        addOrderOf_dvd_of_nsmul_eq_zero (by simpa [nsmul_eq_mul] using h)
      rw [ho] at hd
      exact hsmall (Nat.le_of_dvd (by decide) hd)
    obtain ⟨v, rfl⟩ := h₂
    have hsq : ((s : ZMod q) * v) ^ 2 = 0 := by
      rw [sq, mul_assoc, mul_left_comm, hv, mul_zero]
    have hab : (s : ZMod q) * v * b = 0 := by rw [mul_right_comm, hb, zero_mul]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < Real.sqrt s)]
    exact (hχ.norm_sum_quadratic_mul_sqrt_le hp hsq hab hbb hne
      (by rw [mul_left_comm, hb, mul_zero])).trans (by linarith [(Nat.cast_nonneg (α := ℝ) q)])
  rw [hχ.sum_quadratic_eq_zero hv ha hb, norm_zero, ite_eq_right hv]
  split <;> positivity

private lemma stationary_average (hχ : χ.IsPrimitive) {s : ℕ} (hs : s = 1 ∨ s.Prime)
    {u : ZMod q} (hu : u ^ 3 = 0) (hsu : (s : ZMod q) ∣ u) (hu₂ : (s : ZMod q) * u ^ 2 = 0)
    (P Q b e : ZMod q) :
    ‖∑ t : ZMod q, χ (P + b * (u * t) + (u * t) ^ 2) *
      conj (χ (Q + e * (u * t) + (u * t) ^ 2))‖ ≤
      q * ((if s * u * (b * Q - e * P) = 0 then 2 / Real.sqrt s else 0) +
        if u * (b * Q - e * P) = 0 then 1 else 0) := by
  have ht (t : ZMod q) : (u * t) ^ 3 = 0 := by rw [mul_pow, hu, zero_mul]
  by_cases hp : IsUnit P
  case neg =>
    have hz (t : ZMod q) : χ (P + b * (u * t) + (u * t) ^ 2) = 0 :=
      χ.map_nonunit (mt (quad_shift_unit (ht t) b).mp hp)
    simp only [hz, zero_mul, sum_const_zero, norm_zero]
    split_ifs <;> positivity
  by_cases hq : IsUnit Q
  case neg =>
    have hz (t : ZMod q) : χ (Q + e * (u * t) + (u * t) ^ 2) = 0 :=
      χ.map_nonunit (mt (quad_shift_unit (ht t) e).mp hq)
    simp only [hz, map_zero, mul_zero, sum_const_zero, norm_zero]
    split_ifs <;> positivity
  let L := (b * Q - e * P) * (P * Q)⁻¹
  let M := (Q - P - L * P * e) * (P * Q)⁻¹
  have hL : L * (P * Q) = b * Q - e * P := by
    unfold L
    rw [mul_assoc,
      ZMod.inv_mul_of_unit _ (hp.mul hq), mul_one]
  have h₁ : P * e + L * (P * Q) = b * Q := by rw [hL]; ring
  have h₂ : P + L * P * e + M * (P * Q) = Q := by
    unfold M
    rw [mul_assoc (Q - _ - _), ZMod.inv_mul_of_unit _ (hp.mul hq), mul_one]
    ring
  simp_rw [fun t => quad_shift_expansion χ (ht t) hq h₁ h₂, mul_pow u _ 2, ← mul_assoc L,
    ← mul_assoc M, ← Finset.mul_sum, norm_mul, Complex.norm_conj]
  have hn : ‖χ P‖ * ‖χ Q‖ ≤ 1 :=
    (mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  apply (mul_le_of_le_one_left (norm_nonneg _) hn).trans
  have hA : (s : ZMod q) * (L * u) ^ 2 = 0 := by rw [mul_pow, mul_left_comm, hu₂, mul_zero]
  have hB : (s : ZMod q) * (M * u ^ 2) = 0 := by rw [mul_left_comm, hu₂, mul_zero]
  have hBB : (M * u ^ 2) ^ 2 = 0 := by
    rw [mul_pow, ← pow_mul, pow_eq_zero_of_le (by decide : 3 ≤ 2 * 2) hu, mul_zero]
  have hv (v : ZMod q) : v * L = 0 ↔ v * (b * Q - e * P) = 0 := by
    rw [← hL, ← mul_assoc v L (P * Q)]
    exact ⟨fun h => by rw [h, zero_mul],
      fun h => (hp.mul hq).mul_right_cancel (h.trans (zero_mul _).symm)⟩
  have h := quadratic_average hχ hs (dvd_mul_of_dvd_right hsu L) hBB hA hB
  rw [mul_comm L u, ← mul_assoc (s : ZMod q) u L] at h
  simp only [hv] at h
  rw [mul_comm L u]
  exact h

private lemma count_stationary {p m k n : ℕ} (hp : p.Prime)
    (hq : q = p ^ k) (hm : q = n * p ^ m) (A B C : ℤ)
    (hΔ : ¬ (q : ℤ) ∣ B ^ 2 - 4 * A * C) :
    ((univ.filter fun x : ZMod q =>
      (n : ZMod q) * (A * x ^ 2 + B * x + C) = 0).card : ℝ) ≤
      2 * Real.sqrt (q.gcd (B ^ 2 - 4 * A * C).natAbs) * n := by
  let Δ := B ^ 2 - 4 * A * C
  obtain ⟨d, _, hd, hcard⟩ := Int.card_quadratic_mod_prime_pow hp A B C m
  have hdk : 2 * d ≤ k := by
    by_contra! h
    apply hΔ
    rw [hq, Nat.cast_pow]
    exact dvd_trans (pow_dvd_pow _ h.le) hd
  have hg : (p ^ d : ℝ) ≤ Real.sqrt (q.gcd Δ.natAbs) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, mul_comm d]
    have h : p ^ (2 * d) ∣ q.gcd Δ.natAbs := Nat.dvd_gcd
      (by rw [hq]; exact pow_dvd_pow _ hdk)
      (Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact hd))
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q)) h
  let T := (range (p ^ m)).filter fun x : ℕ => (p : ℤ) ^ m ∣ A * (x : ℤ) ^ 2 + B * x + C
  let S := univ.filter fun x : ZMod q => (n : ZMod q) * (A * x ^ 2 + B * x + C) = 0
  have hn : 0 < n := Nat.pos_of_mul_pos_right (hm ▸ NeZero.pos q : 0 < n * p ^ m)
  have hmp := pow_pos hp.pos m
  have hres (x : ZMod q) (hx : x ∈ S) : x.val % p ^ m ∈ T := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hmp), ?_⟩
    have hz : (q : ℤ) ∣ (n : ℤ) * (A * (x.val : ℤ) ^ 2 + B * x.val + C) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using (mem_filter.mp hx).2
    rw [congrArg (Nat.cast : ℕ → ℤ) hm, Nat.cast_mul] at hz
    have h := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hn.ne') hz
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_mod] using h
  have hc : #S ≤ #(T ×ˢ range n) := by
    apply card_le_card_of_injOn (fun x : ZMod q => (x.val % p ^ m, x.val / p ^ m))
    · exact fun x hx => mem_product.mpr ⟨hres x hx, mem_range.mpr
        ((Nat.div_lt_iff_lt_mul hmp).mpr ((ZMod.val_lt x).trans_eq hm))⟩
    intro x _ y _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact ZMod.val_injective _ ((Nat.mod_add_div _ (p ^ m)).symm.trans
      (by rw [h₁, h₂, Nat.mod_add_div]))
  rw [card_product, card_range] at hc
  apply (Nat.cast_le.mpr (hc.trans (Nat.mul_le_mul_right n hcard)) : (#S : ℝ) ≤ _).trans
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num)) (Nat.cast_nonneg _)

private lemma average_le (f : ZMod q → ℂ) (u : ZMod q) (g : ZMod q → ℝ)
    (h : ∀ x, ‖∑ t : ZMod q, f (x + u * t)‖ ≤ q * g x) :
    ‖∑ x, f x‖ ≤ ∑ x, g x := by
  have he : ∑ x : ZMod q, ∑ t : ZMod q, f (x + u * t) = (q : ℂ) * ∑ x, f x := by
    rw [sum_comm]
    have hh (t) : ∑ x, f (x + u * t) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight _) f
    simp only [hh, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ) by exact_mod_cast NeZero.pos q)
  rw [← Complex.norm_natCast q, ← norm_mul, ← he, Complex.norm_natCast, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun x _ => h x))

private lemma sum_stationary {p m l k s : ℕ} (hp : p.Prime) (hq : q = p ^ k)
    (hm : q = p ^ m * p ^ l) (hl : p ^ l = s * p ^ m) (hs : 0 < s) (A B C : ℤ)
    (hΔ : ¬ (q : ℤ) ∣ B ^ 2 - 4 * A * C) :
    (∑ x : ZMod q, ((if (↑(p ^ l : ℕ) : ZMod q) * (A * x ^ 2 + B * x + C) = 0 then
      2 / Real.sqrt s else 0) +
      if (↑(p ^ m : ℕ) : ZMod q) * (A * x ^ 2 + B * x + C) = 0 then (1 : ℝ) else 0)) ≤
      6 * Real.sqrt q * Real.sqrt (q.gcd (B ^ 2 - 4 * A * C).natAbs) := by
  have h₁ := count_stationary hp hq (hm.trans (mul_comm _ _)) A B C hΔ
  have h₂ := count_stationary hp hq hm A B C hΔ
  have hf : Real.sqrt q = (↑(p ^ m : ℕ) : ℝ) * Real.sqrt s := by
    rw [hm, hl, mul_left_comm, ← sq, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Nat.cast_pow, mul_comm]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one]
  apply (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2 / Real.sqrt s))
    h₂).trans
  let D := Real.sqrt (q.gcd (B ^ 2 - 4 * A * C).natAbs)
  have hs' : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
  have hr : (↑(p ^ m : ℕ) : ℝ) ≤ Real.sqrt q := by
    rw [hf]
    exact le_mul_of_one_le_right (by positivity) hs'
  have he : 2 * D * (↑(p ^ l : ℕ) : ℝ) * (2 / Real.sqrt s) = 4 * Real.sqrt q * D := by
    rw [hl, Nat.cast_mul, hf, ← mul_div_assoc, div_eq_iff (by positivity : Real.sqrt s ≠ 0)]
    linear_combination -4 * D * (↑(p ^ m : ℕ) : ℝ) * (Real.sq_sqrt (Nat.cast_nonneg s))
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ D by unfold D; positivity)]

/-- At a prime power of exponent at least two, the complete four-shift
correlation of a primitive Dirichlet character is bounded by six times the
square root of the modulus times the square root of its gcd with the absolute
discriminant `4 |(a-c)(a-d)(b-c)(b-d)|`. There are no restrictions on the shifts. -/
public theorem IsPrimitive.norm_fourShiftSum_prime_pow_le (hχ : χ.IsPrimitive)
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hq : q = p ^ k) (a b c d : ℤ) :
    ‖χ.fourShiftSum a b c d‖ ≤ 6 * Real.sqrt q *
      Real.sqrt (q.gcd (4 * (a - c) * (a - d) * (b - c) * (b - d)).natAbs) := by
  let A := c + d - a - b
  let B := 2 * (c * d - a * b)
  let C := (a + b) * c * d - (c + d) * a * b
  have hdisc : 4 * (a - c) * (a - d) * (b - c) * (b - d) = B ^ 2 - 4 * A * C := by
    unfold A B C
    ring
  rw [hdisc]
  by_cases hΔ : (q : ℤ) ∣ B ^ 2 - 4 * A * C
  · rw [Nat.gcd_eq_left (Int.natCast_dvd.mp hΔ), mul_assoc, Real.mul_self_sqrt (by positivity)]
    exact (norm_fourShiftSum_le χ a b c d).trans (by linarith [(Nat.cast_nonneg (α := ℝ) q)])
  let m := k / 2
  let l := k - m
  let s := p ^ (l - m)
  let u := (↑(p ^ m : ℕ) : ZMod q)
  have hm : q = p ^ m * p ^ l := by rw [← pow_add, show m + l = k by unfold l m; omega, ← hq]
  have hl : p ^ l = s * p ^ m := by
    unfold s
    rw [← pow_add, Nat.sub_add_cancel (show m ≤ l by unfold l m; omega)]
  have hs : s = 1 ∨ s.Prime := by
    have : l - m = 0 ∨ l - m = 1 := by unfold l m; omega
    rcases this with h | h <;> simp [s, h, hp]
  have hsu : (s : ZMod q) ∣ u := by
    exact map_dvd (Nat.castRingHom (ZMod q)) (pow_dvd_pow p (show l - m ≤ m by unfold l m; omega))
  have hu₂ : (s : ZMod q) * u ^ 2 = 0 := by
    unfold u
    rw [sq, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← hl, mul_comm, ← hm, ZMod.natCast_self]
  have hu : u ^ 3 = 0 := by
    obtain ⟨v, hv⟩ := hsu
    rw [pow_succ, hv, mul_comm, mul_right_comm, ← hv, hu₂, zero_mul]
  refine (average_le _ u _ ?_).trans (sum_stationary hp hq hm hl (pow_pos hp.pos _) A B C hΔ)
  intro x
  have hshift (i j : ℤ) (t : ZMod q) :
      (x + u * t + i) * (x + u * t + j) =
        (x + i) * (x + j) + (2 * x + i + j) * (u * t) + (u * t) ^ 2 := by ring
  have hj : (2 * x + a + b) * ((x + c) * (x + d)) -
      (2 * x + c + d) * ((x + a) * (x + b)) = A * x ^ 2 + B * x + C := by
    unfold A B C
    push_cast
    ring
  have he : (↑(p ^ l : ℕ) : ZMod q) = (s : ZMod q) * u := by rw [hl, Nat.cast_mul]
  simp only [← map_mul χ, hshift, he, ← hj]
  exact stationary_average hχ hs hu hsu hu₂ _ _ _ _

private lemma prime_correlation {p : ℕ} [Fact p.Prime] {ψ : DirichletCharacter ℂ p}
    (hψ : ψ.IsPrimitive) (a b c d : ℤ) :
    ‖ψ.fourShiftSum a b c d‖ ≤ 6 * Real.sqrt p *
      Real.sqrt (p.gcd (4 * (a - c) * (a - d) * (b - c) * (b - d) * (a - b)).natAbs) := by
  let D := 4 * (a - c) * (a - d) * (b - c) * (b - d) * (a - b)
  have hp := Fact.out (p := p.Prime)
  by_cases h : p ∣ D.natAbs
  · rw [Nat.gcd_eq_left h, mul_assoc, Real.mul_self_sqrt (by positivity)]
    exact (norm_fourShiftSum_le ψ a b c d).trans (by linarith [(Nat.cast_nonneg (α := ℝ) p)])
  have hn : ψ ≠ 1 := by
    rintro rfl
    exact hp.ne_one (((isPrimitive_def _).mp hψ).symm.trans conductor_one)
  have hz : (D : ZMod p) ≠ 0 := fun he => h (Int.natCast_dvd.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp he))
  simp only [D, Int.cast_mul, Int.cast_sub, mul_ne_zero_iff, sub_ne_zero] at hz
  have h₁ := MulChar.norm_sum_four_shifts_le ψ hn hz.2 hz.1.1.1.1.2 hz.1.1.1.2
  rw [ZMod.card] at h₁
  have hg : 1 ≤ Real.sqrt (p.gcd D.natAbs) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Nat.gcd_pos_of_pos_left D.natAbs hp.pos : 1 ≤ _))
  exact h₁.trans ((show 3 * Real.sqrt p ≤ 6 * Real.sqrt p by gcongr; norm_num).trans
    (le_mul_of_one_le_right (by positivity) hg))

/-- At any positive modulus `q`, a primitive character's complete four-shift
correlation is bounded by `6^ω(q) √q √g`, where `g` is the gcd of `q` with the
absolute value of `4(a-c)(a-d)(b-c)(b-d)(a-b)`. In particular, the estimate
does not require distinct conjugated shifts `c` and `d`. -/
public theorem IsPrimitive.norm_fourShiftSum_gcd_le (hχ : χ.IsPrimitive) (a b c d : ℤ) :
    ‖χ.fourShiftSum a b c d‖ ≤ 6 ^ q.primeFactors.card * Real.sqrt q *
      Real.sqrt (q.gcd (4 * (a - c) * (a - d) * (b - c) * (b - d) * (a - b)).natAbs) := by
  rename_i hq
  induction q using Nat.recOnPosPrimePosCoprime generalizing hq with
  | zero => exact (NeZero.ne 0 rfl).elim
  | one => simpa using norm_fourShiftSum_le χ a b c d
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, card_singleton, pow_one]
    rcases (show 1 ≤ k from hk).eq_or_lt with h | h
    · subst k
      have : Fact (p ^ 1).Prime := ⟨by rwa [pow_one]⟩
      exact prime_correlation hχ a b c d
    let Δ := 4 * (a - c) * (a - d) * (b - c) * (b - d)
    have hd := Nat.gcd_dvd_gcd_of_dvd_right (p ^ k)
      (Int.natAbs_dvd_natAbs.mpr (dvd_mul_right Δ (a - b)))
    have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos k)) hd
    exact (hχ.norm_fourShiftSum_prime_pow_le hp h rfl a b c d).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hg)) (by positivity))
  | coprime m n hm hn h ihm ihn =>
    have hm₀ : NeZero m := ⟨by omega⟩
    have hn₀ : NeZero n := ⟨by omega⟩
    obtain ⟨ψ, ξ, hp, hx, he⟩ := hχ.fourShiftSum_mul h
    rw [he, norm_mul]
    apply (mul_le_mul (ihm hp) (ihn hx) (norm_nonneg _) (by positivity)).trans
    rw [Nat.primeFactors_mul hm₀.out hn₀.out,
      card_union_of_disjoint ((Nat.disjoint_primeFactors hm₀.out hn₀.out).mpr h), pow_add,
      Nat.gcd_comm (m * n), h.gcd_mul, Nat.gcd_comm _ m, Nat.gcd_comm _ n,
      Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m),
      Real.sqrt_mul (Nat.cast_nonneg _)]
    exact le_of_eq (by ring)

end DirichletCharacter
