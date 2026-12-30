/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomialDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL belongs to NP

`nonDivisibilityOfProductPolynomial_mem_NP` proves that NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL
(`nonDivisibilityOfProductPolynomialDec`) belongs to `Cslib.Complexity.NP`.

A certificate gives a divisor `d` of `N` with its cofactor, a number `K` larger than the number
of terms of every factor together with the list `0, 1, …, K - 1`, and, for every factor
`p(z) = ∑ⱼ aⱼ z^{bⱼ}`, a chain of levels. Each level has a modulus `s` and one term for each term
of `p`; the first level is `p` itself at modulus `d`, and the last level has modulus `1`. A
level of modulus `s` follows a level of modulus `X s` by one of two kinds of step, which keep a
term of the previous level according to the remainder `ρ` of its exponent `b` modulo `X`, with
the new exponent `⌊b / X⌋ + y ρ`, and give every other term the coefficient `0`:

* the terms with `ρ = c` keep their coefficient, where every `a` with `2 ≤ a < K` that divides
  `X` divides `s`;
* for a prime `X ≤ K` that does not divide `s`, a number `y` with `X y ≡ 1 (mod s)` and classes
  `c ≠ c'` below `X`, the terms with `ρ = c` keep their coefficient and the terms with `ρ = c'`
  take the opposite coefficient.

Each step records the quotient and the remainder of every exponent modulo `X` and, for every
`a` with `2 ≤ a < K`, a quotient and a remainder showing that `a` divides `s` or does not divide
`X` (for a step of the second kind, that `a` does not divide `X` when `a < X`). The last level comes
with running sums of its positive and negative coefficient parts, whose totals differ. The
verifier checks every condition with binary additions, multiplications and comparisons.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomial

open Polynomial
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan ListChecks
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph (polyNatAdd)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Sparse polynomials at roots of unity -/

-- The value at `z` of the sparse polynomial with the (coefficient, exponent) pairs of `L`.
private noncomputable def ev (L : List (ℤ × ℕ)) (z : ℂ) : ℂ :=
  (L.map fun u => (u.1 : ℂ) * z ^ u.2).sum

@[simp] private theorem ev_nil (z : ℂ) : ev [] z = 0 := rfl

@[simp] private theorem ev_cons (u : ℤ × ℕ) (L : List (ℤ × ℕ)) (z : ℂ) :
    ev (u :: L) z = (u.1 : ℂ) * z ^ u.2 + ev L z := by
  simp [ev]

-- The integer polynomial with the (coefficient, exponent) pairs of `L`.
private noncomputable def toPoly (L : List (ℤ × ℕ)) : ℤ[X] :=
  (L.map fun u => C u.1 * X ^ u.2).sum

private theorem aeval_toPoly (L : List (ℤ × ℕ)) (z : ℂ) : aeval z (toPoly L) = ev L z := by
  simp [toPoly, ev, map_list_sum, Function.comp_def]

-- A sparse polynomial vanishing at a primitive `s`-th root of unity vanishes at its conjugates.
private theorem ev_pow_eq_zero {L : List (ℤ × ℕ)} {ζ : ℂ} {s : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (hs : 0 < s) (h : ev L ζ = 0) {a : ℕ} (ha : a.Coprime s) : ev L (ζ ^ a) = 0 := by
  rw [← aeval_toPoly] at h ⊢
  obtain ⟨q, hq⟩ : cyclotomic s ℤ ∣ toPoly L := by
    rw [cyclotomic_eq_minpoly hζ hs]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hs) h
  have hroot : aeval (ζ ^ a) (cyclotomic s ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hζ.pow_of_coprime a ha).isRoot_cyclotomic hs
  rw [hq, map_mul, hroot, zero_mul]

private theorem sum_pow_root {ω : ℂ} {t : ℕ} (hω : IsPrimitiveRoot ω t) (j : ℕ) :
    ∑ b ∈ Finset.range t, (ω ^ j) ^ b = if t ∣ j then (t : ℂ) else 0 := by
  split_ifs with hj
  · rw [(hω.pow_eq_one_iff_dvd j).mpr hj]
    simp
  · have h1 : ω ^ j ≠ 1 := fun h => hj ((hω.pow_eq_one_iff_dvd j).mp h)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

private theorem pow_eq_pow_of_modEq {ω : ℂ} {m a b : ℕ} (hω : IsPrimitiveRoot ω m)
    (h : a ≡ b [MOD m]) :
    ω ^ a = ω ^ b := by
  rw [← Nat.mod_add_div a m, ← Nat.mod_add_div b m, pow_add, pow_add, pow_mul, pow_mul,
    hω.pow_eq_one, one_pow, one_pow, h]

private theorem dvd_sub_add_iff {r c c' : ℕ} (hc : c < r) (hc' : c' < r) :
    r ∣ r - c + c' ↔ c' = c := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · have : r * (k + 1 + 1) = r * k + 2 * r := by ring
      omega
  · rintro rfl
    exact ⟨1, by omega⟩

-- The part of `L` whose exponents are `c` modulo `t`, with the exponents divided by `t`; the other
-- coefficients are zero.
private def sect (t c : ℕ) (L : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  L.map fun u => (if u.2 % t = c then u.1 else 0, u.2 / t)

private theorem ev_sect_cons (t c : ℕ) (u : ℤ × ℕ) (L : List (ℤ × ℕ)) (w : ℂ) :
    ev (sect t c (u :: L)) w =
      (if u.2 % t = c then (u.1 : ℂ) else 0) * w ^ (u.2 / t) + ev (sect t c L) w := by
  simp only [sect, List.map_cons, ev_cons]
  split_ifs <;> simp

private theorem ev_sect_of_le {t c : ℕ} (ht : 0 < t) (htc : t ≤ c) (L : List (ℤ × ℕ)) (w : ℂ) :
    ev (sect t c L) w = 0 := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [ev_sect_cons, ih, ite_eq_right (by have := Nat.mod_lt u.2 ht; omega)]
    simp

private theorem ev_eq_sum_sect (L : List (ℤ × ℕ)) {t : ℕ} (ht : 0 < t) (z : ℂ) :
    ev L z = ∑ c ∈ Finset.range t, z ^ c * ev (sect t c L) (z ^ t) := by
  induction L with
  | nil => simp [sect]
  | cons u L ih =>
    simp only [ev_sect_cons, ev_cons, mul_add, Finset.sum_add_distrib, ← ih]
    congr 1
    rw [Finset.sum_eq_single_of_mem (u.2 % t) (Finset.mem_range.mpr (Nat.mod_lt _ ht))]
    · rw [ite_eq_left rfl, ← pow_mul]
      conv_lhs => rw [← Nat.mod_add_div u.2 t, pow_add]
      ring
    · intro c _ hc
      rw [ite_eq_right (Ne.symm hc)]
      simp

-- At a primitive root of order `t s'` with `t ∣ s'`, a zero value makes every class modulo `t`
-- vanish.
private theorem ev_sect_eq_zero_of_dvd {L : List (ℤ × ℕ)} {ζ : ℂ} {t s' : ℕ}
    (hζ : IsPrimitiveRoot ζ (t * s')) (ht : 0 < t) (hs' : 0 < s') (hdvd : t ∣ s')
    (h : ev L ζ = 0) (c : ℕ) : ev (sect t c L) (ζ ^ t) = 0 := by
  rcases lt_or_ge c t with hc | hc
  swap
  · exact ev_sect_of_le ht hc L _
  have hs : 0 < t * s' := Nat.mul_pos ht hs'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hs.ne'
  have hω : IsPrimitiveRoot (ζ ^ s') t := hζ.pow hs (by ring)
  set G : ℕ → ℂ := fun c => ev (sect t c L) (ζ ^ t) with hG
  have hb : ∀ b, ∑ c' ∈ Finset.range t, ((ζ ^ s') ^ b) ^ c' * (ζ ^ c' * G c') = 0 := by
    intro b
    have hcop : (1 + b * s').Coprime (t * s') := by
      have h1 : (1 + b * s').Coprime s' := by
        rw [Nat.coprime_add_mul_right_left]
        exact Nat.coprime_one_left _
      exact Nat.Coprime.mul_right (h1.coprime_dvd_right hdvd) h1
    have h0 := ev_pow_eq_zero hζ hs h hcop
    rw [ev_eq_sum_sect L ht] at h0
    have hzt : (ζ ^ (1 + b * s')) ^ t = ζ ^ t := by
      rw [← pow_mul, show (1 + b * s') * t = t + (t * s') * b by ring, pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, mul_one]
    rw [hzt] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun c' _ => ?_
    ring
  have key : ∑ b ∈ Finset.range t, ((ζ ^ s') ^ (t - c)) ^ b *
      (∑ c' ∈ Finset.range t, ((ζ ^ s') ^ b) ^ c' * (ζ ^ c' * G c')) = 0 := by
    simp [hb]
  simp_rw [Finset.mul_sum] at key
  rw [Finset.sum_comm] at key
  have hterm : ∀ c' ∈ Finset.range t, ∑ b ∈ Finset.range t,
      ((ζ ^ s') ^ (t - c)) ^ b * (((ζ ^ s') ^ b) ^ c' * (ζ ^ c' * G c')) =
      (ζ ^ c' * G c') * ∑ b ∈ Finset.range t, ((ζ ^ s') ^ (t - c + c')) ^ b := by
    intro c' _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm] at key
  simp_rw [sum_pow_root hω] at key
  rw [Finset.sum_eq_single c] at key
  · rw [ite_eq_left ⟨1, by omega⟩] at key
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have := mul_eq_zero.mp key
    rcases this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (pow_ne_zero _ hζ0)
      · exact h2
    · exact absurd h1 ht0
  · intro c' hc' hne
    rw [ite_eq_right (by rw [dvd_sub_add_iff hc (Finset.mem_range.mp hc')]; exact hne)]
    simp
  · intro hn
    exact absurd (Finset.mem_range.mpr hc) hn

-- The class `c` modulo `r` of `L`, with its exponents divided by `r` and shifted by `y c`.
private def sectS (r y c : ℕ) (L : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  L.map fun u => (if u.2 % r = c then u.1 else 0, u.2 / r + y * c)

private theorem ev_sectS (r y c : ℕ) (L : List (ℤ × ℕ)) (w : ℂ) :
    ev (sectS r y c L) w = w ^ (y * c) * ev (sect r c L) w := by
  induction L with
  | nil => simp [sectS, sect]
  | cons u L ih =>
    simp only [sectS, sect, List.map_cons, ev_cons] at ih ⊢
    rw [ih, pow_add]
    split_ifs <;> ring

private theorem ev_eq_sum_sectS (L : List (ℤ × ℕ)) {r m y qy : ℕ} (hr : 0 < r)
    (hy : r * y = 1 + m * qy) {z : ℂ} (hz : z ≠ 0) :
    ev L z = ∑ c ∈ Finset.range r, ((z ^ (m * qy))⁻¹) ^ c * ev (sectS r y c L) (z ^ r) := by
  rw [ev_eq_sum_sect L hr]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ev_sectS, ← mul_assoc]
  congr 1
  have hz' : z ^ (m * qy) ≠ 0 := pow_ne_zero _ hz
  have hzz : z = (z ^ (m * qy))⁻¹ * (z ^ r) ^ y := by
    rw [← pow_mul, hy, pow_add, pow_one, ← mul_assoc, mul_comm _ z, mul_assoc,
      inv_mul_cancel₀ hz', mul_one]
  conv_lhs => rw [hzz]
  rw [mul_pow]
  ring

private theorem coprime_of_mul_eq {r m y qy : ℕ} (hy : r * y = 1 + m * qy) : Nat.Coprime qy r := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd r qy ∣ r * y := dvd_mul_of_dvd_left (Nat.gcd_dvd_left r qy) y
  have h2 : Nat.gcd r qy ∣ m * qy := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r qy) m
  rw [hy] at h1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp (by rwa [add_comm] at h1))

private theorem isPrimitiveRoot_theta {ζ : ℂ} {r m y qy : ℕ} (hζ : IsPrimitiveRoot ζ (r * m))
    (hs : 0 < r * m) (hy : r * y = 1 + m * qy) : IsPrimitiveRoot ((ζ ^ (m * qy))⁻¹) r := by
  have h1 : IsPrimitiveRoot (ζ ^ m) r := hζ.pow hs (by ring)
  have h2 := h1.pow_of_coprime qy (coprime_of_mul_eq hy)
  rw [← pow_mul] at h2
  exact h2.inv

-- At a primitive root of order `r m`, for a prime `r` not dividing `m`, a zero value makes the
-- rotated classes modulo `r` take one value.
private theorem ev_sectS_eq {L : List (ℤ × ℕ)} {ζ : ℂ} {r m y qy : ℕ}
    (hζ : IsPrimitiveRoot ζ (r * m))
    (hr : r.Prime) (hm : 0 < m) (hrm : ¬ r ∣ m) (hy : r * y = 1 + m * qy) (h : ev L ζ = 0)
    {c₀ c₁ : ℕ} (hc₀ : c₀ < r) (hc₁ : c₁ < r) :
    ev (sectS r y c₀ L) (ζ ^ r) = ev (sectS r y c₁ L) (ζ ^ r) := by
  have hr0 : 0 < r := hr.pos
  have hs : 0 < r * m := Nat.mul_pos hr0 hm
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hs.ne'
  set S : ℕ → ℂ := fun c => ev (sectS r y c L) (ζ ^ r) with hS
  set θ : ℂ := (ζ ^ (m * qy))⁻¹ with hθdef
  have hcop : Nat.Coprime m r := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrm)
  have hθ : IsPrimitiveRoot θ r := isPrimitiveRoot_theta hζ hs hy
  have hμ : IsPrimitiveRoot (ζ ^ r) m := hζ.pow hs rfl
  have hE : ∀ b, 0 < b → b < r → ∑ c ∈ Finset.range r, (θ ^ b) ^ c * S c = 0 := by
    intro b hb hbr
    obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop 1 b
    have hacop : a.Coprime (r * m) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, Nat.ModEq.gcd_eq ha2]
        exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr
          (fun hd => absurd (Nat.le_of_dvd hb hd) (by omega))))
      · rw [Nat.Coprime, Nat.ModEq.gcd_eq ha1]
        exact Nat.coprime_one_left _
    have h0 := ev_pow_eq_zero hζ hs h hacop
    rw [ev_eq_sum_sectS L hr0 hy (pow_ne_zero _ hζ0)] at h0
    have hr' : (ζ ^ a) ^ r = ζ ^ r := by
      rw [← pow_mul, mul_comm, pow_mul]
      have := pow_eq_pow_of_modEq hμ ha1
      rwa [pow_one] at this
    have hθa : ((ζ ^ a) ^ (m * qy))⁻¹ = θ ^ b := by
      rw [← pow_mul, mul_comm a, pow_mul, ← inv_pow]
      exact pow_eq_pow_of_modEq hθ ha2
    rw [hθa, hr'] at h0
    exact h0
  have hmain : ∀ c < r, (r : ℂ) * S c = ∑ c' ∈ Finset.range r, S c' := by
    intro c hc
    have lhs : ∑ b ∈ Finset.range r, (θ ^ (r - c)) ^ b *
        (∑ c' ∈ Finset.range r, (θ ^ b) ^ c' * S c') = ∑ c' ∈ Finset.range r, S c' := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hb0
        rw [hE b (Nat.pos_of_ne_zero hb0) (Finset.mem_range.mp hb), mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr hr0) h0
    have rhs : ∑ b ∈ Finset.range r, (θ ^ (r - c)) ^ b *
        (∑ c' ∈ Finset.range r, (θ ^ b) ^ c' * S c') = (r : ℂ) * S c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ c' ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (θ ^ (r - c)) ^ b * ((θ ^ b) ^ c' * S c') =
          S c' * ∑ b ∈ Finset.range r, (θ ^ (r - c + c')) ^ b := by
        intro c' _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [sum_pow_root hθ]
      rw [Finset.sum_eq_single c]
      · rw [ite_eq_left ⟨1, by omega⟩]
        ring
      · intro c' hc' hne
        rw [ite_eq_right (by rw [dvd_sub_add_iff hc (Finset.mem_range.mp hc')]; exact hne)]
        simp
      · intro hn
        exact absurd (Finset.mem_range.mpr hc) hn
    rw [← rhs, lhs]
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have e0 := hmain c₀ hc₀
  have e1 := hmain c₁ hc₁
  exact mul_left_cancel₀ hr0' (e0.trans e1.symm)

private theorem exists_bezout {r m : ℕ} (hrm : Nat.Coprime r m) (hr : 0 < r) (hm : 0 < m) :
    ∃ y qy, r * y = 1 + m * qy ∧ y ≤ m ∧ qy ≤ r := by
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · obtain ⟨y, hy, hmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hrm h1
    refine ⟨y, r * y / m, ?_, hy.le, ?_⟩
    · have := Nat.div_add_mod (r * y) m
      rw [hmod] at this
      linarith
    · calc r * y / m ≤ r * m / m := Nat.div_le_div_right (Nat.mul_le_mul_left r hy.le)
        _ = r := Nat.mul_div_cancel r hm
  · have hm1 : m = 1 := by omega
    subst hm1
    exact ⟨1, r - 1, by omega, le_refl 1, Nat.sub_le r 1⟩

private theorem exists_empty_class {L : List (ℤ × ℕ)} {p : ℕ} (h : L.length < p) :
    ∃ c < p, ∀ u ∈ L, u.2 % p ≠ c := by
  by_contra hcon
  have hcon' : ∀ c < p, ∃ u ∈ L, u.2 % p = c := fun c hc => by
    by_contra h'
    exact hcon ⟨c, hc, fun u hu hu' => h' ⟨u, hu, hu'⟩⟩
  have hsub : Finset.range p ⊆ (L.map fun u => u.2 % p).toFinset := by
    intro c hc
    obtain ⟨u, hu, huc⟩ := hcon' c (Finset.mem_range.mp hc)
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨u, hu, huc⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (L.map fun u => u.2 % p)
  simp only [Finset.card_range, List.length_map] at h1 h2
  omega

private theorem ev_sectS_eq_zero_of_empty {L : List (ℤ × ℕ)} {r y c : ℕ} (h : ∀ u ∈ L, u.2 % r ≠ c)
    (w : ℂ) : ev (sectS r y c L) w = 0 := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    simp only [sectS, List.map_cons, ev_cons] at ih ⊢
    rw [ite_eq_right (h u List.mem_cons_self), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    simp

private theorem mod_mul_eq_iff {e c p t' : ℕ} (hp : 0 < p) (ht' : 0 < t') :
    e % (p * t') = c ↔ (e % p = c % p ∧ e / p % t' = c / p) ∧ c < p * t' := by
  rw [Nat.mod_mul]
  have hlt : e % p < p := Nat.mod_lt _ hp
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rw [← h, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
    · rw [← h, ← Nat.mod_mul]
      exact Nat.mod_lt _ (Nat.mul_pos hp ht')
  · rintro ⟨⟨h1, h2⟩, -⟩
    rw [h1, h2]
    exact Nat.mod_add_div c p

private theorem sect_sect {t' p c : ℕ} (hp : 0 < p) (ht' : 0 < t') (hc : c < p * t')
    (L : List (ℤ × ℕ)) : sect t' (c / p) (sect p (c % p) L) = sect (p * t') c L := by
  simp only [sect, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq]
  refine ⟨?_, by rw [Nat.div_div_eq_div_mul]⟩
  have key := mod_mul_eq_iff (e := u.2) (c := c) (t' := t') hp ht'
  by_cases h : u.2 % (p * t') = c
  · obtain ⟨⟨h1, h2⟩, -⟩ := key.mp h
    rw [ite_eq_left h, ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right h]
    by_cases h2 : u.2 / p % t' = c / p
    · rw [ite_eq_left h2]
      by_cases h1 : u.2 % p = c % p
      · exact absurd (key.mpr ⟨⟨h1, h2⟩, hc⟩) h
      · rw [ite_eq_right h1]
    · rw [ite_eq_right h2]

-- At a primitive root of order `t s'`, a zero value makes every class modulo `t` vanish when every
-- prime factor of `t` divides `s'` or is at least `K`, which exceeds the number of terms.
private theorem ev_sect_eq_zero_gen {K : ℕ} : ∀ (t : ℕ) {s' : ℕ} {L : List (ℤ × ℕ)} {ζ : ℂ},
    IsPrimitiveRoot ζ (t * s') → 0 < t → 0 < s' → L.length < K →
    (∀ p, p.Prime → p ∣ t → p ∣ s' ∨ K ≤ p) → ev L ζ = 0 →
    ∀ c, ev (sect t c L) (ζ ^ t) = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro s' L ζ hζ ht hs' hL hcond h c
  rcases lt_or_ge c t with hc | hc
  swap
  · exact ev_sect_of_le ht hc L _
  by_cases ht1 : t = 1
  · subst ht1
    have hc0 : c = 0 := by omega
    subst hc0
    have hid : sect 1 0 L = L := by
      simp only [sect, Nat.mod_one, Nat.div_one]
      conv_rhs => rw [← List.map_id L]
      exact List.map_congr_left fun u _ => by simp
    rw [hid, pow_one]
    exact h
  have hp : t.minFac.Prime := Nat.minFac_prime ht1
  obtain ⟨t', ht'⟩ := Nat.minFac_dvd t
  set p := t.minFac with hpdef
  have hp0 := hp.pos
  have ht'0 : 0 < t' := by
    rcases Nat.eq_zero_or_pos t' with h0 | h0
    · rw [h0, mul_zero] at ht'
      omega
    · exact h0
  have ht'lt : t' < t := by
    rw [ht']
    exact lt_mul_left ht'0 hp.one_lt
  have hs : t * s' = p * (t' * s') := by rw [ht', mul_assoc]
  have hζ' : IsPrimitiveRoot ζ (p * (t' * s')) := hs ▸ hζ
  have hpos : 0 < p * (t' * s') := by positivity
  have hζ0 : ζ ≠ 0 := hζ'.ne_zero hpos.ne'
  have hA : ∀ c₁, ev (sect p c₁ L) (ζ ^ p) = 0 := by
    intro c₁
    by_cases hpd : p ∣ t' * s'
    · exact ev_sect_eq_zero_of_dvd hζ' hp0 (by positivity) hpd h c₁
    · rcases lt_or_ge c₁ p with hc₁ | hc₁
      swap
      · exact ev_sect_of_le hp0 hc₁ L _
      have hKp : K ≤ p := by
        rcases hcond p hp (ht' ▸ dvd_mul_right p t') with h1 | h1
        · exact absurd (dvd_mul_of_dvd_right h1 t') hpd
        · exact h1
      obtain ⟨y, qy, hy, -, -⟩ := exists_bezout ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
        hp0 (by positivity : 0 < t' * s')
      obtain ⟨c₀, hc₀, hempty⟩ := exists_empty_class (lt_of_lt_of_le hL hKp)
      have h1 := ev_sectS_eq hζ' hp (by positivity) hpd hy h hc₁ hc₀
      rw [ev_sectS_eq_zero_of_empty hempty, ev_sectS] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ hζ0))
  have hrest : ∀ c₁ c₂, ev (sect t' c₂ (sect p c₁ L)) ((ζ ^ p) ^ t') = 0 := by
    intro c₁ c₂
    refine ih t' ht'lt (hζ.pow (by positivity) hs) ht'0 hs' (by simpa [sect] using hL) ?_
      (hA c₁) c₂
    intro q hq hqt
    exact hcond q hq (ht' ▸ dvd_mul_of_dvd_right hqt p)
  have := hrest (c % p) (c / p)
  rwa [sect_sect hp0 ht'0 (ht' ▸ hc), ← pow_mul, ← ht'] at this


/-! ### Certificates and their check on decoded values -/

-- A row of a level: its term, then the quotient and remainder of the previous level's exponent
-- by the step's modulus.
private abbrev Row := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)

-- The header `(kind, X, c, c', y, qy, qm, ρm)` of a step.
private abbrev Hdr := Bool × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))

-- A level: its modulus, the header of the step reaching it, divisor witnesses and rows.
private abbrev Lvl := ℕ × (Hdr × (List (ℕ × ℕ) × List Row))

-- One factor's certificate: its number of terms, its levels, its last level and running sums.
private abbrev Chain := ℕ × (List Lvl × (Lvl × (List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))))

-- The certificate: `(d, (K, [0, …, K - 1]))`, then `N / d` and one chain per factor.
private abbrev Cert := (ℕ × (ℕ × List ℕ)) × (ℕ × List Chain)

-- `f` holds position by position on two lists of the same length.
private def zipAll {α β : Type} (f : α → β → Bool) (L : List α) (M : List β) : Bool :=
  decide (L.length = M.length) && (L.zip M).all fun p => f p.1 p.2

private theorem zipAll_cons {α β : Type} (f : α → β → Bool) (a : α) (L : List α) (b : β)
    (M : List β) :
    zipAll f (a :: L) (b :: M) = (f a b && zipAll f L M) := by
  simp only [zipAll, List.length_cons, add_left_inj, List.zip_cons_cons, List.all_cons]
  cases f a b <;> simp

private theorem zipAll_nil_cons {α β : Type} (f : α → β → Bool) (b : β) (M : List β) :
    zipAll f ([] : List α) (b :: M) = false := by
  simp [zipAll]

private theorem zipAll_cons_nil {α β : Type} (f : α → β → Bool) (a : α) (L : List α) :
    zipAll f (a :: L) ([] : List β) = false := by
  simp [zipAll]

private theorem length_eq_of_zipAll {α β : Type} {f : α → β → Bool} {L : List α} {M : List β}
    (h : zipAll f L M = true) : L.length = M.length := by
  simp only [zipAll, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem zipAll_getElem {α β : Type} {f : α → β → Bool} {L : List α} {M : List β}
    (h : zipAll f L M = true) (k : ℕ) (hk : k < L.length) :
    f L[k] (M[k]'(length_eq_of_zipAll h ▸ hk)) = true := by
  simp only [zipAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hlen : k < (L.zip M).length := by
    rw [List.length_zip]
    have := h.1
    omega
  have hm := h.2 _ (List.getElem_mem (l := L.zip M) (n := k) hlen)
  simpa using hm

private theorem chainTo_singleton {α : Type} (Q : α → α → Bool) (a z : α) :
    chainTo Q [a] z = Q a z := by
  simp [chainTo_def]

private theorem chainTo_cons_cons {α : Type} (Q : α → α → Bool) (a b : α) (L : List α) (z : α) :
    chainTo Q (a :: b :: L) z = (Q a b && chainTo Q (b :: L) z) := by
  simp [chainTo_def]

-- The divisor check at `a`: `a < 2`, `a ≥ Z`, `a` divides `Y`, or `a` does not divide `X`.
private def divOk (X Y Z a : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (a < 2) || decide (Z ≤ a) || (decide (w.2 = 0) && decide (Y = a * w.1)) ||
    (decide (0 < w.2) && decide (w.2 < a) && decide (X = a * w.1 + w.2))

-- One row of a step: the old exponent is `X q + ρ` with `ρ < X`, and the new term keeps the class
-- `c` (and, in a step of the second kind, the negated class `c'`), with exponent `q + y ρ`.
private def rowOk (h : Hdr) (o n : Row) : Bool :=
  decide (o.1.2 = h.2.1 * n.2.1 + n.2.2) && decide (n.2.2 < h.2.1) &&
    if n.2.2 = h.2.2.1 then
      decide (n.1.1 = o.1.1) && decide (n.1.2 = n.2.1 + h.2.2.2.2.1 * n.2.2)
    else if h.1 = true ∧ n.2.2 = h.2.2.2.1 then
      decide (n.1.1 = (o.1.1.2, o.1.1.1)) && decide (n.1.2 = n.2.1 + h.2.2.2.2.1 * n.2.2)
    else decide (n.1.1 = (0, 0))

-- The header of a step from modulus `s` to `s'`; a step of the second kind has a prime modulus
-- `X ≤ K` prime to `s'`, two distinct classes, and `X y = 1 + s' qy`.
private def hdrOk (K s s' : ℕ) (h : Hdr) : Bool :=
  decide (s = h.2.1 * s') &&
    (!h.1 || (decide (2 ≤ h.2.1) && decide (h.2.1 ≤ K) && decide (h.2.2.1 < h.2.1) &&
      decide (h.2.2.2.1 < h.2.1) && decide (h.2.2.1 ≠ h.2.2.2.1) &&
      decide (h.2.1 * h.2.2.2.2.1 = 1 + s' * h.2.2.2.2.2.1) &&
      decide (s' = h.2.1 * h.2.2.2.2.2.2.1 + h.2.2.2.2.2.2.2) &&
      decide (0 < h.2.2.2.2.2.2.2) && decide (h.2.2.2.2.2.2.2 < h.2.1)))

-- A step from level `l` to level `l'`.
private def stepOk (K : ℕ) (R : List ℕ) (l l' : Lvl) : Bool :=
  hdrOk K l.1 l'.1 l'.2.1 &&
    zipAll (divOk l'.2.1.2.1 (if l'.2.1.1 then 1 else l'.1) (if l'.2.1.1 then l'.2.1.2.1 else K))
      R l'.2.2.1 &&
    zipAll (rowOk l'.2.1) l.2.2.2 l'.2.2.2

-- The running sums of the coefficients of `rows` end with two different totals.
private def sumsOk (rows : List Row)
    (sm : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  zipAll (fun r e => decide (r.1.1 = e.1)) rows sm.1 &&
    chainTo (fun e e' => decide (e'.2.1 = e.2.1 + e.1.1) && decide (e'.2.2 = e.2.2 + e.1.2))
      sm.1 sm.2 &&
    decide ((sm.1.headD ((0, 0), (0, 0))).2 = (0, 0)) && decide (sm.2.2.1 ≠ sm.2.2.2)

-- The chain of one factor `A`: its first level is `A` at modulus `d`, every step is right, and
-- the last level, at modulus `1`, has a nonzero value.
private def chainOk (d K : ℕ) (R : List ℕ) (A : List ((ℕ × ℕ) × ℕ)) (ch : Chain) : Bool :=
  decide (A.length = ch.1) && decide (ch.1 < R.length) &&
    decide ((ch.2.1.headD default).1 = d) &&
    zipAll (fun t r => decide (t = r.1)) A (ch.2.1.headD default).2.2.2 &&
    chainTo (stepOk K R) ch.2.1 ch.2.2.1 && decide (ch.2.2.1.1 = 1) &&
    sumsOk ch.2.2.1.2.2.2 ch.2.2.2

-- The check on a decoded instance and certificate.
private def check (i : NonDivisibilityOfProductPolynomialInstance) (w : Cert) : Bool :=
  decide (0 < i.2) && decide (i.2 = w.1.1 * w.2.1) && isRange w.1.2.2 w.1.2.1 &&
    zipAll (chainOk w.1.1 w.1.2.1 w.1.2.2) i.1 w.2.2

/-! ### Soundness of the check -/

-- The (coefficient, exponent) pairs of rows and of instance terms.
private def toL (rows : List Row) : List (ℤ × ℕ) :=
  rows.map fun r => ((r.1.1.1 : ℤ) - r.1.1.2, r.1.2)

private def toLA (A : List ((ℕ × ℕ) × ℕ)) : List (ℤ × ℕ) :=
  A.map fun t => ((t.1.1 : ℤ) - t.1.2, t.2)

private theorem aeval_sparsePoly (A : List ((ℕ × ℕ) × ℕ)) (z : ℂ) :
    aeval z (sparsePoly A) = ev (toLA A) z := by
  rw [← aeval_toPoly]
  congr 1
  simp [sparsePoly, toPoly, toLA, Function.comp_def]

private theorem mod_div_of_eq {X q ρ e : ℕ} (he : e = X * q + ρ) (hρ : ρ < X) :
    e % X = ρ ∧ e / X = q := by
  have hX : 0 < X := by omega
  subst he
  constructor
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hρ, zero_add]

private theorem not_dvd_of_eq {X q ρ e : ℕ} (he : e = X * q + ρ) (h0 : 0 < ρ) (hρ : ρ < X) :
    ¬ X ∣ e := by
  intro hd
  have h1 : X ∣ ρ := (Nat.dvd_add_right (dvd_mul_right X q)).mp (he ▸ hd)
  have := Nat.le_of_dvd h0 h1
  omega

private theorem rowOk_div {h : Hdr} {o n : Row} (hr : rowOk h o n = true) :
    o.1.2 % h.2.1 = n.2.2 ∧ o.1.2 / h.2.1 = n.2.1 := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨he, hlt⟩, -⟩ := hr
  exact mod_div_of_eq he hlt

-- A step of the first kind keeps the class `c`, shifted by `y c`.
private theorem ev_rows_first {h : Hdr} (hk : h.1 = false) :
    ∀ {o n : List Row}, zipAll (rowOk h) o n = true →
      ∀ w : ℂ, ev (toL n) w = w ^ (h.2.2.2.2.1 * h.2.2.1) * ev (sect h.2.1 h.2.2.1 (toL o)) w
  | [], [], _, w => by simp [toL, sect]
  | [], _ :: _, hz, _ => by simp [zipAll_nil_cons] at hz
  | _ :: _, [], hz, _ => by simp [zipAll_cons_nil] at hz
  | a :: o, b :: n, hz, w => by
    rw [zipAll_cons, Bool.and_eq_true] at hz
    have ih := ev_rows_first hk hz.2 w
    obtain ⟨hmod, hdiv⟩ := rowOk_div hz.1
    have hr := hz.1
    simp only [toL, sect, List.map_cons, ev_cons] at ih ⊢
    rw [ih, mul_add]
    congr 1
    rw [hmod, hdiv]
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, hk] at hr
    obtain ⟨-, hr⟩ := hr
    by_cases hc : b.2.2 = h.2.2.1
    · rw [ite_eq_left hc] at hr ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [hr.1, hr.2, hc, pow_add]
      ring
    · rw [ite_eq_right hc] at hr ⊢
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, decide_eq_true_eq] at hr
      simp [hr]

-- A step of the second kind keeps the class `c` minus the class `c'`, each rotated.
private theorem ev_rows_second {h : Hdr} (hk : h.1 = true) (hne : h.2.2.1 ≠ h.2.2.2.1) :
    ∀ {o n : List Row}, zipAll (rowOk h) o n = true →
      ∀ w : ℂ, ev (toL n) w = ev (sectS h.2.1 h.2.2.2.2.1 h.2.2.1 (toL o)) w -
        ev (sectS h.2.1 h.2.2.2.2.1 h.2.2.2.1 (toL o)) w
  | [], [], _, w => by simp [toL, sectS]
  | [], _ :: _, hz, _ => by simp [zipAll_nil_cons] at hz
  | _ :: _, [], hz, _ => by simp [zipAll_cons_nil] at hz
  | a :: o, b :: n, hz, w => by
    rw [zipAll_cons, Bool.and_eq_true] at hz
    have ih := ev_rows_second hk hne hz.2 w
    obtain ⟨hmod, hdiv⟩ := rowOk_div hz.1
    have hr := hz.1
    simp only [toL, sectS, List.map_cons, ev_cons] at ih ⊢
    rw [ih]
    rw [hmod, hdiv]
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, hk, true_and] at hr
    obtain ⟨-, hr⟩ := hr
    by_cases hc : b.2.2 = h.2.2.1
    · rw [ite_eq_left hc] at hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [ite_eq_left hc, ite_eq_right (by rw [hc]; exact hne), hr.1, hr.2, hc]
      ring
    · rw [ite_eq_right hc] at hr
      by_cases hc' : b.2.2 = h.2.2.2.1
      · rw [ite_eq_left hc'] at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        rw [ite_eq_right hc, ite_eq_left hc', hr.1, hr.2, hc']
        push_cast
        ring
      · rw [ite_eq_right hc'] at hr
        simp only [decide_eq_true_eq] at hr
        rw [ite_eq_right hc, ite_eq_right hc', hr]
        simp

private theorem divOk_range {X Y Z K : ℕ} {W : List (ℕ × ℕ)}
    (h : zipAll (divOk X Y Z) (List.range K) W = true) {a : ℕ} (ha : 2 ≤ a) (haK : a < K)
    (haZ : a < Z) : a ∣ Y ∨ ¬ a ∣ X := by
  have key : ∀ w : ℕ × ℕ, divOk X Y Z a w = true → a ∣ Y ∨ ¬ a ∣ X := by
    intro w hw
    simp only [divOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    rcases hw with ((h1 | h1) | ⟨-, h1⟩) | ⟨⟨h0, h1⟩, h2⟩
    · omega
    · omega
    · exact Or.inl ⟨_, h1⟩
    · exact Or.inr (not_dvd_of_eq h2 h0 h1)
  have hk := zipAll_getElem h a (by simpa using haK)
  simp only [List.getElem_range] at hk
  exact key _ hk

-- A nonzero value at every primitive root of unity of order `s`.
private def NZ (s : ℕ) (rows : List Row) : Prop :=
  ∀ ζ : ℂ, IsPrimitiveRoot ζ s → ev (toL rows) ζ ≠ 0

private theorem step_sound {K : ℕ} {l l' : Lvl} (hs : 0 < l.1) (hlen : l.2.2.2.length < K)
    (h : stepOk K (List.range K) l l' = true) (h' : NZ l'.1 l'.2.2.2) : NZ l.1 l.2.2.2 := by
  intro ζ hζ hev
  simp only [stepOk, Bool.and_eq_true] at h
  obtain ⟨⟨hh, hd⟩, hr⟩ := h
  simp only [hdrOk, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨hmul, hk⟩ := hh
  have hX : 0 < l'.2.1.2.1 := by
    rcases Nat.eq_zero_or_pos l'.2.1.2.1 with h0 | h0
    · rw [h0, zero_mul] at hmul
      omega
    · exact h0
  have hs' : 0 < l'.1 := by
    rcases Nat.eq_zero_or_pos l'.1 with h0 | h0
    · rw [h0, mul_zero] at hmul
      omega
    · exact h0
  rw [hmul] at hζ
  have hζX : IsPrimitiveRoot (ζ ^ l'.2.1.2.1) l'.1 := hζ.pow (by positivity) rfl
  cases hkind : l'.2.1.1
  · -- first kind
    rw [hkind] at hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    have hcond : ∀ p, p.Prime → p ∣ l'.2.1.2.1 → p ∣ l'.1 ∨ K ≤ p := by
      intro p hp hpX
      rcases lt_or_ge p K with hpK | hpK
      · rcases divOk_range hd hp.two_le hpK hpK with h1 | h1
        · exact Or.inl h1
        · exact absurd hpX h1
      · exact Or.inr hpK
    have hL : (toL l.2.2.2).length < K := by simpa [toL] using hlen
    have h0 := ev_sect_eq_zero_gen l'.2.1.2.1 hζ hX hs' hL hcond hev l'.2.1.2.2.1
    have h1 := ev_rows_first hkind hr (ζ ^ l'.2.1.2.1)
    rw [h0, mul_zero] at h1
    exact h' _ hζX h1
  · -- second kind
    rw [hkind] at hd hk
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h2X, hXK⟩, hc⟩, hc'⟩, hne⟩, hy⟩, hqm⟩, hρ0⟩, hρX⟩ := hk
    simp only [↓reduceIte] at hd
    have hprime : l'.2.1.2.1.Prime := by
      refine Nat.prime_def_lt'.mpr ⟨h2X, fun a ha haX hdvd => ?_⟩
      rcases divOk_range hd ha (lt_of_lt_of_le haX hXK) haX with h1 | h1
      · have := Nat.le_of_dvd one_pos h1
        omega
      · exact h1 hdvd
    have hndvd : ¬ l'.2.1.2.1 ∣ l'.1 := not_dvd_of_eq hqm hρ0 hρX
    have h0 := ev_sectS_eq hζ hprime hs' hndvd hy hev hc hc'
    have h1 := ev_rows_second hkind hne hr (ζ ^ l'.2.1.2.1)
    rw [h0, sub_self] at h1
    exact h' _ hζX h1

private theorem step_len {K : ℕ} {R : List ℕ} {l l' : Lvl} (h : stepOk K R l l' = true) :
    l'.2.2.2.length = l.2.2.2.length := by
  simp only [stepOk, Bool.and_eq_true] at h
  exact (length_eq_of_zipAll h.2).symm

private theorem step_pos {K : ℕ} {R : List ℕ} {l l' : Lvl} (hs : 0 < l.1)
    (h : stepOk K R l l' = true) :
    0 < l'.1 := by
  simp only [stepOk, hdrOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmul := h.1.1.1
  rcases Nat.eq_zero_or_pos l'.1 with h0 | h0
  · rw [h0, mul_zero] at hmul
    omega
  · exact h0

private theorem chain_sound {K : ℕ} : ∀ (ls : List Lvl) (l last : Lvl), 0 < l.1 →
    l.2.2.2.length < K → chainTo (stepOk K (List.range K)) (l :: ls) last = true →
    NZ last.1 last.2.2.2 → NZ l.1 l.2.2.2
  | [], l, last, hs, hlen, hc, hlast => by
    rw [chainTo_singleton] at hc
    exact step_sound hs hlen hc hlast
  | l' :: ls, l, last, hs, hlen, hc, hlast => by
    rw [chainTo_cons_cons, Bool.and_eq_true] at hc
    exact step_sound hs hlen hc.1 (chain_sound ls l' last (step_pos hs hc.1)
      (by rw [step_len hc.1]; exact hlen) hc.2 hlast)

-- The totals of correct running sums.
private theorem sums_total : ∀ (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (z : (ℕ × ℕ) × (ℕ × ℕ)),
    chainTo (fun e e' => decide (e'.2.1 = e.2.1 + e.1.1) && decide (e'.2.2 = e.2.2 + e.1.2))
      E z = true → E ≠ [] →
    (z.2.1 : ℤ) - z.2.2 = ((E.headD ((0, 0), (0, 0))).2.1 : ℤ) - (E.headD ((0, 0), (0, 0))).2.2 +
      (E.map fun e => (e.1.1 : ℤ) - e.1.2).sum
  | [], _, _, h => absurd rfl h
  | [e], z, hc, _ => by
    rw [chainTo_singleton] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.headD_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hc.1, hc.2]
    push_cast
    ring
  | e :: e' :: E, z, hc, _ => by
    rw [chainTo_cons_cons, Bool.and_eq_true] at hc
    have ih := sums_total (e' :: E) z hc.2 (List.cons_ne_nil _ _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ih]
    simp only [List.headD_cons, List.map_cons, List.sum_cons, hc.1.1, hc.1.2]
    push_cast
    ring

private theorem final_sound {rows : List Row} {sm : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : sumsOk rows sm = true) : NZ 1 rows := by
  intro ζ hζ hev
  rw [IsPrimitiveRoot.one_right_iff] at hζ
  subst hζ
  simp only [sumsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hz, hc⟩, h0⟩, hne⟩ := h
  have hE : sm.1 ≠ [] := by
    rintro hnil
    rw [hnil] at hc
    simp [chainTo_def] at hc
  have ht := sums_total sm.1 _ hc hE
  rw [h0] at ht
  simp only [Nat.cast_zero, sub_zero, zero_add] at ht
  -- the coefficients of `rows` are those of the sums
  have hcoef : ∀ (rs : List Row) (E : List ((ℕ × ℕ) × (ℕ × ℕ))),
      zipAll (fun r e => decide (r.1.1 = e.1)) rs E = true →
      ev (toL rs) 1 = (((E.map fun e => (e.1.1 : ℤ) - e.1.2).sum : ℤ) : ℂ) := by
    intro rs
    induction rs with
    | nil =>
      intro E hzz
      cases E with
      | nil => simp [toL]
      | cons e E => simp [zipAll_nil_cons] at hzz
    | cons r rs ih =>
      intro E hzz
      cases E with
      | nil => simp [zipAll_cons_nil] at hzz
      | cons e E =>
        rw [zipAll_cons, Bool.and_eq_true, decide_eq_true_eq] at hzz
        simp only [toL, List.map_cons, ev_cons, one_pow, mul_one] at ih ⊢
        rw [ih E hzz.2, hzz.1]
        simp only [List.sum_cons, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  rw [hcoef rows sm.1 hz, ← ht] at hev
  apply hne
  have h1 : ((sm.2.2.1 : ℤ) - sm.2.2.2) = 0 := by exact_mod_cast hev
  omega

private theorem toLA_eq_toL : ∀ {A : List ((ℕ × ℕ) × ℕ)} {rs : List Row},
    zipAll (fun t r => decide (t = r.1)) A rs = true → toLA A = toL rs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [zipAll_nil_cons] at h
  | _ :: _, [], h => by simp [zipAll_cons_nil] at h
  | t :: A, r :: rs, h => by
    rw [zipAll_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := toLA_eq_toL h.2
    simp only [toLA, toL, List.map_cons] at ih ⊢
    rw [ih, h.1]

-- A chain that the check accepts gives a nonzero value at every primitive root of order `d`.
private theorem chainOk_sound {d K : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {ch : Chain} (hd : 0 < d)
    (h : chainOk d K (List.range K) A ch = true) :
    ∀ ζ : ℂ, IsPrimitiveRoot ζ d → ev (toLA A) ζ ≠ 0 := by
  obtain ⟨k, ls, last, sm⟩ := ch
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, List.length_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hK⟩, hfirst⟩, hterms⟩, hchain⟩, hone⟩, hsums⟩ := h
  cases ls with
  | nil => simp [chainTo_def] at hchain
  | cons l ls =>
    simp only [List.headD_cons] at hfirst hterms
    have hlast : NZ last.1 last.2.2.2 := hone ▸ final_sound hsums
    have hlenl : l.2.2.2.length < K := by
      rw [← length_eq_of_zipAll hterms, hlen]
      exact hK
    have hnz := chain_sound ls l last (hfirst ▸ hd) hlenl hchain hlast
    rw [hfirst] at hnz
    have heq : toLA A = toL l.2.2.2 := toLA_eq_toL hterms
    intro ζ hζ
    rw [heq]
    exact hnz ζ hζ

-- A divisor `d` of `N` at whose primitive roots no factor vanishes rules out divisibility.
private theorem not_dvd_of_ev {polys : List (List ((ℕ × ℕ) × ℕ))} {N d : ℕ} (hd0 : 0 < d)
    (hd : d ∣ N)
    (h : ∀ A ∈ polys, ∀ ζ : ℂ, IsPrimitiveRoot ζ d → ev (toLA A) ζ ≠ 0) :
    ¬ ((X : ℤ[X]) ^ N - 1 ∣ (polys.map sparsePoly).prod) := by
  rintro ⟨q, hq⟩
  have hζ := Complex.isPrimitiveRoot_exp d hd0.ne'
  have h1 := congrArg (aeval (Complex.exp (2 * Real.pi * Complex.I / d))) hq
  obtain ⟨k, rfl⟩ := hd
  rw [map_mul, map_sub, map_pow, aeval_X, map_one, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
    zero_mul, map_list_prod] at h1
  obtain ⟨_, hmem, hz⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h1)
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hmem
  exact h A hA _ hζ (by rw [← aeval_sparsePoly]; exact hz)

private theorem check_sound {i : NonDivisibilityOfProductPolynomialInstance} {w : Cert}
    (h : check i w = true) : WellFormed i ∧ NonDivisibilityOfProductPolynomialFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hN, hdq⟩, hR⟩, hz⟩ := h
  obtain ⟨-, hReq⟩ := isRange_eq_true_iff.mp hR
  rw [hReq] at hz
  have hd0 : 0 < w.1.1 := by
    rcases Nat.eq_zero_or_pos w.1.1 with h0 | h0
    · rw [h0, zero_mul] at hdq
      omega
    · exact h0
  refine ⟨hN, not_dvd_of_ev hd0 ⟨w.2.1, hdq⟩ fun A hA => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hA
  exact chainOk_sound hd0 (zipAll_getElem hz k hk)

/-! ### Completeness of the check -/

-- A product not divisible by `X ^ N - 1` is nonzero at some `N`-th root of unity.
private theorem exists_root_of_not_dvd {P : ℤ[X]} {N : ℕ} (hN : 0 < N)
    (h : ¬ ((X : ℤ[X]) ^ N - 1 ∣ P)) : ∃ ω : ℂ, ω ^ N = 1 ∧ aeval ω P ≠ 0 := by
  by_contra hcon
  have hall : ∀ ω : ℂ, ω ^ N = 1 → aeval ω P = 0 := fun ω hω => by
    by_contra hne
    exact hcon ⟨ω, hω, hne⟩
  apply h
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  have hmonic : ((X : ℤ[X]) ^ N - 1).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) hN.ne'
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℂ) (RingHom.injective_int _) hmonic]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [X_pow_sub_one_eq_prod hN hζ]
  refine Finset.prod_dvd_of_coprime ?_ fun ω hω => ?_
  · exact (pairwise_coprime_X_sub_C (s := fun ω : ℂ => ω) Function.injective_id).set_pairwise _
  · rw [dvd_iff_isRoot, IsRoot.def, eval_map]
    have := hall ω ((mem_nthRootsFinset hN 1).mp hω)
    rwa [aeval_def, algebraMap_int_eq] at this

private theorem exists_primitive_root {polys : List (List ((ℕ × ℕ) × ℕ))} {N : ℕ} (hN : 0 < N)
    (h : ¬ ((X : ℤ[X]) ^ N - 1 ∣ (polys.map sparsePoly).prod)) :
    ∃ d, ∃ ζ : ℂ, 0 < d ∧ d ∣ N ∧ IsPrimitiveRoot ζ d ∧ ∀ A ∈ polys, ev (toLA A) ζ ≠ 0 := by
  obtain ⟨ω, hω, hP⟩ := exists_root_of_not_dvd hN h
  refine ⟨orderOf ω, ω, ?_, orderOf_dvd_of_pow_eq_one hω, IsPrimitiveRoot.orderOf ω, ?_⟩
  · exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hω⟩)
  · intro A hA hz
    apply hP
    rw [map_list_prod, List.prod_eq_zero_iff]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, by rw [aeval_sparsePoly]; exact hz⟩

private theorem exists_class_first {L : List (ℤ × ℕ)} {t : ℕ} (ht : 0 < t) {z : ℂ}
    (h : ev L z ≠ 0) : ∃ c < t, ev (sect t c L) (z ^ t) ≠ 0 := by
  by_contra hcon
  apply h
  rw [ev_eq_sum_sect L ht]
  refine Finset.sum_eq_zero fun c hc => ?_
  have : ev (sect t c L) (z ^ t) = 0 := by
    by_contra hne
    exact hcon ⟨c, Finset.mem_range.mp hc, hne⟩
  rw [this, mul_zero]

private theorem exists_class_second {L : List (ℤ × ℕ)} {ζ : ℂ} {r m y qy : ℕ}
    (hζ : IsPrimitiveRoot ζ (r * m)) (hr : 1 < r) (hm : 0 < m) (hy : r * y = 1 + m * qy)
    (h : ev L ζ ≠ 0) :
    ∃ c, 0 < c ∧ c < r ∧ ev (sectS r y c L) (ζ ^ r) ≠ ev (sectS r y 0 L) (ζ ^ r) := by
  by_contra hcon
  apply h
  have hs : 0 < r * m := Nat.mul_pos (by omega) hm
  have hζ0 := hζ.ne_zero hs.ne'
  have hθ := isPrimitiveRoot_theta hζ hs hy
  rw [ev_eq_sum_sectS L (by omega) hy hζ0]
  have hall : ∀ c ∈ Finset.range r,
      ev (sectS r y c L) (ζ ^ r) = ev (sectS r y 0 L) (ζ ^ r) := by
    intro c hc
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0]
    · by_contra hne
      exact hcon ⟨c, h0, Finset.mem_range.mp hc, hne⟩
  rw [Finset.sum_congr rfl fun c hc => by rw [hall c hc], ← Finset.sum_mul,
    hθ.geom_sum_eq_zero hr, zero_mul]

private theorem sect_one (L : List (ℤ × ℕ)) : sect 1 0 L = L := by
  simp only [sect, Nat.mod_one, Nat.div_one]
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun u _ => by simp

private theorem zipAll_map {α β : Type} (f : α → β → Bool) (g : α → β) (L : List α) :
    zipAll f L (L.map g) = L.all fun a => f a (g a) := by
  induction L <;> simp_all [zipAll]

-- The level reached by a step of the first kind with modulus `p` and class `c`.
private def stepT (K p c : ℕ) (l : Lvl) : Lvl :=
  (l.1 / p, ((false, (p, (c, (0, (0, (0, (0, 0))))))),
    ((List.range K).map fun a => if p % a = 0 then (l.1 / p / a, 0) else (p / a, p % a),
      l.2.2.2.map fun r => (if r.1.2 % p = c then (r.1.1, r.1.2 / p) else ((0, 0), 0),
        (r.1.2 / p, r.1.2 % p)))))

-- The level reached by a step of the second kind with prime `p`, classes `c` and `0`, and
-- `p y = 1 + (s / p) qy`.
private def stepS (K p c y qy : ℕ) (l : Lvl) : Lvl :=
  (l.1 / p, ((true, (p, (c, (0, (y, (qy, (l.1 / p / p, l.1 / p % p))))))),
    ((List.range K).map fun a => (p / a, p % a),
      l.2.2.2.map fun r => (if r.1.2 % p = c then (r.1.1, r.1.2 / p + y * c)
        else if r.1.2 % p = 0 then ((r.1.1.2, r.1.1.1), r.1.2 / p) else ((0, 0), 0),
        (r.1.2 / p, r.1.2 % p)))))

private theorem stepT_rows {K p c : ℕ} {l : Lvl} (hp : 0 < p) :
    zipAll (rowOk (stepT K p c l).2.1) l.2.2.2 (stepT K p c l).2.2.2 = true := by
  simp only [stepT]
  rw [zipAll_map, List.all_eq_true]
  intro r _
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨(Nat.div_add_mod r.1.2 p).symm, Nat.mod_lt _ hp⟩, ?_⟩
  by_cases hc : r.1.2 % p = c
  · rw [ite_eq_left hc, ite_eq_left hc]
    simp
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

private theorem stepT_ok {K p c : ℕ} {l : Lvl} (hp : 0 < p) (hps : p ∣ l.1)
    (hdiv : ∀ a, 2 ≤ a → a < K → p % a = 0 → a ∣ l.1 / p) :
    stepOk K (List.range K) l (stepT K p c l) = true := by
  rw [stepOk, stepT_rows hp, Bool.and_true, Bool.and_eq_true]
  constructor
  · simp [stepT, hdrOk, Nat.mul_div_cancel' hps]
  · simp only [stepT, Bool.false_eq_true, ↓reduceIte]
    rw [zipAll_map, List.all_eq_true]
    intro a ha
    rw [List.mem_range] at ha
    simp only [divOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases Nat.lt_or_ge a 2 with h2 | h2
    · exact Or.inl (Or.inl (Or.inl h2))
    · by_cases hpa : p % a = 0
      · rw [ite_eq_left hpa]
        exact Or.inl (Or.inr ⟨rfl, (Nat.mul_div_cancel' (hdiv a h2 ha hpa)).symm⟩)
      · rw [ite_eq_right hpa]
        exact Or.inr ⟨⟨Nat.pos_of_ne_zero hpa, Nat.mod_lt _ (by omega)⟩,
          (Nat.div_add_mod p a).symm⟩

private theorem stepS_rows {K p c y qy : ℕ} {l : Lvl} (hp : 0 < p) :
    zipAll (rowOk (stepS K p c y qy l).2.1) l.2.2.2 (stepS K p c y qy l).2.2.2 = true := by
  simp only [stepS]
  rw [zipAll_map, List.all_eq_true]
  intro r _
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨(Nat.div_add_mod r.1.2 p).symm, Nat.mod_lt _ hp⟩, ?_⟩
  by_cases hrc : r.1.2 % p = c
  · rw [ite_eq_left hrc, ite_eq_left hrc]
    simp [hrc]
  · rw [ite_eq_right hrc, ite_eq_right hrc]
    by_cases hr0 : r.1.2 % p = 0
    · rw [ite_eq_left hr0, ite_eq_left ⟨trivial, hr0⟩]
      simp [hr0]
    · rw [ite_eq_right hr0, ite_eq_right (fun h => hr0 h.2)]
      simp

private theorem stepS_ok {K p c y qy : ℕ} {l : Lvl} (hp : p.Prime) (hpK : p ≤ K) (hps : p ∣ l.1)
    (hnd : ¬ p ∣ l.1 / p) (hc0 : 0 < c) (hcp : c < p) (hy : p * y = 1 + l.1 / p * qy) :
    stepOk K (List.range K) l (stepS K p c y qy l) = true := by
  rw [stepOk, stepS_rows hp.pos, Bool.and_true, Bool.and_eq_true]
  constructor
  · have h1 : l.1 = p * (l.1 / p) := (Nat.mul_div_cancel' hps).symm
    have h2 : 0 < l.1 / p % p := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have h3 : l.1 / p = p * (l.1 / p / p) + l.1 / p % p := (Nat.div_add_mod _ p).symm
    have h4 := Nat.mod_lt (l.1 / p) hp.pos
    rw [hdrOk]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    dsimp only [stepS]
    simp only [Bool.true_eq_false, false_or]
    exact ⟨h1, ⟨⟨⟨⟨⟨⟨⟨⟨hp.two_le, hpK⟩, hcp⟩, hp.pos⟩, hc0.ne'⟩, hy⟩, h3⟩, h2⟩, h4⟩⟩
  · simp only [stepS, ↓reduceIte]
    rw [zipAll_map, List.all_eq_true]
    intro a _
    simp only [divOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases Nat.lt_or_ge a 2 with h2 | h2
    · exact Or.inl (Or.inl (Or.inl h2))
    rcases Nat.lt_or_ge a p with hap | hap
    · have hpa : p % a ≠ 0 := by
        intro h0
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
      exact Or.inr ⟨⟨Nat.pos_of_ne_zero hpa, Nat.mod_lt _ (by omega)⟩, (Nat.div_add_mod p a).symm⟩
    · exact Or.inl (Or.inl (Or.inr hap))

/-! ### Length of encodings -/

-- A bound on the length of the encoding of a value from a weight and a bound on its numbers.
private class EncBound (α : Type) [BitstringEncoding α] where
  wt : α → ℕ
  bd : α → ℕ → Prop
  len_le : ∀ (a : α) (M : ℕ), bd a M → (bitEncode a).length ≤ wt a * (M.size + 1)
  mono : ∀ (a : α) {M M' : ℕ}, M ≤ M' → bd a M → bd a M'

private instance instEncBoundNat : EncBound ℕ where
  wt _ := 1
  bd n M := n ≤ M
  mono _ _ _ h1 h2 := h2.trans h1
  len_le n M h := by
    rw [BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size h
    omega

private instance instEncBoundBool : EncBound Bool where
  wt _ := 1
  bd _ _ := True
  mono _ _ _ _ _ := trivial
  len_le b M _ := by
    change [b].length ≤ _
    simp

private instance instEncBoundProd {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [EncBound α] [EncBound β] : EncBound (α × β) where
  wt p := 2 * EncBound.wt p.1 + 1 + EncBound.wt p.2
  bd p M := EncBound.bd p.1 M ∧ EncBound.bd p.2 M
  mono p _ _ h1 h2 := ⟨EncBound.mono p.1 h1 h2.1, EncBound.mono p.2 h1 h2.2⟩
  len_le p M h := by
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
    rw [List.length_append, length_delimit]
    have h1 := EncBound.len_le p.1 M h.1
    have h2 := EncBound.len_le p.2 M h.2
    nlinarith

private instance instEncBoundList {α : Type} [BitstringEncoding α] [EncBound α] :
    EncBound (List α) where
  wt l := (l.map fun a => 2 * EncBound.wt a + 1).sum
  bd l M := ∀ a ∈ l, EncBound.bd a M
  mono _ _ _ h1 h2 := fun a ha => EncBound.mono a h1 (h2 a ha)
  len_le l M h := by
    induction l with
    | nil =>
      change ((([] : List α).map bitEncode).map delimit).flatten.length ≤ _
      simp
    | cons a l ih =>
      change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
      rw [List.length_append, length_delimit]
      have h1 := EncBound.len_le a M (h a List.mem_cons_self)
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, List.sum_cons]
      nlinarith

private theorem bd_nat {n M : ℕ} : EncBound.bd n M ↔ n ≤ M := Iff.rfl

private theorem bd_bool {b : Bool} {M : ℕ} : EncBound.bd b M := trivial

private theorem bd_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] [EncBound α]
    [EncBound β] {p : α × β} {M : ℕ} : EncBound.bd p M ↔ EncBound.bd p.1 M ∧ EncBound.bd p.2 M :=
  Iff.rfl

private theorem bd_list {α : Type} [BitstringEncoding α] [EncBound α] {l : List α} {M : ℕ} :
    EncBound.bd l M ↔ ∀ a ∈ l, EncBound.bd a M := Iff.rfl

private theorem wt_nat (n : ℕ) : EncBound.wt n = 1 := rfl

private theorem wt_bool (b : Bool) : EncBound.wt b = 1 := rfl

private theorem wt_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β] [EncBound α]
    [EncBound β] (p : α × β) : EncBound.wt p = 2 * EncBound.wt p.1 + 1 + EncBound.wt p.2 := rfl

private theorem wt_list {α : Type} [BitstringEncoding α] [EncBound α] (l : List α) :
    EncBound.wt l = (l.map fun a => 2 * EncBound.wt a + 1).sum := rfl

/-! ### The chains of a yes-instance -/

private theorem log_succ_le {s s' p : ℕ} (hs : s = p * s') (hp : 2 ≤ p) (hs' : 0 < s') :
    Nat.log 2 s' + 1 ≤ Nat.log 2 s := by
  rw [← Nat.log_mul_base (by norm_num) hs'.ne']
  exact Nat.log_mono_right (by rw [hs]; nlinarith)

-- A level bounded by `M`, with `K` divisor witnesses and `n` rows.
private def LvlBd (K n M : ℕ) (l : Lvl) : Prop :=
  EncBound.bd l M ∧ l.2.2.1.length = K ∧ l.2.2.2.length = n

private theorem stepT_bd {K M p c : ℕ} {l : Lvl} (hps : p ≤ l.1) (hc : c ≤ M)
    (hsM : l.1 ≤ M) (hrows : ∀ r ∈ l.2.2.2, r.1.1.1 ≤ M ∧ r.1.1.2 ≤ M ∧ r.1.2 ≤ M) :
    LvlBd K l.2.2.2.length M (stepT K p c l) := by
  refine ⟨?_, by simp [stepT], by simp [stepT]⟩
  simp only [stepT, bd_prod, bd_nat, bd_list, bd_bool, true_and, List.mem_map, List.mem_range,
    forall_exists_index, and_imp]
  refine ⟨(Nat.div_le_self _ _).trans hsM, ⟨by omega, hc, by omega, by omega, by omega, by omega,
    by omega⟩, ?_, ?_⟩
  · rintro _ a - rfl
    split_ifs
    · exact ⟨(Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hsM), Nat.zero_le _⟩
    · exact ⟨(Nat.div_le_self _ _).trans (by omega), (Nat.mod_le _ _).trans (by omega)⟩
  · rintro _ r hr rfl
    obtain ⟨h1, h2, h3⟩ := hrows r hr
    refine ⟨?_, (Nat.div_le_self _ _).trans h3, (Nat.mod_le _ _).trans h3⟩
    split_ifs
    · exact ⟨⟨h1, h2⟩, (Nat.div_le_self _ _).trans h3⟩
    · exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩

private theorem stepS_bd {K M p c y qy : ℕ} {l : Lvl} (hps : p ≤ l.1) (hc : c ≤ M) (hy : y ≤ M)
    (hqy : qy ≤ M) (hsM : l.1 ≤ M)
    (hrows : ∀ r ∈ l.2.2.2, r.1.1.1 ≤ M ∧ r.1.1.2 ≤ M ∧ r.1.2 ≤ M ∧ r.1.2 / p + y * c ≤ M) :
    LvlBd K l.2.2.2.length M (stepS K p c y qy l) := by
  refine ⟨?_, by simp [stepS], by simp [stepS]⟩
  simp only [stepS, bd_prod, bd_nat, bd_list, bd_bool, true_and, List.mem_map, List.mem_range,
    forall_exists_index, and_imp]
  have hs' : l.1 / p ≤ M := (Nat.div_le_self _ _).trans hsM
  refine ⟨hs', ⟨by omega, hc, by omega, hy, hqy, (Nat.div_le_self _ _).trans hs',
    (Nat.mod_le _ _).trans hs'⟩, ?_, ?_⟩
  · rintro _ a - rfl
    exact ⟨(Nat.div_le_self _ _).trans (by omega), (Nat.mod_le _ _).trans (by omega)⟩
  · rintro _ r hr rfl
    obtain ⟨h1, h2, h3, h4⟩ := hrows r hr
    refine ⟨?_, (Nat.div_le_self _ _).trans h3, (Nat.mod_le _ _).trans h3⟩
    split_ifs
    · exact ⟨⟨h1, h2⟩, h4⟩
    · exact ⟨⟨h2, h1⟩, (Nat.div_le_self _ _).trans h3⟩
    · exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩

private theorem chain_exists {K M : ℕ} (hKM : K ≤ M) : ∀ (s : ℕ) (l : Lvl) (ζ : ℂ), l.1 = s →
    0 < s → IsPrimitiveRoot ζ s → ev (toL l.2.2.2) ζ ≠ 0 → l.2.2.2.length < K → 2 * s ≤ M →
    (∀ r ∈ l.2.2.2, r.1.1.1 ≤ M ∧ r.1.1.2 ≤ M ∧ r.1.2 + 2 * s ≤ M) →
    ∃ (ls : List Lvl) (last : Lvl), chainTo (stepOk K (List.range K)) (l :: ls) last = true ∧
      last.1 = 1 ∧ ev (toL last.2.2.2) 1 ≠ 0 ∧ ls.length ≤ Nat.log 2 s ∧
      ∀ l' ∈ last :: ls, LvlBd K l.2.2.2.length M l' := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro l ζ hls hs hζ hev hlen hsM hrows
  by_cases hs1 : s = 1
  · subst hs1
    have hζ1 : ζ = 1 := IsPrimitiveRoot.one_right_iff.mp hζ
    subst hζ1
    refine ⟨[], stepT K 1 0 l, ?_, by simp [stepT, hls], ?_, by simp, ?_⟩
    · rw [chainTo_singleton]
      refine stepT_ok one_pos (by rw [hls]) fun a ha _ h1 => ?_
      have := Nat.le_of_dvd one_pos (Nat.dvd_of_mod_eq_zero h1)
      omega
    · have h1 := ev_rows_first (h := (stepT K 1 0 l).2.1) rfl (stepT_rows (c := 0) one_pos) 1
      simp only [stepT, mul_zero, pow_zero, one_mul, sect_one] at h1
      simp only [stepT]
      rw [h1]
      exact hev
    · intro l' hl'
      rw [List.mem_singleton] at hl'
      subst hl'
      refine stepT_bd (by omega) (Nat.zero_le _) (by omega) fun r hr => ?_
      obtain ⟨h1, h2, h3⟩ := hrows r hr
      exact ⟨h1, h2, by omega⟩
  -- a step at the least prime factor
  have hp : s.minFac.Prime := Nat.minFac_prime hs1
  obtain ⟨s', hss'⟩ := Nat.minFac_dvd s
  set p := s.minFac with hpdef
  have hp0 := hp.pos
  have hp2 := hp.two_le
  have hs'0 : 0 < s' := by
    rcases Nat.eq_zero_or_pos s' with h0 | h0
    · rw [h0, mul_zero] at hss'
      omega
    · exact h0
  have hdivs : s / p = s' := by rw [hss', Nat.mul_div_cancel_left _ hp0]
  have hs'lt : s' < s := by
    rw [hss']
    exact lt_mul_left hs'0 hp.one_lt
  have hζp : IsPrimitiveRoot (ζ ^ p) s' := hζ.pow hs hss'
  have hpl : p ∣ l.1 := hls ▸ ⟨s', hss'⟩
  have hpsl : p ≤ l.1 := hls ▸ Nat.minFac_le hs
  have hl1 : l.1 / p = s' := by rw [hls, hdivs]
  by_cases hcase : K ≤ p ∨ p ∣ s'
  · -- a step of the first kind
    obtain ⟨c, hc, hcne⟩ := exists_class_first hp0 hev
    set l' := stepT K p c l with hl'
    have hok : stepOk K (List.range K) l l' = true := by
      refine stepT_ok hp0 hpl fun a ha haK hpa => ?_
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hpa) with h1 | h1
      · omega
      · rw [hl1]
        rcases hcase with h2 | h2
        · omega
        · exact h1 ▸ h2
    have hev' : ev (toL l'.2.2.2) (ζ ^ p) ≠ 0 := by
      have h1 := ev_rows_first (h := l'.2.1) rfl (stepT_rows (K := K) (c := c) (l := l) hp0)
        (ζ ^ p)
      simp only [hl', stepT, zero_mul, pow_zero, one_mul] at h1 ⊢
      rw [h1]
      exact hcne
    obtain ⟨ls, last, hch, hlast1, hlastev, hlslen, hbd⟩ := ih s' hs'lt l' (ζ ^ p)
      (by simp [hl', stepT, hl1]) hs'0 hζp hev' (by simpa [hl', stepT] using hlen) (by omega)
      (by
        intro r hr
        simp only [hl', stepT, List.mem_map] at hr
        obtain ⟨r₀, hr₀, rfl⟩ := hr
        obtain ⟨h1, h2, h3⟩ := hrows r₀ hr₀
        have h4 := Nat.div_le_self r₀.1.2 p
        split_ifs <;> simp only <;> omega)
    refine ⟨l' :: ls, last, ?_, hlast1, hlastev, ?_, ?_⟩
    · rw [chainTo_cons_cons, hok, hch, Bool.and_self]
    · simp only [List.length_cons]
      have := log_succ_le hss' hp2 hs'0
      omega
    · intro l'' hl''
      have hlen' : l'.2.2.2.length = l.2.2.2.length := by simp [hl', stepT]
      rcases List.mem_cons.mp hl'' with h | h
      · rw [← hlen']
        exact hbd l'' (by rw [h]; exact List.mem_cons_self)
      · rcases List.mem_cons.mp h with h | h
        · rw [h]
          refine stepT_bd hpsl (by omega) (by omega) fun r hr => ?_
          obtain ⟨h1, h2, h3⟩ := hrows r hr
          exact ⟨h1, h2, by omega⟩
        · rw [← hlen']
          exact hbd l'' (List.mem_cons_of_mem _ h)
  · -- a step of the second kind
    have hpK : p < K := lt_of_not_ge fun h => hcase (Or.inl h)
    have hnd : ¬ p ∣ s' := fun h => hcase (Or.inr h)
    have hcop : Nat.Coprime p s' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
    obtain ⟨y, qy, hy, hyle, hqyle⟩ := exists_bezout hcop hp0 hs'0
    obtain ⟨c, hc0, hcp, hcne⟩ := exists_class_second (hss' ▸ hζ) hp.one_lt hs'0 hy hev
    set l' := stepS K p c y qy l with hl'
    have hok : stepOk K (List.range K) l l' :=
      stepS_ok hp hpK.le hpl (by rw [hl1]; exact hnd) hc0 hcp (by rw [hl1]; exact hy)
    have hev' : ev (toL l'.2.2.2) (ζ ^ p) ≠ 0 := by
      have h1 := ev_rows_second (h := l'.2.1) rfl (by simp [hl', stepS]; omega)
        (stepS_rows (K := K) (c := c) (y := y) (qy := qy) (l := l) hp0) (ζ ^ p)
      simp only [hl', stepS] at h1 ⊢
      rw [h1]
      exact sub_ne_zero.mpr hcne
    have hyc : y * c + 2 * s' ≤ 2 * s := by
      have : y * c ≤ s' * p := Nat.mul_le_mul hyle hcp.le
      rw [hss']
      nlinarith
    obtain ⟨ls, last, hch, hlast1, hlastev, hlslen, hbd⟩ := ih s' hs'lt l' (ζ ^ p)
      (by simp [hl', stepS, hl1]) hs'0 hζp hev' (by simpa [hl', stepS] using hlen) (by omega)
      (by
        intro r hr
        simp only [hl', stepS, List.mem_map] at hr
        obtain ⟨r₀, hr₀, rfl⟩ := hr
        obtain ⟨h1, h2, h3⟩ := hrows r₀ hr₀
        have h4 := Nat.div_le_self r₀.1.2 p
        split_ifs <;> simp only <;> omega)
    refine ⟨l' :: ls, last, ?_, hlast1, hlastev, ?_, ?_⟩
    · rw [chainTo_cons_cons, hok, hch, Bool.and_self]
    · simp only [List.length_cons]
      have := log_succ_le hss' hp2 hs'0
      omega
    · intro l'' hl''
      have hlen' : l'.2.2.2.length = l.2.2.2.length := by simp [hl', stepS]
      rcases List.mem_cons.mp hl'' with h | h
      · rw [← hlen']
        exact hbd l'' (by rw [h]; exact List.mem_cons_self)
      · rcases List.mem_cons.mp h with h | h
        · rw [h]
          refine stepS_bd hpsl (by omega) (by omega) (by omega) (by omega) fun r hr => ?_
          obtain ⟨h1, h2, h3⟩ := hrows r hr
          have h4 := Nat.div_le_self r.1.2 p
          exact ⟨h1, h2, by omega, by omega⟩
        · rw [← hlen']
          exact hbd l'' (List.mem_cons_of_mem _ h)

-- Running sums of the coefficients of `rows`, starting from `(P, Q)`.
private def runSums : List Row → ℕ → ℕ → List ((ℕ × ℕ) × (ℕ × ℕ))
  | [], _, _ => []
  | r :: rs, P, Q => (r.1.1, (P, Q)) :: runSums rs (P + r.1.1.1) (Q + r.1.1.2)

private theorem runSums_chain : ∀ (rows : List Row) (P Q : ℕ), rows ≠ [] →
    chainTo (fun e e' => decide (e'.2.1 = e.2.1 + e.1.1) && decide (e'.2.2 = e.2.2 + e.1.2))
      (runSums rows P Q)
      ((0, 0), (P + (rows.map fun r => r.1.1.1).sum, Q + (rows.map fun r => r.1.1.2).sum)) = true
  | [], _, _, h => absurd rfl h
  | [r], P, Q, _ => by simp [runSums, chainTo_singleton]
  | r :: r' :: rs, P, Q, _ => by
    have ih := runSums_chain (r' :: rs) (P + r.1.1.1) (Q + r.1.1.2) (List.cons_ne_nil _ _)
    have e1 : P + ((r :: r' :: rs).map fun r => r.1.1.1).sum =
        P + r.1.1.1 + ((r' :: rs).map fun r => r.1.1.1).sum := by simp [add_assoc]
    have e2 : Q + ((r :: r' :: rs).map fun r => r.1.1.2).sum =
        Q + r.1.1.2 + ((r' :: rs).map fun r => r.1.1.2).sum := by simp [add_assoc]
    rw [e1, e2]
    simp only [runSums] at ih ⊢
    rw [chainTo_cons_cons, ih]
    simp

private theorem runSums_zip : ∀ (rows : List Row) (P Q : ℕ),
    zipAll (fun r e => decide (r.1.1 = e.1)) rows (runSums rows P Q) = true
  | [], _, _ => rfl
  | r :: rs, P, Q => by
    rw [runSums, zipAll_cons, runSums_zip rs]
    simp

private theorem sumsOk_runSums {rows : List Row} (h : ev (toL rows) 1 ≠ 0) :
    sumsOk rows (runSums rows 0 0,
      ((0, 0), ((rows.map fun r => r.1.1.1).sum, (rows.map fun r => r.1.1.2).sum))) = true := by
  have hne : rows ≠ [] := by
    rintro rfl
    exact h rfl
  have hc := runSums_chain rows 0 0 hne
  simp only [zero_add] at hc
  simp only [sumsOk, runSums_zip, hc, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · cases rows with
    | nil => exact absurd rfl hne
    | cons r rs => rfl
  · intro heq
    apply h
    have hev : ∀ rs : List Row, ev (toL rs) 1 =
        (((rs.map fun r => r.1.1.1).sum : ℕ) : ℂ) - (((rs.map fun r => r.1.1.2).sum : ℕ) : ℂ) := by
      intro rs
      induction rs with
      | nil => simp [toL]
      | cons r rs ih =>
        simp only [toL, List.map_cons, ev_cons, one_pow, mul_one, List.sum_cons] at ih ⊢
        rw [ih]
        push_cast
        ring
    rw [hev, heq, sub_self]

private theorem wt_lvl (l : Lvl) :
    EncBound.wt l = 49 + 18 * l.2.2.1.length + 51 * l.2.2.2.length := by
  simp only [wt_prod, wt_nat, wt_bool, wt_list, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

private theorem wt_sums (sm : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    EncBound.wt sm = 54 * sm.1.length + 14 := by
  simp only [wt_prod, wt_nat, wt_list, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

-- The first level of a factor: its terms at modulus `d`.
private def lvl0 (d : ℕ) (A : List ((ℕ × ℕ) × ℕ)) : Lvl :=
  (d, ((false, (0, (0, (0, (0, (0, (0, 0))))))), ([], A.map fun t => (t, (0, 0)))))

private theorem runSums_bd {M : ℕ} : ∀ (rows : List Row) (P Q : ℕ),
    (∀ r ∈ rows, r.1.1.1 ≤ M ∧ r.1.1.2 ≤ M) →
    ∀ e ∈ runSums rows P Q, (e.1.1 ≤ M ∧ e.1.2 ≤ M) ∧
      e.2.1 ≤ P + (rows.map fun r => r.1.1.1).sum ∧ e.2.2 ≤ Q + (rows.map fun r => r.1.1.2).sum
  | [], _, _, _, e, he => by simp [runSums] at he
  | r :: rs, P, Q, h, e, he => by
    simp only [runSums, List.mem_cons] at he
    have hr := h r List.mem_cons_self
    rcases he with rfl | he
    · simp only [List.map_cons, List.sum_cons]
      exact ⟨hr, by omega, by omega⟩
    · have ih := runSums_bd rs (P + r.1.1.1) (Q + r.1.1.2)
        (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) e he
      simp only [List.map_cons, List.sum_cons]
      exact ⟨ih.1, by omega, by omega⟩

private theorem length_runSums : ∀ (rows : List Row) (P Q : ℕ),
    (runSums rows P Q).length = rows.length
  | [], _, _ => rfl
  | r :: rs, P, Q => by simp [runSums, length_runSums rs]

-- The chain of one factor of a yes-instance.
private theorem chain_of_factor {K M d : ℕ} {A : List ((ℕ × ℕ) × ℕ)} {ζ : ℂ} (hKM : K ≤ M)
    (hd : 0 < d)
    (hζ : IsPrimitiveRoot ζ d) (hev : ev (toLA A) ζ ≠ 0) (hlen : A.length < K) (hdM : 2 * d ≤ M)
    (hA : ∀ t ∈ A, t.1.1 ≤ M ∧ t.1.2 ≤ M ∧ t.2 + 2 * d ≤ M) :
    ∃ ch : Chain, chainOk d K (List.range K) A ch = true ∧ EncBound.bd ch (K * M) ∧
      EncBound.wt ch ≤ 300 * (Nat.log 2 d + 2) * (K + 1) := by
  have hrows : toL (lvl0 d A).2.2.2 = toLA A := by
    simp [lvl0, toL, toLA, Function.comp_def]
  obtain ⟨ls, last, hch, hlast1, hlastev, hlslen, hbd⟩ := chain_exists hKM d (lvl0 d A) ζ rfl hd
    hζ (by rw [hrows]; exact hev) (by simpa [lvl0] using hlen) hdM (by
      intro r hr
      simp only [lvl0, List.mem_map] at hr
      obtain ⟨t, ht, rfl⟩ := hr
      exact hA t ht)
  have hK1 : 1 ≤ K := by omega
  have hMKM : M ≤ K * M := Nat.le_mul_of_pos_left M hK1
  have hlastbd := hbd last List.mem_cons_self
  have hlastlen : last.2.2.2.length = A.length := by simpa [lvl0] using hlastbd.2.2
  refine ⟨(A.length, (lvl0 d A :: ls, (last, (runSums last.2.2.2 0 0,
    ((0, 0), ((last.2.2.2.map fun r => r.1.1.1).sum, (last.2.2.2.map fun r => r.1.1.2).sum)))))),
    ?_, ?_, ?_⟩
  · simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, List.length_range, List.headD_cons]
    refine ⟨⟨⟨⟨⟨⟨trivial, hlen⟩, by simp [lvl0]⟩, ?_⟩, hch⟩, hlast1⟩, sumsOk_runSums hlastev⟩
    simp only [lvl0]
    rw [zipAll_map, List.all_eq_true]
    intro t _
    simp
  · -- the numbers are bounded
    have hrowsbd : ∀ r ∈ last.2.2.2, r.1.1.1 ≤ M ∧ r.1.1.2 ≤ M := by
      intro r hr
      have := hlastbd.1
      simp only [bd_prod, bd_list, bd_nat] at this
      obtain ⟨h1, h2⟩ := this.2.2.2 r hr
      exact h1.1
    have hsumP : (last.2.2.2.map fun r => r.1.1.1).sum ≤ K * M := by
      have := List.sum_le_length_nsmul (last.2.2.2.map fun r => r.1.1.1) M fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact (hrowsbd r hr).1
      rw [List.length_map, smul_eq_mul] at this
      have : last.2.2.2.length * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
      omega
    have hsumN : (last.2.2.2.map fun r => r.1.1.2).sum ≤ K * M := by
      have := List.sum_le_length_nsmul (last.2.2.2.map fun r => r.1.1.2) M fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact (hrowsbd r hr).2
      rw [List.length_map, smul_eq_mul] at this
      have : last.2.2.2.length * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
      omega
    simp only [bd_prod, bd_nat, bd_list]
    refine ⟨by omega, ?_, EncBound.mono _ hMKM hlastbd.1, ?_, ⟨by omega, by omega⟩, hsumP, hsumN⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simp only [lvl0, bd_bool, true_and, List.mem_map, forall_exists_index, and_imp]
        refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          by simp, ?_⟩
        rintro _ t ht rfl
        obtain ⟨h1, h2, h3⟩ := hA t ht
        dsimp only
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
      · exact EncBound.mono _ hMKM (hbd l (List.mem_cons_of_mem _ hl)).1
    · intro e he
      obtain ⟨h1, h2, h3⟩ := runSums_bd last.2.2.2 0 0 hrowsbd e he
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · -- the weight
    rw [wt_prod, wt_prod, wt_prod, wt_list, wt_sums, wt_nat, length_runSums, hlastlen]
    have hl0 : EncBound.wt (lvl0 d A) = 49 + 51 * A.length := by
      rw [wt_lvl]
      simp [lvl0]
    have hwl : ∀ l ∈ ls, EncBound.wt l ≤ 49 + 69 * K := by
      intro l hl
      have := hbd l (List.mem_cons_of_mem _ hl)
      rw [wt_lvl, this.2.1, this.2.2]
      simp only [lvl0, List.length_map]
      omega
    have hwlast : EncBound.wt last ≤ 49 + 69 * K := by
      rw [wt_lvl, hlastbd.2.1, hlastbd.2.2]
      simp only [lvl0, List.length_map]
      omega
    have hsum := List.sum_le_length_nsmul (ls.map fun l => 2 * EncBound.wt l + 1) (99 + 138 * K)
      fun x hx => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        have := hwl l hl
        omega
    rw [List.length_map, smul_eq_mul] at hsum
    simp only [List.map_cons, List.sum_cons, hl0]
    have hL : ls.length * (99 + 138 * K) ≤ Nat.log 2 d * (99 + 138 * K) :=
      Nat.mul_le_mul_right _ hlslen
    nlinarith

-- A yes-instance has a certificate that the check accepts, of length bounded by the instance's
-- number of factors, the binary length of `N`, a bound `K` on the numbers of terms and a bound `B`
-- on the coefficients and exponents.
private theorem check_complete {i : NonDivisibilityOfProductPolynomialInstance} {K B : ℕ}
    (hK0 : 0 < K) (hK : ∀ A ∈ i.1, A.length < K)
    (hB : ∀ A ∈ i.1, ∀ t ∈ A, t.1.1 ≤ B ∧ t.1.2 ≤ B ∧ t.2 ≤ B)
    (hw : WellFormed i) (hf : NonDivisibilityOfProductPolynomialFeasible i) :
    ∃ w : Cert, check i w = true ∧ (bitEncode w).length ≤
      700 * (i.1.length + 1) * (Nat.log 2 i.2 + 2) * (K + 1) *
        (((K + 1) * (B + 2 * i.2 + K)).size + 1) := by
  classical
  have hN : 0 < i.2 := hw
  obtain ⟨d, ζ, hd, hdN, hζ, hev⟩ := exists_primitive_root hN hf
  set M := B + 2 * i.2 + K with hM
  have hKM : K ≤ M := by omega
  have hdle : d ≤ i.2 := Nat.le_of_dvd hN hdN
  have hex : ∀ A ∈ i.1, ∃ ch : Chain, chainOk d K (List.range K) A ch = true ∧
      EncBound.bd ch (K * M) ∧ EncBound.wt ch ≤ 300 * (Nat.log 2 d + 2) * (K + 1) := by
    intro A hA
    refine chain_of_factor hKM hd hζ (hev A hA) (hK A hA) (by omega) fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hB A hA t ht
    exact ⟨by omega, by omega, by omega⟩
  choose! f hf using hex
  refine ⟨((d, (K, List.range K)), (i.2 / d, i.1.map f)), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hN, (Nat.mul_div_cancel' hdN).symm⟩, isRange_eq_true_iff.mpr ⟨hK0, rfl⟩⟩, ?_⟩
    rw [zipAll_map, List.all_eq_true]
    exact fun A hA => (hf A hA).1
  · have hMM : M ≤ (K + 1) * M := Nat.le_mul_of_pos_left _ (by omega)
    have hKMM : K * M ≤ (K + 1) * M := Nat.mul_le_mul_right _ (by omega)
    have hNM : i.2 ≤ (K + 1) * M := le_trans (by omega) hMM
    have hbd : EncBound.bd ((d, (K, List.range K)), (i.2 / d, i.1.map f)) ((K + 1) * M) := by
      simp only [bd_prod, bd_nat, bd_list, List.mem_range, List.mem_map, forall_exists_index,
        and_imp]
      refine ⟨⟨hdle.trans hNM, by omega, fun a ha => by omega⟩, (Nat.div_le_self _ _).trans hNM,
        ?_⟩
      rintro _ A hA rfl
      exact EncBound.mono _ hKMM (hf A hA).2.1
    have hlog : Nat.log 2 d ≤ Nat.log 2 i.2 := Nat.log_mono_right hdle
    have hwt : EncBound.wt ((d, (K, List.range K)), (i.2 / d, i.1.map f)) ≤
        700 * (i.1.length + 1) * (Nat.log 2 i.2 + 2) * (K + 1) := by
      rw [wt_prod, wt_prod, wt_prod, wt_prod, wt_list, wt_list, wt_nat, wt_nat, wt_nat]
      dsimp only
      rw [show ((List.range K).map fun a : ℕ => 2 * EncBound.wt a + 1).sum = K * 3 by
          simp [wt_nat, List.map_const', List.sum_replicate], List.map_map]
      have hs := List.sum_le_length_nsmul (i.1.map ((fun ch => 2 * EncBound.wt ch + 1) ∘ f))
        (600 * (Nat.log 2 i.2 + 2) * (K + 1) + 1) fun x hx => by
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
          have h1 := (hf A hA).2.2
          have h2 : 300 * (Nat.log 2 d + 2) * (K + 1) ≤ 300 * (Nat.log 2 i.2 + 2) * (K + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          have h3 : 600 * (Nat.log 2 i.2 + 2) * (K + 1) =
              2 * (300 * (Nat.log 2 i.2 + 2) * (K + 1)) := by ring
          simp only [Function.comp_apply]
          omega
      rw [List.length_map, smul_eq_mul] at hs
      have h3 : i.1.length * (600 * (Nat.log 2 i.2 + 2) * (K + 1) + 1) ≤
          i.1.length * (700 * (Nat.log 2 i.2 + 2) * (K + 1)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith
    calc (bitEncode ((d, (K, List.range K)), (i.2 / d, i.1.map f))).length
        ≤ EncBound.wt ((d, (K, List.range K)), (i.2 / d, i.1.map f)) *
          (((K + 1) * M).size + 1) := EncBound.len_le _ _ hbd
      _ ≤ _ := Nat.mul_le_mul_right _ hwt

/-! ### The check on raw bit strings -/

-- `x = a q + r` on raw payloads.
private def mulAddB (x a q r : List Bool) : Bool :=
  decide (decodeNat x = decodeNat a * decodeNat q + decodeNat r)

private theorem polyMulAddB {x a q r : List Bool → List Bool} (hx : IsPolyTime x)
    (ha : IsPolyTime a) (hq : IsPolyTime q) (hr : IsPolyTime r) :
    IsPolyTime fun s => mulAddB (x s) (a s) (q s) (r s) := by
  have h := polyNatEq hx (polyEncodeAdd (polyEncodeMul ha hq) hr)
  simpa only [mulAddB, decode_encodeNat] using h

private theorem polyMulEqB {a b c d e : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) (he : IsPolyTime e) :
    IsPolyTime fun s => decide (decodeNat (a s) * decodeNat (b s) =
      decodeNat (c s) + decodeNat (d s) * decodeNat (e s)) := by
  have h := polyNatEq (polyEncodeMul ha hb) (polyEncodeAdd hc (polyEncodeMul hd he))
  simpa only [decode_encodeNat] using h

-- The fields of a raw header `(kind, X, c, c', y, qy, qm, ρm)`.
private def rKind (h : List Bool) : Bool := (firstFrame h).headD false
private def rX (h : List Bool) : List Bool := firstFrame (afterFrame h)
private def rC (h : List Bool) : List Bool := firstFrame (afterFrame (afterFrame h))
private def rC' (h : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame h)))
private def rY (h : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame h))))
private def rQy (h : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame h)))))
private def rQm (h : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame h))))))
private def rRm (h : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame h))))))

-- The fields of a raw row `(((a⁺, a⁻), e), (q, ρ))`.
private def rP (r : List Bool) : List Bool := firstFrame (firstFrame (firstFrame r))
private def rN (r : List Bool) : List Bool := afterFrame (firstFrame (firstFrame r))
private def rE (r : List Bool) : List Bool := afterFrame (firstFrame r)
private def rQ (r : List Bool) : List Bool := firstFrame (afterFrame r)
private def rR (r : List Bool) : List Bool := afterFrame (afterFrame r)

-- The fields of a raw level `(s, header, witnesses, rows)`.
private def lH (l : List Bool) : List Bool := firstFrame (afterFrame l)
private def lW (l : List Bool) : List Bool := firstFrame (afterFrame (afterFrame l))
private def lRows (l : List Bool) : List Bool := afterFrame (afterFrame (afterFrame l))

private theorem polyRKind {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rKind (g s) := polyHead (hg.comp polyFirstFrame)
private theorem polyRX {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rX (g s) := (hg.comp polyAfterFrame).comp polyFirstFrame
private theorem polyRC {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rC (g s) := polyRX (hg.comp polyAfterFrame)
private theorem polyRC' {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rC' (g s) := polyRC (hg.comp polyAfterFrame)
private theorem polyRY {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rY (g s) := polyRC' (hg.comp polyAfterFrame)
private theorem polyRQy {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rQy (g s) := polyRY (hg.comp polyAfterFrame)
private theorem polyRQm {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rQm (g s) := polyRQy (hg.comp polyAfterFrame)
private theorem polyRP {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rP (g s) :=
  ((hg.comp polyFirstFrame).comp polyFirstFrame).comp polyFirstFrame
private theorem polyRN {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rN (g s) :=
  ((hg.comp polyFirstFrame).comp polyFirstFrame).comp polyAfterFrame
private theorem polyRP' {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => firstFrame (firstFrame (g s)) :=
  (hg.comp polyFirstFrame).comp polyFirstFrame
private theorem polyRE {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rE (g s) := (hg.comp polyFirstFrame).comp polyAfterFrame
private theorem polyRQ {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rQ (g s) := polyRX hg
private theorem polyRR {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rR (g s) := (hg.comp polyAfterFrame).comp polyAfterFrame
private theorem polyRRm {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rRm (g s) := (polyRR (polyRR (polyRR hg))).comp polyAfterFrame
private theorem polyLH {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => lH (g s) := polyRX hg
private theorem polyLW {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => lW (g s) := polyRC hg
private theorem polyLRows {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => lRows (g s) := (polyRR hg).comp polyAfterFrame

private theorem hdr_fields {h : List Bool} {hv : Hdr} (hh : bitDecode h = some hv) :
    rKind h = hv.1 ∧ decodeNat (rX h) = hv.2.1 ∧ decodeNat (rC h) = hv.2.2.1 ∧
      decodeNat (rC' h) = hv.2.2.2.1 ∧ decodeNat (rY h) = hv.2.2.2.2.1 ∧
      decodeNat (rQy h) = hv.2.2.2.2.2.1 ∧ decodeNat (rQm h) = hv.2.2.2.2.2.2.1 ∧
      decodeNat (rRm h) = hv.2.2.2.2.2.2.2 := by
  obtain ⟨h0, h1⟩ := decode_pair_fields hh
  obtain ⟨h2, h3⟩ := decode_pair_fields h1
  obtain ⟨h4, h5⟩ := decode_pair_fields h3
  obtain ⟨h6, h7⟩ := decode_pair_fields h5
  obtain ⟨h8, h9⟩ := decode_pair_fields h7
  obtain ⟨h10, h11⟩ := decode_pair_fields h9
  obtain ⟨h12, h13⟩ := decode_pair_fields h11
  refine ⟨?_, Option.some.inj h2, Option.some.inj h4, Option.some.inj h6, Option.some.inj h8,
    Option.some.inj h10, Option.some.inj h12, Option.some.inj h13⟩
  rw [rKind, bool_eq_of_decode h0]
  rfl

private theorem row_fields {r : List Bool} {rv : Row} (hr : bitDecode r = some rv) :
    decodeNat (rP r) = rv.1.1.1 ∧ decodeNat (rN r) = rv.1.1.2 ∧ decodeNat (rE r) = rv.1.2 ∧
      decodeNat (rQ r) = rv.2.1 ∧ decodeNat (rR r) = rv.2.2 := by
  obtain ⟨h0, h1⟩ := decode_pair_fields hr
  obtain ⟨h2, h3⟩ := decode_pair_fields h0
  obtain ⟨h4, h5⟩ := decode_pair_fields h2
  obtain ⟨h6, h7⟩ := decode_pair_fields h1
  exact ⟨Option.some.inj h4, Option.some.inj h5, Option.some.inj h3, Option.some.inj h6,
    Option.some.inj h7⟩

private theorem lvl_fields {l : List Bool} {lv : Lvl} (hl : bitDecode l = some lv) :
    decodeNat (firstFrame l) = lv.1 ∧ bitDecode (lH l) = some lv.2.1 ∧
      bitDecode (lW l) = some lv.2.2.1 ∧ bitDecode (lRows l) = some lv.2.2.2 := by
  obtain ⟨h0, h1⟩ := decode_pair_fields hl
  obtain ⟨h2, h3⟩ := decode_pair_fields h1
  obtain ⟨h4, h5⟩ := decode_pair_fields h3
  exact ⟨Option.some.inj h0, h2, h4, h5⟩

-- `divOk` on a raw context `(X, Y, Z)`, a raw number and a raw witness.
private def divOkR (c a w : List Bool) : Bool :=
  decide (decodeNat a < decodeNat (encodeNat 2)) ||
    !decide (decodeNat a < decodeNat (afterFrame (afterFrame c))) ||
    (decide (decodeNat (afterFrame w) = decodeNat []) &&
      mulAddB (firstFrame (afterFrame c)) a (firstFrame w) []) ||
    (decide (decodeNat [] < decodeNat (afterFrame w)) &&
      decide (decodeNat (afterFrame w) < decodeNat a) &&
      mulAddB (firstFrame c) a (firstFrame w) (afterFrame w))

private theorem divOkR_eq (X Y Z : List Bool) {a w : List Bool} {av : ℕ} {wv : ℕ × ℕ}
    (ha : bitDecode (α := ℕ) a = some av) (hw : bitDecode w = some wv) :
    divOkR (delimit X ++ (delimit Y ++ Z)) a w =
      divOk (decodeNat X) (decodeNat Y) (decodeNat Z) av wv := by
  obtain ⟨hq, hρ⟩ := decode_pair_fields hw
  simp only [divOkR, divOk, mulAddB, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj ha, Option.some.inj hq, Option.some.inj hρ, decode_encodeNat,
    (show decodeNat [] = 0 from rfl), add_zero]
  rcases lt_or_ge av (decodeNat Z) with h | h
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mpr h]

private theorem polyDivOkR : IsPolyTime fun s =>
    divOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hw := polyAfterFrame.comp polyAfterFrame
  have hY := polyRX hc
  have hZ := polyRR hc
  have hq := hw.comp polyFirstFrame
  have hρ := hw.comp polyAfterFrame
  have h := combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatLt ha (polyConst (encodeNat 2))) (polyNotB (polyNatLt ha hZ)))
    (combine Bool.and (polyNatEq hρ (polyConst [])) (polyMulAddB hY ha hq (polyConst []))))
    (combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hρ) (polyNatLt hρ ha))
      (polyMulAddB (hc.comp polyFirstFrame) ha hq hρ))
  exact h

-- `rowOk` on a raw header, a raw old row and a raw new row.
private def rowOkR (h o n : List Bool) : Bool :=
  mulAddB (rE o) (rX h) (rQ n) (rR n) && decide (decodeNat (rR n) < decodeNat (rX h)) &&
    if decide (decodeNat (rR n) = decodeNat (rC h)) then
      decide (decodeNat (rP n) = decodeNat (rP o)) &&
        decide (decodeNat (rN n) = decodeNat (rN o)) && mulAddB (rE n) (rY h) (rR n) (rQ n)
    else if rKind h && decide (decodeNat (rR n) = decodeNat (rC' h)) then
      decide (decodeNat (rP n) = decodeNat (rN o)) &&
        decide (decodeNat (rN n) = decodeNat (rP o)) && mulAddB (rE n) (rY h) (rR n) (rQ n)
    else decide (decodeNat (rP n) = decodeNat []) && decide (decodeNat (rN n) = decodeNat [])

private theorem rowOkR_eq {h o n : List Bool} {hv : Hdr} {ov nv : Row}
    (hh : bitDecode h = some hv) (ho : bitDecode o = some ov) (hn : bitDecode n = some nv) :
    rowOkR h o n = rowOk hv ov nv := by
  obtain ⟨k0, k1, k2, k3, k4, -, -, -⟩ := hdr_fields hh
  obtain ⟨o0, o1, o2, -, -⟩ := row_fields ho
  obtain ⟨n0, n1, n2, n3, n4⟩ := row_fields hn
  simp only [rowOkR, rowOk, mulAddB, k0, k1, k2, k3, k4, o0, o1, o2, n0, n1, n2,
    n3, n4, (show decodeNat [] = 0 from rfl)]
  obtain ⟨⟨⟨p, q⟩, e⟩, a, b⟩ := ov
  obtain ⟨⟨⟨p', q'⟩, e'⟩, a', b'⟩ := nv
  obtain ⟨kd, X, c, c', y, rest⟩ := hv
  simp only [Prod.mk.injEq]
  by_cases h1 : b' = c <;> by_cases h2 : kd = true ∧ b' = c' <;>
    simp [h1, h2, add_comm, Bool.and_comm]

private theorem polyRowOkR : IsPolyTime fun s =>
    rowOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hh := polyFirstFrame
  have ho := (polyAfterFrame.comp polyFirstFrame)
  have hn := (polyAfterFrame.comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and
    (polyMulAddB (polyRE ho) (polyRX hh) (polyRQ hn) (polyRR hn))
    (polyNatLt (polyRR hn) (polyRX hh)))
    (polyIteB (polyNatEq (polyRR hn) (polyRC hh))
      (combine Bool.and (combine Bool.and (polyNatEq (polyRP hn) (polyRP ho))
        (polyNatEq (polyRN hn) (polyRN ho))) (polyMulAddB (polyRE hn) (polyRY hh) (polyRR hn)
          (polyRQ hn)))
      (polyIteB (combine Bool.and (polyRKind hh) (polyNatEq (polyRR hn) (polyRC' hh)))
        (combine Bool.and (combine Bool.and (polyNatEq (polyRP hn) (polyRN ho))
          (polyNatEq (polyRN hn) (polyRP ho))) (polyMulAddB (polyRE hn) (polyRY hh) (polyRR hn)
            (polyRQ hn)))
        (combine Bool.and (polyNatEq (polyRP hn) (polyConst []))
          (polyNatEq (polyRN hn) (polyConst [])))))
  exact h

-- `hdrOk` on raw payloads.
private def hdrOkR (K s s' h : List Bool) : Bool :=
  mulAddB s (rX h) s' [] &&
    (!rKind h || (!decide (decodeNat (rX h) < decodeNat (encodeNat 2)) &&
      !decide (decodeNat K < decodeNat (rX h)) && decide (decodeNat (rC h) < decodeNat (rX h)) &&
      decide (decodeNat (rC' h) < decodeNat (rX h)) &&
      !decide (decodeNat (rC h) = decodeNat (rC' h)) &&
      decide (decodeNat (rX h) * decodeNat (rY h) =
        decodeNat [true] + decodeNat s' * decodeNat (rQy h)) &&
      mulAddB s' (rX h) (rQm h) (rRm h) && decide (decodeNat [] < decodeNat (rRm h)) &&
      decide (decodeNat (rRm h) < decodeNat (rX h))))

private theorem hdrOkR_eq {K s s' h : List Bool} {hv : Hdr} (hh : bitDecode h = some hv) :
    hdrOkR K s s' h = hdrOk (decodeNat K) (decodeNat s) (decodeNat s') hv := by
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := hdr_fields hh
  simp only [hdrOkR, hdrOk, mulAddB, k0, k1, k2, k3, k4, k5, k6, k7,
    (show decodeNat [] = 0 from rfl), (show decodeNat [true] = 1 from rfl), decode_encodeNat,
    add_zero]
  obtain ⟨kd, X, c, c', y, qy, qm, ρm⟩ := hv
  cases kd
  · simp
  · have e1 : (!decide (X < 2)) = decide (2 ≤ X) := by
      simp only [← decide_not, Nat.not_lt]
    have e2 : (!decide (decodeNat K < X)) = decide (X ≤ decodeNat K) := by
      simp only [← decide_not, Nat.not_lt]
    have e3 : (!decide (c = c')) = decide (c ≠ c') := by
      by_cases h : c = c' <;> simp [h]
    simp only [Bool.not_true, Bool.false_or, e1, e2, e3]

private theorem polyHdrOkR {K s s' h : List Bool → List Bool} (hK : IsPolyTime K)
    (hs : IsPolyTime s) (hs' : IsPolyTime s') (hh : IsPolyTime h) :
    IsPolyTime fun x => hdrOkR (K x) (s x) (s' x) (h x) := by
  have h := combine Bool.and (polyMulAddB hs (polyRX hh) hs' (polyConst []))
    (combine Bool.or (polyNotB (polyRKind hh))
      (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
        (combine Bool.and (combine Bool.and (combine Bool.and
          (polyNotB (polyNatLt (polyRX hh) (polyConst (encodeNat 2))))
          (polyNotB (polyNatLt hK (polyRX hh))))
          (polyNatLt (polyRC hh) (polyRX hh)))
          (polyNatLt (polyRC' hh) (polyRX hh)))
          (polyNotB (polyNatEq (polyRC hh) (polyRC' hh))))
          (polyMulEqB (polyRX hh) (polyRY hh) (polyConst [true]) hs' (polyRQy hh)))
          (polyMulAddB hs' (polyRX hh) (polyRQm hh) (polyRRm hh)))
          (polyNatLt (polyConst []) (polyRRm hh)))
          (polyNatLt (polyRRm hh) (polyRX hh))))
  exact h

-- The raw context `(X, Y, Z)` of the divisor check of a step reaching the raw level `l'`.
private def divCtxR (K l' : List Bool) : List Bool :=
  delimit (rX (lH l')) ++ (delimit (if rKind (lH l') then [true] else firstFrame l') ++
    (if rKind (lH l') then rX (lH l') else K))

-- `stepOk` on raw payloads, with the raw context `(K, R)`.
private def stepOkR (c l l' : List Bool) : Bool :=
  hdrOkR (firstFrame c) (firstFrame l) (firstFrame l') (lH l') &&
    all2 divOkR (divCtxR (firstFrame c) l') (afterFrame c) (lW l') &&
    all2 rowOkR (lH l') (lRows l) (lRows l')

private theorem stepOkR_eq {c l l' : List Bool} {K : ℕ} {R : List ℕ} {lv lv' : Lvl}
    (hc : bitDecode c = some (K, R)) (hl : bitDecode l = some lv)
    (hl' : bitDecode l' = some lv') : stepOkR c l l' = stepOk K R lv lv' := by
  obtain ⟨hK, hR⟩ := decode_pair_fields hc
  obtain ⟨l0, -, -, l3⟩ := lvl_fields hl
  obtain ⟨m0, m1, m2, m3⟩ := lvl_fields hl'
  obtain ⟨k0, k1, -, -, -, -, -, -⟩ := hdr_fields m1
  rw [stepOkR, stepOk, hdrOkR_eq m1, Option.some.inj hK, l0, m0,
    all2_decode hR m2 fun a w av wv ha hw => by rw [divCtxR, divOkR_eq _ _ _ ha hw],
    all2_decode l3 m3 fun o n ov nv ho hn => rowOkR_eq m1 ho hn]
  congr 3
  rw [k1]
  cases hk : lv'.2.1.1 <;>
    simp [k0, hk, k1, m0, Option.some.inj hK, (show decodeNat [true] = 1 from rfl)]

private theorem polyStepOkR : IsPolyTime fun s =>
    stepOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have hl := polyAfterFrame.comp polyFirstFrame
  have hl' := polyAfterFrame.comp polyAfterFrame
  have hkind := polyRKind (polyLH hl')
  have hctx : IsPolyTime fun s => divCtxR (firstFrame (firstFrame s)) (afterFrame (afterFrame s)) :=
    polyPack (polyRX (polyLH hl')) (polyPack
      (polyIte hkind (polyConst [true]) (hl'.comp polyFirstFrame))
      (polyIte hkind (polyRX (polyLH hl')) (hc.comp polyFirstFrame)))
  have h := combine Bool.and (combine Bool.and
    (polyHdrOkR (hc.comp polyFirstFrame) (hl.comp polyFirstFrame) (hl'.comp polyFirstFrame)
      (polyLH hl'))
    (polyAll2 polyDivOkR hctx (hc.comp polyAfterFrame) (polyLW hl')))
    (polyAll2 polyRowOkR (polyLH hl') (polyLRows hl) (polyLRows hl'))
  exact h

-- One step of the running sums, on raw entries `((a⁺, a⁻), (Σ⁺, Σ⁻))`.
private def sumStepR (_c e e' : List Bool) : Bool :=
  decide (decodeNat (firstFrame (afterFrame e)) + decodeNat (firstFrame (firstFrame e)) =
      decodeNat (firstFrame (afterFrame e'))) &&
    decide (decodeNat (afterFrame (afterFrame e)) + decodeNat (afterFrame (firstFrame e)) =
      decodeNat (afterFrame (afterFrame e')))

-- A raw row has the coefficient pair of a raw running-sum entry.
private def coefEqR (_c r e : List Bool) : Bool :=
  decide (decodeNat (rP r) = decodeNat (firstFrame (firstFrame e))) &&
    decide (decodeNat (rN r) = decodeNat (afterFrame (firstFrame e)))

-- `sumsOk` on raw payloads.
private def sumsOkR (rows sm : List Bool) : Bool :=
  all2 coefEqR [] rows (firstFrame sm) &&
    chainToRaw sumStepR [] (firstFrame sm) (afterFrame sm) &&
    (decide (decodeNat (firstFrame (afterFrame (firstFrame (firstFrame sm)))) = decodeNat []) &&
      decide (decodeNat (afterFrame (afterFrame (firstFrame (firstFrame sm)))) = decodeNat [])) &&
    !decide (decodeNat (firstFrame (afterFrame (afterFrame sm))) =
      decodeNat (afterFrame (afterFrame (afterFrame sm))))

private theorem coefEqR_eq {r e : List Bool} {rv : Row} {ev : (ℕ × ℕ) × (ℕ × ℕ)}
    (hr : bitDecode r = some rv) (he : bitDecode e = some ev) :
    coefEqR [] r e = decide (rv.1.1 = ev.1) := by
  obtain ⟨r0, r1, -, -, -⟩ := row_fields hr
  obtain ⟨h0, -⟩ := decode_pair_fields he
  obtain ⟨h2, h3⟩ := decode_pair_fields h0
  simp only [coefEqR, r0, r1, Option.some.inj h2, Option.some.inj h3, Prod.ext_iff,
    Bool.decide_and]

private theorem sumStepR_eq {e e' : List Bool} {ev ev' : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : bitDecode e = some ev) (he' : bitDecode e' = some ev') :
    sumStepR [] e e' =
      (decide (ev'.2.1 = ev.2.1 + ev.1.1) && decide (ev'.2.2 = ev.2.2 + ev.1.2)) := by
  obtain ⟨h0, h1⟩ := decode_pair_fields he
  obtain ⟨h2, h3⟩ := decode_pair_fields h0
  obtain ⟨h4, h5⟩ := decode_pair_fields h1
  obtain ⟨-, h6⟩ := decode_pair_fields he'
  obtain ⟨h7, h8⟩ := decode_pair_fields h6
  simp only [sumStepR, Option.some.inj h2, Option.some.inj h3, Option.some.inj h4,
    Option.some.inj h5, Option.some.inj h7, Option.some.inj h8, @eq_comm _ (ev.2.1 + ev.1.1),
    @eq_comm _ (ev.2.2 + ev.1.2)]

private theorem sumsOkR_eq {rows sm : List Bool} {rv : List Row}
    {smv : List ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))}
    (hr : bitDecode rows = some rv) (hs : bitDecode sm = some smv) :
    sumsOkR rows sm = sumsOk rv smv := by
  obtain ⟨hE, hz⟩ := decode_pair_fields hs
  obtain ⟨-, hT⟩ := decode_pair_fields hz
  obtain ⟨t0, t1⟩ := decode_pair_fields hT
  have hhead :
      (decide (decodeNat (firstFrame (afterFrame (firstFrame (firstFrame sm)))) = decodeNat []) &&
        decide (decodeNat (afterFrame (afterFrame (firstFrame (firstFrame sm)))) = decodeNat [])) =
      decide ((smv.1.headD ((0, 0), (0, 0))).2 = (0, 0)) := by
    cases hl : smv.1 with
    | nil =>
      rw [hl] at hE
      rw [eq_nil_of_bitDecode_eq_nil hE]
      rfl
    | cons e E =>
      rw [hl] at hE
      obtain ⟨-, h1⟩ := decode_pair_fields (bitDecode_firstFrame_of_bitDecode_eq_cons hE)
      obtain ⟨h4, h5⟩ := decode_pair_fields h1
      simp only [Option.some.inj h4, Option.some.inj h5, (show decodeNat [] = 0 from rfl),
        List.headD_cons, Prod.ext_iff, Bool.decide_and]
  rw [sumsOkR, sumsOk, hhead,
    all2_decode (Q := fun r e => decide (r.1.1 = e.1)) hr hE fun r e rv ev hr' he =>
      coefEqR_eq hr' he,
    chainToRaw_eq (Q := fun e e' => decide (e'.2.1 = e.2.1 + e.1.1) &&
      decide (e'.2.2 = e.2.2 + e.1.2)) hE hz fun e e' ev ev' he he' => sumStepR_eq he he']
  simp only [Option.some.inj t0, Option.some.inj t1, ne_eq, decide_not]
  rfl

private theorem polySumsOkR {rows sm : List Bool → List Bool} (hr : IsPolyTime rows)
    (hs : IsPolyTime sm) : IsPolyTime fun x => sumsOkR (rows x) (sm x) := by
  have hcoef : IsPolyTime fun s =>
      coefEqR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hr' := (polyAfterFrame.comp polyFirstFrame)
    have he := (polyAfterFrame.comp polyAfterFrame)
    exact combine Bool.and (polyNatEq (polyRP hr') ((he.comp polyFirstFrame).comp polyFirstFrame))
      (polyNatEq (polyRN hr') ((he.comp polyFirstFrame).comp polyAfterFrame))
  have hstep : IsPolyTime fun s =>
      sumStepR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have he := (polyAfterFrame.comp polyFirstFrame)
    have he' := (polyAfterFrame.comp polyAfterFrame)
    exact combine Bool.and (polyNatAdd (polyRX he) (polyRP' he) (polyRX he'))
      (polyNatAdd (polyRR he) (polyRE he) (polyRR he'))
  have hhead := (hs.comp polyFirstFrame).comp polyFirstFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 hcoef (polyConst []) hr (hs.comp polyFirstFrame))
    (polyChainToRaw hstep (polyConst []) (hs.comp polyFirstFrame) (hs.comp polyAfterFrame)))
    (combine Bool.and (polyNatEq (polyRX hhead) (polyConst []))
      (polyNatEq (polyRR hhead) (polyConst []))))
    (polyNotB (polyNatEq (polyRC hs) ((polyRR hs).comp polyAfterFrame)))
  exact h

-- A raw instance term equals the term of a raw row.
private def termEqR (_c t r : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame t)) = decodeNat (rP r)) &&
    decide (decodeNat (afterFrame (firstFrame t)) = decodeNat (rN r)) &&
    decide (decodeNat (afterFrame t) = decodeNat (rE r))

-- `chainOk` on raw payloads, with the raw context `(d, (K, R))`.
private def chainOkR (c A ch : List Bool) : Bool :=
  frameCountEq (firstFrame ch) A && frameLt (firstFrame ch) (afterFrame (afterFrame c)) &&
    decide (decodeNat (firstFrame (firstFrame (firstFrame (afterFrame ch)))) =
      decodeNat (firstFrame c)) &&
    all2 termEqR [] A (lRows (firstFrame (firstFrame (afterFrame ch)))) &&
    chainToRaw stepOkR (afterFrame c) (firstFrame (afterFrame ch))
      (firstFrame (afterFrame (afterFrame ch))) &&
    decide (decodeNat (firstFrame (firstFrame (afterFrame (afterFrame ch)))) = decodeNat [true]) &&
    sumsOkR (lRows (firstFrame (afterFrame (afterFrame ch))))
      (afterFrame (afterFrame (afterFrame ch)))

private theorem termEqR_eq {t r : List Bool} {tv : (ℕ × ℕ) × ℕ} {rv : Row}
    (ht : bitDecode t = some tv) (hr : bitDecode r = some rv) :
    termEqR [] t r = decide (tv = rv.1) := by
  obtain ⟨h0, h1⟩ := decode_pair_fields ht
  obtain ⟨h2, h3⟩ := decode_pair_fields h0
  obtain ⟨r0, r1, r2, -, -⟩ := row_fields hr
  simp only [termEqR, Option.some.inj h1, Option.some.inj h2, Option.some.inj h3, r0, r1, r2,
    Prod.ext_iff, Bool.decide_and]

private theorem chainOkR_eq {c A ch : List Bool} {d K : ℕ} {R : List ℕ} {Av : List ((ℕ × ℕ) × ℕ)}
    {chv : Chain} (hc : bitDecode c = some (d, (K, R))) (hA : bitDecode A = some Av)
    (hch : bitDecode ch = some chv) : chainOkR c A ch = chainOk d K R Av chv := by
  obtain ⟨hd, hKR⟩ := decode_pair_fields hc
  obtain ⟨-, hR⟩ := decode_pair_fields hKR
  obtain ⟨hk, hch1⟩ := decode_pair_fields hch
  obtain ⟨hls, hch2⟩ := decode_pair_fields hch1
  obtain ⟨hlast, hsm⟩ := decode_pair_fields hch2
  obtain ⟨-, -, -, hlastrows⟩ := lvl_fields hlast
  have hhead1 : decide (decodeNat (firstFrame (firstFrame (firstFrame (afterFrame ch)))) =
      decodeNat (firstFrame c)) = decide ((chv.2.1.headD default).1 = d) := by
    cases hl : chv.2.1 with
    | nil =>
      rw [hl] at hls
      rw [eq_nil_of_bitDecode_eq_nil hls]
      simp only [firstFrame_nil, (show decodeNat [] = 0 from rfl), Option.some.inj hd,
        List.headD_nil]
      rfl
    | cons l₀ ls =>
      rw [hl] at hls
      obtain ⟨l0, -, -, -⟩ := lvl_fields (bitDecode_firstFrame_of_bitDecode_eq_cons hls)
      simp only [l0, Option.some.inj hd, List.headD_cons]
      rfl
  have hhead2 : all2 termEqR [] A (lRows (firstFrame (firstFrame (afterFrame ch)))) =
      zipAll (fun t r => decide (t = r.1)) Av (chv.2.1.headD default).2.2.2 := by
    cases hl : chv.2.1 with
    | nil =>
      rw [hl] at hls
      rw [eq_nil_of_bitDecode_eq_nil hls]
      simp only [firstFrame_nil, lRows, afterFrame_nil, List.headD_nil]
      exact all2_decode (bs := ([] : List Row)) hA rfl fun t r tv rv ht hr => termEqR_eq ht hr
    | cons l₀ ls =>
      rw [hl] at hls
      obtain ⟨-, -, -, l3⟩ := lvl_fields (bitDecode_firstFrame_of_bitDecode_eq_cons hls)
      simp only [List.headD_cons]
      exact all2_decode hA l3 fun t r tv rv ht hr => termEqR_eq ht hr
  obtain ⟨m0, -, -, -⟩ := lvl_fields hlast
  rw [chainOkR, chainOk, frameCountEq_decode hA, frameLt_decode hR, Option.some.inj hk, hhead1,
    hhead2, chainToRaw_eq hls hlast fun l l' lv lv' hl hl' => stepOkR_eq hKR hl hl',
    sumsOkR_eq hlastrows hsm]
  simp only [m0, (show decodeNat [true] = 1 from rfl)]

private theorem polyTermEqR : IsPolyTime fun s =>
    termEqR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have ht := (polyAfterFrame.comp polyFirstFrame)
  have hr := (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (polyNatEq (polyRP' ht) (polyRP hr))
    (polyNatEq (polyRE ht) (polyRN hr))) (polyNatEq (ht.comp polyAfterFrame) (polyRE hr))

private theorem polyChainOkR : IsPolyTime fun s =>
    chainOkR (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hc := polyFirstFrame
  have hA := (polyAfterFrame.comp polyFirstFrame)
  have hch := (polyAfterFrame.comp polyAfterFrame)
  have hls := ((hch.comp polyAfterFrame).comp polyFirstFrame)
  have hlast := (((hch.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and
      (polyFrameCountEq (hch.comp polyFirstFrame) hA)
      (polyFrameLt (hch.comp polyFirstFrame) (polyRR hc)))
      (polyNatEq ((hls.comp polyFirstFrame).comp polyFirstFrame) (hc.comp polyFirstFrame)))
      (polyAll2 polyTermEqR (polyConst []) hA (polyLRows (hls.comp polyFirstFrame))))
      (polyChainToRaw polyStepOkR (hc.comp polyAfterFrame) hls hlast))
      (polyNatEq (hlast.comp polyFirstFrame) (polyConst [true])))
      (polySumsOkR (polyLRows hlast) (polyLRows hch))
  exact h

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkR (x w : List Bool) : Bool :=
  !(afterFrame x).isEmpty &&
    mulAddB (afterFrame x) (firstFrame (firstFrame w)) (firstFrame (afterFrame w)) [] &&
    isRangeRaw (afterFrame (afterFrame (firstFrame w))) (firstFrame (afterFrame (firstFrame w))) &&
    all2 chainOkR (firstFrame w) (firstFrame x) (afterFrame (afterFrame w))

private theorem checkR_eq {x w : List Bool} {i : NonDivisibilityOfProductPolynomialInstance}
    {v : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    checkR x w = check i v := by
  obtain ⟨hP, hN⟩ := decode_pair_fields hx
  obtain ⟨hctx, hrest⟩ := decode_pair_fields hw
  obtain ⟨hd, hKR⟩ := decode_pair_fields hctx
  obtain ⟨hK, hR⟩ := decode_pair_fields hKR
  obtain ⟨hq, hch⟩ := decode_pair_fields hrest
  have hpos : (!(afterFrame x).isEmpty) = decide (0 < i.2) := by
    rw [← (Option.some.inj hN)]
    cases hxa : afterFrame x with
    | nil => rfl
    | cons b t =>
      have : decodeNat (b :: t) ≠ 0 := fun h => by
        rw [decodeNat_eq_zero_iff] at h
        exact List.cons_ne_nil _ _ h
      simp only [List.isEmpty_cons, Bool.not_false]
      exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm
  rw [checkR, check, hpos, isRangeRaw_eq hR hK,
    all2_decode hP hch fun A ch Av chv hA hc => chainOkR_eq hctx hA hc]
  simp only [mulAddB, Option.some.inj hN, Option.some.inj hd, Option.some.inj hq,
    (show decodeNat [] = 0 from rfl), add_zero]
  rfl

-- The verifier: the instance and the certificate decode and pass the check.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := NonDivisibilityOfProductPolynomialInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkR q.1 q.2

private theorem verify_decode {x w : List Bool} {i : NonDivisibilityOfProductPolynomialInstance}
    {v : Cert} (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    verify (x, w) = check i v := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkR_eq hx hw]

private theorem polyVerify : IsPolyTime verify := by
  have nat2 := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have term := polyDecodable_prod nat2 polyDecodable_nat
  have inst := polyDecodable_prod (polyDecodable_list (polyDecodable_list term)) polyDecodable_nat
  have nat3 := polyDecodable_prod polyDecodable_nat nat2
  have nat4 := polyDecodable_prod polyDecodable_nat nat3
  have nat5 := polyDecodable_prod polyDecodable_nat nat4
  have nat6 := polyDecodable_prod polyDecodable_nat nat5
  have nat7 := polyDecodable_prod polyDecodable_nat nat6
  have hdr := polyDecodable_prod polyDecodable_bool nat7
  have row := polyDecodable_prod term nat2
  have lvl := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hdr
    (polyDecodable_prod (polyDecodable_list nat2) (polyDecodable_list row)))
  have entry := polyDecodable_prod nat2 nat2
  have sums := polyDecodable_prod (polyDecodable_list entry) entry
  have chain := polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list lvl)
    (polyDecodable_prod lvl sums))
  have cert := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list chain))
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hcheck : IsPolyTime fun s => checkR (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) := by
    have hx' : IsPolyTime fun s => unframeBits (firstFrame s) := hx
    have hw' : IsPolyTime fun s => unframeBits (afterFrame s) := hw
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB ((hx'.comp polyAfterFrame).comp polyIsEmpty))
      (polyMulAddB (hx'.comp polyAfterFrame) (polyRP' hw') (polyRX hw') (polyConst [])))
      (polyIsRangeRaw (polyRR (hw'.comp polyFirstFrame)) (polyRX (hw'.comp polyFirstFrame))))
      (polyAll2 polyChainOkR (hw'.comp polyFirstFrame) (hx'.comp polyFirstFrame) (polyRR hw'))
  have h := combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) hcheck
  refine polyFromRaw h fun p => ?_
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Bounding the certificate -/

private theorem term_size_le {b : List Bool} {t : (ℕ × ℕ) × ℕ} (h : bitDecode b = some t) :
    t.1.1.size + t.1.2.size + t.2.size ≤ b.length := by
  obtain ⟨⟨u, v⟩, e⟩ := t
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨p', r', rfl, hp', hr'⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hp
  have hsz (q : List Bool) (n : ℕ) (hq : bitDecode (α := ℕ) q = some n) :
      n.size ≤ q.length + 1 := by
    rw [← Option.some.inj hq, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le q
  have h1 := hsz _ _ hp'
  have h2 := hsz _ _ hr'
  have h3 := hsz _ _ hr
  simp only [List.length_append, length_delimit]
  omega

-- The sizes of an instance read off its encoding.
private theorem inst_bounds {x : List Bool} {i : NonDivisibilityOfProductPolynomialInstance}
    (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ (∀ A ∈ i.1, A.length ≤ x.length) ∧
      (∀ A ∈ i.1, ∀ t ∈ A, t.1.1 < 2 ^ x.length ∧ t.1.2 < 2 ^ x.length ∧ t.2 < 2 ^ x.length) ∧
      i.2.size ≤ x.length := by
  obtain ⟨P, Nr, rfl, hP, hN⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hlen : (delimit P ++ Nr).length = 2 * P.length + 1 + Nr.length := by
    simp [length_delimit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hP
    omega
  · intro A hA
    have h1 := sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hP
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hA)
    omega
  · intro A hA t ht
    have h1 := sum_le_of_decode
      (fun A : List ((ℕ × ℕ) × ℕ) => (A.map fun t => t.1.1.size + t.1.2.size + t.2.size).sum)
      (fun b a hb => sum_le_of_decode _ (fun b' t' hb' => term_size_le hb') hb) hP
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun A : List ((ℕ × ℕ) × ℕ) => (A.map fun t => t.1.1.size + t.1.2.size + t.2.size).sum)
      hA)
    have h3 := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun t : (ℕ × ℕ) × ℕ => t.1.1.size + t.1.2.size + t.2.size) ht)
    have hs : t.1.1.size + t.1.2.size + t.2.size ≤ (delimit P ++ Nr).length := by omega
    exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩
  · have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le Nr
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hN] at h
    omega

/-- **NON-DIVISIBILITY OF A PRODUCT POLYNOMIAL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem nonDivisibilityOfProductPolynomial_mem_NP :
    nonDivisibilityOfProductPolynomialDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1400 * (Polynomial.X + Polynomial.C 3) ^ 4, verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := NonDivisibilityOfProductPolynomialInstance) x with
  | none => simp [nonDivisibilityOfProductPolynomialDec, hx, verify]
  | some i =>
    simp only [nonDivisibilityOfProductPolynomialDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hm, hA, hT, hNs⟩ := inst_bounds hx
      obtain ⟨w, hc, hlen⟩ := check_complete (K := x.length + 1) (B := 2 ^ x.length)
        (by omega) (fun A h => Nat.lt_succ_of_le (hA A h))
        (fun A h t ht => by
          obtain ⟨h1, h2, h3⟩ := hT A h t ht
          exact ⟨h1.le, h2.le, h3.le⟩) hw hf
      refine ⟨bitEncode w, ?_, by rw [verify_decode hx (bitDecode_bitEncode w)]; exact hc⟩
      set n := x.length with hn
      have hNlt : i.2 < 2 ^ n := lt_of_lt_of_le (Nat.lt_size_self _)
        (Nat.pow_le_pow_right two_pos hNs)
      have hlog : Nat.log 2 i.2 ≤ n := by
        rcases Nat.eq_zero_or_pos i.2 with h0 | h0
        · rw [h0, Nat.log_zero_right]
          exact Nat.zero_le _
        · exact (Nat.log_lt_of_lt_pow h0.ne' (Nat.lt_size_self _)).le.trans hNs
      have hsize : ((n + 1 + 1) * (2 ^ n + 2 * i.2 + (n + 1))).size ≤ 2 * n + 3 := by
        refine Nat.size_le.mpr ?_
        have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
        have h2 : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self
        have h3 : 2 ^ n + 2 * i.2 + (n + 1) < 2 ^ (n + 2) := by
          rw [pow_succ, pow_succ]
          omega
        calc (n + 1 + 1) * (2 ^ n + 2 * i.2 + (n + 1)) < 2 ^ (n + 1) * 2 ^ (n + 2) :=
              Nat.mul_lt_mul_of_le_of_lt h2 h3 (by positivity)
          _ = 2 ^ (2 * n + 3) := by rw [← pow_add]; ring_nf
      have hbig : 700 * (i.1.length + 1) * (Nat.log 2 i.2 + 2) * (n + 1 + 1) *
          (((n + 1 + 1) * (2 ^ n + 2 * i.2 + (n + 1))).size + 1) ≤
          700 * (n + 1) * (n + 2) * (n + 2) * (2 * n + 4) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
          (by omega)) (by omega)) (by omega)
      have heval : (Polynomial.C 1400 * (Polynomial.X + Polynomial.C 3) ^ 4 :
          Polynomial ℕ).eval n = 1400 * (n + 3) ^ 4 := by
        simp
      rw [heval]
      calc (bitEncode w).length ≤ _ := hlen
        _ ≤ 700 * (n + 1) * (n + 2) * (n + 2) * (2 * n + 4) := hbig
        _ = 1400 * ((n + 1) * (n + 2) ^ 3) := by ring
        _ ≤ 1400 * (n + 3) ^ 4 := by
          refine Nat.mul_le_mul_left _ ?_
          calc (n + 1) * (n + 2) ^ 3 ≤ (n + 3) * (n + 3) ^ 3 :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
            _ = (n + 3) ^ 4 := by ring
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some v => exact check_sound (by rwa [verify_decode hx hw] at hv)

end MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomial
