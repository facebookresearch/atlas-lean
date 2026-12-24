/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HypergeometricNIntegrality

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# Christol's criterion for `N`-integrality

This file proves `christol_criterion`: the series with coefficients
`∏ (αᵢ)ₙ / ∏ (βⱼ)ₙ` becomes integral after a positive rational
rescaling if and only if Christol's counting function `ξ_{α,β}(a, x)`
is nonnegative for every `a ∈ {1, …, d}` coprime to `d` and every
real `x` (Delaygue–Rivoal–Roques, Theorem 3, after Christol).

The proof follows the `p`-adic route.  For a prime `p` larger than an
explicit bound and `ℓ ≥ 1`, write `d αᵢ + d k` for the numerators of
the Pochhammer factors.  The number of `k < n` with `p ^ ℓ` dividing
such a numerator is `⌊n / p ^ ℓ⌋ + [rᵢ < n mod p ^ ℓ]`, where the
residue `rᵢ = p ^ ℓ ⟨a αᵢ⟩ - αᵢ` (with `a p ^ ℓ ≡ 1 mod d`) orders the
parameters exactly as Christol's order `≼` orders the `a αᵢ`.  This
gives `p`-integrality for all large primes when `ξ ≥ 0`; small primes
are absorbed into the rescaling by a factorial bound.  Conversely, if
`ξ(a, x) < 0`, Dirichlet's theorem gives infinitely many primes
`p ≡ a⁻¹ mod d`, and for each a coefficient of index at most `p` has
negative `p`-adic valuation.

## References

* E. Delaygue, T. Rivoal, J. Roques, *On Dwork's `p`-adic formal
  congruences theorem and hypergeometric mirror maps*, Mem. Amer.
  Math. Soc. **246** (2017), no. 1163, Theorem 3.
* G. Christol, *Fonctions hypergéométriques bornées*, Groupe de
  Travail d'Analyse Ultramétrique **14** (1986–1987), exp. 8, 1–16.
-/

@[expose] public section

namespace MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted

open MetaMathlibExt.HypergeometricNIntegrality

section Helpers

open Finset

/-- The integer `d * t`, for `t.den ∣ d`. -/
private def zT (d : ℕ) (t : ℚ) : ℤ := t.num * ((d / t.den : ℕ) : ℤ)

private lemma zT_cast {d : ℕ} {t : ℚ} (h : t.den ∣ d) : ((zT d t : ℤ) : ℚ) = d * t := by
  obtain ⟨c, rfl⟩ := h
  unfold zT
  rw [Nat.mul_div_cancel_left c t.den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- The product `∏_{k < n} (d t + d k) = d ^ n (t)_n`. -/
private def Pt (d : ℕ) (t : ℚ) (n : ℕ) : ℤ := ∏ k ∈ range n, (zT d t + d * k)

private lemma ascPochhammer_eval_eq_prod (t : ℚ) (n : ℕ) :
    (ascPochhammer ℚ n).eval t = ∏ k ∈ range n, (t + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, prod_range_succ]
    simp

private lemma Pt_cast {d : ℕ} {t : ℚ} (h : t.den ∣ d) (n : ℕ) :
    ((Pt d t n : ℤ) : ℚ) = (d : ℚ) ^ n * (ascPochhammer ℚ n).eval t := by
  induction n with
  | zero => simp [Pt]
  | succ n ih =>
    have e : Pt d t (n + 1) = Pt d t n * (zT d t + d * n) := by
      simp [Pt, prod_range_succ]
    rw [e, Int.cast_mul, ih, ascPochhammer_succ_right, Polynomial.eval_mul]
    push_cast
    rw [zT_cast h]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

private lemma zT_add_ne_zero {d : ℕ} (hd : 0 < d) {t : ℚ} (h : t.den ∣ d)
    (ht : ∀ k : ℕ, t ≠ -(k : ℚ)) (k : ℕ) : zT d t + d * k ≠ 0 := by
  intro h0
  have h1 : ((zT d t + d * k : ℤ) : ℚ) = 0 := by rw [h0]; simp
  push_cast at h1
  rw [zT_cast h] at h1
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (d : ℚ) * (t + k) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hd' h3
  · exact ht k (by linarith)

private lemma Pt_ne_zero {d : ℕ} (hd : 0 < d) {t : ℚ} (h : t.den ∣ d)
    (ht : ∀ k : ℕ, t ≠ -(k : ℚ)) (n : ℕ) : Pt d t n ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => zT_add_ne_zero hd h ht k

private lemma prod_Pt_cast {d n : ℕ} (s : Multiset ℚ) (hs : ∀ t ∈ s, t.den ∣ d) :
    (((s.map fun t => Pt d t n).prod : ℤ) : ℚ) =
      (d : ℚ) ^ (s.card * n) * (s.map fun t => (ascPochhammer ℚ n).eval t).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Int.cast_mul,
      ih (fun t ht => hs t (Multiset.mem_cons_of_mem ht)),
      Pt_cast (hs a (Multiset.mem_cons_self a s)), Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons]
    ring

private lemma natAbs_multiset_prod_factorization (s : Multiset ℚ) (f : ℚ → ℤ)
    (hf : ∀ t ∈ s, f t ≠ 0) (p : ℕ) :
    ((s.map f).prod.natAbs).factorization p =
      (s.map fun t => (f t).natAbs.factorization p).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hf a (Multiset.mem_cons_self a s)
    have hs : ∀ t ∈ s, f t ≠ 0 := fun t ht => hf t (Multiset.mem_cons_of_mem ht)
    have hprod : (s.map f).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      rw [Multiset.mem_map]
      rintro ⟨t, ht, h0⟩
      exact hs t ht h0
    rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hprod),
      Finsupp.add_apply, ih hs, Multiset.map_cons, Multiset.sum_cons]

private lemma natAbs_prod_range_factorization (x : ℕ → ℤ) (n p : ℕ)
    (hx : ∀ k < n, x k ≠ 0) :
    (∏ k ∈ range n, x k).natAbs.factorization p =
      ∑ k ∈ range n, (x k).natAbs.factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ k ∈ range n, x k ≠ 0 :=
      prod_ne_zero_iff.mpr fun k hk => hx k (by rw [mem_range] at hk; omega)
    rw [prod_range_succ, sum_range_succ, Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hprod)
        (Int.natAbs_ne_zero.mpr (hx n (by omega))),
      Finsupp.add_apply, ih (fun k hk => hx k (by omega))]

private lemma natAbs_prod_range (x : ℕ → ℤ) (n : ℕ) :
    (∏ k ∈ range n, x k).natAbs = ∏ k ∈ range n, (x k).natAbs := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, prod_range_succ, Int.natAbs_mul, ih]

/-- Legendre-type counting: the `p`-adic valuation of `∏_{k < n} (T + d k)` is the
number of pairs `(ℓ, k)` with `1 ≤ ℓ < L`, `k < n` and `p ^ ℓ ∣ T + d k`. -/
private lemma factorization_eq_sum_count (T : ℤ) (d n L p : ℕ) (hp : p.Prime)
    (hne : ∀ k < n, T + d * k ≠ 0) (hlt : ∀ k < n, (T + d * k).natAbs < p ^ L) :
    (∏ k ∈ range n, (T + d * k)).natAbs.factorization p =
      ∑ ℓ ∈ Ico 1 L, #{k ∈ range n | p ^ ℓ ∣ (T + d * ((k : ℕ) : ℤ)).natAbs} := by
  rw [natAbs_prod_range_factorization _ n p hne]
  have h1 : ∀ k ∈ range n, (T + d * k).natAbs.factorization p =
      ∑ ℓ ∈ Ico 1 L, if p ^ ℓ ∣ (T + d * k).natAbs then 1 else 0 := by
    intro k hk
    rw [mem_range] at hk
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (Int.natAbs_pos.mpr (hne k hk)) (hlt k hk),
      card_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [card_filter]

/-- The residue count: if `T = P G - d z` with `0 ≤ z < P` and `P` coprime to `d`, then
`P ∣ T + d k` exactly for `k ≡ z mod P`. -/
private lemma count_dvd_eq (T : ℤ) (d P n : ℕ) (hP : 0 < P) (hcop : Nat.Coprime P d)
    (G z : ℤ) (hT : T = P * G - d * z) (hz0 : 0 ≤ z) (hzP : z < P) :
    #{k ∈ range n | P ∣ (T + d * ((k : ℕ) : ℤ)).natAbs} =
      n / P + if z.toNat < n % P then 1 else 0 := by
  have hc : IsCoprime (P : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have key : ∀ k : ℕ, P ∣ (T + d * k).natAbs ↔ k ≡ z.toNat [MOD P] := by
    intro k
    rw [← Int.natCast_dvd, Nat.modEq_iff_dvd, Int.toNat_of_nonneg hz0,
      show T + d * k = P * G + d * (k - z) by rw [hT]; ring]
    constructor
    · intro h
      have h2 : (P : ℤ) ∣ d * (k - z) := (dvd_add_right (dvd_mul_right _ _)).mp h
      exact dvd_sub_comm.mp (hc.dvd_of_dvd_mul_left h2)
    · intro h
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_sub_comm.mp h) _)
  rw [filter_congr (fun k _ => key k), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card n hP, Nat.mod_eq_of_lt (by omega : z.toNat < P)]

/-- Integer data attached to a parameter: `d ⟨a t⟩ = G` and `d t = P G - d z`, where
`z = P ⟨a t⟩ - t`. -/
private lemma core {d a P : ℕ} (c : ℤ) (hc : (a : ℤ) * P - 1 = d * c) {t : ℚ} {T : ℤ}
    (hT : (T : ℚ) = d * t) :
    ∃ G z : ℤ, (d : ℝ) * modFract ((a : ℝ) * (t : ℝ)) = G ∧ T = P * G - d * z := by
  obtain ⟨w, hw⟩ := exists_int_eq_sub_modFract ((a : ℝ) * (t : ℝ))
  refine ⟨a * T - d * w, c * T - P * w, ?_, ?_⟩
  · have hT' : (T : ℝ) = d * t := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hT
      push_cast at this
      exact this
    push_cast
    rw [hT']
    linear_combination (-(d : ℝ)) * hw
  · linear_combination (-T) * hc

private lemma G_bounds {d : ℕ} (hd : 0 < d) {x : ℝ} {G : ℤ} (hG : (d : ℝ) * modFract x = G) :
    1 ≤ G ∧ G ≤ d := by
  obtain ⟨h1, h2⟩ := modFract_mem_Ioc x
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · have : (0 : ℝ) < G := by rw [← hG]; positivity
    have : (0 : ℤ) < G := by exact_mod_cast this
    omega
  · have : (G : ℝ) ≤ d := by rw [← hG]; nlinarith
    exact_mod_cast this

private lemma christolLE_trans {x y z : ℝ} (h1 : ChristolLE x y) (h2 : ChristolLE y z) :
    ChristolLE x z := by
  unfold ChristolLE at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (by rw [← h2]; exact h1)
  · exact Or.inl (by rw [h1]; exact h2)
  · exact Or.inr ⟨h1.trans h2, h2'.trans h1'⟩

private lemma christolLE_iff {d : ℕ} (hd : 0 < d) {a : ℕ} (ha : 0 < a) {t u : ℚ}
    {Tt Tu Gt Gu : ℤ} (hTt : (Tt : ℚ) = d * t) (hTu : (Tu : ℚ) = d * u)
    (hGt : (d : ℝ) * modFract ((a : ℝ) * (t : ℝ)) = Gt)
    (hGu : (d : ℝ) * modFract ((a : ℝ) * (u : ℝ)) = Gu) :
    ChristolLE ((a : ℝ) * t) ((a : ℝ) * u) ↔ Gt < Gu ∨ (Gt = Gu ∧ Tu ≤ Tt) := by
  unfold ChristolLE
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e1 : modFract ((a : ℝ) * t) = (Gt : ℝ) / d := by
    rw [← hGt]; field_simp
  have e2 : modFract ((a : ℝ) * u) = (Gu : ℝ) / d := by
    rw [← hGu]; field_simp
  have hTt' : (Tt : ℝ) = d * t := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hTt
    push_cast at this
    exact this
  have hTu' : (Tu : ℝ) = d * u := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hTu
    push_cast at this
    exact this
  have h3 : ((a : ℝ) * u ≤ (a : ℝ) * t) ↔ Tu ≤ Tt := by
    rw [← @Int.cast_le ℝ, hTt', hTu']
    constructor
    · intro h
      have : (u : ℝ) ≤ t := le_of_mul_le_mul_left h ha'
      nlinarith
    · intro h
      have : (u : ℝ) ≤ t := le_of_mul_le_mul_left h hd'
      nlinarith
  rw [e1, e2, h3, div_lt_div_iff_of_pos_right hd', div_left_inj₀ hd'.ne', Int.cast_lt,
    Int.cast_inj]

private lemma lex_iff {P Gt Gu Tt Tu : ℤ} (hP : |Tt| + |Tu| < P) :
    P * Gt - Tt ≤ P * Gu - Tu ↔ Gt < Gu ∨ (Gt = Gu ∧ Tu ≤ Tt) := by
  have h1 := le_abs_self Tt
  have h2 := neg_abs_le Tt
  have h3 := le_abs_self Tu
  have h4 := neg_abs_le Tu
  have hP0 : 0 < P := by
    have := abs_nonneg Tt
    have := abs_nonneg Tu
    linarith
  constructor
  · intro h
    rcases lt_trichotomy Gt Gu with hlt | heq | hgt
    · exact Or.inl hlt
    · subst heq
      exact Or.inr ⟨rfl, by linarith⟩
    · exfalso
      have h5 : 1 ≤ Gt - Gu := by omega
      have h6 := mul_le_mul_of_nonneg_left h5 hP0.le
      rw [mul_sub, mul_one] at h6
      linarith
  · rintro (hlt | ⟨heq, hle⟩)
    · have h5 : 1 ≤ Gu - Gt := by omega
      have h6 := mul_le_mul_of_nonneg_left h5 hP0.le
      rw [mul_sub, mul_one] at h6
      linarith
    · subst heq
      linarith

/-- For a modulus `P` coprime to `d` and above the size bound, every parameter has a
residue `R t < P` that controls divisibility counts and reproduces Christol's order. -/
private lemma residues {Γ : Multiset ℚ} {d P a : ℕ} (hd : 0 < d)
    (hden : ∀ t ∈ Γ, t.den ∣ d) (hadm : ∀ t ∈ Γ, ∀ k : ℕ, t ≠ -(k : ℚ))
    (hP : ∀ t ∈ Γ, ∀ u ∈ Γ, (zT d t).natAbs + (zT d u).natAbs < P)
    (hcop : Nat.Coprime P d) (ha : 0 < a) (haP : (d : ℤ) ∣ a * P - 1) :
    ∃ R : ℚ → ℕ, (∀ t ∈ Γ, R t < P) ∧
      (∀ t ∈ Γ, ∀ n, #{k ∈ range n | P ∣ (zT d t + d * ((k : ℕ) : ℤ)).natAbs} =
        n / P + if R t < n % P then 1 else 0) ∧
      (∀ t ∈ Γ, ∀ u ∈ Γ, R t ≤ R u ↔ ChristolLE ((a : ℝ) * t) ((a : ℝ) * u)) := by
  obtain ⟨c, hc⟩ := haP
  have hcore : ∀ t ∈ Γ, ∃ G z : ℤ, (d : ℝ) * modFract ((a : ℝ) * (t : ℝ)) = G ∧
      zT d t = P * G - d * z := fun t ht => core c hc (zT_cast (hden t ht))
  choose! G z hG hT using hcore
  have habs : ∀ t ∈ Γ, ∀ u ∈ Γ, |zT d t| + |zT d u| < P := by
    intro t ht u hu
    have := hP t ht u hu
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast this
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hz : ∀ t ∈ Γ, 0 ≤ z t ∧ z t < P := by
    intro t ht
    obtain ⟨g1, g2⟩ := G_bounds hd (hG t ht)
    have hTt := hT t ht
    have hab := habs t ht t ht
    have hb1 := le_abs_self (zT d t)
    have hb2 := neg_abs_le (zT d t)
    have hb3 := abs_nonneg (zT d t)
    have hPG : (P : ℤ) * 1 ≤ P * G t := mul_le_mul_of_nonneg_left g1 (by positivity)
    rcases lt_or_eq_of_le g2 with hlt | heq
    · have hPG2 : (P : ℤ) * G t ≤ P * (d - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      constructor
      · by_contra hneg
        have : (d : ℤ) * z t ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hdz.le
        linarith
      · by_contra hge
        have : (d : ℤ) * P ≤ d * z t := mul_le_mul_of_nonneg_left (by omega) hdz.le
        linarith
    · -- `G = d`: then `t = P - z` is an integer, so admissibility forces `z < P`
      have hTd : zT d t = d * (P - z t) := by rw [hTt, heq]; ring
      have hcast := zT_cast (hden t ht)
      rw [hTd] at hcast
      push_cast at hcast
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      have htq : t = (P : ℚ) - z t := by
        have := mul_left_cancel₀ hdq hcast
        linarith
      constructor
      · by_contra hneg
        have : (d : ℤ) * z t ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hdz.le
        have hPd : (P : ℤ) * 1 ≤ P * d := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        rw [heq] at hTt
        linarith
      · by_contra hge
        apply hadm t ht (z t - P).toNat
        have : ((z t - P).toNat : ℤ) = z t - P := Int.toNat_of_nonneg (by omega)
        have hq : (((z t - P).toNat : ℕ) : ℚ) = (z t : ℚ) - P := by exact_mod_cast this
        rw [hq]
        linarith
  refine ⟨fun t => (z t).toNat, ?_, ?_, ?_⟩
  · intro t ht
    have := hz t ht
    dsimp only
    omega
  · intro t ht n
    exact count_dvd_eq (zT d t) d P n (by have := hz t ht; omega) hcop (G t) (z t) (hT t ht)
      (hz t ht).1 (hz t ht).2
  · intro t ht u hu
    dsimp only
    rw [christolLE_iff hd ha (zT_cast (hden t ht)) (zT_cast (hden u hu)) (hG t ht) (hG u hu),
      ← lex_iff (habs t ht u hu)]
    have e : ∀ v ∈ Γ, (P : ℤ) * G v - zT d v = d * z v := fun v hv => by rw [hT v hv]; ring
    rw [e t ht, e u hu, mul_le_mul_iff_of_pos_left hdz]
    have := hz t ht
    have := hz u hu
    omega

private lemma msum_ite (s : Multiset ℚ) (Q : ℚ → Prop) [DecidablePred Q] :
    (s.map fun t => if Q t then 1 else 0).sum = (s.filter Q).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : Q a
    · simp [Multiset.filter_cons_of_pos _ h, h, ih, add_comm]
    · simp [Multiset.filter_cons_of_neg _ h, h, ih]

private lemma msum_finset_sum (s : Multiset ℚ) (I : Finset ℕ) (f : ℕ → ℚ → ℕ) :
    (s.map fun t => ∑ ℓ ∈ I, f ℓ t).sum = ∑ ℓ ∈ I, (s.map (f ℓ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Finset.sum_add_distrib]

/-- The level-`ℓ` comparison: under `ξ ≥ 0` the `α`-counts dominate the `β`-counts. -/
private lemma count_ineq {α β : Multiset ℚ} {a P n : ℕ} (R : ℚ → ℕ) (cnt : ℚ → ℕ)
    (hcnt : ∀ t ∈ α + β, cnt t = n / P + if R t < n % P then 1 else 0)
    (hord : ∀ t ∈ α + β, ∀ u ∈ α + β, R t ≤ R u ↔ ChristolLE ((a : ℝ) * t) ((a : ℝ) * u))
    (hxi : ∀ x : ℝ, 0 ≤ christolXi α β a x) (hcard : β.card ≤ α.card) :
    (β.map cnt).sum ≤ (α.map cnt).sum := by
  have e : ∀ s, s ≤ α + β → (s.map cnt).sum =
      s.card * (n / P) + (s.filter fun t => R t < n % P).card := by
    intro s hs
    rw [Multiset.map_congr rfl (fun t ht => hcnt t (Multiset.mem_of_le hs ht)),
      Multiset.sum_map_add, msum_ite, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
  rw [e β (Multiset.le_add_left _ _), e α (Multiset.le_add_right _ _)]
  have hc : (β.filter fun t => R t < n % P).card ≤ (α.filter fun t => R t < n % P).card := by
    by_cases hex : ∃ t ∈ α + β, R t < n % P
    · obtain ⟨t1, ht1, hlt1⟩ := hex
      let F := ((α + β).filter fun t => R t < n % P).toFinset
      have hF : F.Nonempty :=
        ⟨t1, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ht1, hlt1⟩)⟩
      obtain ⟨t0, ht0, hmax⟩ := F.exists_max_image R hF
      rw [Multiset.mem_toFinset, Multiset.mem_filter] at ht0
      have hiff : ∀ t ∈ α + β, R t < n % P ↔ ChristolLE ((a : ℝ) * t) ((a : ℝ) * t0) := by
        intro t ht
        rw [← hord t ht t0 ht0.1]
        constructor
        · intro h
          exact hmax t (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ht, h⟩))
        · intro h
          exact lt_of_le_of_lt h ht0.2
      have h1 : (α.filter fun t => R t < n % P) =
          α.filter fun t : ℚ => ChristolLE ((a : ℝ) * t) ((a : ℝ) * t0) :=
        Multiset.filter_congr fun t ht => hiff t (Multiset.mem_add.mpr (Or.inl ht))
      have h2 : (β.filter fun t => R t < n % P) =
          β.filter fun t : ℚ => ChristolLE ((a : ℝ) * t) ((a : ℝ) * t0) :=
        Multiset.filter_congr fun t ht => hiff t (Multiset.mem_add.mpr (Or.inr ht))
      have := hxi ((a : ℝ) * t0)
      unfold christolXi at this
      rw [h1, h2]
      omega
    · push Not at hex
      have : (β.filter fun t => R t < n % P) = 0 :=
        Multiset.filter_eq_nil.mpr fun t ht =>
          not_lt.mpr (hex t (Multiset.mem_add.mpr (Or.inr ht)))
      rw [this]
      simp
  exact add_le_add (Nat.mul_le_mul_right _ hcard) hc

/-- A product of distinct positive integers bounded by `M` divides `M!`. -/
private lemma prod_dvd_factorial (S : Finset ℕ) (g : ℕ → ℕ) (M : ℕ) (hinj : Set.InjOn g S)
    (hg : ∀ k ∈ S, 1 ≤ g k ∧ g k ≤ M) : ∏ k ∈ S, g k ∣ M.factorial := by
  rw [← prod_image (f := fun x => x) (fun x hx y hy h => hinj hx hy h),
    ← Finset.prod_Ico_id_eq_factorial]
  apply prod_dvd_prod_of_subset
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
  have := hg k hk
  rw [mem_Ico]
  omega

/-- The factorial bound used for the finitely many small primes. -/
private lemma small_bound (T : ℤ) (d n p : ℕ) (hd : 0 < d) (hp : p.Prime)
    (hne : ∀ k : ℕ, T + d * k ≠ 0) :
    (∏ k ∈ range n, (T + d * k)).natAbs.factorization p ≤ n * (2 * (T.natAbs + d)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set M := T.natAbs + d * n with hM
  have hdvd : (∏ k ∈ range n, (T + d * k)).natAbs ∣ M.factorial * M.factorial := by
    rw [natAbs_prod_range, ← prod_filter_mul_prod_filter_not (range n) (fun k => 0 < T + d * k)]
    have hbd : ∀ k ∈ range n, 1 ≤ (T + d * k).natAbs ∧ (T + d * k).natAbs ≤ M := by
      intro k hk
      rw [mem_range] at hk
      have h0 := hne k
      have hdk : (d : ℤ) * k ≤ d * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have hdk0 : (0 : ℤ) ≤ d * k := by positivity
      constructor
      · omega
      · rw [hM]
        omega
    apply mul_dvd_mul
    · apply prod_dvd_factorial _ _ M
      · intro x hx y hy hxy
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy hxy
        have hdx : (d : ℤ) * x = d * y := by omega
        have := mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0) hdx
        exact_mod_cast this
      · intro k hk
        exact hbd k (mem_filter.mp hk).1
    · apply prod_dvd_factorial _ _ M
      · intro x hx y hy hxy
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy hxy
        have hdx : (d : ℤ) * x = d * y := by omega
        have := mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0) hdx
        exact_mod_cast this
      · intro k hk
        exact hbd k (mem_filter.mp hk).1
  have hne0 : (∏ k ∈ range n, (T + d * k)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (prod_ne_zero_iff.mpr fun k _ => hne k)
  have hf := (Nat.factorization_le_iff_dvd hne0
    (mul_ne_zero (Nat.factorial_ne_zero M) (Nat.factorial_ne_zero M))).mpr hdvd p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero M) (Nat.factorial_ne_zero M),
    Finsupp.add_apply] at hf
  have hleg := Nat.sub_one_mul_factorization_factorial (n := M) hp
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hfM : M.factorial.factorization p ≤ M := by
    have : 1 * M.factorial.factorization p ≤ (p - 1) * M.factorial.factorization p :=
      Nat.mul_le_mul_right _ hp1
    omega
  have hTn : T.natAbs ≤ n * T.natAbs := Nat.le_mul_of_pos_left _ hn
  calc (∏ k ∈ range n, (T + d * k)).natAbs.factorization p ≤ 2 * M := by omega
    _ ≤ n * (2 * (T.natAbs + d)) := by rw [hM]; nlinarith

/-- A modular inverse in `{1, …, d}`. -/
private lemma exists_inv_mod {d P : ℕ} (hd : 0 < d) (hcop : Nat.Coprime P d) :
    ∃ a, 1 ≤ a ∧ a ≤ d ∧ Nat.Coprime a d ∧ (d : ℤ) ∣ a * P - 1 := by
  rcases Nat.lt_or_ge 1 d with h1 | h1
  · obtain ⟨m, hmd, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    have hmod : (m * P) % d = 1 := by rw [mul_comm]; exact hm
    refine ⟨m, ?_, hmd.le, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, zero_mul, Nat.zero_mod] at hmod
        omega
      · exact h0
    · have hc : Nat.Coprime (m * P) d := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_one_left]
      exact Nat.Coprime.coprime_mul_right hc
    · have hme : m * P ≡ 1 [MOD d] := by
        rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt h1]
      have := (Nat.modEq_iff_dvd.mp hme)
      push_cast at this
      exact dvd_sub_comm.mp this
  · have : d = 1 := by omega
    subst this
    exact ⟨1, le_rfl, le_rfl, Nat.coprime_one_left _, by simp⟩

private lemma fz_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
    (x * y).natAbs.factorization p = x.natAbs.factorization p + y.natAbs.factorization p := by
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx)
    (Int.natAbs_ne_zero.mpr hy), Finsupp.add_apply]

private lemma fz_pow (x : ℤ) (n p : ℕ) :
    (x ^ n).natAbs.factorization p = n * x.natAbs.factorization p := by
  rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private lemma fz_eq_zero {x : ℤ} {p : ℕ} (hx : x ≠ 0) (h : x.natAbs < p) :
    x.natAbs.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hd =>
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd) (by omega)

end Helpers

/-- **Christol's criterion** (Delaygue–Rivoal–Roques, Theorem 3,
after Christol).  For multisets `α = (α_1, …, α_r)`,
`β = (β_1, …, β_s)` of rationals none of which lies in `ℤ_{≤ 0}`, let
`F_{α,β}(z) = ∑_n (α_1)_n ⋯ (α_r)_n / ((β_1)_n ⋯ (β_s)_n) z^n`, with
`(x)_n` the ascending Pochhammer symbol (no `1/n!`); call `F_{α,β}`
`N`-integral if `F_{α,β}(Cz) ∈ ℤ[[z]]` for some rational `C > 0`.
Let `d` be the lcm of the denominators of all `α_i`, `β_j`; let `⟨x⟩`
be the element of `(0, 1]` with `x - ⟨x⟩ ∈ ℤ`; order the reals by
`x ≼ y` iff `⟨x⟩ < ⟨y⟩` or (`⟨x⟩ = ⟨y⟩` and `x ≥ y`); and let
`ξ_{α,β}(a, x) = #{i : aα_i ≼ x} - #{j : aβ_j ≼ x}` (with
multiplicity).  Then `F_{α,β}` is `N`-integral if and only if
`ξ_{α,β}(a, x) ≥ 0` for every `a ∈ {1, …, d}` coprime to `d` and
every real `x`.

Source: E. Delaygue, T. Rivoal, J. Roques, *On Dwork's `p`-adic
formal congruences theorem and hypergeometric mirror maps*, Mem.
Amer. Math. Soc. **246** (2017), no. 1163, Theorem 3; G. Christol,
*Fonctions hypergéométriques bornées*, Groupe de Travail d'Analyse
Ultramétrique **14** (1986–1987), exp. 8, 1–16. -/
public theorem christol_criterion (α β : Multiset ℚ)
    (hα : AdmissibleParams α) (hβ : AdmissibleParams β) :
    NIntegral α β ↔
      ∀ a : ℕ, a ∈ Finset.Icc 1 (paramDenLcm α β) →
        Nat.Coprime a (paramDenLcm α β) →
        ∀ x : ℝ, 0 ≤ christolXi α β a x := by
  obtain ⟨d, hd_def⟩ : ∃ d, d = paramDenLcm α β := ⟨_, rfl⟩
  rw [← hd_def]
  have hd : 0 < d := hd_def ▸ paramDenLcm_pos α β
  have hden : ∀ t ∈ α + β, t.den ∣ d := fun t ht =>
    hd_def ▸ Multiset.dvd_lcm (Multiset.mem_map_of_mem Rat.den ht)
  have hadm : ∀ t ∈ α + β, ∀ k : ℕ, t ≠ -(k : ℚ) := by
    intro t ht
    rcases Multiset.mem_add.mp ht with h | h
    · exact hα t h
    · exact hβ t h
  have hdenα : ∀ t ∈ α, t.den ∣ d := fun t ht => hden t (Multiset.mem_add.mpr (Or.inl ht))
  have hdenβ : ∀ t ∈ β, t.den ∣ d := fun t ht => hden t (Multiset.mem_add.mpr (Or.inr ht))
  obtain ⟨S, hS_def⟩ : ∃ S, S = ((α + β).map fun t => (zT d t).natAbs).sum := ⟨_, rfl⟩
  have hS : ∀ t ∈ α + β, (zT d t).natAbs ≤ S := fun t ht =>
    hS_def ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun t => (zT d t).natAbs) ht)
  have hAne : ∀ n, (α.map fun t => Pt d t n).prod ≠ 0 := by
    intro n
    apply Multiset.prod_ne_zero
    rw [Multiset.mem_map]
    rintro ⟨t, ht, h0⟩
    exact Pt_ne_zero hd (hdenα t ht) (hα t ht) n h0
  have hBne : ∀ n, (β.map fun t => Pt d t n).prod ≠ 0 := by
    intro n
    apply Multiset.prod_ne_zero
    rw [Multiset.mem_map]
    rintro ⟨t, ht, h0⟩
    exact Pt_ne_zero hd (hdenβ t ht) (hβ t ht) n h0
  have hcoeff : ∀ n, pochhammerCoeff α β n * (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) *
      (d : ℚ) ^ (α.card * n) =
      (((α.map fun t => Pt d t n).prod : ℤ) : ℚ) * (d : ℚ) ^ (β.card * n) := by
    intro n
    rw [prod_Pt_cast α hdenα, prod_Pt_cast β hdenβ, pochhammerCoeff]
    have hne : (β.map fun t => (ascPochhammer ℚ n).eval t).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      rw [Multiset.mem_map]
      rintro ⟨t, ht, h0⟩
      exact ascPochhammer_eval_ne_zero_of_ne_neg_natCast (hβ t ht) n h0
    field_simp
  constructor
  · ----------------------------------------------------------------------------------
    -- `N`-integrality forces `ξ ≥ 0`
    rintro ⟨C, hC, hgood⟩ a ha hcop x
    by_contra hneg
    push Not at hneg
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    obtain ⟨a', -, -, hcop', hdvd'⟩ := exists_inv_mod hd hcop
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨p, hpN, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      ((ZMod.isUnit_iff_coprime a' d).mpr hcop') (2 * S + d + C.num.natAbs + C.den)
    have hpd : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd hd h; omega
    have hpcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd
    have hdvd : (d : ℤ) ∣ a * p - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd'
      push_cast at h1 ⊢
      rw [hpmod]
      linear_combination h1
    have hPb : ∀ t ∈ α + β, ∀ u ∈ α + β, (zT d t).natAbs + (zT d u).natAbs < p := by
      intro t ht u hu
      have := hS t ht
      have := hS u hu
      omega
    obtain ⟨R, hRlt, hRcnt, hRord⟩ := residues hd hden hadm hPb hpcop ha1 hdvd
    -- a parameter of `β` lies in the down-set `{t : a t ≼ x}`
    have hβex : ∃ t ∈ β, ChristolLE ((a : ℝ) * t) x := by
      by_contra hno
      push Not at hno
      have h0 : (β.filter fun t : ℚ => ChristolLE ((a : ℝ) * t) x) = 0 :=
        Multiset.filter_eq_nil.mpr hno
      unfold christolXi at hneg
      rw [h0, Multiset.card_zero, Nat.cast_zero, sub_zero] at hneg
      omega
    obtain ⟨t1, ht1, hlt1⟩ := hβex
    let F := ((α + β).filter fun t : ℚ => ChristolLE ((a : ℝ) * t) x).toFinset
    have hF : F.Nonempty := ⟨t1, Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (Or.inr ht1), hlt1⟩)⟩
    obtain ⟨t0, ht0, hmax⟩ := F.exists_max_image R hF
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at ht0
    obtain ⟨n, hn⟩ : ∃ n, n = R t0 + 1 := ⟨_, rfl⟩
    have hnp : n ≤ p := by have := hRlt t0 ht0.1; omega
    have hkey : ∀ t ∈ α + β, (Pt d t n).natAbs.factorization p =
        if ChristolLE ((a : ℝ) * t) x then 1 else 0 := by
      intro t ht
      have hbd : ∀ k < n, (zT d t + d * k).natAbs < p ^ 2 := by
        intro k hk
        have h1 := hS t ht
        have h2 : (zT d t + d * k).natAbs ≤ (zT d t).natAbs + d * k := by
          have := Int.natAbs_add_le (zT d t) (d * k)
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
          exact this
        have h3 : d * k ≤ d * p := Nat.mul_le_mul_left _ (by omega)
        have h4 : (2 * S + d + 1) * p ≤ p * p := Nat.mul_le_mul_right _ (by omega)
        have h5 : S ≤ S * p := Nat.le_mul_of_pos_right _ hp.pos
        nlinarith
      rw [Pt, factorization_eq_sum_count (zT d t) d n 2 p hp
        (fun k _ => zT_add_ne_zero hd (hden t ht) (hadm t ht) k) hbd]
      rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one, hRcnt t ht n]
      have hiff : R t < n ↔ ChristolLE ((a : ℝ) * t) x := by
        constructor
        · intro h
          exact christolLE_trans ((hRord t ht t0 ht0.1).mp (by omega)) ht0.2
        · intro h
          have := hmax t (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨ht, h⟩))
          omega
      rcases Nat.lt_or_ge n p with hlt | hge
      · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
        by_cases h : ChristolLE ((a : ℝ) * t) x
        · rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), ite_eq_left_iff.mpr
            (fun h' => absurd (hiff.mpr h) h')]
        · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr
            (fun h' => absurd (hiff.mp h') h)]
      · have hnp' : n = p := le_antisymm hnp hge
        have h : ChristolLE ((a : ℝ) * t) x := hiff.mp (by have := hRlt t ht; omega)
        rw [hnp', Nat.div_self hp.pos, Nat.mod_self]
        simp [h]
    have hfA : ((α.map fun t => Pt d t n).prod).natAbs.factorization p =
        (α.filter fun t : ℚ => ChristolLE ((a : ℝ) * t) x).card := by
      rw [natAbs_multiset_prod_factorization α _
          (fun t ht => Pt_ne_zero hd (hdenα t ht) (hα t ht) n) p,
        Multiset.map_congr rfl (fun t ht => hkey t (Multiset.mem_add.mpr (Or.inl ht))),
        msum_ite]
    have hfB : ((β.map fun t => Pt d t n).prod).natAbs.factorization p =
        (β.filter fun t : ℚ => ChristolLE ((a : ℝ) * t) x).card := by
      rw [natAbs_multiset_prod_factorization β _
          (fun t ht => Pt_ne_zero hd (hdenβ t ht) (hβ t ht) n) p,
        Multiset.map_congr rfl (fun t ht => hkey t (Multiset.mem_add.mpr (Or.inr ht))),
        msum_ite]
    -- clear denominators in `C ^ n * coeff = m`
    obtain ⟨m, hm⟩ := hgood n
    obtain ⟨A, hA⟩ : ∃ A, A = (α.map fun t => Pt d t n).prod := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = (β.map fun t => Pt d t n).prod := ⟨_, rfl⟩
    rw [← hA] at hfA
    rw [← hB] at hfB
    have hA0 : A ≠ 0 := hA ▸ hAne n
    have hB0 : B ≠ 0 := hB ▸ hBne n
    have hq : (m : ℚ) * B * (d : ℚ) ^ (α.card * n) * (C.den : ℚ) ^ n =
        (C.num : ℚ) ^ n * A * (d : ℚ) ^ (β.card * n) := by
      rw [← hm, hA, hB]
      calc C ^ n * pochhammerCoeff α β n * (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) *
            (d : ℚ) ^ (α.card * n) * (C.den : ℚ) ^ n
          = (C * C.den) ^ n * (pochhammerCoeff α β n *
            (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) * (d : ℚ) ^ (α.card * n)) := by ring
        _ = (C.num : ℚ) ^ n * (((α.map fun t => Pt d t n).prod : ℤ) : ℚ) *
            (d : ℚ) ^ (β.card * n) := by rw [Rat.mul_den_eq_num, hcoeff n]; ring
    have hz : m * B * (d : ℤ) ^ (α.card * n) * (C.den : ℤ) ^ n =
        C.num ^ n * A * (d : ℤ) ^ (β.card * n) := by exact_mod_cast hq
    have hnum0 : C.num ≠ 0 := (Rat.num_pos.mpr hC).ne'
    have hden0 : (C.den : ℤ) ≠ 0 := by exact_mod_cast C.den_pos.ne'
    have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_mul, zero_mul] at hz
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnum0) hA0) (pow_ne_zero _ hd0) hz.symm
    have hfz := congrArg (fun z : ℤ => z.natAbs.factorization p) hz
    rw [fz_mul (mul_ne_zero (mul_ne_zero hm0 hB0) (pow_ne_zero _ hd0)) (pow_ne_zero _ hden0),
      fz_mul (mul_ne_zero hm0 hB0) (pow_ne_zero _ hd0), fz_mul hm0 hB0, fz_pow, fz_pow,
      fz_mul (mul_ne_zero (pow_ne_zero _ hnum0) hA0) (pow_ne_zero _ hd0),
      fz_mul (pow_ne_zero _ hnum0) hA0, fz_pow, fz_pow,
      fz_eq_zero hd0 (by rw [Int.natAbs_natCast]; omega),
      fz_eq_zero hden0 (by rw [Int.natAbs_natCast]; omega),
      fz_eq_zero hnum0 (by omega), hfA, hfB] at hfz
    unfold christolXi at hneg
    omega
  · ----------------------------------------------------------------------------------
    -- `ξ ≥ 0` gives `N`-integrality
    intro H
    -- the count at `x` very negative gives `#β ≤ #α`
    have hcard : β.card ≤ α.card := by
      have h1 := H 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩) (Nat.coprime_one_left _)
        (((-((S : ℤ) + 1) : ℤ) : ℝ))
      have hall : ∀ t ∈ α + β, ChristolLE ((1 : ℕ) * (t : ℝ)) (((-((S : ℤ) + 1) : ℤ) : ℝ)) := by
        intro t ht
        have hx1 : modFract (((-((S : ℤ) + 1) : ℤ) : ℝ)) = 1 := modFract_eq_one_iff.mpr ⟨_, rfl⟩
        unfold ChristolLE
        rw [hx1]
        rcases lt_or_eq_of_le (modFract_mem_Ioc ((1 : ℕ) * (t : ℝ))).2 with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, ?_⟩
          have hT := zT_cast (hden t ht)
          have hTS := hS t ht
          have hTS' : -(S : ℤ) ≤ zT d t := by omega
          have hTS'' : -(S : ℚ) ≤ d * t := by
            rw [← hT]
            exact_mod_cast hTS'
          have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
          have ht' : -(S : ℚ) ≤ t := by
            rcases le_or_gt 0 t with h0 | h0
            · have : (0 : ℚ) ≤ S := by positivity
              linarith
            · nlinarith
          have ht'' : -((S : ℝ)) ≤ (t : ℝ) := by exact_mod_cast ht'
          push_cast
          linarith
      have hfα : (α.filter fun t : ℚ => ChristolLE ((1 : ℕ) * (t : ℝ))
          (((-((S : ℤ) + 1) : ℤ) : ℝ))) = α :=
        Multiset.filter_eq_self.mpr fun t ht => hall t (Multiset.mem_add.mpr (Or.inl ht))
      have hfβ : (β.filter fun t : ℚ => ChristolLE ((1 : ℕ) * (t : ℝ))
          (((-((S : ℤ) + 1) : ℤ) : ℝ))) = β :=
        Multiset.filter_eq_self.mpr fun t ht => hall t (Multiset.mem_add.mpr (Or.inr ht))
      unfold christolXi at h1
      rw [hfα, hfβ] at h1
      omega
    obtain ⟨P0, hP0⟩ : ∃ P0, P0 = 2 * S + d := ⟨_, rfl⟩
    -- large primes: the `α`-valuation dominates the `β`-valuation
    have hlarge : ∀ p : ℕ, p.Prime → P0 < p → ∀ n,
        ((β.map fun t => Pt d t n).prod).natAbs.factorization p ≤
          ((α.map fun t => Pt d t n).prod).natAbs.factorization p := by
      intro p hp hpP n
      have hpd : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd hd h; omega
      have hpcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd
      obtain ⟨L, hL⟩ : ∃ L, L = S + d * n + 1 := ⟨_, rfl⟩
      have hbound : ∀ t ∈ α + β, ∀ k < n, (zT d t + d * k).natAbs < p ^ L := by
        intro t ht k hk
        have h1 := hS t ht
        have h2 : (zT d t + d * k).natAbs ≤ (zT d t).natAbs + d * k := by
          have := Int.natAbs_add_le (zT d t) (d * k)
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
          exact this
        have h3 : d * k ≤ d * n := Nat.mul_le_mul_left _ hk.le
        have h4 : L < 2 ^ L := Nat.lt_two_pow_self
        have h5 : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp.two_le L
        omega
      have hf : ∀ t ∈ α + β, (Pt d t n).natAbs.factorization p =
          ∑ ℓ ∈ Finset.Ico 1 L, ((Finset.range n).filter
            fun k => p ^ ℓ ∣ (zT d t + d * ((k : ℕ) : ℤ)).natAbs).card :=
        fun t ht => factorization_eq_sum_count (zT d t) d n L p hp
          (fun k _ => zT_add_ne_zero hd (hden t ht) (hadm t ht) k) (hbound t ht)
      rw [natAbs_multiset_prod_factorization β _
          (fun t ht => Pt_ne_zero hd (hdenβ t ht) (hβ t ht) n) p,
        natAbs_multiset_prod_factorization α _
          (fun t ht => Pt_ne_zero hd (hdenα t ht) (hα t ht) n) p,
        Multiset.map_congr rfl (fun t ht => hf t (Multiset.mem_add.mpr (Or.inr ht))),
        Multiset.map_congr rfl (fun t ht => hf t (Multiset.mem_add.mpr (Or.inl ht))),
        msum_finset_sum, msum_finset_sum]
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hpℓ : p ≤ p ^ ℓ := Nat.le_self_pow (by omega) p
      obtain ⟨a, ha1, had, hacop, hadvd⟩ := exists_inv_mod hd (hpcop.pow_left ℓ)
      have hPb : ∀ t ∈ α + β, ∀ u ∈ α + β, (zT d t).natAbs + (zT d u).natAbs < p ^ ℓ := by
        intro t ht u hu
        have := hS t ht
        have := hS u hu
        omega
      obtain ⟨R, -, hRcnt, hRord⟩ := residues hd hden hadm hPb (hpcop.pow_left ℓ) ha1 hadvd
      exact count_ineq R _ (fun t ht => hRcnt t ht n) hRord
        (H a (Finset.mem_Icc.mpr ⟨ha1, had⟩) hacop) hcard
    -- small primes: a linear bound on the `β`-valuation
    obtain ⟨E, hE⟩ : ∃ E, E = (β.map fun t => 2 * ((zT d t).natAbs + d)).sum := ⟨_, rfl⟩
    have hsmall : ∀ p : ℕ, p.Prime → ∀ n,
        ((β.map fun t => Pt d t n).prod).natAbs.factorization p ≤ n * E := by
      intro p hp n
      rw [natAbs_multiset_prod_factorization β _
          (fun t ht => Pt_ne_zero hd (hdenβ t ht) (hβ t ht) n) p, hE,
        ← Multiset.sum_map_mul_left]
      apply Multiset.sum_map_le_sum_map
      intro t ht
      exact small_bound (zT d t) d n p hd hp (zT_add_ne_zero hd (hdenβ t ht) (hβ t ht))
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = (P0.factorial) ^ E := ⟨_, rfl⟩
    have hK0 : K ≠ 0 := hK ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
    have hKf : ∀ p : ℕ, p.Prime → p ≤ P0 → E ≤ K.factorization p := by
      intro p hp hle
      rw [hK, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have : 1 ≤ P0.factorial.factorization p :=
        (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).mp
          (Nat.dvd_factorial hp.pos hle)
      nlinarith
    refine ⟨(K : ℚ) * (d : ℚ) ^ α.card, by positivity, fun n => ?_⟩
    have hdiv : ((β.map fun t => Pt d t n).prod) ∣
        (K : ℤ) ^ n * (α.map fun t => Pt d t n).prod := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      apply (Nat.factorization_prime_le_iff_dvd (Int.natAbs_ne_zero.mpr (hBne n))
        (mul_ne_zero (pow_ne_zero _ hK0) (Int.natAbs_ne_zero.mpr (hAne n)))).mp
      intro p hp
      rw [Nat.factorization_mul (pow_ne_zero _ hK0) (Int.natAbs_ne_zero.mpr (hAne n)),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rcases le_or_gt p P0 with hle | hgt
      · have h1 := hsmall p hp n
        have h2 := Nat.mul_le_mul_left n (hKf p hp hle)
        omega
      · have := hlarge p hp hgt n
        omega
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨m * (d : ℤ) ^ (β.card * n), ?_⟩
    have hB0' : (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hBne n
    have hd0 : (d : ℚ) ^ (α.card * n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
    have hmq : ((K : ℚ)) ^ n * (((α.map fun t => Pt d t n).prod : ℤ) : ℚ) =
        (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) * m := by exact_mod_cast hm
    apply mul_right_cancel₀ (mul_ne_zero hB0' hd0)
    calc ((K : ℚ) * (d : ℚ) ^ α.card) ^ n * pochhammerCoeff α β n *
          ((((β.map fun t => Pt d t n).prod : ℤ) : ℚ) * (d : ℚ) ^ (α.card * n))
        = (K : ℚ) ^ n * (d : ℚ) ^ (α.card * n) * (pochhammerCoeff α β n *
          (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) * (d : ℚ) ^ (α.card * n)) := by
          rw [mul_pow, ← pow_mul, mul_comm α.card n]; ring
      _ = (K : ℚ) ^ n * (d : ℚ) ^ (α.card * n) *
          ((((α.map fun t => Pt d t n).prod : ℤ) : ℚ) * (d : ℚ) ^ (β.card * n)) := by
          rw [hcoeff n]
      _ = (((m * (d : ℤ) ^ (β.card * n) : ℤ)) : ℚ) *
          ((((β.map fun t => Pt d t n).prod : ℤ) : ℚ) * (d : ℚ) ^ (α.card * n)) := by
          have : (K : ℚ) ^ n * (((α.map fun t => Pt d t n).prod : ℤ) : ℚ) *
              (d : ℚ) ^ (α.card * n) * (d : ℚ) ^ (β.card * n) =
              (((β.map fun t => Pt d t n).prod : ℤ) : ℚ) * m *
              (d : ℚ) ^ (α.card * n) * (d : ℚ) ^ (β.card * n) := by rw [hmq]
          rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          linear_combination this

end MathlibExt.Analysis.SpecialFunctions.ChristolHypergeometricIntegralityWanted
