/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.SplitPrimeClassNumberBound
public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# Square roots of a fundamental discriminant modulo `4n`

For a fundamental discriminant `D` and `n ≥ 1`, the number of `β` modulo `2n` with
`β² ≡ D (mod 4n)` is `ν_D(n)`, where `ν_D = |μ| ⋆ χ_D` (`MetaMathlibExt.AbsMoebiusKronecker.nu`).

Writing `β = 2c + ε` with `ε ≡ D (mod 2)` turns the count into the number of roots modulo `n` of
`c² + εc + (ε - D)/4`, a polynomial of discriminant `D`. That count is multiplicative by the
Chinese remainder theorem. At a prime power `p^k` with `k ≥ 1` there are two roots if
`χ_D(p) = 1` (a root `c` and `-c - ε`; a root exists by Hensel's lemma), none if `χ_D(p) = -1`,
and, if `p ∣ D`, one root for `k = 1` and none for `k ≥ 2`.

## Main results

* `MetaMathlibExt.card_filter_sq_sub_dvd_eq_nu`.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset AbsMoebiusKronecker

namespace SquareRootCount

-- Throughout, `D` is an integer with `D ≡ 0` or `1 (mod 4)` (the hypothesis `h4` of the lemmas
-- below, satisfied by every discriminant), and `p` denotes a prime. The definitions accept any
-- `D`, but the discriminant identity, the change of variables and the root counts need `h4`.

-- The shift `ε = D mod 2` and the constant `κ = (ε - D)/4`.
private def eps (D : ℤ) : ℤ := D % 2
private def kap (D : ℤ) : ℤ := (D % 2 - D) / 4

-- The polynomial `c² + εc + κ`, of discriminant `D` when `D ≡ 0, 1 (mod 4)`, over `ℤ` and over a
-- ring.
private def gZ (D c : ℤ) : ℤ := c ^ 2 + eps D * c + kap D
private def g {R : Type*} [CommRing R] (D : ℤ) (x : R) : R := x ^ 2 + (eps D : R) * x + (kap D : R)

variable {D : ℤ}

-- `(2c + ε)² - D = 4 g(c)`.
private lemma sq_sub_eq (h4 : D % 4 = 0 ∨ D % 4 = 1) (c : ℤ) :
    (2 * c + eps D) ^ 2 - D = 4 * gZ D c := by
  have hk : 4 * kap D = eps D - D := by unfold kap eps; omega
  have hs : eps D ^ 2 = eps D := by
    unfold eps; rcases Int.emod_two_eq_zero_or_one D with h | h <;> rw [h] <;> norm_num
  simp only [gZ]
  linear_combination hs - hk

-- A root of `β² ≡ D (mod 4)` has the parity of `D`.
private lemma eq_two_mul_add_eps {b : ℤ} (hb : 4 ∣ b ^ 2 - D) : b = 2 * (b / 2) + eps D := by
  have h2 : Even (b ^ 2 - D) := even_iff_two_dvd.2 (dvd_trans ⟨2, by norm_num⟩ hb)
  rw [Int.even_sub, Int.even_pow' two_ne_zero, Int.even_iff, Int.even_iff] at h2
  unfold eps
  rcases Int.emod_two_eq_zero_or_one b with h | h <;> omega

private lemma g_eq_zero_iff {q : ℕ} (X : ℤ) : g D (X : ZMod q) = 0 ↔ (q : ℤ) ∣ gZ D X := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [g, gZ]

-- The count of `β` modulo `2n` is the number of roots of `g` modulo `n`.
private lemma card_range_eq (h4 : D % 4 = 0 ∨ D % 4 = 1) (n : ℕ) :
    ((range (2 * n)).filter fun b : ℕ => (4 * n : ℤ) ∣ (b : ℤ) ^ 2 - D).card =
      ((range n).filter fun c : ℕ => (n : ℤ) ∣ gZ D c).card := by
  have he0 : 0 ≤ eps D := by unfold eps; omega
  have he1 : eps D ≤ 1 := by unfold eps; omega
  set e := (eps D).toNat with he
  have hec : (e : ℤ) = eps D := Int.toNat_of_nonneg he0
  have he1' : e ≤ 1 := by omega
  symm
  refine card_nbij' (fun c => 2 * c + e) (fun b => b / 2) (fun c hc => ?_) (fun b hb => ?_)
    (fun c _ => by simp only; omega) (fun b hb => ?_)
  · simp only [mem_coe, mem_filter, mem_range] at hc ⊢
    refine ⟨by omega, ?_⟩
    push_cast
    rw [hec, sq_sub_eq h4]
    exact mul_dvd_mul_left 4 hc.2
  · simp only [mem_coe, mem_filter, mem_range] at hb ⊢
    refine ⟨by omega, ?_⟩
    have h := hb.2
    rw [eq_two_mul_add_eps (dvd_trans (dvd_mul_right 4 (n : ℤ)) hb.2), sq_sub_eq h4] at h
    rw [Int.natCast_div, Nat.cast_ofNat]
    exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 h
  · simp only [mem_coe, mem_filter, mem_range] at hb
    have hpar := eq_two_mul_add_eps (dvd_trans (dvd_mul_right 4 (n : ℤ)) hb.2)
    simp only
    omega

-- The number of roots of `g` modulo `n`, as a count over `ZMod n`.
private lemma card_range_eq_card_zmod (n : ℕ) [NeZero n] :
    ((range n).filter fun c : ℕ => (n : ℤ) ∣ gZ D c).card =
      (univ.filter fun x : ZMod n => g D x = 0).card := by
  refine card_nbij' (fun c => (c : ZMod n)) (fun x => x.val) (fun c hc => ?_) (fun x hx => ?_)
    (fun c hc => ?_) (fun x _ => ZMod.natCast_zmod_val x)
  · simp only [mem_coe, mem_filter, mem_range, mem_univ, true_and] at hc ⊢
    rw [show ((c : ℕ) : ZMod n) = ((c : ℤ) : ZMod n) by push_cast; rfl, g_eq_zero_iff]
    exact hc.2
  · simp only [mem_coe, mem_filter, mem_range, mem_univ, true_and] at hx ⊢
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← g_eq_zero_iff]
    push_cast
    rwa [ZMod.natCast_zmod_val]
  · simp only [mem_coe, mem_filter, mem_range] at hc
    exact ZMod.val_cast_of_lt hc.1

-- The root count over `ZMod` is multiplicative.
private lemma card_zmod_mul {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    (univ.filter fun x : ZMod (m * n) => g D x = 0).card =
      (univ.filter fun x : ZMod m => g D x = 0).card *
        (univ.filter fun x : ZMod n => g D x = 0).card := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e := ZMod.chineseRemainder hmn
  have hge : ∀ x : ZMod (m * n), e (g D x) = g D (e x) := fun x => by simp [g]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Fintype.card_prod]
  refine Fintype.card_congr ((e.toEquiv.subtypeEquiv
    (q := fun y : ZMod m × ZMod n => g D y = 0) fun x => ?_).trans
    ((Equiv.subtypeEquivRight
      (q := fun y : ZMod m × ZMod n => g D y.1 = 0 ∧ g D y.2 = 0) fun y => ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => g D x = 0)
        (q := fun x : ZMod n => g D x = 0))))
  · change g D x = 0 ↔ g D (e x) = 0
    rw [← hge, map_eq_zero_iff e e.injective]
  · rw [Prod.ext_iff]
    simp [g]

-- `p^k ∣ uv` with `p` not dividing both gives `p^k ∣ u` or `p^k ∣ v`.
private lemma pow_dvd_or_pow_dvd {p : ℕ} (hp : p.Prime) {k : ℕ} {u v : ℤ}
    (h : (p : ℤ) ^ k ∣ u * v) (hn : ¬((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v)) :
    (p : ℤ) ^ k ∣ u ∨ (p : ℤ) ^ k ∣ v := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  by_cases hu : (p : ℤ) ∣ u
  · exact Or.inl
      (((hp'.coprime_iff_not_dvd).2 fun hv => hn ⟨hu, hv⟩).pow_left.dvd_of_dvd_mul_right h)
  · exact Or.inr (((hp'.coprime_iff_not_dvd).2 hu).pow_left.dvd_of_dvd_mul_left h)

-- For `p ∤ D` and `k ≥ 1`, a root `x` modulo `p^k` gives exactly two roots, `x` and `-x - ε`.
private lemma card_eq_two_of_not_dvd (h4 : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ} (hp : p.Prime)
    (hpD : ¬(p : ℤ) ∣ D) {k : ℕ} (hk : 1 ≤ k) {X : ℤ} (hX : (p : ℤ) ^ k ∣ gZ D X) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (univ.filter fun x : ZMod (p ^ k) => g D x = 0).card = 2 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
  -- `p` does not divide `2Y + ε` for a root `Y`
  have hnd : ∀ Y : ℤ, (p : ℤ) ^ k ∣ gZ D Y → ¬(p : ℤ) ∣ 2 * Y + eps D := fun Y hY h => by
    have h2 := dvd_pow h two_ne_zero
    rw [show (2 * Y + eps D) ^ 2 = D + 4 * gZ D Y by linear_combination sq_sub_eq h4 Y] at h2
    exact hpD ((dvd_add_left (dvd_mul_of_dvd_right (hpk.trans hY) 4)).1 h2)
  rw [card_eq_two]
  refine ⟨(X : ZMod (p ^ k)), ((-X - eps D : ℤ) : ZMod (p ^ k)), fun h => ?_, ?_⟩
  · rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow] at h
    exact hnd X hX (hpk.trans (by convert dvd_neg.2 h using 1; ring))
  ext y
  obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, g_eq_zero_iff]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]
  constructor
  · intro hY
    have hprod : (p : ℤ) ^ k ∣ (Y - X) * (Y + X + eps D) := by
      convert dvd_sub hY hX using 1; simp only [gZ]; ring
    rcases pow_dvd_or_pow_dvd hp hprod fun ⟨h1, h2⟩ => hnd Y hY (by
        convert dvd_add h1 h2 using 1; ring) with h | h
    · left; convert dvd_neg.2 h using 1; ring
    · right; convert dvd_neg.2 h using 1; ring
  · rintro (h | h)
    · convert dvd_sub hX (dvd_mul_of_dvd_left h (X + Y + eps D)) using 1; simp only [gZ]; ring
    · convert dvd_sub hX (dvd_mul_of_dvd_left h (Y - X)) using 1; simp only [gZ]; ring

-- A fundamental discriminant is `0` or `1` modulo `4`.
private lemma emod_four (hD : IsFundamentalDiscriminant D) : D % 4 = 0 ∨ D % 4 = 1 := by
  rcases hD with ⟨_, h⟩ | ⟨m, rfl, _, _⟩ <;> omega

-- An odd prime does not divide `2`.
private lemma not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬(p : ℤ) ∣ 2 := fun h =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h))

-- An odd prime square does not divide a fundamental discriminant.
private lemma not_sq_dvd (hD : IsFundamentalDiscriminant D) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬(p : ℤ) ^ 2 ∣ D := by
  intro h
  have hu : ∀ {m : ℤ}, Squarefree m → (p : ℤ) ^ 2 ∣ m → False := fun hm hdvd =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (hm _ (by rwa [← sq]))
  rcases hD with ⟨hsq, _⟩ | ⟨m, rfl, hm, _⟩
  · exact hu hsq h
  · refine hu hm (IsCoprime.dvd_of_dvd_mul_left ?_ h)
    refine IsCoprime.pow_left ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.2 fun h4 =>
      not_dvd_two hp hp2 ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
        (show (p : ℤ) ∣ 2 ^ 2 by norm_num; exact h4)))

-- An even fundamental discriminant is `4m` with `m ≡ 2, 3 (mod 4)`, and then `g(X) = X² - m`.
private lemma exists_of_two_dvd (hD : IsFundamentalDiscriminant D) (h2 : ((2 : ℕ) : ℤ) ∣ D) :
    ∃ m, D = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ ∀ X, gZ D X = X ^ 2 - m := by
  rcases hD with ⟨_, h⟩ | ⟨m, rfl, -, hm⟩
  · push_cast at h2; omega
  · refine ⟨m, rfl, hm, fun X => ?_⟩
    simp only [gZ, eps, kap]
    rw [show 4 * m % 2 = 0 by omega, show (0 - 4 * m) / 4 = -m by omega]
    ring

-- At an odd prime, the Kronecker symbol is the Legendre symbol.
private lemma kroneckerSym_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    kroneckerSym D p = legendreSym p D := by
  rw [kroneckerSym_prime D p Fact.out]
  simp [kroneckerAtPrime, hp2, (Fact.out : p.Prime)]

-- The count at a prime power is `ν_D(p^k)`.
private lemma card_prime_pow (hD : IsFundamentalDiscriminant D) {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : 1 ≤ k) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ((univ.filter fun x : ZMod (p ^ k) => g D x = 0).card : ℤ) = nu D (p ^ k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := Fact.mk hp
  have h4 := emod_four hD
  have hp' := Nat.prime_iff_prime_int.mp hp
  rw [nu_prime_pow hD.ne_neg_one hp hk]
  have hempty : (∀ X : ℤ, ¬(p : ℤ) ^ k ∣ gZ D X) →
      (univ.filter fun x : ZMod (p ^ k) => g D x = 0).card = 0 := fun h => by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    rw [g_eq_zero_iff, Nat.cast_pow] at hx
    exact h X hx
  by_cases hpD : (p : ℤ) ∣ D
  · -- `χ(p) = 0`
    have hχ : kroneckerSym D p = 0 := by
      by_cases hp2 : p = 2
      · subst hp2
        have h2 : D % 2 = 0 := by push_cast at hpD; omega
        simp [kroneckerSym_two, kroneckerAtTwo, h2]
      · rw [kroneckerSym_odd hp2, legendreSym.eq_zero_iff,
          ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hpD
    rw [hχ, add_zero, mul_one]
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · obtain rfl : k = 1 := by omega
      rw [Nat.sub_self, pow_zero, Nat.cast_eq_one, card_eq_one]
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨m, rfl, hm, hg⟩ := exists_of_two_dvd hD hpD
        refine ⟨(m : ZMod (2 ^ 1)), ?_⟩
        ext y
        obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
        simp only [mem_filter, mem_univ, true_and, mem_singleton, g_eq_zero_iff,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hg]
        push_cast
        constructor
        · intro h
          rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [show (t + t) ^ 2 - m = 2 * (2 * t ^ 2) - m by ring] at h; omega
          · rw [show (2 * t + 1) ^ 2 - m = 2 * (2 * t ^ 2 + 2 * t) + 1 - m by ring] at h; omega
        · intro h
          obtain ⟨c, hc⟩ := h
          rw [show Y = m - 2 * c by omega]
          obtain ⟨t, ht⟩ := Int.even_mul_pred_self m
          exact ⟨2 * c ^ 2 - 2 * m * c + t, by linear_combination ht⟩
      · -- odd `p`: the roots are the `X` with `p ∣ 2X + ε`
        have hiff : ∀ X : ℤ, (p : ℤ) ∣ gZ D X ↔ (p : ℤ) ∣ 2 * X + eps D := fun X => by
          have h4g := sq_sub_eq h4 X
          constructor
          · intro h
            exact hp'.dvd_of_dvd_pow (n := 2) (by
              rw [show (2 * X + eps D) ^ 2 = D + 4 * gZ D X by linear_combination h4g]
              exact dvd_add hpD (dvd_mul_of_dvd_right h 4))
          · intro h
            have h1 : (p : ℤ) ∣ 4 * gZ D X := by
              rw [← h4g]; exact dvd_sub (dvd_pow h two_ne_zero) hpD
            exact (Int.Prime.dvd_mul' hp h1).resolve_left fun h2 =>
              not_dvd_two hp hp2 (hp'.dvd_of_dvd_pow (n := 2) (by norm_num; exact h2))
        have hodd : (p : ℤ) % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
        refine ⟨((((p : ℤ) - 1) / 2 * eps D : ℤ) : ZMod (p ^ 1)), ?_⟩
        ext y
        obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
        simp only [mem_filter, mem_univ, true_and, mem_singleton, g_eq_zero_iff,
          ZMod.intCast_eq_intCast_iff_dvd_sub, pow_one, hiff]
        have h2X : 2 * (((p : ℤ) - 1) / 2 * eps D) + eps D = p * eps D := by
          have : 2 * (((p : ℤ) - 1) / 2) = p - 1 := by omega
          linear_combination eps D * this
        constructor
        · intro h
          have h1 : (p : ℤ) ∣ 2 * ((((p : ℤ) - 1) / 2 * eps D) - Y) := by
            convert dvd_sub (dvd_mul_right (p : ℤ) (eps D)) h using 1
            linear_combination h2X
          exact (Int.Prime.dvd_mul' hp h1).resolve_left (not_dvd_two hp hp2)
        · intro h
          convert dvd_sub (dvd_mul_right (p : ℤ) (eps D)) (dvd_mul_of_dvd_right h 2) using 1
          linear_combination h2X
    · rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_zero, Nat.cast_eq_zero]
      refine hempty fun X hX => ?_
      have hX2 : (p : ℤ) ^ 2 ∣ gZ D X := (pow_dvd_pow _ hk2).trans hX
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨m, rfl, hm, hg⟩ := exists_of_two_dvd hD hpD
        rw [hg] at hX2
        push_cast at hX2
        rcases Int.even_or_odd X with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [show (t + t) ^ 2 - m = 4 * t ^ 2 - m by ring] at hX2; omega
        · rw [show (2 * t + 1) ^ 2 - m = 4 * (t ^ 2 + t) + 1 - m by ring] at hX2; omega
      · -- `p ∣ 2X + ε`, so `p² ∣ (2X + ε)² - 4 g(X) = D`
        have h1 : (p : ℤ) ∣ 2 * X + eps D := hp'.dvd_of_dvd_pow (n := 2) (by
          rw [show (2 * X + eps D) ^ 2 = D + 4 * gZ D X by linear_combination sq_sub_eq h4 X]
          exact dvd_add hpD (dvd_mul_of_dvd_right ((dvd_pow_self _ two_ne_zero).trans hX2) 4))
        refine not_sq_dvd hD hp hp2 ?_
        rw [show D = (2 * X + eps D) ^ 2 - 4 * gZ D X by linear_combination -(sq_sub_eq h4 X)]
        exact dvd_sub (pow_dvd_pow_of_dvd h1 2) (dvd_mul_of_dvd_right hX2 4)
  · -- `χ(p) = ±1`
    have hχ : kroneckerSym D p = 1 ∨ kroneckerSym D p = -1 := by
      by_cases hp2 : p = 2
      · subst hp2
        rw [kroneckerSym_two, kroneckerAtTwo]
        split_ifs <;> omega
      · rw [kroneckerSym_odd hp2]
        exact legendreSym.eq_one_or_neg_one p fun h =>
          hpD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    rcases hχ with hχ | hχ
    · rw [hχ, one_pow, one_mul]
      obtain ⟨b, hb⟩ := exists_four_mul_pow_dvd_sq_sub_of_kroneckerSym_eq_one h4 hp hχ k
      rw [eq_two_mul_add_eps (dvd_trans (dvd_mul_right 4 _) hb), sq_sub_eq h4] at hb
      rw [card_eq_two_of_not_dvd h4 hp hpD hk
        ((mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 hb)]
      norm_num
    · rw [hχ, add_neg_cancel, mul_zero, Nat.cast_eq_zero]
      refine hempty fun X hX => ?_
      by_cases hp2 : p = 2
      · subst hp2
        have hε : eps D = 1 := by unfold eps; omega
        rw [kroneckerSym_two, kroneckerAtTwo] at hχ
        have h8 : (8 : ℤ) ∣ (2 * X + eps D) ^ 2 - D := by
          rw [sq_sub_eq h4]
          exact mul_dvd_mul_left 4 ((dvd_pow_self _ (by omega)).trans hX)
        rw [hε] at h8
        obtain ⟨t, ht⟩ := Int.even_mul_succ_self X
        rw [show (2 * X + 1) ^ 2 - D = 4 * (X * (X + 1)) + 1 - D by ring, ht] at h8
        split_ifs at hχ
        omega
      · have h1 : (p : ℤ) ∣ (2 * X + eps D) ^ 2 - D := by
          rw [sq_sub_eq h4]; exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by omega)).trans hX) 4
        rw [kroneckerSym_odd hp2] at hχ
        have hD0 : (D : ZMod p) ≠ 0 := fun h => hpD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
        have hsq : IsSquare (D : ZMod p) := by
          refine ⟨((2 * X + eps D : ℤ) : ZMod p), ?_⟩
          have := (ZMod.intCast_eq_intCast_iff_dvd_sub D ((2 * X + eps D) ^ 2) p).2 h1
          push_cast at this ⊢
          rw [this, sq]
        rw [(legendreSym.eq_one_iff p hD0).2 hsq] at hχ
        norm_num at hχ

end SquareRootCount

open SquareRootCount in
/-- **Square roots of a fundamental discriminant modulo `4n`.** Let `D` be a fundamental
discriminant and `n ≥ 1`. Then the number of residues `β` modulo `2n` with `β² ≡ D (mod 4n)` is
`ν_D(n)`, where `ν_D = |μ| ⋆ χ_D` is the Dirichlet convolution of the absolute value of the Möbius
function with the Kronecker symbol `χ_D(n) = (D/n)` (`AbsMoebiusKronecker.nu`).

Source: the count is worked out here. -/
theorem card_filter_sq_sub_dvd_eq_nu {D : ℤ} (hD : IsFundamentalDiscriminant D) {n : ℕ}
    (hn : n ≠ 0) :
    (((Finset.range (2 * n)).filter fun b : ℕ => (4 * n : ℤ) ∣ (b : ℤ) ^ 2 - D).card : ℤ) =
      nu D n := by
  have h4 := emod_four hD
  let N : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else
    (((Finset.range (2 * n)).filter fun b : ℕ => (4 * n : ℤ) ∣ (b : ℤ) ^ 2 - D).card : ℤ),
    by simp⟩
  have hN : ∀ m [NeZero m], N m = ((univ.filter fun x : ZMod m => g D x = 0).card : ℤ) :=
    fun m _ => by
      simp only [N, ArithmeticFunction.coe_mk, NeZero.ne m, ↓reduceIte]
      rw [card_range_eq h4, card_range_eq_card_zmod]
  have hmult : N.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨?_, fun {a b} ha hb hab => ?_⟩
    · rw [hN, filter_true_of_mem fun x _ => Subsingleton.elim _ _, card_univ, ZMod.card]
      norm_num
    · have := NeZero.mk ha; have := NeZero.mk hb; have := NeZero.mk (mul_ne_zero ha hb)
      rw [hN, hN, hN, card_zmod_mul hab]
      push_cast
      rfl
  have heq := (hmult.eq_iff_eq_on_prime_powers N (nu D) (isMultiplicative_nu hD.ne_neg_one)).2
    fun p k hp => by
      have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [pow_zero, hmult.map_one, (isMultiplicative_nu hD.ne_neg_one).map_one]
      · rw [hN, card_prime_pow hD hp hk]
  have := congrArg (fun f : ArithmeticFunction ℤ => f n) heq
  simpa [N, hn] using this

end MetaMathlibExt
