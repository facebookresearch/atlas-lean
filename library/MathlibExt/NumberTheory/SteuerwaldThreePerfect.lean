/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pillai equations and Steuerwald's theorem
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

@[expose] public section

/-- The divisor sum of a power of two: `σ(2^a) = 2^{a+1} - 1`. -/
private lemma sigma_prime_pow_two (a : ℕ) :
    (ArithmeticFunction.sigma 1) (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add 1 (a + 1)
  rw [one_add_one_eq_two] at h
  omega

/-- Twice the divisor sum of a power of three: `2 * σ(3^b) = 3^{b+1} - 1`. -/
private lemma two_mul_sigma_prime_pow_three (b : ℕ) :
    2 * (ArithmeticFunction.sigma 1) (3 ^ b) = 3 ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  have h := geom_sum_mul_add 2 (b + 1)
  rw [two_add_one_eq_three] at h
  omega

/-- If `b ^ 2 % m = 1`, then even powers `b ^ (2 * u)` are `1` mod `m` and odd powers
    `b ^ (2 * u + 1)` are `b` mod `m`. -/
private lemma pow_mod_of_sq_mod_eq_one {b m : ℕ} (hb : b ^ 2 % m = 1) (u : ℕ) :
    b ^ (2 * u) % m = 1 ∧ b ^ (2 * u + 1) % m = b % m := by
  have heven : b ^ (2 * u) % m = 1 := by
    rw [pow_mul, Nat.pow_mod, hb, one_pow, Nat.one_mod_eq_one]
    rintro rfl
    omega
  refine ⟨heven, ?_⟩
  rw [pow_succ, Nat.mul_mod, heven, one_mul, Nat.mod_mod]

/-- If `n ^ 2 = p ^ k + 1` for a prime `p`, then `n - 1` and `n + 1` are powers of `p`, so
    `n - 1` divides their difference `2` and `n` is `2` or `3`. -/
private lemma eq_two_or_three_of_sq_eq_prime_pow_add_one {p n k : ℕ}
    (hp : p.Prime) (h : n ^ 2 = p ^ k + 1) : n = 2 ∨ n = 3 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by rintro rfl; simp at h)
  have hfactor : v * (v + 2) = p ^ k := by
    have e : (v + 1) ^ 2 = v * (v + 2) + 1 := by ring
    omega
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro (v + 2) hfactor)
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left v hfactor)
  have hst : s ≤ t := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by omega)
  have hdvd : v ∣ v + 2 := by
    rw [ht, hs]
    exact pow_dvd_pow p hst
  have hv := (Nat.dvd_prime Nat.prime_two).mp ((Nat.dvd_add_right (dvd_refl v)).mp hdvd)
  omega

/-- Powers `2 ^ n` with `n ≥ 2` are `0` mod `4`. -/
private lemma two_pow_mod_four {n : ℕ} (h : 2 ≤ n) : 2 ^ n % 4 = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)

/-- Powers `3 ^ n` with `n ≥ 1` are `0` mod `3`. -/
private lemma three_pow_mod_three {n : ℕ} (h : 1 ≤ n) : 3 ^ n % 3 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))

/-- Powers `3 ^ n` with `n ≥ 2` are at least `9`. -/
private lemma nine_le_three_pow {n : ℕ} (h : 2 ≤ n) : 9 ≤ 3 ^ n :=
  Nat.pow_le_pow_right (n := 3) (by norm_num) h

/-- First exponential Diophantine lemma: `2 ^ x = 3 ^ y + 1` with `x ≥ 2`
    forces `(x, y) = (2, 1)`. -/
private lemma pillaiA {x y : ℕ} (hx : 2 ≤ x) (h : 2 ^ x = 3 ^ y + 1) :
    x = 2 ∧ y = 1 := by
  have hy1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with rfl | hpos
    · simp only [pow_zero] at h
      norm_num at h
      have hle : (2 : ℕ) ^ 2 ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) hx
      norm_num at hle
      omega
    · exact hpos
  have hxeven : Even x := by
    by_contra hc
    rw [Nat.not_even_iff_odd] at hc
    obtain ⟨u, rfl⟩ := hc
    have h2 : (2 ^ (2 * u + 1)) % 3 = 2 :=
      (pow_mod_of_sq_mod_eq_one (b := 2) (m := 3) (by norm_num) u).2
    have hz : (3 ^ y) % 3 = 0 := three_pow_mod_three hy1
    have hcon := congrArg (· % 3) h
    rw [Nat.add_mod, hz] at hcon
    norm_num at hcon
    rw [h2] at hcon
    norm_num at hcon
  obtain ⟨u, rfl⟩ := hxeven
  have hu1 : 1 ≤ u := by omega
  have hueven : Even ((2 : ℕ) ^ u) := even_two.pow_of_ne_zero (by omega)
  have hsq : ((2 : ℕ) ^ u) ^ 2 = 3 ^ y + 1 := by
    rw [← h, pow_two, pow_add]
  have hu2 : (2 : ℕ) ^ u = 2 :=
    (eq_two_or_three_of_sq_eq_prime_pow_add_one Nat.prime_three hsq).resolve_right fun h3 => by
      rw [h3] at hueven
      exact absurd hueven (by decide)
  have hu_eq : u = 1 := (Nat.pow_eq_self_iff (by norm_num)).mp hu2
  have hy3 : (3 : ℕ) ^ y = 3 := by
    rw [hu2] at hsq
    omega
  exact ⟨by omega, (Nat.pow_eq_self_iff (by norm_num)).mp hy3⟩

/-- Second exponential Diophantine lemma: `3 ^ y = 2 ^ x + 1` with `y ≥ 2`
    forces `(x, y) = (3, 2)`. -/
private lemma pillaiB {x y : ℕ} (hy : 2 ≤ y) (h : 3 ^ y = 2 ^ x + 1) :
    x = 3 ∧ y = 2 := by
  have h9 : 9 ≤ 3 ^ y := nine_le_three_pow hy
  have hx3 : 3 ≤ x := by
    by_contra hc
    have hx2 : x ≤ 2 := by omega
    have hle : (2 : ℕ) ^ x ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hx2
    norm_num at hle
    omega
  have hyeven : Even y := by
    by_contra hc
    rw [Nat.not_even_iff_odd] at hc
    obtain ⟨w, rfl⟩ := hc
    have h3 : (3 ^ (2 * w + 1)) % 4 = 3 :=
      (pow_mod_of_sq_mod_eq_one (b := 3) (m := 4) (by norm_num) w).2
    have hx2 : (2 ^ x) % 4 = 0 := two_pow_mod_four (by omega)
    have hcon := congrArg (· % 4) h
    rw [Nat.add_mod, hx2] at hcon
    norm_num at hcon
    rw [h3] at hcon
    norm_num at hcon
  obtain ⟨v, rfl⟩ := hyeven
  have hv1 : 1 ≤ v := by omega
  have h3v3 : 3 ≤ 3 ^ v := Nat.le_self_pow (by omega) 3
  have hsq : ((3 : ℕ) ^ v) ^ 2 = 2 ^ x + 1 := by
    rw [← h, pow_two, pow_add]
  have hv3 : (3 : ℕ) ^ v = 3 :=
    (eq_two_or_three_of_sq_eq_prime_pow_add_one Nat.prime_two hsq).resolve_left (by omega)
  have hv_eq : v = 1 := (Nat.pow_eq_self_iff (by norm_num)).mp hv3
  have hx8 : (2 : ℕ) ^ x = 2 ^ 3 := by
    rw [hv3] at hsq
    omega
  exact ⟨Nat.pow_right_injective le_rfl hx8, by omega⟩

/-- Odd powers of two are `2` mod `3`. -/
private lemma odd_pow_two_mod_three {n : ℕ} (h : Odd n) : (2 ^ n) % 3 = 2 := by
  obtain ⟨u, rfl⟩ := h
  exact (pow_mod_of_sq_mod_eq_one (b := 2) (m := 3) (by norm_num) u).2

/-- Odd powers of three are `3` mod `4`. -/
private lemma odd_pow_three_mod_four {n : ℕ} (h : Odd n) : (3 ^ n) % 4 = 3 := by
  obtain ⟨u, rfl⟩ := h
  exact (pow_mod_of_sq_mod_eq_one (b := 3) (m := 4) (by norm_num) u).2

/-- If `b` is `4` mod `5`, then `b ^ n` is `1` mod `5` for even `n` and `4` mod `5` for odd `n`. -/
private lemma pow_mod_five_cases {b : ℕ} (hb : b % 5 = 4) (n : ℕ) :
    Even n ∧ b ^ n % 5 = 1 ∨ Odd n ∧ b ^ n % 5 = 4 := by
  have hsq : b ^ 2 % 5 = 1 := by rw [Nat.pow_mod, hb]
  rcases Nat.even_or_odd' n with ⟨u, rfl | rfl⟩
  · exact Or.inl ⟨even_two_mul u, (pow_mod_of_sq_mod_eq_one hsq u).1⟩
  · exact Or.inr ⟨odd_two_mul_add_one u, (pow_mod_of_sq_mod_eq_one hsq u).2.trans hb⟩

/-- Second half of the third Diophantine lemma: from the doubled equation and
    `V` odd, conclude `(X, Y, Z) = (4, 2, 3)`. -/
private lemma pillaiC_finish {U V W : ℕ} (hVod : Odd V)
    (h : 2 ^ (U + U) + 1 = 3 ^ (V + V) + 2 ^ (2 * W + 1)) :
    U + U = 4 ∧ V + V = 2 ∧ 2 * W + 1 = 3 := by
  obtain ⟨v, hvV⟩ := hVod
  have h3V : 3 ≤ 3 ^ V := Nat.le_self_pow (by omega) 3
  have h3Y16 : 3 ^ (V + V) % 16 = 9 := by
    -- `3 ^ (V + V) = (3 ^ 2) ^ (2 * v + 1)` is an odd power of `9`, and `9 ^ 2 % 16 = 1`.
    rw [show V + V = 2 * (2 * v + 1) by omega, pow_mul]
    exact (pow_mod_of_sq_mod_eq_one (b := 3 ^ 2) (m := 16) (by norm_num) v).2
  have h3Y9 : 9 ≤ 3 ^ (V + V) := nine_le_three_pow (by omega)
  have hXgtZ : 2 * W + 1 < U + U := by
    by_contra hc
    have hle : (2 : ℕ) ^ (U + U) ≤ 2 ^ (2 * W + 1) :=
      pow_le_pow_right₀ (by norm_num) (not_lt.mp hc)
    omega
  -- `2 ^ X + 1 = 3 ^ Y + 2 ^ Z` fails mod `16` when `Z ≥ 4` and mod `4` when `Z = 1`.
  have hZ3 : 2 * W + 1 = 3 := by
    have hX4 : 2 ^ (U + U) % 4 = 0 := two_pow_mod_four (by omega)
    rcases (by omega : W = 0 ∨ W = 1 ∨ 2 ≤ W) with rfl | rfl | hW
    · omega
    · rfl
    · have hX16 : 2 ^ 4 ∣ 2 ^ (U + U) := pow_dvd_pow 2 (by omega)
      have hZ16 : 2 ^ 4 ∣ 2 ^ (2 * W + 1) := pow_dvd_pow 2 (by omega)
      omega
  rw [hZ3, pow_add, pow_add] at h
  have hlt : (3 : ℕ) ^ V < 2 ^ U := lt_of_mul_self_lt_mul_self₀ (Nat.zero_le _) (by omega)
  have hsq := Nat.mul_le_mul hlt hlt
  have h3V3 : (3 : ℕ) ^ V = 3 := by
    rw [Nat.succ_mul_succ] at hsq
    omega
  rw [h3V3] at h
  have h2U4 : (2 : ℕ) ^ U = 2 ^ 2 := Nat.mul_self_inj.mp (by omega)
  have hV1 : V = 1 := (Nat.pow_eq_self_iff (by norm_num)).mp h3V3
  have hU2 : U = 2 := Nat.pow_right_injective le_rfl h2U4
  omega

/-- Third exponential Diophantine lemma: `2 ^ X + 1 = 3 ^ Y + 2 ^ Z` with
    `Y ≥ 2` and `Z ≥ 1` forces `(X, Y, Z) = (4, 2, 3)`. -/
private lemma pillaiC {X Y Z : ℕ} (hY : 2 ≤ Y) (hZ : 1 ≤ Z)
    (h : 2 ^ X + 1 = 3 ^ Y + 2 ^ Z) : X = 4 ∧ Y = 2 ∧ Z = 3 := by
  have h3Y9 : 9 ≤ 3 ^ Y := nine_le_three_pow hY
  have h3Y0 : (3 ^ Y) % 3 = 0 := three_pow_mod_three (by omega)
  rcases eq_or_ne Z 1 with rfl | hZne
  · have hX2 : 2 ≤ X := by
      by_contra hc
      have hc' : X < 2 := not_le.mp hc
      have hx1 : X ≤ 1 := by omega
      have hle : (2 : ℕ) ^ X ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hx1
      norm_num at h
      norm_num at hle
      omega
    have hA : (2 : ℕ) ^ X = 3 ^ Y + 1 := by
      norm_num at h
      omega
    obtain ⟨-, hY1eq⟩ := pillaiA hX2 hA
    omega
  · have hZ2 : 2 ≤ Z := by omega
    rcases Nat.even_or_odd Z with hZe | hZo
    · obtain ⟨W, rfl⟩ := hZe
      have h2Z1 : (2 ^ (W + W)) % 3 = 1 := by
        rw [← two_mul]
        exact (pow_mod_of_sq_mod_eq_one (b := 2) (m := 3) (by norm_num) W).1
      have hcon := congrArg (· % 3) h
      rw [Nat.add_mod (2 ^ X) 1 3, Nat.add_mod (3 ^ Y) (2 ^ (W + W)) 3,
        h3Y0, h2Z1] at hcon
      norm_num at hcon
      have hE0 : (2 ^ X) % 3 = 0 := by
        have hElt : (2 ^ X) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        omega
      have hdvd : (3 : ℕ) ∣ 2 ^ X := ⟨2 ^ X / 3, by omega⟩
      have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
      obtain ⟨k, hk⟩ := h32
      omega
    · obtain ⟨W, rfl⟩ := hZo
      have h2Z2 : (2 ^ (2 * W + 1)) % 3 = 2 := odd_pow_two_mod_three ⟨W, rfl⟩
      have hcon3 := congrArg (· % 3) h
      rw [Nat.add_mod (2 ^ X) 1 3, Nat.add_mod (3 ^ Y) (2 ^ (2 * W + 1)) 3,
        h3Y0, h2Z2] at hcon3
      norm_num at hcon3
      have h2X1 : (2 ^ X) % 3 = 1 := by
        have hElt : (2 ^ X) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        omega
      have hXeven : Even X := by
        by_contra hc
        rw [Nat.not_even_iff_odd] at hc
        have h2 := odd_pow_two_mod_three hc
        omega
      have hX1 : 1 ≤ X := by
        rcases Nat.eq_zero_or_pos X with rfl | hpos
        · norm_num at h
          have hle : (9 : ℕ) ≤ 2 := by
            calc (9 : ℕ) ≤ 3 ^ Y := h3Y9
              _ ≤ 3 ^ Y + 2 ^ (2 * W + 1) := Nat.le_add_right _ _
              _ = 2 := h.symm
          norm_num at hle
        · exact hpos
      obtain ⟨U, rfl⟩ := hXeven
      have h2X0 : (2 ^ (U + U)) % 4 = 0 := two_pow_mod_four (by omega)
      have h2Z0 : (2 ^ (2 * W + 1)) % 4 = 0 := two_pow_mod_four hZ2
      have hcon4 := congrArg (· % 4) h
      rw [Nat.add_mod (2 ^ (U + U)) 1 4, Nat.add_mod (3 ^ Y) (2 ^ (2 * W + 1)) 4,
        h2X0, h2Z0] at hcon4
      norm_num at hcon4
      have h3Y1 : (3 ^ Y) % 4 = 1 := by omega
      have hYeven : Even Y := by
        by_contra hc
        rw [Nat.not_even_iff_odd] at hc
        have h3 := odd_pow_three_mod_four hc
        omega
      obtain ⟨V, rfl⟩ := hYeven
      have h2X4 : (2 : ℕ) ^ (U + U) = 4 ^ U := by
        rw [pow_add, ← mul_pow]
        norm_num
      have h3Y9v : (3 : ℕ) ^ (V + V) = 9 ^ V := by
        rw [pow_add, ← mul_pow]
        norm_num
      have h2Z24 : (2 : ℕ) ^ (2 * W + 1) = 2 * 4 ^ W := by
        have h1 : (2 : ℕ) ^ (2 * W) = 4 ^ W := by
          rw [pow_mul]
          norm_num
        calc (2 : ℕ) ^ (2 * W + 1) = 2 ^ (2 * W) * 2 ^ 1 := pow_add 2 (2 * W) 1
          _ = 2 * 4 ^ W := by rw [h1]; ring
      have hcon5 := congrArg (· % 5) h
      rw [Nat.add_mod (2 ^ (U + U)) 1 5,
        Nat.add_mod (3 ^ (V + V)) (2 ^ (2 * W + 1)) 5, h2X4, h3Y9v, h2Z24,
        Nat.mul_mod] at hcon5
      have hVod : Odd V := by
        rcases pow_mod_five_cases (b := 4) rfl U with ⟨-, hU⟩ | ⟨-, hU⟩ <;>
          rcases pow_mod_five_cases (b := 9) rfl V with ⟨-, hV⟩ | ⟨hVo, hV⟩ <;>
          rcases pow_mod_five_cases (b := 4) rfl W with ⟨-, hW⟩ | ⟨-, hW⟩ <;>
          rw [hU, hV, hW] at hcon5 <;> norm_num at hcon5
        exact hVo
      exact pillaiC_finish hVod h

/-- **Two Pillai equations in powers of two and three.** For natural numbers $a$ and $b$, the
integer equation $2^a - 3^b = -1$ holds if and only if $(a, b) = (1, 1)$ or $(a, b) = (3, 2)$.
For natural numbers $a$, $b$ and $c$, the integer equation $2^a - 3^b = 2^c - 1$ holds if and
only if $(a, b, c) = (2, 1, 1)$, or $(a, b, c) = (4, 2, 3)$, or $b = 0$ and $c = a$.

Source: Paulo J. Almeida and Gabriel Cardoso, *An Extension of the
Euclid–Euler Theorem to Certain α-Perfect Numbers*, Journal of Integer
Sequences 25 (2022), Article 22.8.4, Lemma `pillai`, lines 176–184,
<https://cs.uwaterloo.ca/journals/JIS/VOL25/Almeida/almeida9.tex>. -/
public theorem pillai_equations_two_pow_three_pow :
    (∀ a b : ℕ, (2 : ℤ) ^ a - 3 ^ b = -1 ↔
        (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 2)) ∧
      (∀ a b c : ℕ, (2 : ℤ) ^ a - 3 ^ b = 2 ^ c - 1 ↔
        (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 4 ∧ b = 2 ∧ c = 3) ∨
        (b = 0 ∧ c = a)) := by
  constructor
  · intro a b
    constructor
    · intro h
      have hz : (2 : ℤ) ^ a + 1 = 3 ^ b := by omega
      have hn : (2 : ℕ) ^ a + 1 = 3 ^ b := by exact_mod_cast hz
      by_cases hb2 : 2 ≤ b
      · exact Or.inr (pillaiB hb2 hn.symm)
      · have hb01 : b = 0 ∨ b = 1 := by omega
        rcases hb01 with rfl | rfl
        · norm_num at hn
        · norm_num at hn
          have haPow : (2 : ℕ) ^ a = 2 := by omega
          exact Or.inl ⟨(Nat.pow_eq_self_iff (by norm_num)).mp haPow, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · intro a b c
    constructor
    · intro h
      have hz : (2 : ℤ) ^ a + 1 = 3 ^ b + 2 ^ c := by omega
      have hn : (2 : ℕ) ^ a + 1 = 3 ^ b + 2 ^ c := by exact_mod_cast hz
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · norm_num at hn
        have hac : a = c := Nat.pow_right_injective le_rfl (show 2 ^ a = 2 ^ c by omega)
        exact Or.inr (Or.inr ⟨rfl, hac.symm⟩)
      · rcases Nat.eq_zero_or_pos c with rfl | hcpos
        · norm_num at hn
          have hpow : (2 : ℕ) ^ a = 3 ^ b := by omega
          have ha1 : 1 ≤ a := by
            by_contra ha
            have ha0 : a = 0 := by omega
            have h3 : 3 ≤ 3 ^ b := Nat.le_self_pow (by omega) 3
            rw [ha0] at hpow
            norm_num at hpow
            omega
          have heven : Even ((2 : ℕ) ^ a) := even_two.pow_of_ne_zero (by omega)
          have hodd : Odd ((3 : ℕ) ^ b) := Odd.pow ⟨1, rfl⟩
          rw [hpow] at heven
          obtain ⟨u, hu⟩ := heven
          obtain ⟨v, hv⟩ := hodd
          omega
        · by_cases hb2 : 2 ≤ b
          · exact Or.inr (Or.inl (pillaiC hb2 hcpos hn))
          · have hb1 : b = 1 := by omega
            subst b
            norm_num at hn
            have heq : (2 : ℕ) ^ a = 2 ^ c + 2 := by omega
            have hca : c < a := by
              by_contra hca
              have hac : a ≤ c := Nat.le_of_not_gt hca
              have hle : (2 : ℕ) ^ a ≤ 2 ^ c :=
                pow_le_pow_right₀ (by norm_num) hac
              omega
            have hc1 : c = 1 := by
              by_contra hc1
              have hc2 : 2 ≤ c := by omega
              have ha2 : 2 ≤ a := by omega
              have hma : ((2 : ℕ) ^ a) % 4 = 0 := two_pow_mod_four ha2
              have hmc : ((2 : ℕ) ^ c) % 4 = 0 := two_pow_mod_four hc2
              have hmod := congrArg (· % 4) heq
              rw [Nat.add_mod, hma, hmc] at hmod
              norm_num at hmod
            subst c
            norm_num at heq
            have haPow : (2 : ℕ) ^ a = 2 ^ 2 := by
              norm_num
              exact heq
            exact Or.inl ⟨Nat.pow_right_injective le_rfl haPow, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · norm_num
      · norm_num
      · simp

/-- The main equation `σ(m) * den = m * num`, from multiplicativity of `σ`
    and the prime-power values. -/
private lemma main_equation {N a b m : ℕ}
    (hperfect : (ArithmeticFunction.sigma 1) N = 3 * N)
    (hform : N = 2 ^ a * 3 ^ b * m)
    (hcop : Nat.Coprime (2 ^ a * 3 ^ b) m)
    (hcop23 : Nat.Coprime (2 ^ a) (3 ^ b)) :
    (ArithmeticFunction.sigma 1) m * ((2 ^ (a + 1) - 1) * (3 ^ (b + 1) - 1))
      = m * (2 ^ (a + 1) * 3 ^ (b + 1)) := by
  have hmult : (ArithmeticFunction.sigma 1).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_sigma
  have e1 := hmult.map_mul_of_coprime hcop
  have e2 := hmult.map_mul_of_coprime hcop23
  rw [hform, e1, e2, sigma_prime_pow_two a] at hperfect
  have hC := two_mul_sigma_prime_pow_three b
  have eA : (2 : ℕ) ^ (a + 1) = 2 * 2 ^ a := by
    rw [pow_succ]
    ring
  have eB : (3 : ℕ) ^ (b + 1) = 3 * 3 ^ b := by
    rw [pow_succ]
    ring
  have goal2 : (ArithmeticFunction.sigma 1) m
      * ((2 ^ (a + 1) - 1) * (2 * (ArithmeticFunction.sigma 1) (3 ^ b)))
      = m * (2 ^ (a + 1) * 3 ^ (b + 1)) := by
    have e : (ArithmeticFunction.sigma 1) m
        * ((2 ^ (a + 1) - 1) * (2 * (ArithmeticFunction.sigma 1) (3 ^ b)))
        = 2 * (((2 ^ (a + 1) - 1) * (ArithmeticFunction.sigma 1) (3 ^ b))
          * (ArithmeticFunction.sigma 1) m) := by ring
    rw [e, hperfect, eA, eB]
    ring
  rw [← hC]
  exact goal2

/-- A divisor of `n ≥ 1` is coprime to `n - 1`. -/
private lemma coprime_sub_one_of_dvd {x n : ℕ} (hn : 1 ≤ n) (hx : x ∣ n) :
    Nat.Coprime x (n - 1) :=
  ((Nat.coprime_self_sub_right hn).mpr (Nat.coprime_one_right n)).coprime_dvd_left hx

/-- Reduction of the main equation: assume `m ≠ 0` and
    `S * ((2 ^ (a + 1) - 1) * (3 ^ (b + 1) - 1)) = m * (2 ^ (a + 1) * 3 ^ (b + 1))`. Then, with
    `gcd num den = 2 ^ s * 3 ^ t`, `m = (P * Q) * k` and `S = N'' * k`. -/
private lemma gcd_reduction {a b m S : ℕ} (hm0 : m ≠ 0)
    (hS : S * ((2 ^ (a + 1) - 1) * (3 ^ (b + 1) - 1))
      = m * (2 ^ (a + 1) * 3 ^ (b + 1))) :
    ∃ s t P Q k N'',
      1 ≤ s ∧ 2 ^ (a + 1) = 3 ^ t * P + 1 ∧ 3 ^ (b + 1) = 2 ^ s * Q + 1 ∧
      1 ≤ P ∧ 1 ≤ Q ∧ m = (P * Q) * k ∧ S = N'' * k ∧ 1 ≤ k ∧
      N'' * (2 ^ s * 3 ^ t) = 2 ^ (a + 1) * 3 ^ (b + 1) := by
  set num : ℕ := 2 ^ (a + 1) * 3 ^ (b + 1) with hnum
  set den : ℕ := (2 ^ (a + 1) - 1) * (3 ^ (b + 1) - 1) with hden
  set d : ℕ := Nat.gcd num den with hd
  have hA : 1 < 2 ^ (a + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hC : 1 < 3 ^ (b + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hdvdnum : d ∣ num := Nat.gcd_dvd_left num den
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvdnum (by positivity)
  obtain ⟨x, y, hx, hy, hdecomp⟩ := exists_dvd_and_dvd_of_dvd_mul hdvdnum
  obtain ⟨s, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨t, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hy
  have h2num : (2 : ℕ) ∣ num := by
    rw [hnum]
    exact dvd_mul_of_dvd_left ⟨2 ^ a, by rw [pow_succ]; ring⟩ _
  have h2den : (2 : ℕ) ∣ den := by
    rw [hden]
    apply dvd_mul_of_dvd_right
    have hodd : Odd ((3 : ℕ) ^ (b + 1)) := Odd.pow ⟨1, rfl⟩
    have heven : Even ((3 : ℕ) ^ (b + 1) - 1) := Nat.Odd.sub_odd hodd ⟨0, rfl⟩
    exact even_iff_two_dvd.mp heven
  have h2d : (2 : ℕ) ∣ d := Nat.dvd_gcd h2num h2den
  have hs1 : 1 ≤ s := by
    by_contra hc
    obtain rfl : s = 0 := by omega
    rw [hdecomp, pow_zero, one_mul] at h2d
    exact absurd (Nat.prime_two.dvd_of_dvd_pow h2d) (by norm_num)
  have hdden : 2 ^ s * 3 ^ t ∣ den := hdecomp ▸ Nat.gcd_dvd_right num den
  have h3tA : 3 ^ t ∣ 2 ^ (a + 1) - 1 :=
    (coprime_sub_one_of_dvd hC.le hy).dvd_of_dvd_mul_right (dvd_of_mul_left_dvd hdden)
  have h2sC : 2 ^ s ∣ 3 ^ (b + 1) - 1 :=
    (coprime_sub_one_of_dvd hA.le hx).dvd_of_dvd_mul_left (dvd_of_mul_right_dvd hdden)
  obtain ⟨P, hP⟩ := h3tA
  obtain ⟨Q, hQ⟩ := h2sC
  have hP1 : 1 ≤ P := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hdenPQ : den = d * (P * Q) := by
    rw [hden, hdecomp, hP, hQ]
    ring
  obtain ⟨N'', hN''⟩ := hdvdnum
  have hred : S * (P * Q) = m * N'' := by
    have hS' := hS
    rw [hdenPQ, hN''] at hS'
    have e1 : S * (d * (P * Q)) = d * (S * (P * Q)) := by ring
    have e2 : m * (d * N'') = d * (m * N'') := by ring
    rw [e1, e2] at hS'
    exact Nat.mul_left_cancel hdpos hS'
  have hgcdpos : 0 < Nat.gcd num den := hdpos
  have hNdiv : num / d = N'' := by
    have hN''' : num = N'' * d := by
      rw [hN'']
      ring
    exact Nat.div_eq_of_eq_mul_left hdpos hN'''
  have hPQdiv : den / d = P * Q := by
    have hden' : den = (P * Q) * d := by
      rw [hdenPQ]
      ring
    exact Nat.div_eq_of_eq_mul_left hdpos hden'
  have hcopdiv : Nat.Coprime N'' (P * Q) := by
    have h0 : Nat.Coprime (num / d) (den / d) :=
      Nat.coprime_div_gcd_div_gcd hgcdpos
    rw [hNdiv, hPQdiv] at h0
    exact h0
  have hDvd : (P * Q) ∣ m := by
    have h1 : (P * Q) ∣ m * N'' := by
      rw [← hred]
      exact dvd_mul_left _ _
    exact Nat.Coprime.dvd_of_dvd_mul_right hcopdiv.symm h1
  obtain ⟨k, hk⟩ := hDvd
  have hSk : S = N'' * k := by
    have h2 : S * (P * Q) = (N'' * k) * (P * Q) := by
      rw [hred, hk]
      ring
    exact Nat.mul_right_cancel (mul_pos (by omega) (by omega)) h2
  have hk1 : 1 ≤ k := by
    by_contra hc
    have hk0 : k = 0 := by omega
    have hm : m = 0 :=
      calc m = (P * Q) * k := hk
        _ = 0 := by rw [hk0, mul_zero]
    exact hm0 hm
  have hNd : N'' * (2 ^ s * 3 ^ t) = num := by
    rw [hdecomp.symm, mul_comm N'' d, ← hN'']
  exact ⟨s, t, P, Q, k, N'', hs1, by omega, by omega, hP1, hQ1, hk, hSk, hk1, hNd⟩

/-- If `σ(n * k) = c * k` with `k ≥ 1`, then any set of divisors of `n` has sum at most `c`,
    since its multiples by `k` are distinct divisors of `n * k`. -/
private lemma sum_divisors_le_of_sigma_mul {n k c : ℕ} (hk : 1 ≤ k)
    (h : (ArithmeticFunction.sigma 1) (n * k) = c * k) {D : Finset ℕ} (hD : D ⊆ n.divisors) :
    ∑ d ∈ D, d ≤ c := by
  refine Nat.le_of_mul_le_mul_right ?_ hk
  have hinj : Set.InjOn (· * k) (D : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hk h
  rw [← h, ArithmeticFunction.sigma_one_apply, Finset.sum_mul,
    ← Finset.sum_image (f := fun d => d) hinj]
  refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun d hd => ?_)
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp (hD hd)
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hdn k, mul_ne_zero hn (by omega)⟩

/-- Key inequality for the first case: with `X ≥ 2`, `Y ≥ 3`, `P, Q ≤ M`,
    `P * Y + Q * X + 1 < (M + 1) * X * Y`. -/
private lemma caseA_ineq {P Q M X Y : ℕ} (hPM : P ≤ M) (hQM : Q ≤ M)
    (hX : 2 ≤ X) (hY : 3 ≤ Y) :
    P * Y + Q * X + 1 < (M + 1) * X * Y := by
  obtain ⟨u, rfl, hu⟩ : ∃ u, X = u + 1 ∧ 1 ≤ u := ⟨X - 1, by omega, by omega⟩
  obtain ⟨v, rfl, hv⟩ : ∃ v, Y = v + 1 ∧ 2 ≤ v := ⟨Y - 1, by omega, by omega⟩
  have hle : P * (v + 1) + Q * (u + 1) + 1
      ≤ M * (v + 1) + M * (u + 1) + 1 := by
    have h1 : P * (v + 1) ≤ M * (v + 1) := Nat.mul_le_mul_right _ hPM
    have h2 : Q * (u + 1) ≤ M * (u + 1) := Nat.mul_le_mul_right _ hQM
    omega
  have huv1 : 1 ≤ u * v := by
    have h := Nat.mul_le_mul hu (show 1 ≤ v by omega)
    simpa using h
  have hle_inner : u + v + 2 ≤ u * v + u + v + 1 := by omega
  have hge : M * (u + v + 2) ≤ M * (u * v + u + v + 1) :=
    Nat.mul_le_mul le_rfl hle_inner
  have hgt : 1 < u * v + u + v + 1 := by omega
  have hfin : M * (u + v + 2) + 1
      < M * (u * v + u + v + 1) + (u * v + u + v + 1) :=
    add_lt_add_of_le_of_lt hge hgt
  have e1 : (M + 1) * (u + 1) * (v + 1)
      = M * (u * v + u + v + 1) + (u * v + u + v + 1) := by ring
  have e2 : M * (v + 1) + M * (u + 1) = M * (u + v + 2) := by ring
  calc P * (v + 1) + Q * (u + 1) + 1 ≤ M * (v + 1) + M * (u + 1) + 1 := hle
    _ = M * (u + v + 2) + 1 := by rw [e2]
    _ < M * (u * v + u + v + 1) + (u * v + u + v + 1) := hfin
    _ = (M + 1) * (u + 1) * (v + 1) := e1.symm

/-- Key inequality for the second case: `N'' * X = P * Q * X + P + Q * X + 1`
    with `X ≥ 2` forces `N'' < P * Q + P + Q + 1`. -/
private lemma caseB_ineq {P Q N'' X : ℕ} (hX2 : 2 ≤ X)
    (hid : N'' * X = P * Q * X + P + Q * X + 1) :
    N'' < P * Q + P + Q + 1 := by
  obtain ⟨w, hXw, hw⟩ : ∃ w, X = w + 1 ∧ 1 ≤ w := ⟨X - 1, by omega, by omega⟩
  rw [hXw] at hid
  have eB : (P * Q + P + Q + 1) * (w + 1) = N'' * (w + 1) + (P + 1) * w := by
    rw [hid]
    ring
  have hpos : 0 < (P + 1) * w := mul_pos (by omega) (by omega)
  have hlt : N'' * (w + 1) < (P * Q + P + Q + 1) * (w + 1) := by
    rw [eB]
    exact lt_add_of_pos_right _ hpos
  have hltX : N'' * X < (P * Q + P + Q + 1) * X := by
    rw [hXw]
    exact hlt
  exact (Nat.mul_lt_mul_right (by omega)).mp hltX

/-- First case (`t ≥ 1`): the divisor bound forces `P = 1` or `Q = 1`,
    and the first two Diophantine lemmas give `a = 1 ∨ b = 1`. -/
private lemma caseA {a b m s t P Q k N'' : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (h2e : 2 ^ (a + 1) = 3 ^ t * P + 1) (h3e : 3 ^ (b + 1) = 2 ^ s * Q + 1)
    (hP1 : 1 ≤ P) (hQ1 : 1 ≤ Q) (hmk : m = (P * Q) * k)
    (hSk : (ArithmeticFunction.sigma 1) m = N'' * k) (hk1 : 1 ≤ k)
    (hNd : N'' * (2 ^ s * 3 ^ t) = 2 ^ (a + 1) * 3 ^ (b + 1)) :
    a = 1 ∨ b = 1 := by
  set M : ℕ := max P Q with hMdef
  have hPM : P ≤ M := le_max_left _ _
  have hQM : Q ≤ M := le_max_right _ _
  have hX : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2
  have hY : 3 ≤ 3 ^ t := Nat.le_self_pow (by omega) 3
  have hid : N'' * 2 ^ s * 3 ^ t
      = P * Q * 2 ^ s * 3 ^ t + P * 3 ^ t + Q * 2 ^ s + 1 := by
    have h1 : N'' * 2 ^ s * 3 ^ t = 2 ^ (a + 1) * 3 ^ (b + 1) := by
      calc N'' * 2 ^ s * 3 ^ t = N'' * (2 ^ s * 3 ^ t) := by ring
        _ = 2 ^ (a + 1) * 3 ^ (b + 1) := hNd
    rw [h1, h2e, h3e]
    ring
  have hXYpos : 0 < 2 ^ s * 3 ^ t :=
    mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have hltXY : N'' * (2 ^ s * 3 ^ t) < (P * Q + M + 1) * (2 ^ s * 3 ^ t) := by
    have h1 : N'' * (2 ^ s * 3 ^ t)
        = (P * Q) * (2 ^ s * 3 ^ t) + (P * 3 ^ t + Q * 2 ^ s + 1) := by
      rw [show N'' * (2 ^ s * 3 ^ t) = N'' * 2 ^ s * 3 ^ t from by ring, hid]
      ring
    have h2 : (P * Q + M + 1) * (2 ^ s * 3 ^ t)
        = (P * Q) * (2 ^ s * 3 ^ t) + (M + 1) * (2 ^ s * 3 ^ t) := by ring
    have hineq : P * 3 ^ t + Q * 2 ^ s + 1 < (M + 1) * (2 ^ s * 3 ^ t) := by
      have h := caseA_ineq hPM hQM hX hY
      rwa [show (M + 1) * 2 ^ s * 3 ^ t = (M + 1) * (2 ^ s * 3 ^ t) from by ring] at h
    rw [h1, h2]
    exact add_lt_add_of_le_of_lt le_rfl hineq
  have hsmaller : N'' < P * Q + M + 1 := (Nat.mul_lt_mul_right hXYpos).mp hltXY
  rcases eq_or_ne P 1 with rfl | hP1ne
  · have hcon := pillaiA (by omega : 2 ≤ a + 1) (by rw [h2e, mul_one])
    omega
  rcases eq_or_ne Q 1 with rfl | hQ1ne
  · have hcon := pillaiB (by omega : 2 ≤ b + 1) (by rw [h3e, mul_one])
    omega
  have hMlt : M < P * Q :=
    max_lt (lt_mul_of_one_lt_right (by omega) (by omega))
      (lt_mul_of_one_lt_left (by omega) (by omega))
  have hMdvd : M ∣ P * Q := by
    rcases max_choice P Q with hM | hM
    · exact hMdef.trans hM ▸ dvd_mul_right P Q
    · exact hMdef.trans hM ▸ dvd_mul_left Q P
  have hsum := sum_divisors_le_of_sigma_mul (D := {P * Q, M, 1}) hk1 (hmk ▸ hSk) (by
    simp [Finset.insert_subset_iff, hMdvd]
    omega)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hsum
  omega

/-- Second case (`t = 0`, `P ≠ Q`): four divisors force a contradiction unless
    `Q = 1`, and the second Diophantine lemma gives `b = 1`. -/
private lemma caseB {a b m s P Q k N'' : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs1 : 1 ≤ s) (hPQne : P ≠ Q)
    (h2e : 2 ^ (a + 1) = P + 1) (h3e : 3 ^ (b + 1) = 2 ^ s * Q + 1)
    (hQ1 : 1 ≤ Q) (hmk : m = (P * Q) * k)
    (hSk : (ArithmeticFunction.sigma 1) m = N'' * k) (hk1 : 1 ≤ k)
    (hNd : N'' * 2 ^ s = 2 ^ (a + 1) * 3 ^ (b + 1)) :
    b = 1 := by
  have h4 : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases eq_or_ne Q 1 with rfl | hQ1ne
  · have hcon := pillaiB (by omega : 2 ≤ b + 1) (by rw [h3e, mul_one])
    omega
  have hPlt : P < P * Q := lt_mul_of_one_lt_right (by omega) (by omega)
  have hQlt : Q < P * Q := lt_mul_of_one_lt_left (by omega) (by omega)
  have hsum := sum_divisors_le_of_sigma_mul (D := {P * Q, P, Q, 1}) hk1 (hmk ▸ hSk) (by
    simp [Finset.insert_subset_iff]
    omega)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega)] at hsum
  have hid : N'' * 2 ^ s = P * Q * 2 ^ s + P + Q * 2 ^ s + 1 := by
    rw [hNd, h2e, h3e]
    ring
  have hNlt := caseB_ineq (Nat.le_self_pow (by omega) 2) hid
  omega

/-- Third case (`t = 0`, `P = Q`): the third Diophantine lemma forces
    `a = 0`, contradicting `a ≥ 1`. -/
private lemma caseC {a b s P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs1 : 1 ≤ s)
    (h2e : 2 ^ (a + 1) = P + 1) (h3e : 3 ^ (b + 1) = 2 ^ s * P + 1) :
    False := by
  have hC : (2 : ℕ) ^ (a + 1 + s) + 1 = 3 ^ (b + 1) + 2 ^ s := by
    rw [pow_add, h2e, h3e]
    ring
  have hcon := pillaiC (by omega : 2 ≤ b + 1) hs1 hC
  omega

/-- **Steuerwald's theorem on 3-perfect numbers.** Let $N$, $a$, $b$ and $m$ be natural numbers
with $N = 2^a 3^b m$, $a \ge 1$, $b \ge 1$, and $m$ coprime to $6$. If $\sigma(N) = 3N$, where
$\sigma(N)$ is the sum of the divisors of $N$, then either $a = 1$ and $b \ne 1$, or $a \ne 1$
and $b = 1$.

Source: https://cs.uwaterloo.ca/journals/JIS/VOL25/Almeida/almeida9.tex, lines 210-219,
text SHA cfc728d5cbd8ccc703d9bfda34db0857b0ba43251881d2ba3a73b45503209f75,
file SHA 47d90eedae7bb76cfb0845e93958ce17dff96d5d9a65ca310917738a33a1eea6. -/
public theorem steuerwald_three_perfect_exponents
    (N a b m : ℕ)
    (hperfect : ArithmeticFunction.sigma 1 N = 3 * N)
    (hform : N = 2 ^ a * 3 ^ b * m)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcoprime : Nat.Coprime 6 m) :
    (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1) := by
  have hm0 : m ≠ 0 := by
    intro hcon
    subst hcon
    exact absurd ((Nat.coprime_zero_right 6).mp hcoprime) (by norm_num)
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow_right b (Nat.Coprime.pow_left a (by decide))
  have hcop2m : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a
      (hcoprime.coprime_dvd_left (show (2 : ℕ) ∣ 6 by norm_num))
  have hcop3m : Nat.Coprime (3 ^ b) m :=
    Nat.Coprime.pow_left b
      (hcoprime.coprime_dvd_left (show (3 : ℕ) ∣ 6 by norm_num))
  have hcop : Nat.Coprime (2 ^ a * 3 ^ b) m :=
    Nat.Coprime.mul_left hcop2m hcop3m
  have hme := main_equation hperfect hform hcop hcop23
  obtain ⟨s, t, P, Q, k, N'', hs1, h2e, h3e, hP1, hQ1, hmk, hSk, hk1, hNd⟩ :=
    gcd_reduction hm0 hme
  have hstep3 : a = 1 ∨ b = 1 := by
    rcases eq_or_ne t 0 with rfl | htne
    · rw [pow_zero, one_mul] at h2e
      rw [pow_zero, mul_one] at hNd
      rcases eq_or_ne P Q with rfl | hPQne
      · exact False.elim (caseC ha hb hs1 h2e h3e)
      · exact Or.inr (caseB ha hb hs1 hPQne h2e h3e hQ1 hmk hSk hk1 hNd)
    · exact caseA ha hb hs1 (Nat.pos_of_ne_zero htne) h2e h3e hP1 hQ1 hmk hSk hk1 hNd
  have hstep4 : ¬(a = 1 ∧ b = 1) := by
    rintro ⟨ha1, hb1⟩
    have h2S3m : 2 * (ArithmeticFunction.sigma 1) m = 3 * m := by
      have h := hme
      rw [ha1, hb1] at h
      norm_num at h
      omega
    have h2nm : ¬ (2 : ℕ) ∣ m := by
      intro h2m
      have hdvd1 : (2 : ℕ) ∣ 1 := by
        have h := Nat.dvd_gcd (show (2 : ℕ) ∣ 6 by norm_num) h2m
        rwa [show Nat.gcd 6 m = 1 from hcoprime] at h
      omega
    have hodd : Odd m := by
      rcases Nat.even_or_odd m with he | ho
      · exfalso
        exact h2nm (even_iff_two_dvd.mp he)
      · exact ho
    have heven : Even (2 * (ArithmeticFunction.sigma 1) m) :=
      even_iff_two_dvd.mpr ⟨(ArithmeticFunction.sigma 1) m, rfl⟩
    have hodd' : Odd (3 * m) := Odd.mul ⟨1, rfl⟩ hodd
    rw [h2S3m] at heven
    obtain ⟨x, hx⟩ := heven
    obtain ⟨y, hy⟩ := hodd'
    omega
  rcases hstep3 with ha1 | hb1
  · exact Or.inl ⟨ha1, fun hb1 => hstep4 ⟨ha1, hb1⟩⟩
  · exact Or.inr ⟨fun ha1 => hstep4 ⟨ha1, hb1⟩, hb1⟩

end

end MetaMathlibExt
