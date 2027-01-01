/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.RamifiedPrimes
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Ramified primes of quaternion algebras by classes modulo eight

The Hilbert-symbol computations behind Proposition 10 of J. Koenigsmann, "Defining $\mathbb{Z}$
in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93. For $x \in \mathbb{Q}$,
`Rat.oddValuationPrimes x` is the set $\mathbb{P}(x)$ of primes $\ell$ with $v_\ell(x)$ odd and
`Rat.oddValuationPrimesMod k x` is $\mathbb{P}^{[k]}(x)$, its primes congruent to $k$ modulo $8$
(for every natural $k$);
`Rat.ModEightTwoAdic x k` says $x \equiv k \pmod{8\mathbb{Z}_{(2)}}$, that is, $|x - k|_2 \le 1/8$.

* $\Delta_{3,3} = \{2, 3\}$, $\Delta_{2,5} = \{2, 5\}$, so $\Delta_{3,3} \cap \Delta_{2,5} = \{2\}$.
* For $k = 3, 5, 7$, the pairs of Koenigsmann's rings $R^{[k]}_p$ and $p \neq 0$, the odd primes
  of $\Delta_{a_1,b_1} \cap \Delta_{a_2,b_2}$ are exactly $\mathbb{P}^{[k]}(p)$, and $2$ is not in
  the intersection when $p \equiv k \pmod{8\mathbb{Z}_{(2)}}$.
* For primes $p \equiv 1$, $q \equiv 3 \pmod 8$ with $p$ not a square modulo $q$,
  $\Delta_{-2p,q} \cap \Delta_{2p,q} = \{p\}$; and $2 \notin \Delta_{-2p,q}$ whenever
  $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$.

At an odd prime $\ell$ and an integer $c$ prime to $\ell$, $(c, y)_\ell = (c/\ell)^{v_\ell(y)}$
(Serre's formula), so membership depends on the parity of $v_\ell(y)$ and on the Legendre symbol
of $c = -1, 2, -2$, which the supplementary laws express through $\ell \bmod 8$. At $2$ the
$2$-adic formula is evaluated on the residues modulo $8$.
-/

set_option autoImplicit false

@[expose] public section

namespace Rat

/-- $\mathbb{P}(x)$: the primes $\ell$ at which the $\ell$-adic valuation of $x \in \mathbb{Q}$ is
odd (for $x = 0$ the valuation is $0$ and the set is empty).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Definition 9(b), p. 9:
"For $p \in \mathbb{Q}^\times$, define
$\mathbb{P}(p) := \{l \in \mathbb{P} \mid v_l(p)$ is odd$\}$". -/
def oddValuationPrimes (x : ℚ) : Set Nat.Primes :=
  {ℓ | Odd (padicValRat (ℓ : ℕ) x)}

/-- $\mathbb{P}^{[k]}(x)$: the primes $\ell \equiv k \pmod 8$ at which $v_\ell(x)$ is odd.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Definition 9, p. 9: "$\mathbb{P}^{[k]} :=
\{l \in \mathbb{P} \mid l \equiv k \bmod 8\}$" and "$\mathbb{P}^{[k]}(p) := \mathbb{P}(p) \cap
\mathbb{P}^{[k]}$, where $k = 1, 3, 5$ or $7$". -/
def oddValuationPrimesMod (k : ℕ) (x : ℚ) : Set Nat.Primes :=
  {ℓ ∈ oddValuationPrimes x | (ℓ : ℕ) % 8 = k % 8}

/-- $x \equiv k \pmod{8\mathbb{Z}_{(2)}}$ for $x \in \mathbb{Q}$ and $k \in \mathbb{Z}$: the
difference $x - k$ lies in $8\mathbb{Z}_{(2)}$, that is, $|x - k|_2 \le 1/8$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Proposition 10(b), p. 9: "if
$p \equiv k$ ( mod $8\mathbb{Z}_{(2)}$)". -/
def ModEightTwoAdic (x : ℚ) (k : ℤ) : Prop :=
  padicNorm 2 (x - k) ≤ 1 / 8

/-- Membership in $\mathbb{P}^{[k]}(x)$: $\ell \in \mathbb{P}^{[k]}(x)$ if and only if $v_\ell(x)$
is odd and $\ell \equiv k \pmod 8$. -/
theorem mem_oddValuationPrimesMod {k : ℕ} {x : ℚ} {ℓ : Nat.Primes} :
    ℓ ∈ oddValuationPrimesMod k x ↔ Odd (padicValRat (ℓ : ℕ) x) ∧ (ℓ : ℕ) % 8 = k % 8 :=
  Iff.rfl

/-! ### Odd primes -/

/-- Serre's formula for $(c, y)_\ell$ with $\ell$ odd and $c$ an integer prime to $\ell$. -/
private theorem padicHilbertSymbol_eq_legendreSym_pow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    {c : ℤ} (hc : ¬(ℓ : ℤ) ∣ c) {y : ℚ} (hy : y ≠ 0) (a b : ℚ_[ℓ]ˣ)
    (ha : (a : ℚ_[ℓ]) = c) (hb : (b : ℚ_[ℓ]) = y) :
    padicHilbertSymbol ℓ a b = legendreSym ℓ c ^ (padicValRat ℓ y).natAbs := by
  have hcn : ‖(c : ℚ_[ℓ])‖ = 1 := by
    have h := Padic.eq_padicNorm (p := ℓ) (c : ℚ)
    rw [Rat.cast_intCast] at h
    rw [h, (padicNorm.int_eq_one_iff c).2 hc, Rat.cast_one]
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  have hwn : ‖(y : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-padicValRat ℓ y)‖ = 1 := by
    rw [norm_mul, norm_zpow, Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hy, Padic.norm_p]
    push_cast
    rw [← mul_zpow, mul_inv_cancel₀ hℓR, one_zpow]
  refine (padicHilbertSymbol.eq_formula_of_ne_two hℓ a b 0 (padicValRat ℓ y)
    (PadicInt.mkUnits hcn) (PadicInt.mkUnits hwn) ?_ ?_).trans ?_
  · rw [ha, zpow_zero, one_mul]
    rfl
  · rw [hb]
    change (y : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ padicValRat ℓ y *
      ((y : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-padicValRat ℓ y))
    rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hℓ0), mul_one]
  · have hu : ((PadicInt.mkUnits hcn : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (c : ℤ_[ℓ]) :=
      PadicInt.ext (by push_cast; rfl)
    rw [hu, map_intCast, ZMod.val_intCast, ← legendreSym.mod]
    simp only [zero_mul, Int.natAbs_zero, pow_zero, one_mul, mul_one]

/-- At an odd prime $\ell$, an integer $c$ prime to $\ell$ and $y \neq 0$:
$\ell \in \Delta_{c,y}$ if and only if $v_\ell(y)$ is odd and $(c/\ell) = -1$. -/
private theorem mem_iff_of_intCast_left (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime] (hℓ : (ℓ : ℕ) ≠ 2)
    {a : ℚ} {c : ℤ} (hac : a = c) (hc : ¬((ℓ : ℕ) : ℤ) ∣ c) {y : ℚ} (hy : y ≠ 0) :
    ℓ ∈ quaternionRamifiedPrimes a y ↔
      Odd (padicValRat (ℓ : ℕ) y) ∧ legendreSym (ℓ : ℕ) c = -1 := by
  subst hac
  have hc0 : (c : ℚ) ≠ 0 := by
    rintro h
    exact hc (by rw [Int.cast_eq_zero.1 h]; exact dvd_zero _)
  have h := mem_quaternionRamifiedPrimes_iff (Units.mk0 (c : ℚ) hc0) (Units.mk0 y hy) ℓ
  simp only [Units.val_mk0] at h
  rw [h, padicHilbertSymbol_eq_legendreSym_pow hℓ hc hy _ _ (by simp) (by simp)]
  have hz : (c : ZMod (ℓ : ℕ)) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases legendreSym.eq_one_or_neg_one (ℓ : ℕ) hz with h1 | h1 <;> rw [h1]
  · simp
  · rw [neg_one_pow_eq_neg_one_iff_odd (by decide), Int.natAbs_odd]
    simp

/-- An odd prime does not divide an integer dividing $2$. -/
private theorem not_dvd_of_natAbs_dvd_two {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {c : ℤ}
    (hc : c.natAbs ∣ 2) : ¬(ℓ : ℤ) ∣ c := by
  intro h
  have h2 := (Int.natCast_dvd.1 h).trans hc
  exact hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

private theorem odd_prime {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : ℓ % 2 = 1 :=
  (Fact.out : ℓ.Prime).eq_two_or_odd.resolve_left hℓ

/-- $\ell \in \Delta_{-1,y}$ for odd $\ell$ and $y \neq 0$: $v_\ell(y)$ odd and
$\ell \equiv 3, 7 \pmod 8$. -/
private theorem mem_neg_one_iff (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime] (hℓ : (ℓ : ℕ) ≠ 2) {y : ℚ}
    (hy : y ≠ 0) : ℓ ∈ quaternionRamifiedPrimes (-1) y ↔
      Odd (padicValRat (ℓ : ℕ) y) ∧ ((ℓ : ℕ) % 8 = 3 ∨ (ℓ : ℕ) % 8 = 7) := by
  rw [mem_iff_of_intCast_left ℓ hℓ (c := -1) (by norm_num)
    (not_dvd_of_natAbs_dvd_two hℓ (by decide)) hy, legendreSym.at_neg_one hℓ,
    ZMod.χ₄_nat_eq_if_mod_four]
  have ho := odd_prime hℓ
  refine and_congr Iff.rfl ?_
  have h4 : (ℓ : ℕ) % 4 = (ℓ : ℕ) % 8 % 4 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h8 : (ℓ : ℕ) % 8 = 1 ∨ (ℓ : ℕ) % 8 = 3 ∨ (ℓ : ℕ) % 8 = 5 ∨ (ℓ : ℕ) % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [ho, h4, h]

/-- $\ell \in \Delta_{2,y}$ for odd $\ell$ and $y \neq 0$: $v_\ell(y)$ odd and
$\ell \equiv 3, 5 \pmod 8$. -/
private theorem mem_two_iff (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime] (hℓ : (ℓ : ℕ) ≠ 2) {y : ℚ}
    (hy : y ≠ 0) : ℓ ∈ quaternionRamifiedPrimes 2 y ↔
      Odd (padicValRat (ℓ : ℕ) y) ∧ ((ℓ : ℕ) % 8 = 3 ∨ (ℓ : ℕ) % 8 = 5) := by
  rw [mem_iff_of_intCast_left ℓ hℓ (c := 2) (by norm_num)
    (not_dvd_of_natAbs_dvd_two hℓ (by decide)) hy, legendreSym.at_two hℓ,
    ZMod.χ₈_nat_eq_if_mod_eight]
  have ho := odd_prime hℓ
  refine and_congr Iff.rfl ?_
  have h8 : (ℓ : ℕ) % 8 = 1 ∨ (ℓ : ℕ) % 8 = 3 ∨ (ℓ : ℕ) % 8 = 5 ∨ (ℓ : ℕ) % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [ho, h]

/-- $\ell \in \Delta_{-2,y}$ for odd $\ell$ and $y \neq 0$: $v_\ell(y)$ odd and
$\ell \equiv 5, 7 \pmod 8$. -/
private theorem mem_neg_two_iff (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime] (hℓ : (ℓ : ℕ) ≠ 2) {y : ℚ}
    (hy : y ≠ 0) : ℓ ∈ quaternionRamifiedPrimes (-2) y ↔
      Odd (padicValRat (ℓ : ℕ) y) ∧ ((ℓ : ℕ) % 8 = 5 ∨ (ℓ : ℕ) % 8 = 7) := by
  rw [mem_iff_of_intCast_left ℓ hℓ (c := -2) (by norm_num)
    (not_dvd_of_natAbs_dvd_two hℓ (by decide)) hy, legendreSym.at_neg_two hℓ,
    ZMod.χ₈'_nat_eq_if_mod_eight]
  have ho := odd_prime hℓ
  refine and_congr Iff.rfl ?_
  have h8 : (ℓ : ℕ) % 8 = 1 ∨ (ℓ : ℕ) % 8 = 3 ∨ (ℓ : ℕ) % 8 = 5 ∨ (ℓ : ℕ) % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [ho, h]

/-- The valuation of a prime at a prime. -/
private theorem padicValRat_natCast_prime {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime] :
    padicValRat ℓ (q : ℚ) = if ℓ = q then 1 else 0 := by
  split_ifs with h
  · subst h
    exact padicValRat.self (Fact.out : ℓ.Prime).one_lt
  · rw [padicValRat.of_nat, multiplicity_primes h, Nat.cast_zero]

/-! ### The prime 2 -/

/-- A rational congruent to an odd $k$ modulo $8\mathbb{Z}_{(2)}$ is a unit of $\mathbb{Z}_2$ with
residue $k$ modulo $8$. -/
private theorem exists_unit_of_modEightTwoAdic {x : ℚ} {k : ℤ} (hk : Odd k)
    (h : ModEightTwoAdic x k) :
    ∃ u : ℤ_[2]ˣ, ((u : ℤ_[2]) : ℚ_[2]) = x ∧ PadicInt.toZModPow 3 (u : ℤ_[2]) = k := by
  have h8 : ‖(x : ℚ_[2]) - k‖ ≤ 1 / 8 := by
    have e := Padic.eq_padicNorm (p := 2) (x - k)
    push_cast at e
    rw [e]
    unfold ModEightTwoAdic at h
    calc ((padicNorm 2 (x - k) : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := Rat.cast_le.2 h
      _ = 1 / 8 := by norm_num
  have hk1 : ‖(k : ℚ_[2])‖ = 1 := by
    have e := Padic.eq_padicNorm (p := 2) (k : ℚ)
    rw [Rat.cast_intCast] at e
    rw [e, (padicNorm.int_eq_one_iff k).2 ?_, Rat.cast_one]
    intro hd
    exact Int.not_even_iff_odd.2 hk (even_iff_two_dvd.2 (by exact_mod_cast hd))
  have hxn : ‖(x : ℚ_[2])‖ = 1 := by
    have hne : ‖(x : ℚ_[2]) - k‖ ≠ ‖(k : ℚ_[2])‖ := by
      rw [hk1]
      intro he
      rw [he] at h8
      norm_num at h8
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    rw [sub_add_cancel, hk1, max_eq_right (by linarith)] at e
    exact e
  refine ⟨PadicInt.mkUnits hxn, rfl, ?_⟩
  have hmem : ((PadicInt.mkUnits hxn : ℤ_[2]ˣ) : ℤ_[2]) - k ∈
      Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 3} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
    push_cast
    change ‖(x : ℚ_[2]) - k‖ ≤ _
    refine h8.trans (le_of_eq ?_)
    norm_num
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero] at hmem
  exact hmem

private theorem modEightTwoAdic_neg {x : ℚ} {k : ℤ} (h : ModEightTwoAdic x k) :
    ModEightTwoAdic (-x) (-k) := by
  unfold ModEightTwoAdic at *
  rw [show -x - ((-k : ℤ) : ℚ) = -(x - k) by push_cast; ring, padicNorm.neg]
  exact h

private theorem modEightTwoAdic_self (k : ℤ) : ModEightTwoAdic k k := by
  simp [ModEightTwoAdic]

/-- A natural number with residue $k$ modulo $8$ is congruent to $k$ modulo $8\mathbb{Z}_{(2)}$. -/
private theorem modEightTwoAdic_natCast {n k : ℕ} (h : n % 8 = k) : ModEightTwoAdic n k := by
  unfold ModEightTwoAdic
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 8 * m := ⟨n / 8, by omega⟩
  have e : ((k + 8 * m : ℕ) : ℚ) - ((k : ℤ) : ℚ) = 2 * (2 * (2 * ((m : ℤ) : ℚ))) := by
    push_cast
    ring
  have h2 : padicNorm 2 (2 : ℚ) = 1 / 2 := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    push_cast at this
    rw [this]
    norm_num
  rw [e, padicNorm.mul, padicNorm.mul, padicNorm.mul, h2]
  have hm := padicNorm.of_int (p := 2) (m : ℤ)
  linarith [padicNorm.nonneg (p := 2) (((m : ℤ)) : ℚ)]

/-- The $2$-adic formula for $a = 2^\alpha x_1$, $b = 2^\beta x_2$ with $x_i \equiv k_i$ modulo
$8\mathbb{Z}_{(2)}$, $k_i$ odd. -/
private theorem two_mem_iff {a b x₁ x₂ : ℚ} {k₁ k₂ : ℤ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (h₁ : ModEightTwoAdic x₁ k₁) (h₂ : ModEightTwoAdic x₂ k₂) (α β : ℕ)
    (ha : a = 2 ^ α * x₁) (hb : b = 2 ^ β * x₂) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ quaternionRamifiedPrimes a b ↔
      (-1 : ℤ) ^ ((((k₁ : ZMod 8).val - 1) / 2 * (((k₂ : ZMod 8).val - 1) / 2) +
        α * (((k₂ : ZMod 8).val ^ 2 - 1) / 8) + β * (((k₁ : ZMod 8).val ^ 2 - 1) / 8))) =
        -1 := by
  obtain ⟨u, hu, hur⟩ := exists_unit_of_modEightTwoAdic hk₁ h₁
  obtain ⟨v, hv, hvr⟩ := exists_unit_of_modEightTwoAdic hk₂ h₂
  have hx₁ : x₁ ≠ 0 := by
    rintro rfl
    simp at hu
  have hx₂ : x₂ ≠ 0 := by
    rintro rfl
    simp at hv
  have ha0 : a ≠ 0 := by rw [ha]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hx₁
  have hb0 : b ≠ 0 := by rw [hb]; exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hx₂
  have h := mem_quaternionRamifiedPrimes_iff (Units.mk0 a ha0) (Units.mk0 b hb0)
    ⟨2, Nat.prime_two⟩
  simp only [Units.val_mk0] at h
  refine h.trans ?_
  change padicHilbertSymbol 2 _ _ = -1 ↔ _
  rw [padicHilbertSymbol.eq_formula_two _ _ α β u v (by simp [ha, hu]) (by simp [hb, hv]),
    hur, hvr, Int.natAbs_natCast, Int.natAbs_natCast]

/-! ### Proposition 10(a) -/

private theorem mem_pair_iff {ℓ : Nat.Primes} {m n : ℕ} {hm : m.Prime} {hn : n.Prime} :
    ℓ ∈ ({⟨m, hm⟩, ⟨n, hn⟩} : Set Nat.Primes) ↔ (ℓ : ℕ) = m ∨ (ℓ : ℕ) = n :=
  ⟨fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val),
    fun h => h.imp Subtype.ext Subtype.ext⟩

/-- **$\Delta_{3,3} = \{2, 3\}$.** The quaternion algebra $H_{3,3}$ ramifies exactly at $2$ and
$3$: $(3,3)_2 = -1$ as $3 \equiv 3 \pmod 8$, $(3,3)_3 = (-1)^{(3-1)/2} = -1$, and
$(3,3)_\ell = 1$ at the other primes.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(a), p. 9: "By Observation 5,
$\Delta_{3,3} = \{2, 3\}$ and $\Delta_{2,5} = \{2, 5\}$". -/
theorem quaternionRamifiedPrimes_three_three :
    quaternionRamifiedPrimes 3 3 = {⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩} := by
  ext ℓ
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  refine Iff.trans ?_ mem_pair_iff.symm
  rcases eq_or_ne (ℓ : ℕ) 2 with h2 | h2
  · refine iff_of_true ?_ (Or.inl h2)
    obtain rfl : ℓ = ⟨2, Nat.prime_two⟩ := Subtype.ext h2
    exact (two_mem_iff (k₁ := 3) (k₂ := 3) (by decide) (by decide) (modEightTwoAdic_self 3)
      (modEightTwoAdic_self 3) 0 0 (by norm_num) (by norm_num)).2 (by decide)
  rcases eq_or_ne (ℓ : ℕ) 3 with h3 | h3
  · refine iff_of_true ?_ (Or.inr h3)
    obtain rfl : ℓ = ⟨3, Nat.prime_three⟩ := Subtype.ext h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := mem_quaternionRamifiedPrimes_iff (Units.mk0 3 three_ne_zero)
      (Units.mk0 3 three_ne_zero) ⟨3, Nat.prime_three⟩
    simp only [Units.val_mk0] at h
    refine h.2 ?_
    change padicHilbertSymbol 3 _ _ = -1
    rw [padicHilbertSymbol.eq_formula_of_ne_two (by decide) _ _ 1 1 1 1 (by simp) (by simp)]
    simp only [Int.reduceNeg, mul_one, Nat.add_one_sub_one, Order.lt_two_iff, zero_le,
      Nat.div_self, Nat.cast_one, isUnit_one, Int.natAbs_of_isUnit, pow_one, Units.val_one,
      map_one, ZMod.natCast_val, neg_mul, one_mul, neg_inj]
    rw [show (ZMod.cast (1 : ZMod 3) : ℤ) = 1 from rfl, legendreSym.at_one, mul_one]
  · simp only [h2, h3, or_self, iff_false]
    rw [mem_iff_of_intCast_left ℓ h2 (c := 3) (by norm_num) ?_ three_ne_zero]
    · have e : padicValRat (ℓ : ℕ) (3 : ℚ) = 0 := by
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have e' := padicValRat_natCast_prime (ℓ := (ℓ : ℕ)) (q := 3)
        simp only [h3, ↓reduceIte] at e'
        exact_mod_cast e'
      rw [e]
      simp
    · intro hd
      have h3' := Int.natCast_dvd.1 hd
      exact h3 ((Nat.prime_dvd_prime_iff_eq ℓ.prop Nat.prime_three).1 h3')

/-- **$\Delta_{2,5} = \{2, 5\}$.** The quaternion algebra $H_{2,5}$ ramifies exactly at $2$ and
$5$: $(2,5)_2 = (-1)^{(5^2-1)/8} = -1$, $(2,5)_5 = (2/5) = -1$, and $(2,5)_\ell = 1$ at the other
primes.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(a), p. 9: "By Observation 5,
$\Delta_{3,3} = \{2, 3\}$ and $\Delta_{2,5} = \{2, 5\}$". -/
theorem quaternionRamifiedPrimes_two_five :
    quaternionRamifiedPrimes 2 5 = {⟨2, Nat.prime_two⟩, ⟨5, by decide⟩} := by
  ext ℓ
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine Iff.trans ?_ mem_pair_iff.symm
  rcases eq_or_ne (ℓ : ℕ) 2 with h2 | h2
  · refine iff_of_true ?_ (Or.inl h2)
    obtain rfl : ℓ = ⟨2, Nat.prime_two⟩ := Subtype.ext h2
    exact (two_mem_iff (k₁ := 1) (k₂ := 5) (by decide) (by decide) (modEightTwoAdic_self 1)
      (modEightTwoAdic_self 5) 1 0 (by norm_num) (by norm_num)).2 (by decide)
  have e := padicValRat_natCast_prime (ℓ := (ℓ : ℕ)) (q := 5)
  push_cast at e
  rw [mem_two_iff ℓ h2 (by norm_num), e]
  simp only [h2, false_or]
  split_ifs with h5
  · rw [h5]
    simp
  · simp [h5]

/-- **Proposition 10(a), the Hilbert-symbol input.** $\Delta_{3,3} \cap \Delta_{2,5} = \{2\}$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(a), p. 9:
"$T_{3,3} + T_{2,5} = \bigcap_{l \in \Delta_{3,3} \cap \Delta_{2,5}} \mathbb{Z}_{(l)} =
\mathbb{Z}_{(2)}$". -/
theorem quaternionRamifiedPrimes_three_three_inter_two_five :
    quaternionRamifiedPrimes 3 3 ∩ quaternionRamifiedPrimes 2 5 = {⟨2, Nat.prime_two⟩} := by
  rw [quaternionRamifiedPrimes_three_three, quaternionRamifiedPrimes_two_five]
  ext ℓ
  refine (and_congr mem_pair_iff mem_pair_iff).trans
    ⟨fun h => Subtype.ext (show (ℓ : ℕ) = 2 by omega), fun h => ?_⟩
  have h' : (ℓ : ℕ) = 2 := congrArg Subtype.val h
  exact ⟨Or.inl h', Or.inl h'⟩

/-! ### Proposition 10(b) -/

private theorem ne_two_primes {ℓ : Nat.Primes} (h2 : (ℓ : ℕ) ≠ 2) :
    ℓ ≠ ⟨2, Nat.prime_two⟩ :=
  fun h => h2 (congrArg Subtype.val h)

/-- Let $k < 8$ be odd. Suppose that at every odd prime $\ell$, $\ell \in A$ if and only if
$v_\ell(x)$ is odd and $P(\ell \bmod 8)$, and $\ell \in B$ if and only if $v_\ell(x)$ is odd and
$Q(\ell \bmod 8)$, where for every odd $r < 8$, $P(r)$ and $Q(r)$ both hold exactly when $r = k$.
Then $(A \cap B) \setminus \{2\} = \mathbb{P}^{[k]}(x)$. -/
private theorem inter_diff_two_eq_oddValuationPrimesMod {A B : Set Nat.Primes} {x : ℚ} {k : ℕ}
    (hk : k < 8) (hk2 : k % 2 = 1) (P Q : ℕ → Prop)
    (hA : ∀ (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime], (ℓ : ℕ) ≠ 2 →
      (ℓ ∈ A ↔ Odd (padicValRat (ℓ : ℕ) x) ∧ P ((ℓ : ℕ) % 8)))
    (hB : ∀ (ℓ : Nat.Primes) [Fact (ℓ : ℕ).Prime], (ℓ : ℕ) ≠ 2 →
      (ℓ ∈ B ↔ Odd (padicValRat (ℓ : ℕ) x) ∧ Q ((ℓ : ℕ) % 8)))
    (hPQ : ∀ r < 8, r % 2 = 1 → (P r ∧ Q r ↔ r = k)) :
    (A ∩ B) \ {⟨2, Nat.prime_two⟩} = oddValuationPrimesMod k x := by
  ext ℓ
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  rcases eq_or_ne (ℓ : ℕ) 2 with h2 | h2
  · refine iff_of_false (fun h => h.2 (Subtype.ext h2)) (fun h => ?_)
    have := h.2
    omega
  have hr := hPQ ((ℓ : ℕ) % 8) (Nat.mod_lt _ (by norm_num)) (by have := odd_prime h2; omega)
  rw [Set.mem_sdiff, Set.mem_inter_iff, hA ℓ h2, hB ℓ h2, mem_oddValuationPrimesMod,
    Nat.mod_eq_of_lt hk]
  constructor
  · rintro ⟨⟨⟨hv, hP⟩, -, hQ⟩, -⟩
    exact ⟨hv, hr.1 ⟨hP, hQ⟩⟩
  · rintro ⟨hv, h⟩
    obtain ⟨hP, hQ⟩ := hr.2 h
    exact ⟨⟨⟨hv, hP⟩, hv, hQ⟩, ne_two_primes h2⟩

/-- **Proposition 10(b), $k = 3$: odd primes.** For $p \in \mathbb{Q}^\times$, the odd primes of
$\Delta_{-1,-p} \cap \Delta_{2,-p}$ are exactly $\mathbb{P}^{[3]}(p)$.

Proof: an odd $\ell$ is in $\Delta_{-1,-p}$ iff $v_\ell(p)$ is odd and $\ell \equiv 3, 7 \pmod 8$,
and in $\Delta_{2,-p}$ iff $v_\ell(p)$ is odd and $\ell \equiv 3, 5 \pmod 8$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Definition 7, p. 8 ("$R^{[3]}_p := T_{-1,-p} +
T_{2,-p}$"), and the proof of Proposition 10(b), p. 10: "$\Delta_{-1,-p} \cap \mathbb{P} =
\mathbb{P}^{[3]}(p) \cup \mathbb{P}^{[7]}(p)$, $\Delta_{2,-p} = \mathbb{P}^{[3]}(p) \cup
\mathbb{P}^{[5]}(p) \cup \{2\}$, so $\Delta_{-1,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[3]}(p)$";
this odd part holds for every $p \ne 0$. -/
theorem quaternionRamifiedPrimes_modEight_three_diff_two {p : ℚ} (hp : p ≠ 0) :
    (quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes 2 (-p)) \
      {⟨2, Nat.prime_two⟩} = oddValuationPrimesMod 3 p := by
  refine inter_diff_two_eq_oddValuationPrimesMod (by norm_num) (by norm_num)
    (fun r => r = 3 ∨ r = 7) (fun r => r = 3 ∨ r = 5) (fun ℓ _ h2 => ?_) (fun ℓ _ h2 => ?_)
    (by decide)
  · rw [mem_neg_one_iff ℓ h2 (neg_ne_zero.2 hp), padicValRat.neg]
  · rw [mem_two_iff ℓ h2 (neg_ne_zero.2 hp), padicValRat.neg]

/-- **Proposition 10(b), $k = 5$: odd primes.** For $p \in \mathbb{Q}^\times$, the odd primes of
$\Delta_{-2,-p} \cap \Delta_{2,-p}$ are exactly $\mathbb{P}^{[5]}(p)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Definition 7, p. 8 ("$R^{[5]}_p := T_{-2,-p} +
T_{2,-p}$"), and the proof of Proposition 10(b), p. 10: "$\Delta_{-2,-p} \cap \mathbb{P} =
\mathbb{P}^{[5]}(p) \cup \mathbb{P}^{[7]}(p)$, $\Delta_{2,-p} = \mathbb{P}^{[3]}(p) \cup
\mathbb{P}^{[5]}(p) \cup \{2\}$, so $\Delta_{-2,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[5]}(p)$";
this odd part holds for every $p \ne 0$. -/
theorem quaternionRamifiedPrimes_modEight_five_diff_two {p : ℚ} (hp : p ≠ 0) :
    (quaternionRamifiedPrimes (-2) (-p) ∩ quaternionRamifiedPrimes 2 (-p)) \
      {⟨2, Nat.prime_two⟩} = oddValuationPrimesMod 5 p := by
  refine inter_diff_two_eq_oddValuationPrimesMod (by norm_num) (by norm_num)
    (fun r => r = 5 ∨ r = 7) (fun r => r = 3 ∨ r = 5) (fun ℓ _ h2 => ?_) (fun ℓ _ h2 => ?_)
    (by decide)
  · rw [mem_neg_two_iff ℓ h2 (neg_ne_zero.2 hp), padicValRat.neg]
  · rw [mem_two_iff ℓ h2 (neg_ne_zero.2 hp), padicValRat.neg]

/-- **Proposition 10(b), $k = 7$: odd primes.** For $p \in \mathbb{Q}^\times$, the odd primes of
$\Delta_{-1,-p} \cap \Delta_{-2,p}$ are exactly $\mathbb{P}^{[7]}(p)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Definition 7, p. 8 ("$R^{[7]}_p := T_{-1,-p} +
T_{-2,p}$"), and the proof of Proposition 10(b), p. 10: "$\Delta_{-1,-p} \cap \mathbb{P} =
\mathbb{P}^{[3]}(p) \cup \mathbb{P}^{[7]}(p)$, $\Delta_{-2,p} \cap \mathbb{P} = \mathbb{P}^{[5]}(p)
\cup \mathbb{P}^{[7]}(p) \cup \{2\}$, so $\Delta_{-1,-p} \cap \Delta_{-2,p} = \mathbb{P}^{[7]}(p)$";
this odd part holds for every $p \ne 0$. -/
theorem quaternionRamifiedPrimes_modEight_seven_diff_two {p : ℚ} (hp : p ≠ 0) :
    (quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes (-2) p) \
      {⟨2, Nat.prime_two⟩} = oddValuationPrimesMod 7 p := by
  refine inter_diff_two_eq_oddValuationPrimesMod (by norm_num) (by norm_num)
    (fun r => r = 3 ∨ r = 7) (fun r => r = 5 ∨ r = 7) (fun ℓ _ h2 => ?_)
    (fun ℓ _ h2 => mem_neg_two_iff ℓ h2 hp) (by decide)
  rw [mem_neg_one_iff ℓ h2 (neg_ne_zero.2 hp), padicValRat.neg]

/-- **Proposition 10(b), $k = 3$: the prime 2.** If $p \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, then
$2 \notin \Delta_{-1,-p} \cap \Delta_{2,-p}$.

The proof excludes $2$ from the first factor:
$(-1, -p)_2 = (-1)^{\varepsilon(-1)\varepsilon(-p)} = 1$ with $-p \equiv 5 \pmod 8$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(b), p. 10: "First assume
$p \in \mathbb{Q}^\times$ with $p \equiv 3$ ( mod $8\mathbb{Z}_{(2)}$). … so $\Delta_{-1,-p} \cap
\Delta_{2,-p} = \mathbb{P}^{[3]}(p)$". -/
theorem two_notMem_quaternionRamifiedPrimes_modEight_three {p : ℚ} (h : ModEightTwoAdic p 3) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉
      quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes 2 (-p) := fun hm => by
  exact absurd ((two_mem_iff (k₁ := -1) (k₂ := -3) (by decide) (by decide)
    (modEightTwoAdic_self (-1)) (modEightTwoAdic_neg h) 0 0 (by norm_num) (by ring)).1 hm.1)
    (by decide)

/-- **Proposition 10(b), $k = 5$: the prime 2.** If $p \equiv 5 \pmod{8\mathbb{Z}_{(2)}}$, then
$2 \notin \Delta_{-2,-p} \cap \Delta_{2,-p}$.

The proof excludes $2$ from the first factor:
$(-2, -p)_2 = (-1)^{\varepsilon(-1)\varepsilon(-p) + \omega(-p)} = 1$ with $-p \equiv 3 \pmod 8$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(b), p. 10: "If $p \equiv 5$ (
mod $8\mathbb{Z}_{(2)}$) then … so $\Delta_{-2,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[5]}(p)$". -/
theorem two_notMem_quaternionRamifiedPrimes_modEight_five {p : ℚ} (h : ModEightTwoAdic p 5) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉
      quaternionRamifiedPrimes (-2) (-p) ∩ quaternionRamifiedPrimes 2 (-p) := fun hm => by
  exact absurd ((two_mem_iff (k₁ := -1) (k₂ := -5) (by decide) (by decide)
    (modEightTwoAdic_self (-1)) (modEightTwoAdic_neg h) 1 0 (by norm_num) (by ring)).1 hm.1)
    (by decide)

/-- **Proposition 10(b), $k = 7$: the prime 2.** If $p \equiv 7 \pmod{8\mathbb{Z}_{(2)}}$, then
$2 \notin \Delta_{-1,-p} \cap \Delta_{-2,p}$.

The proof excludes $2$ from the first factor: $(-1, -p)_2 = 1$ with $-p \equiv 1 \pmod 8$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(b), p. 10: "Finally, if
$p \equiv 7$ ( mod $8\mathbb{Z}_{(2)}$) then … so $\Delta_{-1,-p} \cap \Delta_{-2,p} =
\mathbb{P}^{[7]}(p)$". -/
theorem two_notMem_quaternionRamifiedPrimes_modEight_seven {p : ℚ} (h : ModEightTwoAdic p 7) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉
      quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes (-2) p := fun hm => by
  exact absurd ((two_mem_iff (k₁ := -1) (k₂ := -7) (by decide) (by decide)
    (modEightTwoAdic_self (-1)) (modEightTwoAdic_neg h) 0 0 (by norm_num) (by ring)).1 hm.1)
    (by decide)

private theorem ne_zero_of_modEightTwoAdic {p : ℚ} {k : ℤ} (hk : Odd k)
    (h : ModEightTwoAdic p k) : p ≠ 0 := by
  obtain ⟨u, hu, -⟩ := exists_unit_of_modEightTwoAdic hk h
  rintro rfl
  simp at hu

/-- **Proposition 10(b), $k = 3$.** If $p \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$, then
$\Delta_{-1,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[3]}(p)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(b), p. 10: "so
$\Delta_{-1,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[3]}(p)$". -/
theorem quaternionRamifiedPrimes_modEight_three {p : ℚ} (h : ModEightTwoAdic p 3) :
    quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes 2 (-p) =
      oddValuationPrimesMod 3 p := by
  exact (Set.sdiff_singleton_eq_self
    (two_notMem_quaternionRamifiedPrimes_modEight_three h)).symm.trans
    (quaternionRamifiedPrimes_modEight_three_diff_two (ne_zero_of_modEightTwoAdic (by decide) h))

/-- **Proposition 10(b), $k = 5$.** If $p \equiv 5 \pmod{8\mathbb{Z}_{(2)}}$, then
$\Delta_{-2,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[5]}(p)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(b), p. 10: "so
$\Delta_{-2,-p} \cap \Delta_{2,-p} = \mathbb{P}^{[5]}(p)$". -/
theorem quaternionRamifiedPrimes_modEight_five {p : ℚ} (h : ModEightTwoAdic p 5) :
    quaternionRamifiedPrimes (-2) (-p) ∩ quaternionRamifiedPrimes 2 (-p) =
      oddValuationPrimesMod 5 p := by
  exact (Set.sdiff_singleton_eq_self
    (two_notMem_quaternionRamifiedPrimes_modEight_five h)).symm.trans
    (quaternionRamifiedPrimes_modEight_five_diff_two (ne_zero_of_modEightTwoAdic (by decide) h))

/-- **Proposition 10(b), $k = 7$.** If $p \equiv 7 \pmod{8\mathbb{Z}_{(2)}}$, then
$\Delta_{-1,-p} \cap \Delta_{-2,p} = \mathbb{P}^{[7]}(p)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), proof of Proposition 10(b), p. 10: "so
$\Delta_{-1,-p} \cap \Delta_{-2,p} = \mathbb{P}^{[7]}(p)$". -/
theorem quaternionRamifiedPrimes_modEight_seven {p : ℚ} (h : ModEightTwoAdic p 7) :
    quaternionRamifiedPrimes (-1) (-p) ∩ quaternionRamifiedPrimes (-2) p =
      oddValuationPrimesMod 7 p := by
  exact (Set.sdiff_singleton_eq_self
    (two_notMem_quaternionRamifiedPrimes_modEight_seven h)).symm.trans
    (quaternionRamifiedPrimes_modEight_seven_diff_two (ne_zero_of_modEightTwoAdic (by decide) h))

/-! ### Proposition 10(c) -/

/-- **Proposition 10(c): the prime 2.** If $p \equiv 1$ and $q \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$,
then $2 \notin \Delta_{-2p,q}$: with $-2p = 2 \cdot (-p)$, $-p \equiv 7$ and $q \equiv 3 \pmod 8$,
$(-2p, q)_2 = (-1)^{\varepsilon(-p)\varepsilon(q) + \omega(q)} = 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Proposition 10(c), p. 9: "For $p, q \in \mathbb{Q}^\times$
with $p \equiv 1$ ( mod $8\mathbb{Z}_{(2)}$) and $q \equiv 3$ ( mod $8\mathbb{Z}_{(2)}$),
$R^{[1]}_{p,q} = \bigcap_{l \in \mathbb{P}(p,q)} \mathbb{Z}_{(l)}$ where $\mathbb{P}(p, q) :=
\Delta_{-2p,q} \cap \Delta_{2p,q}$". -/
theorem two_notMem_quaternionRamifiedPrimes_neg_two_mul {p q : ℚ} (hp : ModEightTwoAdic p 1)
    (hq : ModEightTwoAdic q 3) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∉ quaternionRamifiedPrimes (-2 * p) q := fun hm =>
  absurd ((two_mem_iff (k₁ := -1) (k₂ := 3) (by decide) (by decide) (modEightTwoAdic_neg hp) hq
    1 0 (by ring) (by ring)).1 hm) (by decide)

/-- An odd prime other than `p` does not divide `2 * p`. -/
private theorem not_dvd_two_mul {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (h2 : ℓ ≠ 2)
    (hp : ℓ ≠ p) : ¬(ℓ : ℤ) ∣ 2 * p := by
  intro h
  have h' : ℓ ∣ 2 * p := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul Fact.out).1 h' with h'' | h''
  · exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h'')
  · exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h'')

/-- **Proposition 10(c), the case of primes.** Let $p \equiv 1 \pmod 8$ and $q \equiv 3 \pmod 8$
be primes with $p$ not a square modulo $q$. Then $\Delta_{-2p,q} \cap \Delta_{2p,q} = \{p\}$.

By quadratic reciprocity $(q/p) = (p/q) = -1$, so $p$ lies in both sets; $2 \notin \Delta_{-2p,q}$
(`Rat.two_notMem_quaternionRamifiedPrimes_neg_two_mul`); $q \notin \Delta_{2p,q}$ as
$(2p/q) = (2/q)(p/q) = (-1)(-1) = 1$; and every other prime has $v_\ell(q) = 0$ and an
$\ell$-unit $2p$. (The preprint's proof lists $\Delta_{-2p,q} = \{p\}$ and
$\Delta_{2p,q} = \{p, q\}$; here $q \notin \Delta_{2p,q}$, so $q$ is not in the intersection, which
is $\{p\}$ as claimed.)

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93;
preprint arXiv:1011.3424v2 (13 Nov 2013), Proposition 10(c), p. 9: "In particular, if $p$ is a
prime $\equiv 1 \bmod 8$ and $q$ is a prime $\equiv 3 \bmod 8$ with $\left(\frac{p}{q}\right) = -1$
then $\mathbb{Z}_{(p)} = R^{[1]}_{p,q}$", with its proof, p. 10: "by quadratic reciprocity,
$\left(\frac{q}{p}\right) = -1$". -/
theorem quaternionRamifiedPrimes_neg_two_mul_inter_two_mul (p q : Nat.Primes)
    (hp : (p : ℕ) % 8 = 1) (hq : (q : ℕ) % 8 = 3) (hpq : ¬IsSquare (((p : ℕ) : ℤ) : ZMod q)) :
    quaternionRamifiedPrimes (-2 * ((p : ℕ) : ℚ)) ((q : ℕ) : ℚ) ∩
      quaternionRamifiedPrimes (2 * ((p : ℕ) : ℚ)) ((q : ℕ) : ℚ) = {p} := by
  have hpp := p.prop
  have hqp := q.prop
  have : Fact (p : ℕ).Prime := ⟨hpp⟩
  have : Fact (q : ℕ).Prime := ⟨hqp⟩
  have hp0 : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have hq0 : ((q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hqp.ne_zero
  have hp2 : (p : ℕ) ≠ 2 := by omega
  have hq2 : (q : ℕ) ≠ 2 := by omega
  have hpq' : (p : ℕ) ≠ q := by omega
  have hLqp : legendreSym q p = -1 := (legendreSym.eq_neg_one_iff q).2 hpq
  have hLpq : legendreSym p q = -1 := by
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (by omega) hq2, hLqp]
  -- odd primes other than `p` are not in `Δ_{2p,q}`
  have hnot : ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 → (ℓ : ℕ) ≠ p →
      ℓ ∉ quaternionRamifiedPrimes (2 * ((p : ℕ) : ℚ)) ((q : ℕ) : ℚ) := by
    intro ℓ h2 hlp hm
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
    rw [mem_iff_of_intCast_left ℓ h2 (c := 2 * (p : ℕ)) (by push_cast; ring)
      (not_dvd_two_mul h2 hlp) hq0] at hm
    rcases eq_or_ne (ℓ : ℕ) q with hlq | hlq
    · obtain rfl : ℓ = q := Subtype.ext hlq
      have h' := hm.2
      rw [legendreSym.mul, legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight, hLqp] at h'
      simp only [hq] at h'
      split_ifs at h' <;> omega
    · rw [padicValRat_natCast_prime] at hm
      simp only [hlq, ↓reduceIte] at hm
      exact absurd hm.1 (by simp)
  -- `p` is in both sets
  have hmem : ∀ s : ℤ, s = 2 ∨ s = -2 →
      p ∈ quaternionRamifiedPrimes (s * ((p : ℕ) : ℚ)) ((q : ℕ) : ℚ) := by
    intro s hs
    have hs' : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hs0 : (s : ℚ) * (p : ℕ) ≠ 0 := mul_ne_zero hs' hp0
    have hcomm : quaternionRamifiedPrimes (s * ((p : ℕ) : ℚ)) ((q : ℕ) : ℚ) =
        quaternionRamifiedPrimes ((q : ℕ) : ℚ) (s * ((p : ℕ) : ℚ)) := by
      ext ℓ
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
      have h₁ := mem_quaternionRamifiedPrimes_iff (Units.mk0 _ hs0) (Units.mk0 _ hq0) ℓ
      have h₂ := mem_quaternionRamifiedPrimes_iff (Units.mk0 _ hq0) (Units.mk0 _ hs0) ℓ
      simp only [Units.val_mk0] at h₁ h₂
      rw [h₁, h₂]
      simp only [padicHilbertSymbol]
      rw [hilbertSymbol.comm]
    rw [hcomm, mem_iff_of_intCast_left p hp2 (c := (q : ℕ)) (by push_cast; rfl) ?_ hs0]
    · refine ⟨?_, hLpq⟩
      rw [padicValRat.mul hs' hp0, padicValRat.self hpp.one_lt]
      have e : padicValRat (p : ℕ) ((2 : ℕ) : ℚ) = 0 := by
        rw [padicValRat_natCast_prime]
        simp [hp2]
      have hsv : padicValRat (p : ℕ) (s : ℚ) = 0 := by
        rcases hs with rfl | rfl
        · rw [show ((2 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) by norm_num]
          exact e
        · rw [show ((-2 : ℤ) : ℚ) = -((2 : ℕ) : ℚ) by norm_num, padicValRat.neg, e]
      rw [hsv, zero_add]
      exact odd_one
    · intro hd
      have h' : (p : ℕ) ∣ q := by exact_mod_cast hd
      exact hpq' ((Nat.prime_dvd_prime_iff_eq hpp hqp).1 h')
  ext ℓ
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2'⟩
    rcases eq_or_ne (ℓ : ℕ) 2 with hl2 | hl2
    · obtain rfl : ℓ = ⟨2, Nat.prime_two⟩ := Subtype.ext hl2
      exact absurd h1 (two_notMem_quaternionRamifiedPrimes_neg_two_mul
        (modEightTwoAdic_natCast hp) (modEightTwoAdic_natCast hq))
    · by_contra hlp
      exact hnot ℓ hl2 (fun h => hlp (Subtype.ext h)) h2'
  · rintro rfl
    have h1 := hmem (-2) (Or.inr rfl)
    have h2' := hmem 2 (Or.inl rfl)
    push_cast at h1 h2'
    exact ⟨h1, h2'⟩

end Rat
