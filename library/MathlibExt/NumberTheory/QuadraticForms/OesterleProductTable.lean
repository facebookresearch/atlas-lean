/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleProductLowerBound

/-!
# Oesterlé's table of lower bounds for his product

The factor $1 - \lfloor 2\sqrt p \rfloor / (p + 1)$ of Oesterlé's product is $\tfrac13$,
$\tfrac14$, $\tfrac13$, $\tfrac38$ at $p = 2, 3, 5, 7$ and at least $\tfrac12$ at every other
prime. So the product over a set of at most $k$ primes is at least `OesterleTwoAdic.tableBound k`:
$1, \tfrac14, \tfrac1{12}, \tfrac1{36}$ for $k = 0, 1, 2, 3$ and $\tfrac16\, 2^{-k}$ for $k \ge 4$
(`MetaMathlibExt.OesterleTwoAdic.tableBound_le_prod_factor`). These are the constants of
Oesterlé's 2-adic consequences of his Théorème 1 (`OesterleTheoremOneTwoAdic`).
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

namespace OesterleTwoAdic

open OesterleProduct (floor_two_mul_sqrt_eq half_le_factor eleven_le_of_prime)

/-- Oesterlé's table of lower bounds: a lower bound of the product of
$1 - \lfloor 2\sqrt p \rfloor / (p + 1)$ over a set of at most $k$ primes, namely $1$,
$\tfrac14$, $\tfrac1{12}$, $\tfrac1{36}$ for $k = 0, 1, 2, 3$ and
$\tfrac16 \left(\tfrac12\right)^k$ for $k \ge 4$ (`tableBound_le_prod_factor`). -/
noncomputable def tableBound : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 4
  | 2 => 1 / 12
  | 3 => 1 / 36
  | k + 4 => 1 / 6 * (1 / 2) ^ (k + 4)

/-- The factor `1 - ⌊2√p⌋/(p + 1)` is at least `1/3` at every prime `p ≠ 3`: it is `1/3`, `1/3`,
`3/8` at `p = 2, 5, 7` and at least `1/2` from `11` on. -/
private theorem third_le_floor_sqrt_factor {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    1 / 3 ≤ 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) := by
  by_cases h2 : p = 2
  · subst h2; rw [floor_two_mul_sqrt_eq 2 2 (by norm_num) (by norm_num)]; norm_num
  by_cases h5 : p = 5
  · subst h5; rw [floor_two_mul_sqrt_eq 5 4 (by norm_num) (by norm_num)]; norm_num
  by_cases h7 : p = 7
  · subst h7; rw [floor_two_mul_sqrt_eq 7 5 (by norm_num) (by norm_num)]; norm_num
  have := half_le_factor p (eleven_le_of_prime hp h2 h3 h5 h7)
  linarith

/-- The lower bound for the factor at a prime `p`, tripled: `3/4` at `p = 3` and `1` otherwise. -/
private noncomputable def tripledLowerFactor (p : ℕ) : ℝ :=
  if p = 3 then 3 / 4 else 1

private theorem tripledLowerFactor_nonneg (p : ℕ) : 0 ≤ tripledLowerFactor p := by
  unfold tripledLowerFactor; split_ifs <;> norm_num

private theorem tripledLowerFactor_le {p : ℕ} (hp : p.Prime) :
    tripledLowerFactor p ≤ 3 * (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  unfold tripledLowerFactor
  split_ifs with h3
  · subst h3; rw [floor_two_mul_sqrt_eq 3 3 (by norm_num) (by norm_num)]; norm_num
  · have := third_le_floor_sqrt_factor hp h3
    linarith

/-- **The product bound for small sets of primes.** For a finite set $P$ of primes,
$$\prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)
  \ge \frac34 \left(\frac13\right)^{|P|}.$$
The factor is $\tfrac14$ at $p = 3$ and at least $\tfrac13$ at every other prime ($\tfrac13$,
$\tfrac13$, $\tfrac38$ at $p = 2, 5, 7$ and at least $\tfrac12$ from $11$ on). For $|P| = 1, 2, 3$
this is Oesterlé's $\tfrac14$, $\tfrac1{12}$, $\tfrac1{36}$.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, for the values of the factors
at $p = 2, 3, 5, 7$ and the bound $\tfrac12$ for $p \ge 11$. -/
theorem three_quarters_mul_third_pow_card_le_prod_floor_sqrt (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (3 / 4 : ℝ) * (1 / 3) ^ P.card ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun p => 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) with hf
  have hsplit : ∏ p ∈ P, f p = (1 / 3) ^ P.card * ∏ p ∈ P, (3 * f p) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow]
    norm_num
  have hcmp : ∏ p ∈ P, tripledLowerFactor p ≤ ∏ p ∈ P, (3 * f p) :=
    Finset.prod_le_prod₀ (fun p _ => tripledLowerFactor_nonneg p)
      (fun p hp => tripledLowerFactor_le (hP p hp))
  have hq : 3 / 4 ≤ ∏ p ∈ P, tripledLowerFactor p := by
    by_cases h3 : 3 ∈ P
    · rw [← Finset.mul_prod_erase P _ h3]
      have hrest : ∏ p ∈ P.erase 3, tripledLowerFactor p = 1 :=
        Finset.prod_eq_one fun p hp => by
          simp [tripledLowerFactor, Finset.ne_of_mem_erase hp]
      rw [hrest]
      simp [tripledLowerFactor]
    · have hall : ∏ p ∈ P, tripledLowerFactor p = 1 :=
        Finset.prod_eq_one fun p hp => by
          have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
          simp [tripledLowerFactor, hp3]
      rw [hall]
      norm_num
  rw [hsplit]
  have hpow : (0 : ℝ) ≤ (1 / 3) ^ P.card := by positivity
  rw [mul_comm (3 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hq.trans hcmp) hpow

/-- `tableBound k` is positive. -/
theorem tableBound_pos (k : ℕ) : 0 < tableBound k := by
  match k with
  | 0 => norm_num [tableBound]
  | 1 => norm_num [tableBound]
  | 2 => norm_num [tableBound]
  | 3 => norm_num [tableBound]
  | k + 4 =>
    rw [tableBound]
    positivity

/-- **Oesterlé's table.** For a finite set $P$ of at most $k$ primes,
$$\mathrm{tableBound}(k) \le
  \prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$
where $\mathrm{tableBound}(k)$ is $1, \tfrac14, \tfrac1{12}, \tfrac1{36}$ for $k = 0, 1, 2, 3$ and
$\tfrac16 \left(\tfrac12\right)^k$ for $k \ge 4$, obtained from the four exceptional factor values
and the lower bound $\tfrac12$ at every remaining prime.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323, pp. 310–311, whose factors at
$p = 2, 3, 5, 7$ and bound for $p \ge 11$ give the constants $1, 4, 12, 36$ of his implications;
for $k \ge 4$, Guy Fowler, arXiv:2405.06456v2, proof of Proposition 2.6, p. 8. -/
theorem tableBound_le_prod_factor (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {k : ℕ}
    (hk : P.card ≤ k) :
    tableBound k ≤ ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  have key3 : ∀ j : ℕ, P.card ≤ j → (3 / 4 : ℝ) * (1 / 3) ^ j ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
      (by norm_num)).trans (three_quarters_mul_third_pow_card_le_prod_floor_sqrt P hP)
  have key6 : ∀ j : ℕ, P.card ≤ j → (1 / 6 : ℝ) * (1 / 2) ^ j ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
      (by norm_num)).trans (sixth_mul_half_pow_card_le_prod_floor_sqrt P hP)
  match k, hk with
  | 0, hk =>
    have hP0 : P = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    subst hP0
    simp [tableBound]
  | 1, hk =>
    calc tableBound 1 = (3 / 4 : ℝ) * (1 / 3) ^ 1 := by norm_num [tableBound]
      _ ≤ _ := key3 1 hk
  | 2, hk =>
    calc tableBound 2 = (3 / 4 : ℝ) * (1 / 3) ^ 2 := by norm_num [tableBound]
      _ ≤ _ := key3 2 hk
  | 3, hk =>
    calc tableBound 3 = (3 / 4 : ℝ) * (1 / 3) ^ 3 := by norm_num [tableBound]
      _ ≤ _ := key3 3 hk
  | k + 4, hk =>
    calc tableBound (k + 4) = (1 / 6 : ℝ) * (1 / 2) ^ (k + 4) := by rw [tableBound]
      _ ≤ _ := key6 (k + 4) hk

end OesterleTwoAdic

end MetaMathlibExt
