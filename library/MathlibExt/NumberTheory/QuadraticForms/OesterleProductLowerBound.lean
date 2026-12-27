/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GenusTwoRank
public import Mathlib.Analysis.Real.Sqrt

/-!
# A lower bound for Oesterlé's product

For a fundamental discriminant $D < 0$, Oesterlé's effective class number bound carries the product
$\vartheta(|D|) = \prod_{p} \left(1 - \lfloor 2\sqrt p \rfloor / (p + 1)\right)$ over the primes $p$
dividing $|D|$ other than the largest one. Fowler bounds it below by
$\tfrac16\, 2^{-v_2(h(D))}$
(`MetaMathlibExt.oesterle_product_lower_bound`): the product has at most $\omega(D) - 1$ factors,
and $\omega(D) - 1 \le v_2(h(D))$ by genus theory
(`MetaMathlibExt.card_primeFactors_sub_one_le_padicValNat_gaussClassNumber`). Each factor is
$\tfrac13$, $\tfrac14$, $\tfrac13$, $\tfrac38$ for $p = 2, 3, 5, 7$ and at least $\tfrac12$ for
every other prime, so the product over any finite set $P$ of primes is at least
$\tfrac16\, 2^{-|P|}$ (`MetaMathlibExt.OesterleTwoAdic.sixth_mul_half_pow_card_le_prod_floor_sqrt`).
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt

namespace OesterleProduct

/-- For natural numbers $n$ and $k$ with $k^2 \le 4n < (k + 1)^2$,
$\lfloor 2\sqrt n \rfloor = k$. -/
theorem floor_two_mul_sqrt_eq (n k : ℕ) (h1 : k ^ 2 ≤ 4 * n) (h2 : 4 * n < (k + 1) ^ 2) :
    ⌊2 * Real.sqrt n⌋ = k := by
  have hs : 2 * Real.sqrt n = Real.sqrt (4 * n) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [Int.floor_eq_iff, hs]
  constructor
  · push_cast
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast h1
  · push_cast
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast h2

/-- The floor `k = ⌊2√n⌋` is a natural number with `k² ≤ 4n`. -/
private theorem floor_two_mul_sqrt_sq_le (n : ℕ) :
    0 ≤ ⌊2 * Real.sqrt n⌋ ∧ ⌊2 * Real.sqrt n⌋ ^ 2 ≤ 4 * (n : ℤ) := by
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt n := by positivity
  have hk0 : 0 ≤ ⌊2 * Real.sqrt n⌋ := Int.floor_nonneg.2 h0
  refine ⟨hk0, ?_⟩
  have hk : (⌊2 * Real.sqrt n⌋ : ℝ) ≤ 2 * Real.sqrt n := Int.floor_le _
  have hk0' : (0 : ℝ) ≤ (⌊2 * Real.sqrt n⌋ : ℝ) := by exact_mod_cast hk0
  have hsq : ((⌊2 * Real.sqrt n⌋ : ℝ)) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hk0' hk 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact_mod_cast (show ((⌊2 * Real.sqrt n⌋ : ℝ)) ^ 2 ≤ 4 * (n : ℝ) by linarith)

/-- For every natural number $n \ge 11$, Oesterlé's factor $1 - \lfloor 2\sqrt n \rfloor / (n + 1)$
is at least $\tfrac12$. -/
theorem half_le_factor (n : ℕ) (hn : 11 ≤ n) :
    1 / 2 ≤ 1 - (⌊2 * Real.sqrt n⌋ : ℝ) / ((n : ℝ) + 1) := by
  obtain ⟨hk0, hk⟩ := floor_two_mul_sqrt_sq_le n
  have hle : 2 * ⌊2 * Real.sqrt n⌋ ≤ (n : ℤ) + 1 := by
    by_contra h
    push Not at h
    have hn' : (11 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℤ) + 2 ≤ 2 * ⌊2 * Real.sqrt n⌋ := by omega
    have h3 : ((n : ℤ) + 2) ^ 2 ≤ (2 * ⌊2 * Real.sqrt n⌋) ^ 2 :=
      pow_le_pow_left₀ (by omega) h2 2
    rcases eq_or_lt_of_le hn' with h11 | h12
    · have h7 : 7 ≤ ⌊2 * Real.sqrt n⌋ := by omega
      nlinarith
    · nlinarith
  have hle' : 2 * (⌊2 * Real.sqrt n⌋ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : (⌊2 * Real.sqrt n⌋ : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- A prime $p$ other than $2$, $3$, $5$ and $7$ satisfies $p \ge 11$. -/
theorem eleven_le_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra h
  push Not at h
  interval_cases p <;> first
    | exact absurd hp (by decide) | exact (h2 rfl).elim | exact (h3 rfl).elim
    | exact (h5 rfl).elim | exact (h7 rfl).elim

/-- The lower bound for Oesterlé's factor at a prime `p`, doubled: `2/3`, `1/2`, `2/3`, `3/4` at
`p = 2, 3, 5, 7`, and `1` otherwise. -/
private noncomputable def lowerFactor (p : ℕ) : ℝ :=
  if p = 2 then 2 / 3 else if p = 3 then 1 / 2 else if p = 5 then 2 / 3 else
    if p = 7 then 3 / 4 else 1

private theorem lowerFactor_nonneg (p : ℕ) : 0 ≤ lowerFactor p := by
  unfold lowerFactor; split_ifs <;> norm_num

private theorem lowerFactor_le_one (p : ℕ) : lowerFactor p ≤ 1 := by
  unfold lowerFactor; split_ifs <;> norm_num

private theorem lowerFactor_le {p : ℕ} (hp : p.Prime) :
    lowerFactor p ≤ 2 * (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  unfold lowerFactor
  split_ifs with h2 h3 h5 h7
  · subst h2; rw [floor_two_mul_sqrt_eq 2 2 (by norm_num) (by norm_num)]; norm_num
  · subst h3; rw [floor_two_mul_sqrt_eq 3 3 (by norm_num) (by norm_num)]; norm_num
  · subst h5; rw [floor_two_mul_sqrt_eq 5 4 (by norm_num) (by norm_num)]; norm_num
  · subst h7; rw [floor_two_mul_sqrt_eq 7 5 (by norm_num) (by norm_num)]; norm_num
  · have := half_le_factor p (eleven_le_of_prime hp h2 h3 h5 h7)
    linarith

end OesterleProduct

namespace OesterleTwoAdic

open OesterleProduct in
/-- **Fowler's product bound for a finite set of primes.** For a finite set $P$ of primes,
$$\prod_{p \in P} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)
  \ge \frac16 \left(\frac12\right)^{|P|}.$$
The factors are $\tfrac13$, $\tfrac14$, $\tfrac13$, $\tfrac38$ at $p = 2, 3, 5, 7$ and at least
$\tfrac12$ at every other prime, and $\tfrac13 \cdot \tfrac14 \cdot \tfrac13 \cdot \tfrac38 =
\tfrac1{6} \left(\tfrac12\right)^4$.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, read in the preprint
arXiv:2405.06456v2, proof of Proposition 2.6, p. 8; the factor values are Oesterlé's,
*Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exp. 631,
Astérisque 121–122 (1985), 309–323, pp. 310–311. -/
theorem sixth_mul_half_pow_card_le_prod_floor_sqrt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (1 / 6 : ℝ) * (1 / 2) ^ P.card ≤
      ∏ p ∈ P, (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun p => 1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1) with hf
  have hsplit : ∏ p ∈ P, f p = (1 / 2) ^ P.card * ∏ p ∈ P, (2 * f p) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow]
    norm_num
  have hcmp : ∏ p ∈ P, lowerFactor p ≤ ∏ p ∈ P, (2 * f p) :=
    Finset.prod_le_prod₀ (fun p _ => lowerFactor_nonneg p)
      (fun p hp => lowerFactor_le (hP p hp))
  set S : Finset ℕ := {2, 3, 5, 7} with hS
  have hSval : ∏ p ∈ S, lowerFactor p = 1 / 6 := by
    simp [hS, lowerFactor]
    norm_num
  have hPS : ∏ p ∈ P, lowerFactor p = ∏ p ∈ P ∩ S, lowerFactor p := by
    refine (Finset.prod_subset Finset.inter_subset_left fun p hp hn => ?_).symm
    have hpS : p ∉ S := fun h => hn (Finset.mem_inter.2 ⟨hp, h⟩)
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    obtain ⟨h2, h3, h5, h7⟩ := hpS
    simp [lowerFactor, h2, h3, h5, h7]
  have hsub : P ∩ S ⊆ S := Finset.inter_subset_right
  have hsd := Finset.prod_sdiff (f := lowerFactor) hsub
  have hle1 : ∏ p ∈ S \ (P ∩ S), lowerFactor p ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => lowerFactor_nonneg p)
      (fun p _ => lowerFactor_le_one p)
  have hnn : 0 ≤ ∏ p ∈ P ∩ S, lowerFactor p :=
    Finset.prod_nonneg fun p _ => lowerFactor_nonneg p
  have hsixth : 1 / 6 ≤ ∏ p ∈ P, lowerFactor p := by
    rw [hPS, ← hSval, ← hsd]
    nlinarith
  rw [hsplit]
  have hpow : (0 : ℝ) ≤ (1 / 2) ^ P.card := by positivity
  rw [mul_comm (1 / 6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hsixth.trans hcmp) hpow

end OesterleTwoAdic

open OesterleProduct in
/-- **Lower bound for Oesterlé's product.** Let $D < 0$ be a fundamental discriminant, let
$P(|D|)$ be the set of primes dividing $|D|$ other than the largest one, and let $v_2(h(D))$ be the
largest integer $k$ with $2^k \mid h(D)$, where $h(D)$ is the Gauss class number. Then
$$\vartheta(|D|) = \prod_{p \in P(|D|)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right)
  \ge \frac16\, 2^{-v_2(h(D))}.$$
Here $P(|D|)$ is `D.natAbs.primeFactors` with its largest element `D.natAbs.primeFactors.sup id`
erased, $2^{-v_2(h(D))}$ is written $(1/2)^{v_2(h(D))}$ and $v_2(h(D))$ is
`padicValNat 2 (gaussClassNumber D)`.

The proof: $P(|D|)$ has $\omega(D) - 1 \le v_2(h(D))$ elements by genus theory
(`MetaMathlibExt.card_primeFactors_sub_one_le_padicValNat_gaussClassNumber`); the factors are
$\tfrac13$, $\tfrac14$, $\tfrac13$, $\tfrac38$ at $p = 2, 3, 5, 7$ and at least $\tfrac12$ at every
other prime, and $\tfrac13 \cdot \tfrac14 \cdot \tfrac13 \cdot \tfrac38 \cdot 2^{4 - v} =
\tfrac16\, 2^{-v}$. Thus the product over any set of at most $v$ primes is at least
$\tfrac16\, 2^{-v}$.

Source: Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in*
$\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, proof of Proposition 2.6,
p. 615, for the bound and the use of genus theory; Joseph Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exp. 631, Astérisque 121–122 (1985), 309–323,
pp. 310–311, for the product and its factors at $p = 2, 3, 5, 7$ and $p \ge 11$. -/
theorem oesterle_product_lower_bound {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D) :
    (1 / 6 : ℝ) * (1 / 2) ^ padicValNat 2 (gaussClassNumber D) ≤
      ∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  set P := D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id) with hPdef
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hcard : P.card ≤ D.natAbs.primeFactors.card - 1 := by
    rcases D.natAbs.primeFactors.eq_empty_or_nonempty with h | h
    · simp [hPdef, h]
    · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup _ h id
      simp only [id] at heq
      rw [hPdef, heq, Finset.card_erase_of_mem hi]
  have hv : P.card ≤ padicValNat 2 (gaussClassNumber D) :=
    hcard.trans (card_primeFactors_sub_one_le_padicValNat_gaussClassNumber hD)
  have hpow : (1 / 2 : ℝ) ^ padicValNat 2 (gaussClassNumber D) ≤ (1 / 2) ^ P.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hv
  calc (1 / 6 : ℝ) * (1 / 2) ^ padicValNat 2 (gaussClassNumber D)
      ≤ (1 / 6) * (1 / 2) ^ P.card := by gcongr
    _ ≤ _ := OesterleTwoAdic.sixth_mul_half_pow_card_le_prod_floor_sqrt P hPprime

end MetaMathlibExt
