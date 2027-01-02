/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.ResidueCoverage
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.OneModDivisorDensity.CharacterPrimeSum
import MathlibExt.NumberTheory.OneModDivisorDensity.CharacterMoment
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Average number of uncovered residue classes

The normalized character second moment, averaged over the nonprincipal characters, bounds the
mean number of missing classes on integers admitting sufficiently many subset products.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real

/-- **Reduced primes up to a cutoff.** For $m\in\mathbb N$ and $Y\in\mathbb R$, these are the
primes $p\le Y$ coprime to $m$. -/
@[expose] public noncomputable def reducedPrimes (m : ℕ) (Y : ℝ) : Finset ℕ :=
  (⌊Y⌋₊).primesLE.filter (·.Coprime m)

/-- **Missing residues above a divisor budget.** For a finite set $S$, put $S_n=\{p\in S:p\mid n\}$.
When $2^{|S_n|}\ge H$, take the uncovered reduced residues for $S_n$ modulo $m$;
otherwise take the empty set. -/
@[expose] public noncomputable def missingAbove (m : ℕ) (s : Finset ℕ) (H : ℝ) (n : ℕ) :=
  let u := s.filter (· ∣ n)
  if H ≤ (2 : ℝ) ^ u.card then uncoveredResidues m u else ∅

private theorem char_product_le {m : ℕ} (hm : 2 ≤ m) {Y : ℝ} (hY : 3 ≤ Y)
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    ∏ p ∈ reducedPrimes m Y, (1 + (χ p).re / p) ≤ exp 10 * (2 + log m) := by
  have he : (∑ p ∈ reducedPrimes m Y, (χ p).re / p) = ∑ p ∈ (⌊Y⌋₊).primesLE, (χ p).re / p := by
    apply sum_subset (filter_subset ..)
    intro p hp hx
    have hn : ¬p.Coprime m := fun h ↦ hx (mem_filter.mpr ⟨hp, h⟩)
    rw [χ.map_nonunit (fun h ↦ hn ((ZMod.isUnit_iff_coprime p m).mp h))]
    simp
  calc
    _ ≤ ∏ p ∈ reducedPrimes m Y, exp ((χ p).re / p) := by
      apply prod_le_prod₀
      · intro p hp
        have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
        have hr := (neg_le_abs (χ p).re).trans ((Complex.abs_re_le_norm _).trans (χ.norm_le_one p))
        have hh : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
        have hu : (-1 : ℝ) ≤ (χ p).re / p := (le_div_iff₀ (zero_lt_one.trans hh)).mpr (by linarith)
        linarith
      · intro p _
        simpa only [add_comm] using add_one_le_exp ((χ p).re / p)
    _ = _ := (exp_sum ..).symm
    _ ≤ exp (log (2 + log m) + 10) := exp_le_exp.mpr (he ▸ sum_re_char_prime_div_le hm hχ hY)
    _ = _ := by rw [exp_add, exp_log (by linarith [log_natCast_nonneg m]), mul_comm]

/-- **Mean uncovered residue count.** For $m\ge2$, $Y\ge3$, and $H>0$, take $S$ to be the primes
up to $Y$ coprime to $m$ and $Q>0$ a multiple of their product. The mean over $0\le n<Q$ of the
number of missing residues above budget $H$ is at most $\varphi(m)^2e^{10}(2+\log m)/H$. -/
public theorem mean_missingAbove_le {m Q : ℕ} (hm : 2 ≤ m) (hQ : 0 < Q) {Y H : ℝ}
    (hY : 3 ≤ Y) (hH : 0 < H) (hd : (∏ p ∈ reducedPrimes m Y, p) ∣ Q) :
    (∑ n ∈ range Q, ((missingAbove m (reducedPrimes m Y) H n).card : ℝ)) / Q ≤
      (m.totient : ℝ) ^ 2 * exp 10 * (2 + log m) / H := by
  classical
  let instMod : NeZero m := ⟨by omega⟩
  let s := reducedPrimes m Y
  let u (n : ℕ) := s.filter (· ∣ n)
  let D (n : ℕ) := (2 : ℝ) ^ (u n).card
  let g (χ : DirichletCharacter ℂ m) (n : ℕ) := ‖∏ p ∈ u n, (1 + χ p)‖^2 / D n
  let chars := (univ : Finset (DirichletCharacter ℂ m)).erase 1
  have hD (n : ℕ) : 0 < D n := pow_pos (by norm_num) _
  have hc (p : ℕ) (hp : p ∈ s) : p.Coprime m := (mem_filter.mp hp).2
  have hprime (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hpt (n : ℕ) : ((missingAbove m s H n).card : ℝ) * H ≤ m.totient * ∑ χ ∈ chars, g χ n := by
    change (↑(if H ≤ D n then uncoveredResidues m (u n) else ∅).card : ℝ) * H ≤ _
    by_cases hx : H ≤ D n
    · simp only [hx, ite_true]
      apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
      dsimp only [g]
      rw [← sum_div, ← mul_div_assoc, le_div_iff₀ (hD n), mul_assoc, ← sq]
      have he : ((uncoveredResidues m (u n)).card : ℝ) * ((2 : ℝ) ^ (u n).card) ^ 2 ≤
          (m.totient : ℝ) * ∑ χ ∈ chars, ‖∏ p ∈ u n, (1 + χ p)‖^2 :=
        uncovered_mul_sq_le (u n) (fun p hp ↦ hc p (mem_filter.mp hp).1)
      exact he
    · simp only [hx, ite_false, card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun χ _ ↦ div_nonneg (sq_nonneg _) (hD n).le)
  have hmean (χ : DirichletCharacter ℂ m) (hx : χ ∈ chars) : (∑ n ∈ range Q, g χ n) ≤
      exp 10 * (2 + log m) * Q := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hQ)).mp
    exact (mean_divisor_character_sq hprime hc hQ hd χ).trans_le (char_product_le hm hY
      (mem_erase.mp hx).1)
  have hsum := sum_le_sum (s := range Q) (fun n _ ↦ hpt n)
  rw [← sum_mul, ← mul_sum, sum_comm] at hsum
  have hcard : (chars.card : ℝ) ≤ m.totient := by
    have he := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
    rw [Nat.card_eq_fintype_card] at he
    exact_mod_cast card_erase_le.trans_eq ((card_univ.trans he) : (univ : Finset
      (DirichletCharacter ℂ m)).card = m.totient)
  have hle := sum_le_sum (s := chars) hmean
  rw [sum_const, nsmul_eq_mul] at hle
  have hcoef : 0 ≤ exp 10 * (2 + log m) * Q := by positivity
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left
    (hle.trans (mul_le_mul_of_nonneg_right hcard hcoef)) (Nat.cast_nonneg _))
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hQ) hH]
  linarith

end MathlibExt.NumberTheory.OneModDivisorDensity
