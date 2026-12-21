/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherOrderHarmonic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Isolated prime powers in denominators of reciprocal-power sums

Between a prime power and its double, only one denominator contains that prime power.
Consequently one summand has strictly smaller valuation than all the others, for every
positive reciprocal exponent. Reducedness transfers its valuation to the denominator.

## References

* P. Shiu, *The denominators of harmonic numbers*, §2, p. 3, and §3, p. 4,
  [arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2).
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Exact prime power in a higher harmonic denominator.** If $p$ is prime, $a,r\ge1$ and
$p^a\le n<2p^a$, then $v_p(\operatorname{den} H_n^{(r)})=ar$.

Source: P. Shiu, *The denominators of harmonic numbers*, §2, proof of Theorem 1(i)–(ii), p. 3, [arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2); the extension to reciprocal powers is derived here by the same isolated-term argument. -/
public theorem multiplicity_den_higherHarmonic {p a r n : ℕ} [hp : Fact p.Prime]
    (ha : 0 < a) (hr : 0 < r) (hl : p ^ a ≤ n) (hu : n < 2 * p ^ a) :
    multiplicity p (higherHarmonic n r).den = a * r := by
  let f (k : ℕ) : ℚ := if k = 0 then 1 else 1 / (k : ℚ) ^ r
  let s := Icc 1 n
  have hpos (k : ℕ) : 0 < f k := by dsimp [f]; split <;> positivity
  have hval (k : ℕ) (hk : 0 < k) : padicValRat p (f k) = -(r * (multiplicity p k : ℤ)) := by
    simp only [f, hk.ne', ite_false, one_div, padicValRat.inv, padicValRat.pow, padicValRat.of_nat]
  have hP : 0 < p ^ a := pow_pos hp.out.pos _
  have hmem : p ^ a ∈ s := mem_Icc.mpr ⟨hP, hl⟩
  have H : higherHarmonic n r = ∑ i ∈ s, f i := by
    apply sum_congr rfl; intro i hi
    have hh : 0 < i := (mem_Icc.mp hi).1
    simp [f, hh.ne']
  have h₁ : padicValRat p (f (p ^ a)) = -((a * r : ℕ) : ℤ) := by
    rw [hval _ hP, Nat.multiplicity_prime_pow]; push_cast; ring
  have h₂ : padicValRat p (higherHarmonic n r) = padicValRat p (f (p ^ a)) := by
    rw [H, ← sum_erase_add _ _ hmem, add_comm]
    by_cases hs : (s.erase (p ^ a)).Nonempty
    · have hlt := padicValRat.lt_sum_of_lt (p := p) (j := p ^ a) (F := f) hs (fun i hi ↦ by
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        obtain ⟨hi0,hin⟩ := mem_Icc.mp hi
        have hnd : ¬p ^ a ∣ i := by
          rintro ⟨k,rfl⟩
          have h1 : 1 ≤ k := by by_contra! hh; simp [show k = 0 by omega] at hi0
          have h2 : k < 2 := by
            by_contra! hk
            nlinarith only [hin, hu, Nat.mul_le_mul_left (p ^ a) hk]
          simp [show k = 1 by omega] at hne
        have hval' : multiplicity p i < a := by
          apply lt_of_not_ge; intro hh; apply hnd
          exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (by omega : i ≠ 0)).mpr hh
        rw [hval _ hP, hval _ hi0, Nat.multiplicity_prime_pow, neg_lt_neg_iff]
        exact_mod_cast Nat.mul_lt_mul_of_pos_left hval' hr) hpos
      apply padicValRat.add_eq_of_lt _ (hpos _).ne' _ hlt
      · exact (add_pos (hpos _) (sum_pos (fun i _ ↦ hpos i) hs)).ne'
      · exact (sum_pos (fun i _ ↦ hpos i) hs).ne'
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  have h := h₂.trans h₁
  rw [padicValRat_def] at h
  have H0 := (higherHarmonic n r).num_or_den_zero_padicVal hp.out
  have HH := Nat.mul_pos ha hr
  omega

/-- **Large prime divisors of an ordinary harmonic denominator.** Every prime $p$ with
$n/2<p\le n$ divides the reduced denominator of $H_n$, with exponent one.

Source: P. Shiu, *The denominators of harmonic numbers*, §2, proof of Theorem 1(i)–(ii), p. 3,
[arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2); $1/p$ is the isolated term. -/
public theorem prime_dvd_harmonic_den_of_lt_double {p n : ℕ} [Fact p.Prime]
    (hl : p ≤ n) (hu : n < 2 * p) : p ∣ (harmonic n).den ∧ multiplicity p (harmonic n).den = 1 := by
  have h := multiplicity_den_higherHarmonic (p := p) (a := 1) (r := 1) (by decide) (by decide)
    (by simpa using hl) (by simpa using hu)
  rw [higherHarmonic_order_one] at h
  exact ⟨Nat.multiplicity_dvd_of_ne_zero (by omega), h⟩

/-- **Power of two in the reciprocal-square denominator.** For $n\ge2$, the reduced denominator
of $\sum_{k=1}^n 1/k^2$ has $2$-adic exponent $2\lfloor\log_2 n\rfloor$.

Source: P. Shiu, *The denominators of harmonic numbers*, §2, p. 3, [arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2); the reciprocal-square statement is derived here by the isolated-power argument. -/
public theorem multiplicity_two_den_reciprocal_squares (n : ℕ) (hn : 2 ≤ n) :
    multiplicity 2 (higherHarmonic n 2).den = 2 * Nat.log 2 n := by
  have ha : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn
  simpa [Nat.mul_comm] using multiplicity_den_higherHarmonic (p := 2) (r := 2) ha (by decide)
    (Nat.pow_log_le_self _ (by omega : n ≠ 0)) (by
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

end MathlibExt.NumberTheory
