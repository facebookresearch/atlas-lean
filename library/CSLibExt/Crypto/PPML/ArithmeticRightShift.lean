/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
public import CSLibExt.Crypto.PPML.ShareDivision

/-!
# Exact carry correction for signed right shift

Specializing the public-divisor identity to powers of two leaves a signed-wrap term and one
low carry. For a fixed reconstructed word this carry has an exact count over first shares.
The module proves arithmetic identities, not an implementation of a secure protocol.
-/

namespace Cslib.Crypto.PPML.ShareDivision


private theorem divisor_shift {n d : ℕ} (hd : 0 < d) (hn : d < n) (hdiv : d ∣ n)
    {a x y : ZMod n} (ha : x + y = a) :
    rdiv x d + rdiv y d + ((corr a x y * ((n : ℤ) / d) +
      (if d ≤ x.val % d + y.val % d then 1 else 0) : ℤ) : ZMod n) = rdiv a d := by
  have pos : (0 : ℤ) < d := by exact_mod_cast hd
  have zero : (n : ℤ) % d = 0 := by exact_mod_cast Nat.mod_eq_zero_of_dvd hdiv
  have gen := rdiv_add_rdiv_add_correction pos (by exact_mod_cast hn) ha
  have div0 (z : ZMod n) : ((z.val : ℤ) % d).fdiv d = 0 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ pos.le]
    exact Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ pos.ne') (Int.emod_lt_of_pos _ pos)
  simp only [shareQuotients, comparisonCount, remainderSum, zero, mul_zero, sub_zero, div0,
    zero_add] at gen
  have lo := Int.emod_nonneg (x.val : ℤ) pos.ne'
  have lo' := Int.emod_nonneg (y.val : ℤ) pos.ne'
  have cmp : (d ≤ x.val % d + y.val % d) ↔ (d : ℤ) ≤ (x.val : ℤ) % d + (y.val : ℤ) % d := by
    exact_mod_cast Iff.rfl
  rw [← gen]; congr 2
  split_ifs <;> omega


/-- **Exact arithmetic right shift of two additive shares.** For `0 < s < ℓ` and
`a₀ + a₁ = a` in `ZMod (2 ^ ℓ)`, arithmetic right shift is `rdiv x ((2 : ℤ) ^ s)`:
divide the signed two's-complement lift by `2 ^ s`, rounding toward negative infinity,
then reduce modulo `2 ^ ℓ`. The unsigned low part of share `aᵦ` is `aᵦ.val % 2 ^ s`.

The signed wrap-around correction `corr a a₀ a₁` is `-1` when `a` is negative and both
shares are nonnegative, `1` when `a` is nonnegative and both shares are negative, and
`0` otherwise; negativity means the unsigned lift is at least `2 ^ (ℓ - 1)`.
The sum of the shifted shares, `corr · 2 ^ (ℓ - s)`, and the low-part carry equals
the shift of `a` exactly, for every pair of shares, with no failure event or `±1` error.
This is the power-of-two specialization of `rdiv_add_rdiv_add_correction`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*,
[arXiv:2010.06457v1](https://arxiv.org/abs/2010.06457v1), rendered p. 8,
§4.1.1, Corollary 4.2 and Algorithm 5; ACM CCS 2020, DOI 10.1145/3372297.3417274. -/
public theorem rdiv_pow_two_add_rdiv_pow_two_add_correction
    (ℓ s : ℕ) (hs : 0 < s) (hsℓ : s < ℓ) (a a₀ a₁ : ZMod (2 ^ ℓ))
    (ha : a₀ + a₁ = a) :
    rdiv a₀ ((2 : ℤ) ^ s) + rdiv a₁ ((2 : ℤ) ^ s) +
        ((corr a a₀ a₁ * (2 : ℤ) ^ (ℓ - s) +
          (if 2 ^ s ≤ a₀.val % 2 ^ s + a₁.val % 2 ^ s then 1 else 0) : ℤ) :
          ZMod (2 ^ ℓ)) =
      rdiv a ((2 : ℤ) ^ s) := by
  have hd : 0 < 2 ^ s := Nat.zero_lt_one.trans (Nat.one_lt_two_pow hs.ne')
  have hn : (2 : ℕ) ^ s < 2 ^ ℓ := Nat.pow_lt_pow_right (by decide) hsℓ
  have split : 2 ^ ℓ = 2 ^ (ℓ - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hsℓ.le]
  have cancel : ((2 ^ ℓ : ℕ) : ℤ) / ((2 ^ s : ℕ) : ℤ) = 2 ^ (ℓ - s) := by
    rw [split]; push_cast; exact Int.mul_ediv_cancel _ (by positivity)
  have eq := divisor_shift hd hn (pow_dvd_pow 2 hsℓ.le) ha
  rw [cancel] at eq
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using eq

/-- **The low carry can be read from one share and the reconstructed residue.** For a divisor
$d>0$ of a positive modulus $n$, the two low remainders sum to at least $d$ precisely when the first
share's remainder is larger than the reconstructed word's. Equality does not generate a carry.

Source: Rathee et al., [§4.1.1, Corollary 4.2](https://arxiv.org/pdf/2010.06457v1#page=8),
for the sum-of-low-parts indicator in the power-of-two shift. The threshold formulation for
any divisor of the modulus is derived here. -/
public theorem low_carry_iff {n d : ℕ} [NeZero n] (hd : 0 < d) (dvd : d ∣ n)
    {a x y : ZMod n} (sum : x + y = a) :
    d ≤ x.val % d + y.val % d ↔ a.val % d < x.val % d := by
  have hx := Nat.mod_lt x.val hd
  have hy := Nat.mod_lt y.val hd
  have eq : a.val % d = (x.val % d + y.val % d) % d := by
    rw [← sum, ZMod.val_add, Nat.mod_mod_of_dvd _ dvd, Nat.add_mod]
  rw [eq]
  by_cases h : x.val % d + y.val % d < d
  · rw [Nat.mod_eq_of_lt h]; omega
  · have sub : (x.val % d + y.val % d) % d = x.val % d + y.val % d - d :=
      (Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)).trans (Nat.mod_eq_of_lt (by omega))
    rw [sub]; omega

private theorem count_low (q d z : ℕ) (hz : z < d) :
    ((Finset.range (q * d)).filter (fun x => z < x % d)).card = q * (d - 1 - z) := by
  have chunk : (∑ j ∈ Finset.range d, if z < j % d then 1 else 0) = d - 1 - z := by
    have filt : (Finset.range d).filter (fun j => z < j % d) = Finset.Ico (z + 1) d := by
      ext j; by_cases h : j < d <;> simp [Finset.mem_Ico, Finset.mem_range, Nat.mod_eq_of_lt, *]
    rw [← Finset.sum_filter, filt, Finset.sum_const, Nat.card_Ico]; simp; omega
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    simpa only [Nat.mul_add_mod_self_right] using chunk

/-- **Exact number of first shares requiring the low carry.** Let $n>0$. Fix the reconstructed
residue $a$ modulo $n$ and let its first share range over the $n$ possible unsigned representatives;
the other share is forced. For a positive divisor $d$ of $n$, exactly
$(n/d)(d-1-(a\bmod d))$ representatives trigger the low-part correction. In particular,
when the low part of $a$ is maximal the carry never occurs.

Source: Rathee et al., [§4.1.1, Corollary 4.2](https://arxiv.org/pdf/2010.06457v1#page=8),
for the low carry in signed truncation. The fixed-input count and divisor generalization are
derived here, not a security or communication guarantee. -/
public theorem card_low_carry {n d : ℕ} [NeZero n] (hd : 0 < d) (dvd : d ∣ n) (a : ZMod n) :
    ((Finset.range n).filter fun (x : ℕ) => d ≤ x % d + (a - (x : ZMod n)).val % d).card =
      (n / d) * (d - 1 - a.val % d) := by
  have same : (Finset.range n).filter (fun x : ℕ => d ≤ x % d + (a - (x : ZMod n)).val % d) =
      (Finset.range n).filter (fun x => a.val % d < x % d) := by
    apply Finset.filter_congr; intro x hx
    have eq := low_carry_iff hd dvd (x := (x : ZMod n)) (y := a - x) (a := a) (by abel)
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)] using eq
  rw [same]
  convert count_low (n / d) d (a.val % d) (Nat.mod_lt _ hd) using 2; rw [Nat.div_mul_cancel dvd]

/-- **The low carry is the entire residual error once signed wrap is corrected.** For a
positive proper divisor $d$ of the modulus, combining the two floor quotients and the
signed-wrap term is exact precisely when the first share's low remainder does not exceed
the reconstructed remainder. Otherwise that partial reconstruction is exactly one below
the required quotient in the residue ring.

Source: Rathee et al., [§4.1, Theorem 4.1, and §4.1.1, Corollary 4.2](https://arxiv.org/pdf/2010.06457v1#page=8),
for the two-share corrections. The exact failure criterion for omitting only the low carry
is derived here for divisors of the modulus. -/
public theorem wrap_corrected_quotient {n d : ℕ} (hd : 0 < d) (hn : d < n) (dvd : d ∣ n)
    {a x y : ZMod n} (ha : x + y = a) :
    let partialQ := rdiv x d + rdiv y d + ((corr a x y * ((n : ℤ) / d) : ℤ) : ZMod n)
    (partialQ = rdiv a d ↔ x.val % d ≤ a.val % d) ∧
      (a.val % d < x.val % d → partialQ = rdiv a d - 1) := by
  intro partialQ
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have exactQ := divisor_shift hd hn dvd ha
  have carry := low_carry_iff hd dvd ha
  by_cases h : d ≤ x.val % d + y.val % d
  · have low := carry.mp h
    simp only [h, ite_true, Int.cast_add, Int.cast_one, ← add_assoc] at exactQ
    change partialQ + 1 = rdiv a d at exactQ
    refine ⟨⟨fun eq => ?_, fun le => (low.not_ge le).elim⟩, fun _ => eq_sub_of_add_eq exactQ⟩
    have bad : (1 : ZMod n) = 0 := add_left_cancel (exactQ.trans (eq.symm.trans (add_zero _).symm))
    exact (one_ne_zero bad).elim
  · have low : x.val % d ≤ a.val % d := Nat.le_of_not_lt (fun lt => h (carry.mpr lt))
    simp only [h, ite_false, add_zero] at exactQ
    exact ⟨⟨fun _ => low, fun _ => exactQ⟩, fun lt => (low.not_gt lt).elim⟩

/-- **Exact fixed-input error rate for dropping just the low carry.** Choose the first share
uniformly among the $n$ unsigned representatives and fix the reconstructed input; the second
share is then determined. For a positive proper divisor $d$ of $n$, the fraction of incorrect
wrap-corrected quotients is $(d-1-(a\bmod d))/d$. The signed-wrap correction is retained.

Source: Rathee et al., [§4.1.1, Corollary 4.2](https://arxiv.org/pdf/2010.06457v1#page=8),
for the exact shift with both corrections. The conditional rate for dropping one correction
is derived here; it is not a failure rate of the source's exact shift. -/
public theorem fraction_incorrect_without_low_carry {n d : ℕ} (hd : 0 < d) (hn : d < n)
    (dvd : d ∣ n) (a : ZMod n) :
    let wrong := (Finset.range n).filter fun x : ℕ =>
      let y := a - (x : ZMod n)
      rdiv (x : ZMod n) d + rdiv y d + ((corr a (x : ZMod n) y * ((n : ℤ) / d) : ℤ) : ZMod n) ≠
        rdiv a d
    (wrong.card : ℚ) / n = ((d - 1 - a.val % d : ℕ) : ℚ) / d := by
  intro wrong
  let _ : NeZero n := ⟨by omega⟩
  have eq : wrong = (Finset.range n).filter
      (fun x : ℕ => d ≤ x % d + (a - (x : ZMod n)).val % d) := by
    apply Finset.filter_congr; intro x hx
    have sum : (x : ZMod n) + (a - x) = a := by abel
    have exactQ := (wrap_corrected_quotient hd hn dvd sum).1
    have carry := low_carry_iff hd dvd sum
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)] using
      (not_congr exactQ).trans (Nat.not_le.trans carry.symm)
  rw [eq, card_low_carry hd dvd]
  have npos : (0 : ℚ) < n := by exact_mod_cast (hd.trans hn)
  have dpos : (0 : ℚ) < d := by exact_mod_cast hd
  apply (div_eq_div_iff npos.ne' dpos.ne').mpr
  have factor : ((n / d : ℕ) : ℚ) * d = n := by exact_mod_cast Nat.div_mul_cancel dvd
  push_cast
  linear_combination ((d - 1 - a.val % d : ℕ) : ℚ) * factor

end Cslib.Crypto.PPML.ShareDivision
