/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Fleck's congruence for alternating binomial sums

The cyclic group ring records the exponent modulo the prime. If $X^p=1$, expanding
$((X-1)+1)^p$ shows that $(X-1)^p$ is divisible by $p(X-1)$. The surviving factor
$X-1$ is why each further block of $p-1$ powers gives another factor of $p$.

## References

* A. Granville, *Binomial coefficients modulo prime powers*, §1, manuscript p. 5, (12).
-/

namespace Nat
open Finset

section Ring

variable {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) {X : A}

include hp

private lemma fleck_step (hX : X ^ p = 1) : (p : A) * (X-1) ∣ (X-1)^p := by
  let z := X-1
  have hsum := add_pow z (1 : A) p
  rw [show z + 1 = X by simp [z], hX, sum_range_succ] at hsum
  simp only [one_pow, mul_one, Nat.choose_self, cast_one] at hsum
  have h₀ : 0 ∈ range p := mem_range.mpr hp.pos
  rw [← sum_erase_add _ _ h₀] at hsum
  simp only [pow_zero, Nat.choose_zero_right, cast_one, one_mul] at hsum
  have h : (p : A) * z ∣ ∑ i ∈ (range p).erase 0, z^i * (p.choose i : A) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hi0, hip⟩ := mem_erase.mp hi
    obtain ⟨c, hc⟩ := hp.dvd_choose_self hi0 (mem_range.mp hip)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    refine ⟨z^k * c, ?_⟩
    rw [hc, Nat.cast_mul, pow_succ]; ring
  have he : z^p = -(∑ i ∈ (range p).erase 0, z^i * (p.choose i : A)) := by
    linear_combination -hsum
  rw [show X-1=z from rfl, he]
  exact dvd_neg.mpr h

private lemma fleck_power (hX : X ^ p = 1) (q : ℕ) :
    (p : A)^q * (X-1) ∣ (X-1)^(1+(p-1)*q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := fleck_step hp hX
    refine ⟨a*b, ?_⟩
    have he : 1 + (p-1)*(q+1) = (1+(p-1)*q) + (p-1) := by ring
    have hz : (X-1) * (X-1)^(p-1) = (X-1)^p := by
      rw [← _root_.pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [he, pow_add, ha, pow_succ]
    linear_combination (p : A)^q * a * (hz.trans hb)

end Ring

/-- **Fleck's congruence.** Let $p$ be prime, $0\le j<p$, and $n>p-1$. Then
$p^{\lfloor(n-1)/(p-1)\rfloor}$ divides the sum of $(-1)^k\binom nk$ over the integers
$0\le k\le n$ with $k\equiv j\pmod p$.

The bound $j<p$ selects the standard representative of the residue class; the proof does not use
this bound.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §1, p. 5, equation (12). -/
public theorem fleck_dvd_sum_choose {p : ℕ} (hp : p.Prime) {j n : ℕ} (_hj : j < p)
    (hn : p - 1 < n) : (p : ℤ)^((n-1)/(p-1)) ∣
      ∑ k ∈ (range (n+1)).filter (fun k => k ≡ j [MOD p]), (-1 : ℤ)^k * n.choose k := by
  let X : AddMonoidAlgebra ℤ (ZMod p) := AddMonoidAlgebra.single 1 1
  have hX : X ^ p = 1 := by simp [X, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.one_def]
  let q := (n-1)/(p-1)
  have hp₁ := hp.one_lt
  have hle : 1 + (p-1)*q ≤ n := by
    have := Nat.mul_div_le (n-1) (p-1)
    dsimp [q]; omega
  have hd : (p : AddMonoidAlgebra ℤ (ZMod p))^q ∣ (X-1)^n := (dvd_mul_right _ _).trans
    ((fleck_power hp hX q).trans (pow_dvd_pow _ hle))
  have hd' : (p : AddMonoidAlgebra ℤ (ZMod p))^q ∣ (-X+1)^n := by
    rw [show -X+1 = -1*(X-1) by ring, mul_pow]; exact hd.mul_left _
  obtain ⟨a, ha⟩ := hd'
  refine ⟨a.coeff (j : ZMod p), ?_⟩
  have hz := congrArg (fun v : AddMonoidAlgebra ℤ (ZMod p) => v.coeff (j : ZMod p)) ha
  change ((-X+1)^n).coeff (j : ZMod p) = ((p : AddMonoidAlgebra ℤ (ZMod p))^q * a).coeff j at hz
  rw [add_pow, ← Nat.cast_pow, AddMonoidAlgebra.coeff_natCast_mul] at hz
  simp only [one_pow, mul_one, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_mul_natCast, Nat.cast_pow] at hz
  rw [← hz, sum_filter]
  apply sum_congr rfl
  intro k _
  have hxk : (-X)^k = AddMonoidAlgebra.single (k : ZMod p) ((-1 : ℤ)^k) := by
    change (-(AddMonoidAlgebra.single (1 : ZMod p) (1 : ℤ)))^k = _
    rw [← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_pow]; simp
  rw [hxk, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hsym : j ≡ k [MOD p] ↔ k ≡ j [MOD p] := ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  simp only [ZMod.natCast_eq_natCast_iff, hsym]
  split_ifs <;> simp

end Nat
