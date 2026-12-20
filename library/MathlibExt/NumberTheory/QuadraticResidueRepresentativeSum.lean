/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith

/-!
# Sum of least positive square residues

## References

* C. Aebi and G. Cairns, [*Sums of quadratic residues and nonresidues*](https://arxiv.org/pdf/1512.00896v1),
  2 December 2015, abstract, p. 1.
-/

namespace ZMod

open Finset

/-- **Sum of the quadratic residues.** If $p$ is prime and $p\equiv1\pmod4$, the sum in the
integers of the least positive representatives of the nonzero squares modulo $p$ is $p(p-1)/4$.

Source: C. Aebi and G. Cairns, [*Sums of quadratic residues and nonresidues*](https://arxiv.org/pdf/1512.00896v1#page=1),
abstract, p. 1, for equality of the residue and nonresidue sums; their common value is derived
here. -/
public theorem four_mul_sum_val_quadratic_residues {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    4 * (∑ x : ZMod p with quadraticChar (ZMod p) x = 1, (x.val : ℤ)) = (p : ℤ) * (p - 1) := by
  classical
  let χ := quadraticChar (ZMod p)
  let S := univ.filter (fun x : ZMod p ↦ χ x = 1)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; omega
  have hneg : χ (-1) = 1 := by rw [quadraticChar_neg_one hchar, card, χ₄_nat_one_mod_four hp]
  have he (x : ZMod p) : χ (-x) = χ x := by rw [← neg_one_mul x, map_mul, hneg, one_mul]
  have hswap : ∑ x ∈ S, ((-x).val : ℤ) = ∑ x ∈ S, (x.val : ℤ) := by
    refine sum_equiv (s := S) (t := S) (f := fun x ↦ ((-x).val : ℤ))
      (g := fun x ↦ (x.val : ℤ)) (Equiv.neg (ZMod p)) ?_ (fun _ _ ↦ rfl)
    intro x; simp [S, he]
  have hsum : 2 * (∑ x ∈ S, (x.val : ℤ)) = S.card * (p : ℤ) := by
    calc
      _ = ∑ x ∈ S, ((-x).val + (x.val : ℤ)) := by rw [sum_add_distrib, hswap]; ring
      _ = ∑ _ ∈ S, (p : ℤ) := by
        apply sum_congr rfl; intro x hx
        have hχ := (mem_filter.mp hx).2
        have hx₀ : x ≠ 0 := fun h ↦ by simp [h, χ] at hχ
        let : NeZero x := ⟨hx₀⟩
        rw [val_neg_of_ne_zero, Nat.cast_sub (val_lt x).le]; ring
      _ = _ := by simp
  have hweight (x : ZMod p) : (if χ x = 1 then (2 : ℤ) else 0) =
      1 + χ x - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [hx, χ]
    · rcases quadraticChar_dichotomy hx with h | h <;> simp [χ, h, hx]
  have hcount := Finset.sum_congr (s₁ := univ) rfl (fun x _ ↦ hweight x)
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, sum_sub_distrib,
    sum_add_distrib, quadraticChar_sum_zero hchar] at hcount
  change 4 * (∑ x ∈ S, (x.val : ℤ)) = _
  have hcard : (S.card : ℤ) * 2 = p - 1 := by simpa [S, χ, ZMod.card] using hcount
  linear_combination 2 * hsum + (p : ℤ) * hcard

end ZMod
