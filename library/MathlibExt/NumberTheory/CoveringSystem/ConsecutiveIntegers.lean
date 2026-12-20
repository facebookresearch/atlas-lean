/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# Covering consecutive integers (Erdős Problem 275)

If a family of `r` congruences with positive, not necessarily distinct moduli covers an interval
of `2 ^ r` consecutive integers, it covers every integer. The product of the corresponding
root-of-unity factors vanishes exactly at covered integers. Its expansion has `2 ^ r` terms;
successively subtracting a multiple of the unshifted sum from the shifted sum eliminates one
term at a time, so a zero window of that length forces the entire sum to vanish.

## References

* R. B. Crittenden and C. L. Vanden Eynden, *Any n arithmetic progressions covering the first
  $2^n$ integers cover all integers*, Proc. Amer. Math. Soc. 24 (1970), 475–481, main theorem.
  https://doi.org/10.1090/S0002-9939-1970-0258719-2
* Paul Balister, Béla Bollobás, Robert Morris, Julian Sahasrabudhe and Marius Tiba,
  *Covering intervals with arithmetic progressions*, Acta Math. Hungar. 161 (2020), 197–200,
  Theorem 1. https://doi.org/10.1007/s10474-019-00980-z
  The proof here uses their root-of-unity expansion, but propagates the zeros by a recurrence
  instead of using linear independence of translated polynomials.
* Aristotle and Boris Alexeev previously formalized Theorem 1 using the translated-polynomial
  argument in `Erdos275.theorem_1` and `Erdos275.erdos_275`:
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos275.lean

Source: T. F. Bloom, Erdős Problems, Problem #275, https://www.erdosproblems.com/275 (status PROVED
(LEAN)). UnsolvedMath record UM-30006801 (`EP-275`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.CoveringConsecutiveIntegersErdosProblem275Wanted

open Finset

-- The bases may repeat. Units give the nonzero multiplier needed for backward propagation.
private theorem sum_zpow_eq_zero_of_window {ι : Type*} (s : Finset ι) (z : ι → ℂˣ)
    (c : ι → ℂ) (k : ℤ)
    (h : ∀ x : ℤ, k ≤ x → x < k + (s.card : ℤ) → ∑ i ∈ s, c i * (z i : ℂ) ^ x = 0) :
    ∀ x : ℤ, ∑ i ∈ s, c i * (z i : ℂ) ^ x = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    let f (x : ℤ) : ℂ := ∑ i ∈ insert j s, c i * (z i : ℂ) ^ x
    have hdiff (x : ℤ) : f (x + 1) - (z j : ℂ) * f x =
        ∑ i ∈ s, (c i * ((z i : ℂ) - z j)) * (z i : ℂ) ^ x := by
      dsimp only [f]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj]
      have hterm (i : ι) :
          c i * (z i : ℂ) ^ (x + 1) - (z j : ℂ) * (c i * (z i : ℂ) ^ x) =
            (c i * ((z i : ℂ) - z j)) * (z i : ℂ) ^ x := by
        rw [zpow_add_one₀ (z i).ne_zero]
        ring
      rw [hterm j, sub_self, mul_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hcard : ((insert j s).card : ℤ) = (s.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have hwindow (x : ℤ) (hx : k ≤ x) (hx' : x < k + (s.card : ℤ)) :
        ∑ i ∈ s, (c i * ((z i : ℂ) - z j)) * (z i : ℂ) ^ x = 0 := by
      have hnext : f (x + 1) = 0 := h (x + 1) (by omega) (by omega)
      have hnow : f x = 0 := h x hx (by omega)
      rw [← hdiff, hnext, hnow, mul_zero, sub_zero]
    have hstep (x : ℤ) : f (x + 1) = (z j : ℂ) * f x := by
      apply sub_eq_zero.mp
      rw [hdiff]
      exact ih _ hwindow x
    have hk : f k = 0 := h k le_rfl (by omega)
    intro x
    refine Int.inductionOn' (motive := fun y ↦ f y = 0) x k hk ?_ ?_
    · intro x _ hx
      rw [hstep, hx, mul_zero]
    · intro x _ hx
      have hprev := hstep (x - 1)
      rw [sub_add_cancel, hx] at hprev
      exact (mul_eq_zero.mp hprev.symm).resolve_left (z j).ne_zero

@[expose] public section

/-- Erdős Problem 275: if `r` congruences `x ≡ a i (mod n i)` (moduli positive, not necessarily
distinct) cover `2 ^ r` consecutive integers, then they cover all integers. -/
def coveringConsecutiveCoversAll : Prop :=
  ∀ (r : ℕ) (a : Fin r → ℤ) (n : Fin r → ℕ), (∀ i, 0 < n i) →
    (∃ k : ℤ, ∀ x : ℤ, k ≤ x → x < k + 2 ^ r → ∃ i, x ≡ a i [ZMOD n i]) →
      ∀ x : ℤ, ∃ i, x ≡ a i [ZMOD n i]

/--
Resolved true: Crittenden and Vanden Eynden (and independently Selfridge) proved that `r` arithmetic
progressions covering `2^r` consecutive integers cover all integers. erdosproblems.com/275 lists the
problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #275,
https://www.erdosproblems.com/275 (status PROVED (LEAN)); resolution: R. B. Crittenden and C. L.
Vanden Eynden, Any n arithmetic progressions covering the first 2^n integers cover all integers,
Proc. Amer. Math. Soc. (1970), 475-481, main theorem (the title); erdosproblems.com/275: proved
independently by Selfridge and by Crittenden and Vanden Eynden, best possible by 2^{i-1} (mod 2^i);
simpler proof by Balister, Bollobás, Morris, Sahasrabudhe and Tiba, Acta Math. Hungar. (2020),
197-200, https://www.erdosproblems.com/275.
-/
theorem coveringConsecutiveCoversAll_holds : coveringConsecutiveCoversAll := by
  classical
  rintro r a n hn ⟨k, hk⟩ x
  let ζ (i : Fin r) : ℂˣ :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n i)) (Complex.exp_ne_zero _)
  have hζ (i : Fin r) : IsPrimitiveRoot (ζ i : ℂ) (n i) :=
    Complex.isPrimitiveRoot_exp _ (hn i).ne'
  let f (y : ℤ) : ℂ := ∏ i, (1 - (ζ i : ℂ) ^ (y - a i))
  have hcover (y : ℤ) : f y = 0 ↔ ∃ i, y ≡ a i [ZMOD n i] := by
    simp only [f, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    apply exists_congr
    intro i
    rw [eq_comm, (hζ i).zpow_eq_one_iff_dvd, Int.modEq_comm, Int.modEq_iff_dvd]
  let c (i : Fin r) : ℂ := -(ζ i : ℂ) ^ (-a i)
  let s : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powerset
  let b (t : Finset (Fin r)) : ℂˣ := ∏ i ∈ t, ζ i
  have hexpand (y : ℤ) : f y = ∑ t ∈ s, (∏ i ∈ t, c i) * (b t : ℂ) ^ y := by
    calc
      f y = ∏ i, (c i * (ζ i : ℂ) ^ y + 1) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [show y - a i = y + -a i from sub_eq_add_neg _ _, zpow_add₀ (ζ i).ne_zero]
        dsimp only [c]
        ring
      _ = ∑ t ∈ s, ∏ i ∈ t, (c i * (ζ i : ℂ) ^ y) := Finset.prod_add_one _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.prod_mul_distrib]
        simp only [b, ← Units.val_zpow_eq_zpow_val, ← Units.coe_prod, Finset.prod_zpow]
  have hcard : (s.card : ℤ) = 2 ^ r := by
    simp [s]
  apply (hcover x).mp
  rw [hexpand]
  apply sum_zpow_eq_zero_of_window s b _ k
  intro y hy hy'
  rw [← hexpand]
  exact (hcover y).mpr (hk y hy (hcard ▸ hy'))

end

end MathlibExt.NumberTheory.CoveringConsecutiveIntegersErdosProblem275Wanted
