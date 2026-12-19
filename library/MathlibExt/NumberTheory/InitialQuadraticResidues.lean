/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Initial segments consisting entirely of square residues

## References

* W. W. L. Chen, [*Elementary Number Theory*, Chapter 4](https://www.williamchen-mathematics.info/lnentfolder/ent04.pdf#page=7),
  2013, §4.5, p. 31, argument preceding Theorem 4.14.
-/

/-- **Arbitrarily long initial segments of quadratic residues.** For any positive integer $k$,
infinitely many odd primes $p>k$ have every integer from $1$ through $k$ a square modulo $p$.

Source: W. W. L. Chen, [*Elementary Number Theory*, Chapter 4](https://www.williamchen-mathematics.info/lnentfolder/ent04.pdf#page=7),
 2013, §4.5, p. 31, argument before Theorem 4.14. The source takes $k>0$; positivity is not
needed for the vacuous initial interval when $k=0$. -/
public theorem Nat.infinite_prime_initial_squares {k : ℕ} (_hk : 0 < k) :
    {p : ℕ | p.Prime ∧ Odd p ∧ k < p ∧ ∀ n, 1 ≤ n → n ≤ k → IsSquare (n : ZMod p)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq (max N k)
    (q := 8 * k.factorial) (a := 1) (by positivity) (by simp)
  let : Fact p.Prime := ⟨hp⟩
  have hp8 : p % 8 = 1 := hc.of_dvd (dvd_mul_right 8 k.factorial)
  have hp₂ : p ≠ 2 := by omega
  have hpk : k < p := (le_max_right ..).trans_lt hpN
  refine ⟨p, ⟨hp, hp.odd_of_ne_two hp₂, hpk, fun n _ hn ↦ ?_⟩, (le_max_left ..).trans_lt hpN⟩
  revert hn
  induction n using Nat.prime_composite_induction with
  | zero => simp
  | one => simp_all
  | prime q hq =>
    intro hqk
    have : Fact q.Prime := ⟨hq⟩
    rcases eq_or_ne q 2 with rfl | hq₂
    · simpa using (ZMod.exists_sq_eq_two_iff hp₂).mpr (Or.inl hp8)
    · have hd := (Nat.dvd_factorial hq.pos hqk).trans (dvd_mul_left _ 8)
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc.of_dvd hd)
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := q) (by omega) hq₂).mpr
      simpa only [hcast, Nat.cast_one] using (show IsSquare (p : ZMod q) by rw [hcast]; simp)
  | composite a ha iha b hb ihb =>
    intro hle
    rw [Nat.cast_mul]
    exact (iha (by omega) ((Nat.le_mul_of_pos_right a (by omega)).trans hle)).mul
      (ihb (by omega) ((Nat.le_mul_of_pos_left b (by omega)).trans hle))
