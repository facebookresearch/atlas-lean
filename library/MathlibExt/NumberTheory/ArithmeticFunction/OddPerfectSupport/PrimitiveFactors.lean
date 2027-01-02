/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Exponents
public import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.BangZsigmondy
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Prime powers dividing the length of a geometric sum

Fix a prime divisor of a candidate. For each positive power of a
prime at least five dividing the length of its geometric sum, a
primitive divisor provides a distinct prime in the support of the
candidate. The predecessor of that divisor is divisible by the prime power.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

variable {N E p m l j : ℕ}

/-- The primes of `N` whose predecessors are multiples of `m`. -/
def residue (N m : ℕ) := N.primeFactors.filter fun q => m ∣ q - 1

private theorem new_prime (h : Candidate N E) (hp : p ∈ N.primeFactors)
    (hm : 5 ≤ m) (hd : m ∣ N.factorization p + 1) :
    ∃ q ∈ N.primeFactors, q ≠ p ∧ m ∣ q - 1 ∧ orderOf (p : ZMod q) = m := by
  have hp5 := h.five_le hp
  obtain ⟨q, hq, _, _, he, he'⟩ := bangZsigmondy_exists_primitivePrimeDivisor
    (a := p) (b := 1) (n := m) (by decide) (by omega) (Nat.coprime_one_right _)
    (by omega) (by unfold IsBangZsigmondyExceptional; omega)
  let : Fact q.Prime := ⟨hq⟩
  have hz (n : ℕ) : (q : ℤ) ∣ (p : ℤ) ^ n - (↑(1 : ℕ) : ℤ) ^ n ↔
      (p : ZMod q) ^ n = 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [sub_eq_zero]
  have ho : orderOf (p : ZMod q) = m :=
    (orderOf_eq_iff (by omega)).mpr ⟨(hz m).mp he,
      fun n hn hpos e => he' n hpos hn ((hz n).mpr e)⟩
  have hn : (p : ZMod q) ≠ 0 := by
    have hu := (hz m).mp he
    rintro hzero
    simp [hzero, show m ≠ 0 by omega] at hu
  have hne : q ≠ p := by
    rintro rfl
    exact hn (ZMod.natCast_eq_zero_iff _ _ |>.mpr dvd_rfl)
  have hmo : m ∣ q - 1 := ho ▸ (orderOf_dvd_iff_pow_eq_one.mpr
    (ZMod.pow_card_sub_one_eq_one hn))
  have hlarge := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hmo
  have hdd : q ∣ p ^ m - 1 := by
    have hpow : 1 ≤ p ^ m := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.cast_one, one_pow] at he
    exact_mod_cast (show (q : ℤ) ∣ ((↑(p ^ m - 1 : ℕ)) : ℤ) by
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
      exact he)
  have hn1 : ¬q ∣ p - 1 := by
    intro e
    apply he' 1 le_rfl (by omega)
    simpa using (show (q : ℤ) ∣ (p : ℤ) - 1 by
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ p)]
      exact_mod_cast e)
  have hmul := hdd.trans (Nat.pow_sub_one_dvd_pow_sub_one p hd)
  rw [← geom_mul (by omega : 2 ≤ p)] at hmul
  have hin := supported_of_dvd h.perfect (geom_dvd_double h.perfect hp) q hq
    ((hq.dvd_mul.mp hmul).resolve_right hn1)
  exact ⟨q, hin.resolve_left (by omega), hne, hmo, ho⟩

/-- For a prime divisor `p` of a candidate and prime `l ≥ 5`, each power
of `l` starting at level `j ≥ 1` dividing the length of the geometric sum
uses a distinct prime other than `p` congruent to one modulo `l ^ j`.
This uses `bangZsigmondy_exists_primitivePrimeDivisor`. -/
theorem Candidate.levels (h : Candidate N E) (hp : p ∈ N.primeFactors)
    (hl : l.Prime) (hl5 : 5 ≤ l) (hj : 1 ≤ j) :
    (N.factorization p + 1).factorization l + 1 ≤ ((residue N (l ^ j)).erase p).card + j := by
  let s := Finset.Icc j ((N.factorization p + 1).factorization l)
  have pick (i : ℕ) (hi : i ∈ s) :
      ∃ q ∈ (residue N (l ^ j)).erase p, orderOf (p : ZMod q) = l ^ i := by
    obtain ⟨hij, hi'⟩ := Finset.mem_Icc.mp hi
    have he := Nat.pow_le_pow_right hl.pos (show 1 ≤ i by omega)
    rw [pow_one] at he
    obtain ⟨q, hq, hn, hd, ho⟩ := new_prime h hp (hl5.trans he)
      ((hl.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr hi')
    exact ⟨q, Finset.mem_erase.mpr ⟨hn,
      Finset.mem_filter.mpr ⟨hq, (Nat.pow_dvd_pow _ hij).trans hd⟩⟩, ho⟩
  have hcard : s.card ≤ ((residue N (l ^ j)).erase p).card := by
    choose! f hf he using pick
    apply Finset.card_le_card_of_injOn f (fun i hi => hf i hi)
    intro i hi j hj e
    apply Nat.pow_right_injective hl.two_le
    exact (he i hi).symm.trans ((congrArg (fun q => orderOf (p : ZMod q)) e).trans (he j hj))
  simp only [s, Nat.card_Icc] at hcard
  omega

end MetaMathlibExt.OddPerfectSupport
