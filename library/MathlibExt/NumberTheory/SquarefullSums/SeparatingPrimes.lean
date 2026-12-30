/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.Progressions
public import MathlibExt.NumberTheory.SquarefullSums.ImaginaryPrimeBasis
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticReciprocityBridgeFour
import Mathlib.Tactic.NormNum

/-!
# Separating two split-prime sets

For distinct primes p and r congruent to one modulo four, a residue
which is one modulo 4p and a nonsquare modulo r gives a rich set of
primes splitting for p but not for r.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open MetaMathlibExt

/-- Specialize
`chi4_mul_jacobiSym_natAbs_eq_kroneckerSym_of_odd_of_four_mul_three_mod_four`
to −p for p prime and p and q both congruent to one modulo four. -/
private theorem symbol_eq {p q : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (hq : q % 4 = 1) :
    kroneckerSym (4 * (-(p : ℤ))) q = legendreSym p q := by
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  have h3 : -(p : ℤ) % 4 = 3 := by omega
  rw [← chi4_mul_jacobiSym_natAbs_eq_kroneckerSym_of_odd_of_four_mul_three_mod_four
    _ q hodd h3, ZMod.χ₄_nat_one_mod_four hq, one_mul, Int.natAbs_neg,
    Int.natAbs_natCast, jacobiSym.legendreSym.to_jacobiSym]

/-- For distinct primes p and r both congruent to one modulo four, the
split primes for p outside the split set for r have unbounded reciprocal
sums. -/
theorem rich_difference {p r : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 1)
    (hr : r.Prime) (hr₄ : r % 4 = 1) (hne : p ≠ r) :
    Rich {q | Split p q ∧ ¬Split r q} := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hr₂ : r ≠ 2 := by omega
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod r) (by
    rwa [ZMod.ringChar_zmod_n])
  have h2 : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr₂)
  have h4 : Nat.Coprime 4 r := h2.mul_left h2
  have hco : Nat.Coprime (4 * p) r := h4.mul_left ((Nat.coprime_primes hp hr).mpr hne)
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder hco 1 u.val
  have hx : (a : ZMod (4 * p)) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  have hy : (a : ZMod r) = u := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  have hc : a.Coprime (4 * p * r) := by
    rw [Nat.coprime_mul_iff_right, ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hx, hy]
    exact ⟨isUnit_one, isUnit_iff_ne_zero.mpr fun h => hu (h.symm ▸ IsSquare.zero)⟩
  intro M
  obtain ⟨s, hs, hM⟩ := rich_progression (show 0 < 4 * p * r by
    exact Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hr.pos) hc M
  refine ⟨s, ?_, hM⟩
  intro q hq
  obtain ⟨hprime, hm⟩ := hs hq
  have hqa := (hm.of_dvd (dvd_mul_right (4 * p) r)).trans ha
  have hq₄ : q % 4 = 1 := hqa.of_dvd (dvd_mul_right 4 p)
  have hqp : (q : ZMod p) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hqa.of_dvd (dvd_mul_left p 4))
  have hqr : (q : ZMod r) = u :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd (dvd_mul_left r _))).trans hy
  have hne' : q ≠ p := by
    rintro rfl
    simp at hqp
  refine ⟨⟨hprime, by omega, hne', ?_⟩, ?_⟩
  · rw [symbol_eq hp₄ hq₄, legendreSym.eq_one_iff p (by simp [hqp])]
    simp [hqp]
  intro hr'
  have hneg : legendreSym r q = -1 :=
    (legendreSym.eq_neg_one_iff r).mpr (by simpa [hqr] using hu)
  have he := hr'.2.2.2
  rw [symbol_eq hr₄ hq₄, hneg] at he
  norm_num at he

end MathlibExt.NumberTheory.SquarefullSums
