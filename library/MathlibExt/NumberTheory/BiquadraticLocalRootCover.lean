/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.AlgebraMap
import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddFormula
import MathlibExt.NumberTheory.Padics.HilbertSymbol.TwoFormula
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# A polynomial with roots at all finite places but not over the rationals

## References

* J. S. Milne, *Class Field Theory*, version 4.03, Chapter VIII, Example 4.5.
-/

namespace Polynomial

private lemma odd_lift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    (h₀ : (n : ZMod p) ≠ 0) (hs : IsSquare (n : ZMod p)) : IsSquare (n : ℤ_[p]) :=
  PadicInt.isSquare_of_isSquare_toZMod hp2 (by simpa using h₀) (by simpa using hs)

private lemma special₁ : (17 : ZMod 13) ≠ 0 ∧ (17 : ZMod 13) = 2*2 := by decide
private lemma special₂ : (13 : ZMod 17) ≠ 0 ∧ (13 : ZMod 17) = 8*8 := by decide

private lemma some_square (p : ℕ) [Fact p.Prime] :
    IsSquare (13 : ℤ_[p]) ∨ IsSquare (17 : ℤ_[p]) ∨ IsSquare (221 : ℤ_[p]) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  by_cases hp2 : p = 2
  · subst p; right; left; apply PadicInt.isSquare_of_toZModPow_three_eq_one; rw [map_ofNat]; decide
  by_cases h13 : p = 13
  · subst p; right; left; apply odd_lift (p := 13) (n := 17) (by decide)
      special₁.1
    exact ⟨2,special₁.2⟩
  by_cases h17 : p = 17
  · subst p; left; apply odd_lift (p := 17) (n := 13) (by decide)
      special₂.1
    exact ⟨8,special₂.2⟩
  have h₁ : (13 : ZMod p) ≠ 0 := by exact_mod_cast (ZMod.prime_ne_zero p 13 h13)
  have h₂ : (17 : ZMod p) ≠ 0 := by exact_mod_cast (ZMod.prime_ne_zero p 17 h17)
  by_cases ha : IsSquare (13 : ZMod p)
  · exact .inl (odd_lift (n := 13) hp2 h₁ ha)
  by_cases hb : IsSquare (17 : ZMod p)
  · exact .inr (.inl (odd_lift (n := 17) hp2 h₂ hb))
  have ha' : legendreSym p 13 = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using ha)
  have hb' : legendreSym p 17 = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hb)
  have h₃ : (221 : ZMod p) ≠ 0 := by
    rw [show (221 : ZMod p)=13*17 by norm_num]; exact mul_ne_zero h₁ h₂
  right; right; apply odd_lift (n := 221) hp2 h₃
  apply (legendreSym.eq_one_iff' p (by exact_mod_cast h₃)).mp
  change legendreSym p 221 = 1
  rw [show (221 : ℤ)=13*17 by norm_num,legendreSym.mul,ha',hb']; norm_num

/-- **The biquadratic polynomial for thirteen and seventeen has a root at every finite place.**
Let $f(X)=(X^2-13)(X^2-17)(X^2-221)$ over the integers. For every prime $p$, the polynomial
has a zero in the ring of $p$-adic integers; it has no zero over the rational numbers.
The factors for $17,17,13$ supply the roots at $p=2,13,17$, respectively. At any other
prime either one of $13,17$ is a square residue or their product is.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter VIII, Example 4.5, p. 241. The single polynomial and its local roots are derived here from the biquadratic example. -/
public theorem biquadratic_13_17_local_root_cover :
    let f : ℤ[X] := (X ^ 2 - 13) * (X ^ 2 - 17) * (X ^ 2 - 221)
    (∀ (p : ℕ) [Fact p.Prime], ∃ x : ℤ_[p], aeval x f = 0) ∧
      (¬ ∃ x : ℚ, aeval x f = 0) := by
  dsimp only
  simp only [map_mul,map_sub,map_pow,aeval_X,map_ofNat,mul_eq_zero,sub_eq_zero]
  constructor
  · intro p hp; rcases some_square p with ⟨x,h⟩|⟨x,h⟩|⟨x,h⟩ <;>
      exact ⟨x,by simp [pow_two,←h]⟩
  · rintro ⟨x,h⟩
    have no (n : ℕ) (hn : ¬IsSquare n) (e : x^2=n) : False :=
      hn (Rat.isSquare_natCast_iff.mp ⟨x,by simpa [pow_two] using e.symm⟩)
    rcases h with (h|h)|h
    · exact no 13 (by decide +kernel) h
    · exact no 17 (by decide +kernel) h
    · exact no 221 (by decide +kernel) h

end Polynomial
