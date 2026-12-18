/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Finset.Insert
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Classify the prime values of both forms of discriminant −20

## References

* F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Corollary 4.11 and the discriminant −20 example, p. 66.
-/

namespace BinaryQuadraticForm

open MetaMathlibExt

private abbrev principal (n : ℕ) := ∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = n
private abbrev other (n : ℕ) := ∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = n
private abbrev firstResidues : Finset ℕ := {1, 9}
private abbrev secondResidues : Finset ℕ := {3, 7}

-- A square root t of −5 determines the form (p,2t,(t²+5)/p) representing p.
private lemma one_class {p : ℕ} (hp : p.Prime) (hr : IsSquare ((-5 : ℤ) : ZMod p)) :
    principal p ∨ other p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u, hu⟩ := hr
  let t : ℤ := u.val
  have ht : (t : ZMod p) = u := by simp [t]
  have hdiv : (p : ℤ) ∣ t ^ 2 + 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    push_cast; rw [ht, pow_two, ← hu]; norm_num)
  obtain ⟨v, hv⟩ := hdiv
  let F : ℤ × ℤ × ℤ := (p, 2 * t, v)
  have hD : discrim F.1 F.2.1 F.2.2 = -20 := by dsimp [F, discrim]; linear_combination 4 * hv
  have hpos : 0 < F.1 := by change 0 < (p : ℤ); exact_mod_cast hp.pos
  obtain ⟨G, he, hred⟩ := GaussClassNumberTotient.exists_reduced F hpos
    (by rw [hD]; decide)
  have hmem := GaussClassNumberTotient.mem_reducedForms.mpr ⟨hred, he.discrim_eq.trans hD⟩
  have table : reducedFormsOfDiscriminant (-20) = {(1, 0, 5), (2, 2, 3)} := by decide +kernel
  rw [table] at hmem
  obtain ⟨γ, hγ⟩ := he.symm
  have hrp := congrArg Prod.fst hγ
  rcases Finset.mem_insert.mp hmem with rfl | hl
  · left; refine ⟨γ 0 0, γ 1 0, ?_⟩; simpa [substitute, F] using hrp.symm
  · have hG := Finset.mem_singleton.mp hl
    subst G
    right; refine ⟨γ 0 0, γ 1 0, ?_⟩; simpa [substitute, F] using hrp.symm

private lemma root_of_residue {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : p % 20 ∈ firstResidues ∨ p % 20 ∈ secondResidues) :
    IsSquare ((-5 : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  apply ZMod.isSquare_of_jacobiSym_eq_one
  rw [jacobiSym.mod_right (-5) ho]
  change jacobiSym (-5) (p % 20) = 1
  simp only [firstResidues, secondResidues, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with (h | h) | (h | h) <;> rw [h] <;> norm_num

-- Evaluate the necessary congruences on the finite ring, not on a bounded set of primes.
private lemma principal_mod (x y : ZMod 20) :
    let r := (x ^ 2 + 5 * y ^ 2).val
    r % 2 = 0 ∨ r % 5 = 0 ∨ r ∈ firstResidues := by
  revert x y; decide +kernel

private lemma other_mod (x y : ZMod 20) :
    let r := (2 * x ^ 2 + 2 * x * y + 3 * y ^ 2).val
    r % 2 = 0 ∨ r % 5 = 0 ∨ r ∈ secondResidues := by
  revert x y; decide +kernel

private lemma split_class {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (principal p ↔ p % 20 ∈ firstResidues) ∧ (other p ↔ p % 20 ∈ secondResidues) := by
  have ho := hp.odd_of_ne_two h2
  have hm2 : p % 2 ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hm5 : p % 5 ≠ 0 := by
    intro h
    exact h5 (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have hl (h : principal p) : p % 20 ∈ firstResidues := by
    obtain ⟨x, y, h⟩ := h
    have hc : (x : ZMod 20) ^ 2 + 5 * (y : ZMod 20) ^ 2 = p := by
      simpa using congrArg (fun z : ℤ ↦ (z : ZMod 20)) h
    have he := principal_mod (x : ZMod 20) (y : ZMod 20)
    dsimp only at he
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 20),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20)] at he
    exact (he.resolve_left hm2).resolve_left hm5
  have hr (h : other p) : p % 20 ∈ secondResidues := by
    obtain ⟨x, y, h⟩ := h
    have hc : 2 * (x : ZMod 20) ^ 2 + 2 * (x : ZMod 20) * y + 3 * (y : ZMod 20) ^ 2 = p := by
      simpa using congrArg (fun z : ℤ ↦ (z : ZMod 20)) h
    have he := other_mod (x : ZMod 20) (y : ZMod 20)
    dsimp only at he
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 20),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20)] at he
    exact (he.resolve_left hm2).resolve_left hm5
  have hd : Disjoint firstResidues secondResidues := by decide
  exact ⟨⟨hl, fun h ↦ (one_class hp (root_of_residue hp ho (.inl h))).resolve_right
    (fun H ↦ Finset.disjoint_left.mp hd h (hr H))⟩,
    ⟨hr, fun h ↦ (one_class hp (root_of_residue hp ho (.inr h))).resolve_left
    (fun H ↦ Finset.disjoint_left.mp hd (hl H) h)⟩⟩

private lemma principal_ne_two : ¬ principal 2 := by
  rintro ⟨x, y, h⟩
  have hc : (x : ZMod 5) ^ 2 + 5 * (y : ZMod 5) ^ 2 = 2 := by
    simpa using congrArg (fun z : ℤ ↦ (z : ZMod 5)) h
  exact (by decide +kernel : ∀ a b : ZMod 5, a ^ 2 + 5 * b ^ 2 ≠ 2) _ _ hc

private lemma other_ne_five : ¬ other 5 := by
  rintro ⟨x, y, h⟩
  have hc : 2 * (x : ZMod 4) ^ 2 + 2 * (x : ZMod 4) * y + 3 * (y : ZMod 4) ^ 2 = 5 := by
    simpa using congrArg (fun z : ℤ ↦ (z : ZMod 4)) h
  exact (by decide +kernel : ∀ a b : ZMod 4, 2*a^2 + 2*a*b + 3*b^2 ≠ 5) _ _ hc

/-- **Prime values of the forms of discriminant $-20$.** A prime $p$ is of the form $x^2+5y^2$
if and only if $p = 5$ or $p \equiv 1, 9 \pmod{20}$, and of the form $2x^2+2xy+3y^2$ if and
only if $p = 2$ or $p \equiv 3, 7 \pmod{20}$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Corollary 4.11 and the discriminant −20 example, p. 66. The two ramified cases are checked directly here. -/
public theorem prime_representations_neg_twenty {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℤ, x ^ 2 + 5 * y ^ 2 = p) ↔ p = 5 ∨ p % 20 ∈ ({1, 9} : Finset ℕ)) ∧
    ((∃ x y : ℤ, 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 = p) ↔
      p = 2 ∨ p % 20 ∈ ({3, 7} : Finset ℕ)) := by
  by_cases h₂ : p = 2
  · subst p
    exact ⟨iff_of_false principal_ne_two (by decide), iff_of_true ⟨1, 0, rfl⟩ (by decide)⟩
  by_cases h₅ : p = 5
  · subst p
    exact ⟨iff_of_true ⟨0, 1, rfl⟩ (by decide), iff_of_false other_ne_five (by decide)⟩
  simpa only [h₂, h₅, false_or] using split_class hp h₂ h₅

end BinaryQuadraticForm
