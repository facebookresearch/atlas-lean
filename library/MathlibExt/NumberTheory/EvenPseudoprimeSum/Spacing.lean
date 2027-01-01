/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeModSixteenReciprocals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocals of separated integers

Use the reciprocal bound for spaced sets with the spacing as
the lower endpoint. For a fixed `a` and odd `l`, solutions
of `a * v ≡ 1` modulo `l` with a fixed residue modulo sixteen are
spaced at least `16 * l` apart.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

/-- For a finite set of integers in `[d, b]` with spacing at least
`d` and `0 < d ≤ b`, bound the sum of reciprocals times `d` by
one plus the difference of endpoint logarithms. Specialize
`EvenPseudoprimeModSixteenReciprocals.sum_reciprocal_le_of_spacing`. -/
theorem spaced (s : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (lo : ∀ x ∈ s, d ≤ x) (sep : ∀ x ∈ s, ∀ y ∈ s, x < y → x + d ≤ y) :
    ∀ b : ℕ, d ≤ b → (∀ x ∈ s, x ≤ b) →
      d * (∑ x ∈ s, 1 / (x : ℝ)) ≤ 1 + log b - log d := by
  intro b hb hi
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := EvenPseudoprimeModSixteenReciprocals.sum_reciprocal_le_of_spacing s hd'
    (show (d : ℝ) ≤ b by exact_mod_cast hb) hd'
    (fun n hn => ⟨by exact_mod_cast lo n hn, by exact_mod_cast hi n hn⟩)
    (fun m hm n hn hmn => by exact_mod_cast sep m hm n hn hmn)
  refine (mul_le_mul_of_nonneg_left h hd'.le).trans_eq ?_
  field_simp
  ring

/-- Let `l` be odd. Two distinct solutions `x < y` of `a * v ≡ 1`
modulo `l` in the same residue class modulo sixteen differ by at
least `16 * l`. -/
theorem separated {l a x y : ℕ} (hl : Odd l) (hx : a * x ≡ 1 [MOD l])
    (hy : a * y ≡ 1 [MOD l]) (he : x % 16 = y % 16) (hlt : x < y) :
    x + 16 * l ≤ y := by
  have hc : (a * x).Coprime l := by
    rw [Nat.Coprime, hx.gcd_eq, Nat.gcd_one_left]
  have hd := (hc.of_dvd_left (dvd_mul_right a x)).symm
  have h₁ := (hx.trans hy.symm).cancel_left_of_coprime hd
  have h₂ : Nat.Coprime 16 l := (Nat.coprime_two_left.mpr hl).pow_left 4
  have h := (Nat.modEq_iff_dvd' hlt.le).mp
    ((Nat.modEq_and_modEq_iff_modEq_mul h₂).mp ⟨he, h₁⟩)
  have := Nat.le_of_dvd (by omega) h
  omega

end MathlibExt.NumberTheory.EvenPseudoprimeSum
