/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.DyadicFinish
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Cast.Field

/-!
# Residues of sums of distinct unit fractions

Use the binary divisors of the largest power of two at most an odd prime `p` to
represent each residue modulo `p`. This gives the initial cover for subsequent lifts.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

/-- Every element of `ZMod p` is a sum of values `(d : ZMod p)⁻¹` for distinct natural
denominators `d ≤ U`, each a power of two times a positive integer strictly below `p`.
This uses the total operation `ZMod.inv`. For odd prime `p` these values are multiplicative
inverses by `denominator_ne_zero`. -/
def Covers (p U : ℕ) : Prop :=
  ∀ z : ZMod p, ∃ s : Finset ℕ,
    (∀ d ∈ s, d ≤ U ∧ ∃ j a : ℕ, 0 < a ∧ a < p ∧ d = 2 ^ j * a) ∧
    ∑ d ∈ s, (d : ZMod p)⁻¹ = z

/-- A positive bound `U` suffices in `Covers` for all odd primes through `X`. -/
def Adequate (X U : ℕ) : Prop :=
  0 < U ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ X → Covers p U

variable {p U V : ℕ}

/-- Increasing the denominator bound preserves a residue cover. -/
lemma Covers.mono (h : Covers p U) (hu : U ≤ V) : Covers p V := by
  intro z
  obtain ⟨s, hs, he⟩ := h z
  exact ⟨s, fun d hd => ⟨(hs d hd).1.trans hu, (hs d hd).2⟩, he⟩

/-- For an odd prime `p`, the denominators allowed in `Covers` are nonzero modulo
`p`, by `Nat.Prime.dvd_mul` and `Nat.Prime.dvd_of_dvd_pow`. -/
lemma denominator_ne_zero (hp : p.Prime) (ho : p ≠ 2) {d : ℕ}
    (hd : ∃ j a : ℕ, 0 < a ∧ a < p ∧ d = 2 ^ j * a) : (d : ZMod p) ≠ 0 := by
  obtain ⟨j, a, ha, hap, rfl⟩ := hd
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_mul]
  exact fun h => h.elim
    (fun he => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow he)))
    (fun he => hap.not_ge (Nat.le_of_dvd ha he))

/-- For an odd prime `p` the binary construction gives a residue cover with bound `p`. -/
theorem binary_cover (hp : p.Prime) (ho : p ≠ 2) : Covers p p := by
  let : Fact p.Prime := ⟨hp⟩
  intro z
  let b := Nat.log 2 p
  let m := 2 ^ b
  have hm : (m : ZMod p) ≠ 0 :=
    denominator_ne_zero hp ho ⟨b, 1, Nat.one_pos, hp.one_lt, (mul_one _).symm⟩
  let a := (m : ZMod p) * z
  have ha : a.val < 2 ^ (b + 1) :=
    (ZMod.val_lt a).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
  obtain ⟨s, hs, he⟩ := binary_divisors (t := 0) ha (by simp)
  refine ⟨s, ?_, ?_⟩
  · intro d hd
    obtain ⟨_, hd', j, rfl⟩ := hs d hd
    exact ⟨(Nat.le_of_dvd (Nat.two_pow_pos b) hd').trans (Nat.pow_log_le_self _ hp.ne_zero),
      j, 1, Nat.one_pos, hp.one_lt, (mul_one _).symm⟩
  · apply mul_left_cancel₀ hm
    rw [mul_sum]
    calc
      _ = (↑(∑ d ∈ s, m / d) : ZMod p) := by
        rw [Nat.cast_sum]
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨_, hd', j, rfl⟩ := hs d hd
        rw [Nat.cast_div hd' (denominator_ne_zero hp ho
          ⟨j, 1, Nat.one_pos, hp.one_lt, (mul_one _).symm⟩), div_eq_mul_inv]
      _ = a := by rw [show ∑ d ∈ s, m / d = a.val from he, ZMod.natCast_zmod_val]

/-- The initial bound `X + 1` works through `X` by `binary_cover`. -/
lemma adequate_initial (X : ℕ) : Adequate X (X + 1) :=
  ⟨Nat.succ_pos _, fun _ hp ho hx => (binary_cover hp ho).mono (Nat.le_succ_of_le hx)⟩

end MathlibExt.NumberTheory.EgyptianLeastStart
