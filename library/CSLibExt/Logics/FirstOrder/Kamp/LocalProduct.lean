/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Varieties
import Mathlib.GroupTheory.DedekindFinite

/-!
# Products between occurrences of a distinguished letter

Two adjacent blocks share their boundary letter `c`. Multiplication in the local divisor
counts that letter once, not twice. Its identity represents the one-letter block.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

variable {M : Type} [Monoid M] {c : M}

/-- Elements of a monoid that are both left and right multiples of `c`. -/
def Divisor (c : M) : Set M := {x | (∃ a, x = a * c) ∧ ∃ b, x = c * b}

namespace Divisor

/-- Multiply left and right multiples `a * c` and `c * b` by forming `a * c * b`.
The definition chooses a witness `b` for the right factor. -/
noncomputable instance instMul : Mul (Divisor c) where
  mul x y := ⟨x.val * y.property.2.choose, by
    obtain ⟨a, ha⟩ := x.property.1
    obtain ⟨b, hb⟩ := x.property.2
    obtain ⟨d, hd⟩ := y.property.1
    exact ⟨⟨a * d, by rw [ha, mul_assoc, ← y.property.2.choose_spec, hd, mul_assoc]⟩,
      b * y.property.2.choose, by rw [hb, mul_assoc]⟩⟩

lemma mul_left (x y : Divisor c) {a : M} (hx : x.val = a * c) :
    (x * y).val = a * y.val := by
  change x.val * y.property.2.choose = _
  rw [hx, mul_assoc, ← y.property.2.choose_spec]

lemma mul_right (x y : Divisor c) {b : M} (hy : y.val = c * b) :
    (x * y).val = x.val * b := by
  obtain ⟨a, ha⟩ := x.property.1
  rw [mul_left x y ha, ha, hy, mul_assoc]

/-- The local product on `Divisor c` is associative with identity `c`. -/
noncomputable instance instMonoid : Monoid (Divisor c) where
  one := ⟨c, ⟨1, (one_mul c).symm⟩, 1, (mul_one c).symm⟩
  one_mul x := Subtype.ext ((mul_left _ x (a := 1) (one_mul c).symm).trans (one_mul x.val))
  mul_one x := Subtype.ext ((mul_right x _ (b := 1) (mul_one c).symm).trans (mul_one x.val))
  mul_assoc x y z := by
    obtain ⟨a, ha⟩ := x.property.1
    obtain ⟨b, hb⟩ := z.property.2
    apply Subtype.ext
    rw [mul_right _ _ hb, mul_left _ _ ha, mul_left _ _ ha, mul_right _ _ hb, mul_assoc]

/-- A block with two distinguished boundary letters and interior product `b`. -/
def block (c b : M) : Divisor c :=
  ⟨c * b * c, ⟨c * b, rfl⟩, b * c, mul_assoc _ _ _⟩

lemma aperiodic (h : Language.IsAperiodic M) (c : M) :
    Language.IsAperiodic (Divisor c) := by
  intro x
  obtain ⟨b, hb⟩ := x.property.2
  have power (n : ℕ) : (x ^ n).val = c * b ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ n ih => rw [pow_succ, mul_right _ _ hb, ih, mul_assoc, pow_succ]
  obtain ⟨n, hn⟩ := h b
  exact ⟨n, Subtype.ext (by rw [power, power, hn])⟩

lemma smaller [Finite M] (h : Language.IsAperiodic M) (hc : c ≠ 1) :
    Nat.card (Divisor c) < Nat.card M := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  refine Set.ncard_lt_ncard ?_
  refine ⟨Set.subset_univ _, fun he => ?_⟩
  obtain ⟨_, b, hb⟩ := he (Set.mem_univ (1 : M))
  obtain ⟨n, hn⟩ := h c
  apply hc
  apply ((IsUnit.of_mul_eq_one b hb.symm).pow n).mul_left_cancel
  rw [← pow_succ, hn, mul_one]

end Divisor

end Cslib.LTL.Word.Kamp
