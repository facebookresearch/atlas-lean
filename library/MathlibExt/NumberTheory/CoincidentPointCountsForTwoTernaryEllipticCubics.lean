/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Equal point counts for two elliptic cubics over finite extensions of the ternary field
-/

namespace TernaryCubics
private def E {K : Type*} [Field K] (b : K) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, -1, b⟩

private noncomputable def baseCount (b : ZMod 3) : ℕ :=
  Nat.card (E b).Point

private lemma base (b : ZMod 3) :
    baseCount b = if b = 0 then 4 else if b = 1 then 7 else 1 := by
  have eq (x y : ZMod 3) : (E b).Nonsingular x y ↔ y ^ 2 = x ^ 3 - x + b := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [E, show (3 : ZMod 3) = 0 by decide, sub_eq_add_neg]
  let e : (E b).Point ≃ Option { z : ZMod 3 × ZMod 3 // z.2 ^ 2 = z.1 ^ 3 - z.1 + b } :=
    (E b).nonsingularPointEquiv.trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun z => eq z.1 z.2))
  change Nat.card (E b).Point = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_subtype]
  clear e eq; revert b; decide +kernel

private def trace (t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | n + 2 => t * trace t (n + 1) - 3 * trace t n

private lemma tracePowers (t : ℤ) (u v : ℂ) (sum : u + v = t) (det : u * v = 3) (n : ℕ) :
    (trace t n : ℂ) = u ^ n + v ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [trace]; norm_num
  | one => simpa [trace] using sum.symm
  | more n h k =>
    rw [trace, Int.cast_sub, Int.cast_mul, Int.cast_mul, k, h, ← sum,
      show ((3 : ℤ) : ℂ) = 3 by norm_num, ← det, pow_succ u (n + 1), pow_succ v (n + 1),
      pow_succ u n, pow_succ v n]
    ring

private lemma shift (t : ℤ) (ht : t = 0 ∨ t = -3) (d : ℕ) :
    trace t (d + 6) = -27 * trace t d := by
  induction d using Nat.twoStepInduction with
  | zero => rcases ht with rfl | rfl <;> decide
  | one => rcases ht with rfl | rfl <;> decide
  | more d h k =>
    change
      t * trace t ((d + 1) + 6) - 3 * trace t (d + 6) =
        -27 * (t * trace t (d + 1) - 3 * trace t d)
    rw [h, k]; ring

private lemma blocks (t : ℤ) (ht : t = 0 ∨ t = -3) (d : ℕ) :
    trace t d = (-27) ^ (d / 6) * trace t (d % 6) := by
  have per (k r : ℕ) : trace t (6 * k + r) = (-27) ^ k * trace t r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 6 * (k + 1) + r = (6 * k + r) + 6 by omega, shift t ht, ih, pow_succ]; ring
  convert per (d / 6) (d % 6) using 1; congr 1; omega

private def init₀ : Fin 6 → ℤ :=
  ![2, 0, -6, 0, 18, 0]

private def init₁ : Fin 6 → ℤ :=
  ![2, -3, 3, 0, -9, 27]

private lemma tab₀ (r : Fin 6) : trace 0 r = init₀ r := by revert r; decide +kernel

private lemma tab₁ (r : Fin 6) : trace (-3) r = init₁ r := by revert r; decide +kernel

private lemma compare (d : ℕ) : trace 0 d = trace (-3) d ↔ 3 ∣ d := by
  let r : Fin 6 := ⟨d % 6, by omega⟩
  rw [blocks 0 (Or.inl rfl), blocks (-3) (Or.inr rfl),
    mul_right_inj' (pow_ne_zero _ (by decide : (-27 : ℤ) ≠ 0))]
  change trace 0 r = trace (-3) r ↔ _
  rw [tab₀, tab₁,
    show init₀ r = init₁ r ↔ r = 0 ∨ r = 3 from
      (by decide +kernel : ∀ i : Fin 6, init₀ i = init₁ i ↔ i = 0 ∨ i = 3) r]
  change (⟨d % 6, _⟩ : Fin 6) = 0 ∨ (⟨d % 6, _⟩ : Fin 6) = 3 ↔ _
  simp only [Fin.ext_iff, Fin.val_zero]; omega

private lemma compareOne (t : ℤ) (u v : ℂ) (sum : u + v = t) (det : u * v = 3) (d n : ℕ)
    (count : (n : ℂ) = 3 ^ d + 1 - (u ^ d + v ^ d)) : (n : ℤ) = 3 ^ d + 1 - trace t d :=
  by rw [← tracePowers t u v sum det] at count; exact_mod_cast count

private lemma totals (d : ℕ) (c₀ c₁ : ℕ) (h₀ : (c₀ : ℤ) = 3 ^ d + 1 - trace 0 d)
    (h₁ : (c₁ : ℤ) = 3 ^ d + 1 - trace (-3) d) :
    let r : Fin 6 := ⟨d % 6, by omega⟩
    (c₀ = c₁ ↔ 3 ∣ d) ∧
      (c₀ : ℤ) = 3 ^ d + 1 - (-27) ^ (d / 6) * init₀ r ∧
        (c₁ : ℤ) = 3 ^ d + 1 - (-27) ^ (d / 6) * init₁ r := by
  intro r; refine ⟨?_, ?_, ?_⟩
  · rw [← compare d]; omega
  · rw [h₀, blocks 0 (Or.inl rfl), ← tab₀]
  · rw [h₁, blocks (-3) (Or.inr rfl), ← tab₁]

/-- **Coincident point counts for two ternary cubics.**
Consider $y^2=x^3-x$ and $y^2=x^3-x+1$ over the field of three elements,
including the point at infinity. Their base-field counts are 4 and 7.
Use the elliptic Frobenius comparison: the two roots for each curve have
product three and sum four minus its base count; in degree $d$ the count
is $3^d+1$ minus the sum of their $d$th powers.

The counts agree exactly when three divides the extension degree. The
traces for residues zero through five are $(2,0,-6,0,18,0)$ and
$(2,-3,3,0,-9,27)$ respectively; each block of six is multiplied by
$-27$ to obtain the next. In degrees one through four the count pairs
are $(4,7),(16,7),(28,28),(64,91)$.

Source: Bjorn Poonen, [Elliptic curves](https://library.slmath.org/books/Book44/files/07poonen.pdf#page=10),
§5.3, Examples 1–2, p. 192. The chapter counts the base points. The
extension counts and their coincidence degrees are derived here. -/
public theorem coincident_point_counts_for_two_ternary_elliptic_cubics :
    let E (b : ZMod 3) : WeierstrassCurve.Affine (ZMod 3) := ⟨0, 0, 0, -1, b⟩
    let B₀ := Nat.card (E (0 : ZMod 3)).Point
    let B₁ := Nat.card (E (1 : ZMod 3)).Point
    B₀ = 4 ∧
      B₁ = 7 ∧
        ∀ (d : ℕ),
          0 < d →
            ∀ (K : Type*) [Field K] [Fintype K] [CharP K 3],
              Fintype.card K = 3 ^ d →
                let W (b : K) : WeierstrassCurve.Affine K := ⟨0, 0, 0, -1, b⟩
                let C₀ := Nat.card (W 0).Point
                let C₁ := Nat.card (W 1).Point
                (∃ u v : ℂ,
                    u + v = 4 - B₀ ∧ u * v = 3 ∧ (C₀ : ℂ) = 3 ^ d + 1 - (u ^ d + v ^ d)) →
                  (∃ u v : ℂ,
                      u + v = 4 - B₁ ∧
                        u * v = 3 ∧ (C₁ : ℂ) = 3 ^ d + 1 - (u ^ d + v ^ d)) →
                    let r : Fin 6 := ⟨d % 6, by omega⟩
                    (C₀ = C₁ ↔ 3 ∣ d) ∧
                      (C₀ : ℤ) =
                          3 ^ d + 1 -
                            (-27) ^ (d / 6) * (![2, 0, -6, 0, 18, 0] : Fin 6 → ℤ) r ∧
                        (C₁ : ℤ) =
                          3 ^ d + 1 -
                            (-27) ^ (d / 6) * (![2, -3, 3, 0, -9, 27] : Fin 6 → ℤ) r := by
  intro _ B₀ B₁; have h₀ : B₀ = 4 := (base 0).trans (by decide)
  have h₁ : B₁ = 7 := (base 1).trans (by decide); refine ⟨h₀, h₁, ?_⟩
  intro d _ K _ _ _ _ _ C₀ C₁ ⟨a, b, t₀, n₀, c₀⟩ ⟨x, y, t₁, n₁, c₁⟩; rw [h₀] at t₀
  rw [h₁] at t₁; apply totals
  · exact compareOne 0 a b (by norm_num at t₀ ⊢; exact t₀) n₀ d C₀ c₀
  · exact compareOne (-3) x y (by norm_num at t₁ ⊢; exact t₁) n₁ d C₁ c₁


end TernaryCubics
