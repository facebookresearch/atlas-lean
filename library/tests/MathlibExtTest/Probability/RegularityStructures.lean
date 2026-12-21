/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RegularityStructures

/-!
# Regularity structure tests

The polynomial regularity structure has the index set `ℕ ⊂ ℝ`, and its unit is the constant
polynomial `1`. The operator `Γ_h` sends the variable `X i` to `X i + h i`, and `h ↦ Γ_h` is an
injective homomorphism, so the structure group is a copy of `(ℝ^d, +)`.
-/

open MvPolynomial
open MathlibExt.Probability.RegularityStructures

namespace MathlibExtTest.Probability.RegularityStructures

variable {d : ℕ} {𝔰 : Fin d → ℕ}

-- The index set of the polynomial regularity structure is `ℕ ⊂ ℝ`.
example (h𝔰 : ∀ i, 0 < 𝔰 i) :
    (polynomialRegularityStructure d 𝔰 h𝔰).A = Set.range ((↑) : ℕ → ℝ) :=
  rfl

-- The unit of the polynomial regularity structure is the constant polynomial `1`.
example (h𝔰 : ∀ i, 0 < 𝔰 i) :
    polyEquiv h𝔰 (DirectSum.of (PolyPiece 𝔰) ⟨0, 0, Nat.cast_zero⟩
      (polynomialRegularityStructure d 𝔰 h𝔰).unit) = 1 :=
  polyEquiv_unit h𝔰

-- `Γ_h` sends the variable `X i` to `X i + h i`.
private theorem polyEquiv_translationOp_X (h𝔰 : ∀ i, 0 < 𝔰 i) (h : Fin d → ℝ) (i : Fin d) :
    polyEquiv h𝔰 (translationOp h𝔰 h (monomialVec h𝔰 (Finsupp.single i 1))) =
      X i + C (h i) := by
  rw [translationOp_apply, LinearEquiv.apply_symm_apply]
  have hX : polyEquiv h𝔰 (monomialVec h𝔰 (Finsupp.single i 1)) = X i :=
    toPoly_monomialVec h𝔰 _
  rw [hX, translate_X]

example (h𝔰 : ∀ i, 0 < 𝔰 i) (h : Fin d → ℝ) (i : Fin d) :
    polyEquiv h𝔰 (translationOp h𝔰 h (monomialVec h𝔰 (Finsupp.single i 1))) =
      X i + C (h i) :=
  polyEquiv_translationOp_X h𝔰 h i

-- `Γ_h ∘ Γ_g = Γ_{h + g}`.
example (h𝔰 : ∀ i, 0 < 𝔰 i) (h g : Multiplicative (Fin d → ℝ)) :
    translationHom h𝔰 (h * g) = translationHom h𝔰 h * translationHom h𝔰 g :=
  map_mul _ h g

-- `h ↦ Γ_h` is injective, so the structure group is a copy of `(ℝ^d, +)`.
example (h𝔰 : ∀ i, 0 < 𝔰 i) : Function.Injective (translationHom h𝔰) := by
  intro h g hhg
  apply Multiplicative.toAdd.injective
  funext i
  have hi := congrArg (fun Γ => polyEquiv h𝔰 (Γ (monomialVec h𝔰 (Finsupp.single i 1)))) hhg
  have hh : translationHom h𝔰 h = translationOp h𝔰 (Multiplicative.toAdd h) := rfl
  have hg : translationHom h𝔰 g = translationOp h𝔰 (Multiplicative.toAdd g) := rfl
  simp only [hh, hg, polyEquiv_translationOp_X, add_right_inj, C_inj] at hi
  exact hi

end MathlibExtTest.Probability.RegularityStructures
