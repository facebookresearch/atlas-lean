/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.NilpotentAnnihilatingPartners
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Matrix.NilpotentPartnerTests

open Module LinearMap

variable {K : Type*} [Field K] [Finite K] {n : ℕ}

private abbrev partners (A : Matrix (Fin n) (Fin n) K) :=
  {B : Matrix (Fin n) (Fin n) K // A * B = 0 ∧ B * A = 0 ∧ IsNilpotent B}

-- If the kernel is contained in the image, every annihilating partner is nilpotent.
example (A : Matrix (Fin n) (Fin n) K) (h : (toLin' A).ker ≤ (toLin' A).range) :
    Nat.card (partners A) = Nat.card K ^ (finrank K (toLin' A).ker ^ 2) := by
  let a := toLin' A
  have he : a.range.mkQ ∘ₗ a.ker.subtype = 0 := by
    apply LinearMap.ext; intro v; exact (Submodule.Quotient.mk_eq_zero _).mpr (h v.prop)
  calc
    _ = Nat.card K ^ (finrank K a.ker ^ 2 - finrank K (a.range.mkQ ∘ₗ a.ker.subtype).range) :=
      natCard_nilpotent_annihilating_partners K A
    _ = _ := by rw [LinearMap.range_eq_bot.mpr he, finrank_bot, Nat.sub_zero]

-- For an idempotent A, including nonnilpotent projections, the exponent instead loses m.
example (A : Matrix (Fin n) (Fin n) K) (h : A * A = A) :
    let m := finrank K (toLin' A).ker
    Nat.card (partners A) = Nat.card K ^ (m ^ 2 - m) := by
  let a := toLin' A
  have ha : a ∘ₗ a = a := by simpa [a, toLin'_mul] using congrArg toLin' h
  have hi : Function.Injective (a.range.mkQ ∘ₗ a.ker.subtype) := by
    apply LinearMap.ker_eq_bot.mp; rw [Submodule.eq_bot_iff]; intro x hx
    have hx' : (x : Fin n → K) ∈ a.range := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨y, hy⟩ := hx'
    apply Subtype.ext
    calc
      x.val = a y := hy.symm
      _ = a (a y) := (LinearMap.congr_fun ha y).symm
      _ = 0 := hy ▸ x.prop
  have hd := LinearMap.finrank_range_of_inj hi
  calc
    _ = Nat.card K ^ (finrank K a.ker ^ 2 - finrank K (a.range.mkQ ∘ₗ a.ker.subtype).range) :=
      natCard_nilpotent_annihilating_partners K A
    _ = _ := by rw [hd]

end Matrix.NilpotentPartnerTests
