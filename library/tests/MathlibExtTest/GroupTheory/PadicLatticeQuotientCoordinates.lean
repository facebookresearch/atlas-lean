/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PadicLatticeQuotientCoordinates
public import MathlibExt.NumberTheory.Padics.FullLattice
import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# The standard rank-two lattice modulo nine

The integral span of the coordinate axes in $\mathbb Q_3^2$ has $81$ classes modulo $9$.
The vector with coordinates $(11,-1)$ represents the class with residues $(2,8)$.
-/

namespace PadicLatticeQuotientCoordinatesTest

local notation "v" => Pi.basisFun ℚ_[3] (Fin 2)
local notation "L" => Submodule.span ℤ_[3] (Set.range v)
local notation "e" => Module.Basis.restrictScalars ℤ_[3] v

example : Submodule.HasFullPadicBasis L := by
  unfold Submodule.HasFullPadicBasis
  rw [Module.finrank_fin_fun]
  exact ⟨v, e, fun i ↦ ((v).restrictScalars_apply ℤ_[3] i).symm⟩

example : (e).padicQuotientCoordinates 2
    (Submodule.Quotient.mk ((11 : ℤ_[3]) • e 0 - e 1)) = ![2, 8] := by
  have h := (e).padicQuotientCoordinates_mk_sum 2 (![11, -1] : Fin 2 → ℤ_[3])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_smul,
    ← sub_eq_add_neg] at h
  rw [h]
  funext i
  fin_cases i
  · change PadicInt.toZModPow 2 (11 : ℤ_[3]) = 2
    rw [map_ofNat]
    decide
  · change PadicInt.toZModPow 2 (-1 : ℤ_[3]) = 8
    rw [map_neg, map_one]
    decide

/-- **Coordinates on a quotient of a $p$-adic lattice.** The standard lattice in $\mathbb Q_3^2$
has $9^2=81$ residue classes modulo $9$. -/
public theorem card_standardLattice : Nat.card (QuotSMulTop ((3 : ℤ_[3]) ^ 2) L) = 81 := by
  calc
    _ = Nat.card (Fin 2 → ZMod (3 ^ 2)) := by
      simpa only [Nat.cast_ofNat] using Nat.card_congr ((e).padicQuotientCoordinates 2).toEquiv
    _ = 9 ^ 2 := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      decide
    _ = 81 := rfl

end PadicLatticeQuotientCoordinatesTest
