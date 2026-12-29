/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementaryPi
import Mathlib.Data.ZMod.Basic

namespace Matrix.GeneralLinearGroup

private inductive Factor
  | integers | residues | matrices
  deriving DecidableEq

private instance : Fintype Factor where
  elems := {.integers, .residues, .matrices}
  complete k := by cases k <;> simp

private def Coeff : Factor → Type
  | .integers => ℤ
  | .residues => ZMod 5
  | .matrices => Matrix (Fin 2) (Fin 2) ℤ

private instance (k : Factor) : Ring (Coeff k) := by
  cases k <;> unfold Coeff <;> infer_instance

private def coordinates (k : Factor) : GL (Fin 2) (Coeff k) :=
  match k with
  | .integers => elementary 0 1 (by decide) (2 : ℤ)
  | .residues => elementary 1 0 (by decide) (3 : ZMod 5)
  | .matrices => elementary 0 1 (by decide) (Matrix.single 0 1 1)

private def assembled : GL (Fin 2) (∀ k, Coeff k) :=
  (piMulEquiv Coeff).symm coordinates

-- The converse criterion detects membership of this assembled mixed family.
example : assembled ∈ elementarySubgroup (Fin 2) (∀ k, Coeff k) := by
  apply mem_elementarySubgroup_pi_iff.mpr
  intro k
  rw [← piMulEquiv_apply, assembled, MulEquiv.apply_symm_apply]
  cases k <;> exact elementary_mem_elementarySubgroup _ _ (by decide) _

example : assembled.val 0 1 Factor.integers = (2 : ℤ) := by
  rw [assembled, piMulEquiv_symm_val_apply]
  change ((elementary (n := Fin 2) 0 1 (by decide) (2 : ℤ)).val) 0 1 = 2
  simp [Matrix.single]

example : assembled.val 1 0 Factor.residues = (3 : ZMod 5) := by
  rw [assembled, piMulEquiv_symm_val_apply]
  change ((elementary (n := Fin 2) 1 0 (by decide) (3 : ZMod 5)).val) 1 0 = 3
  simp [Matrix.single]

example : assembled.inv 0 1 Factor.matrices 0 1 = (-1 : ℤ) := by
  rw [assembled, piMulEquiv_symm_inv_apply]
  change ((elementary (n := Fin 2) 0 1 (by decide)
    (Matrix.single 0 1 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).inv) 0 1 0 1 = -1
  change ((1 + Matrix.single 0 1 (-(Matrix.single 0 1 (1 : ℤ)))) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ)) 0 1 0 1 = -1
  simp [Matrix.single]

-- The empty family requires no choice of a coefficient coordinate.
example (g : GL (Fin 2) (PEmpty → ℤ)) : g ∈ elementarySubgroup (Fin 2) (PEmpty → ℤ) :=
  mem_elementarySubgroup_pi_iff.mpr fun k => PEmpty.elim k

end Matrix.GeneralLinearGroup
