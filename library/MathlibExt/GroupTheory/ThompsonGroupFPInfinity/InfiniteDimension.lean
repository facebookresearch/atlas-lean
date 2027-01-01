/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.AbelianSubgroups
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.LatticeExt
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.RestrictionDimension

/-!
# Infinite integral cohomological dimension of the split group

A strict dimension bound restricts to the image of each free abelian subgroup.
The independent bump coordinates of the rank-`n` image give a nonzero Ext
class in degree `n`, contradicting a strict bound of `n`.
-/

public section

open CategoryTheory ThompsonHomology

namespace ThompsonPL

/-- The trivial integers of the half-line group have infinite projective dimension. -/
theorem infinite_dimension (n : ℕ) : ¬ HasProjectiveDimensionLT
    ((Rep.toModuleMonoidAlgebra (k := ℤ) (G := splitGroup)).obj
      (Rep.trivial ℤ splitGroup ℤ)) n := by
  intro h
  let S := (abelianMap n).range
  let e : (Fin n → Multiplicative ℤ) ≃* S := MonoidHom.ofInjective (abelianMap_injective n)
  let sc : CommGroup S := { S.toGroup with
    mul_comm := fun a b ↦ e.symm.injective (by simp only [map_mul, mul_comm]) }
  have hs := subgroup_dimension_bound S n h
  exact not_dimension_lt_rank e.symm.toMonoidHom e.symm.surjective hs

end ThompsonPL
