/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorBasisSplit

/-!
# Tensor coordinates of signed degree-two inclusion

The native tensor-product basis reads a signed wedge as a two-by-two
minor. The ordered projection retains an upper coordinate, negates its
transposed coordinate below the diagonal, and vanishes on the diagonal.
This gives its coordinates on arbitrary tensors, not only on generators.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {I : Type uI} (b : Module.Basis I R M)

/-- A signed wedge has the minor determined by two basis coordinates.

\(C_{ij}(\delta(x\wedge y))=x_i y_j-y_i x_j\).

Source: derived here. -/
theorem twoTensorUnshuffle_coordinate_ιMulti (v : Fin 2 → M) (i j : I) :
    (b.tensorProduct b).repr (twoTensorUnshuffle R M (ιMulti R 2 v)) (i, j) =
      b.repr (v 0) i * b.repr (v 1) j -
        b.repr (v 1) i * b.repr (v 0) j := by
  rw [twoTensorUnshuffle_ιMulti, map_sub]
  simp only [Finsupp.sub_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul, mul_comm]

variable [LinearOrder I]

/-- On a tensor basis vector the ordered projection is its signed wedge or zero.

\(Q_b(b_i\otimes b_j)=\mathbf1_{i<j}(b_i\otimes b_j-b_j\otimes b_i)\).

Source: derived here. -/
theorem twoTensorProjection_basis (i j : I) :
    twoTensorProjection R b (b i ⊗ₜ[R] b j) =
      if i < j then b i ⊗ₜ[R] b j - b j ⊗ₜ[R] b i else 0 := by
  unfold twoTensorProjection
  rw [LinearMap.comp_apply, twoTensorRetraction_basis]
  by_cases h : i < j
  · simp only [h, if_true, twoTensorWedge_tmul, twoTensorUnshuffle_ιMulti]
  · simp only [h, if_false, map_zero]

/-- A coordinate after projection is an upper coordinate, its negative transpose, or zero.

\(C_{ij}Q_b=C_{ij}\ (i<j),\quad-C_{ji}\ (j<i),\quad0\ (i=j)\).

Source: derived here. -/
theorem tensorCoordinate_comp_twoTensorProjection (i j : I) :
    ((b.tensorProduct b).coord (i, j)).comp (twoTensorProjection R b) =
      if i < j then (b.tensorProduct b).coord (i, j)
      else if j < i then -(b.tensorProduct b).coord (j, i) else 0 := by
  classical
  apply (b.tensorProduct b).ext
  rintro ⟨a, c⟩
  rw [Module.Basis.tensorProduct_apply]
  by_cases hac : (a, c) = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hac
    rcases lt_trichotomy i j with hij | hij | hji
    · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
      simp [twoTensorProjection_basis, Module.Basis.coord_apply,
        ← Module.Basis.tensorProduct_apply, hij, hji, ne_of_lt hij]
    · subst j
      simp [twoTensorProjection_basis, Module.Basis.coord_apply,
        ← Module.Basis.tensorProduct_apply]
    · have hij : ¬ i < j := not_lt_of_ge (le_of_lt hji)
      simp [twoTensorProjection_basis, Module.Basis.coord_apply,
        ← Module.Basis.tensorProduct_apply, hij, hji, ne_of_gt hji]
  · by_cases hca : (c, a) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hca
      rcases lt_trichotomy i j with hij | hij | hji
      · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
        simp [twoTensorProjection_basis, Module.Basis.coord_apply,
          ← Module.Basis.tensorProduct_apply, hij, hji, ne_of_lt hij]
      · subst j
        simp [twoTensorProjection_basis, Module.Basis.coord_apply,
          ← Module.Basis.tensorProduct_apply]
      · have hij : ¬ i < j := not_lt_of_ge (le_of_lt hji)
        simp [twoTensorProjection_basis, Module.Basis.coord_apply,
          ← Module.Basis.tensorProduct_apply, hij, hji, ne_of_gt hji]
    · have har : (a, c) ≠ (j, i) := by
        intro h
        apply hca
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      simp [twoTensorProjection_basis, Module.Basis.coord_apply,
        ← Module.Basis.tensorProduct_apply, Finsupp.single_apply,
        hac, Ne.symm hac, hca, Ne.symm hca, har, Ne.symm har]

/-- The coordinate formula for the ordered projection holds on every tensor.

\(C_{ij}(Q_b t)=C_{ij}t\ (i<j),\quad-C_{ji}t\ (j<i),\quad0\ (i=j)\).

Source: derived here. -/
theorem twoTensorProjection_coordinate (t : M ⊗[R] M) (i j : I) :
    (b.tensorProduct b).repr (twoTensorProjection R b t) (i, j) =
      if i < j then (b.tensorProduct b).repr t (i, j)
      else if j < i then -(b.tensorProduct b).repr t (j, i) else 0 := by
  have h := LinearMap.congr_fun (tensorCoordinate_comp_twoTensorProjection R b i j) t
  by_cases hij : i < j
  · simpa only [hij, if_true, LinearMap.comp_apply, Module.Basis.coord_apply] using h
  · by_cases hji : j < i
    · simpa only [hij, hji, if_false, if_true, LinearMap.comp_apply,
        Module.Basis.coord_apply, LinearMap.neg_apply] using h
    · simpa only [hij, hji, if_false, LinearMap.comp_apply,
        Module.Basis.coord_apply, LinearMap.zero_apply] using h

/-- Every projected tensor has zero diagonal coordinates, in every characteristic.

\(C_{ii}(Q_b t)=0\).

Source: derived here. -/
theorem twoTensorProjection_diagonal (t : M ⊗[R] M) (i : I) :
    (b.tensorProduct b).repr (twoTensorProjection R b t) (i, i) = 0 := by
  simp only [twoTensorProjection_coordinate, lt_self_iff_false, if_false]

/-- Opposite coordinates of a projected tensor add to zero.

\(C_{ij}(Q_b t)+C_{ji}(Q_b t)=0\).

Source: derived here. -/
theorem twoTensorProjection_skew (t : M ⊗[R] M) (i j : I) :
    (b.tensorProduct b).repr (twoTensorProjection R b t) (i, j) +
      (b.tensorProduct b).repr (twoTensorProjection R b t) (j, i) = 0 := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    simp only [twoTensorProjection_coordinate, hij, hji, if_true, if_false,
      add_neg_cancel]
  · subst j
    simp only [twoTensorProjection_diagonal, zero_add]
  · have hij : ¬ i < j := not_lt_of_ge (le_of_lt hji)
    simp only [twoTensorProjection_coordinate, hij, hji, if_true, if_false,
      neg_add_cancel]

end exteriorPower
