/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGCoherentPosetIndex

/-!
# Tests for the free DG index

The empty word is the identity even on a singleton interval. On three vertices the
boundary of the two-edge chain distinguishes the direct edge from the composite.
-/

namespace MathlibExtTest.CategoryTheory.DGCoherentPosetIndex

open MathlibExt.CategoryTheory.DGCoherentIndexModels
open MathlibExt.CategoryTheory.DGCoherentPosetIndex
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

private def triangle : Generator (Fin 3) 0 2 1 where
  vertices := id
  strict := strictMono_id
  first := rfl
  last := rfl

example (k : Type) [Field k] :
    (dg_coherent_poset_index k (Fin 1)).objects.symm 0 = (0 : Fin 1) := rfl

example (k : Type) [Field k] :
    ((dg_coherent_poset_index k (Fin 3)).cell triangle : space k (0 : Fin 3) 2 (-1)).val =
      atom [.inl (1 : Fin 3), .inr 2] := rfl

example (k : Type) [Field k] :
    boundary (atom (k := k) (segment triangle)) =
      atom [.inr (2 : Fin 3)] - atom [.inr 1, .inr 2] := by
  rw [boundary_segment, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  change _ - atom [.inr 1] * atom [.inr 2] = _
  rw [← map_mul]
  rfl

example (k : Type) [Field k] (a : Fin 1) :
    ((dg_coherent_poset_index k (Fin 1)).termIso a a 0).hom
      (wordElement (dg_coherent_poset_index k (Fin 1)).category
        (dg_coherent_poset_index k (Fin 1)).objects (dg_coherent_poset_index k (Fin 1)).cell
        (.nil a)) =
      Finsupp.single ⟨Word.nil a, rfl⟩ 1 :=
  (dg_coherent_poset_index k (Fin 1)).word_eq (.nil a)

private def tetrahedron : Generator (Fin 4) 0 3 2 where
  vertices := id
  strict := strictMono_id
  first := rfl
  last := rfl

example (k : Type) [Field k] :
    boundary (atom (k := k) (segment tetrahedron)) =
      (atom [.inl (2 : Fin 4), .inr 3] - atom [.inr 1, .inl 2, .inr 3]) -
      (atom [.inl 1, .inr 3] - atom [.inl 1, .inr 2, .inr 3]) := by
  rw [boundary_segment, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul,
    ← sub_eq_add_neg, atom, ← map_mul (MonoidAlgebra.of k _)]
  rfl

open _root_.CategoryTheory MathlibExt.DGSource in
example (k : Type) [Field k] (a b : Fin 3) :
    let R := dg_coherent_poset_index k (Fin 3)
    ∃ f : dgHomComplex k (R.objects.symm a) (R.objects.symm b) ⟶ linearizedHom k a b,
      QuasiIso f :=
  ⟨augmentationMap k a b, augmentation_quasiIso a b⟩

example (k : Type) [Field k] : line k ((0, 1) : ℕ × ℕ) (1, 0) 0 = ⊥ := by
  have h : ¬ ((0, 1) : ℕ × ℕ) ≤ (1, 0) := by decide
  simp [line, h]

end MathlibExtTest.CategoryTheory.DGCoherentPosetIndex
