/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A tensor that is not a sum of two pure tensors -/

open Module Submodule
open scoped TensorProduct

namespace TensorProduct

/-- **Two pure tensors do not suffice when both factors have dimension greater than two.**
Let $V$ and $W$ be finite-dimensional vector spaces over a field, each of dimension greater than
two. Some tensor in $V \otimes W$ cannot be written as $x \otimes u+y \otimes v$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§9D, Exercise 7, p. 381](https://linear.axler.net/LADR4e.pdf#page=395), for real or complex
spaces under the [chapter assumptions, p. 332](https://linear.axler.net/LADR4e.pdf#page=346).
The extension to arbitrary fields is derived here. -/
public theorem exists_ne_tmul_add_tmul {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hV : 2 < finrank K V) (hW : 2 < finrank K W) :
    ∃ t : V ⊗[K] W, ∀ (x y : V) (u v : W), t ≠ x ⊗ₜ[K] u + y ⊗ₜ[K] v := by
  classical
  let b := finBasis K V
  let f : Fin 3 → W := (finBasis K W) ∘ Fin.castLE hW
  have hf : LinearIndependent K f :=
    (finBasis K W).linearIndependent.comp _ (Fin.castLE_injective _)
  let t := ∑ j : Fin 3, b (Fin.castLE hV j) ⊗ₜ[K] f j
  refine ⟨t, ?_⟩
  intro x y u v heq
  let P := span K ({u, v} : Set W)
  have hu : u ∈ P := subset_span (by simp)
  have hv : v ∈ P := subset_span (by simp)
  -- Reading the j-th coefficient gives f j on the left and an element of span {u,v} on the right.
  have slices (j : Fin 3) : f j ∈ P := by
    let i := Fin.castLE hV j
    let C := equivFinsuppOfBasisLeft (N := W) b
    have hcoef : C t i = f j := by
      simp [t, C, i, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [← hcoef, heq, map_add, Finsupp.add_apply]
    simp only [C, equivFinsuppOfBasisLeft_apply_tmul_apply]
    exact P.add_mem (P.smul_mem _ hu) (P.smul_mem _ hv)
  have hle : span K (Set.range f) ≤ P := span_le.mpr (Set.range_subset_iff.mpr slices)
  have hthree : 3 ≤ finrank K P := by
    simpa [finrank_span_eq_card hf] using Submodule.finrank_mono hle
  have htwo : finrank K P ≤ 2 := (finrank_span_le_ncard _ (Set.toFinite _)).trans
    (by simpa using Set.ncard_insert_le u ({v} : Set W))
  omega

end TensorProduct
