/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Max

/-!
# A large-support element of a coordinate subspace

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §2, Lemma 2.4.
-/

namespace Submodule
open Finset

/-- **A vector of weight at least the dimension.**
Let $I$ be a finite index set, $K$ a field, and $V$ a linear subspace of the coordinate space
$K^I$. Some $v\in V$ takes the value one on at least $\dim_K V$ coordinates. In particular its
Hamming weight (the number of nonzero coordinates) is at least that dimension. No condition
is imposed on the remaining coordinates.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §2, Lemma 2.4, p. 10, for the nonzero-coordinate conclusion. The prescribed ones follow from the pivot-coordinate argument. -/
public theorem exists_weight_ge_finrank {K I : Type*} [Field K] [Fintype I] [DecidableEq K]
    (V : Submodule K (I → K)) : ∃ v : V, Module.finrank K V ≤
    (univ.filter fun i => (v : I → K) i = 1).card := by
  classical
  let sep (s : Finset I) := ∀ v : V, (∀ i ∈ s, (v : I → K) i = 0) → v = 0
  let C := (univ : Finset (Finset I)).filter sep
  have hex : C.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, fun v hv => Subtype.ext
    (funext fun i => hv i (mem_univ _))⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image C Finset.card hex
  have hsep := (mem_filter.mp hs).2
  let L : V →ₗ[K] (s → K) := {
    toFun := fun x i => (x : I → K) i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective L := by
    intro x y e; apply sub_eq_zero.mp; apply hsep
    intro i hi; exact sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
  have rank : Module.finrank K V ≤ s.card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using L.finrank_le_finrank_of_injective hinj
  have witness (i : s) : ∃ v : V, (v : I → K) i = 1 ∧
      ∀ j : s, j ≠ i → (v : I → K) j = 0 := by
    have hns : ¬sep (s.erase i) := fun h => (Nat.not_le.mpr (card_erase_lt_of_mem i.2))
      (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    change ¬∀ v : V, (∀ j ∈ s.erase i, (v : I → K) j = 0) → v = 0 at hns
    push Not at hns; obtain ⟨v,hv,hn⟩ := hns
    have hvi : (v : I → K) i ≠ 0 := fun h => hn (hsep v (by
      intro j hj; by_cases e : j = i
      · simpa only [e] using h
      · exact hv _ (mem_erase.mpr ⟨e,hj⟩)))
    refine ⟨((v : I → K) i)⁻¹ • v, inv_mul_cancel₀ hvi, ?_⟩
    intro j hj
    change _ * (v : I → K) j = 0
    rw [hv _ (mem_erase.mpr ⟨fun e => hj (Subtype.ext e),j.2⟩),mul_zero]
  choose w hw hz using witness
  refine ⟨∑ i, w i, rank.trans (card_le_card ?_)⟩
  intro i hi; refine mem_filter.mpr ⟨mem_univ _,?_⟩
  let j : s := ⟨i,hi⟩
  change (V.subtype (∑ l, w l)) j = 1
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · exact hw j
  · intro l _ hl; exact hz l j hl.symm
  · simp

end Submodule
