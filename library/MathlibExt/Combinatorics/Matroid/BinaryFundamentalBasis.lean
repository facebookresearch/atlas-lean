/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.BinaryCycleSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# Fundamental circuits of a finite binary matroid

For any base of a finite matroid represented over the two-element field, restriction to the
complement of the base gives coordinates on the cycle space. Its coordinate basis consists
of the indicators of the fundamental circuits.

Source: J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on
binary matroids (not read; unverified).
-/

public section

namespace Matroid.DivisionRingRepresentation

open Finset

universe v w

variable {α : Type v} {M : Matroid α} [M.Finite]
  (R : DivisionRingRepresentation.{0, v, w} (ZMod 2) M)

open Classical in
/-- Let $M$ have finite ground set $E$, base $B$, and a representation by columns $v_e$
over $\mathbb F_2$. Let $C$ be the kernel of $x\mapsto\sum_{e\in E} x_e v_e$. Restriction
is a linear isomorphism from $C$ to all binary functions on $E\setminus B$. Its coordinate
basis consists of the indicators of the fundamental circuits of the elements outside $B$.
The dimension of $C$ is $|E|-|B|$, including when the complement is empty. -/
theorem binary_fundamentalCircuit_basis {B : Set α} (hB : M.IsBase B) :
    letI := M.ground_finite.fintype
    letI := (M.ground_finite.sdiff (t := B)).fintype
    let C := LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec)
    ∃ φ : C ≃ₗ[(ZMod 2)ᵐᵒᵖ] (↥(M.E \ B) → (ZMod 2)ᵐᵒᵖ),
      (∀ x j, φ x j = x.val ⟨j.val, j.property.1⟩) ∧
      (∀ j i, ((Module.Basis.ofEquivFun φ) j).val i =
        if i.val ∈ M.fundCircuit j.val B then 1 else 0) ∧
      Module.finrank (ZMod 2)ᵐᵒᵖ C = M.E.ncard - B.ncard := by
  let _ := M.ground_finite.fintype
  let _ := (M.ground_finite.sdiff (t := B)).fintype
  intro C
  let inc : ↥(M.E \ B) → M.E := fun j ↦ ⟨j.val, j.property.1⟩
  let res := (LinearMap.funLeft (ZMod 2)ᵐᵒᵖ (ZMod 2)ᵐᵒᵖ inc).domRestrict C
  have inj : Function.Injective res := by
    refine (injective_iff_map_eq_zero res).mpr fun x hx ↦ ?_
    let s := univ.filter fun i ↦ x.val i ≠ 0
    have hsub : Subtype.val '' (s : Set M.E) ⊆ B := by
      rintro _ ⟨i, hi, rfl⟩
      by_contra h
      exact (mem_filter.mp hi).2 (congrFun hx ⟨i.val, i.property, h⟩)
    have hlin := (R.indep_iff _).mp (hB.indep.subset hsub)
    have hz : ∑ i ∈ s, x.val i • R.vec i = 0 := by
      have hk := LinearMap.mem_ker.mp x.property
      rw [Fintype.linearCombination_apply] at hk
      refine Eq.trans ?_ hk
      exact sum_filter_of_ne fun i _ hi h ↦ hi (by simp [h])
    apply Subtype.ext
    funext i
    by_contra hi
    exact hi (linearIndepOn_finset_iff.mp hlin x.val hz i (mem_filter.mpr ⟨mem_univ _, hi⟩))
  let b (j : ↥(M.E \ B)) (i : M.E) : (ZMod 2)ᵐᵒᵖ :=
    if i.val ∈ M.fundCircuit j.val B then 1 else 0
  have cycle (j : ↥(M.E \ B)) : b j ∈ C := by
    have hc := hB.fundCircuit_isCircuit j.property.1 j.property.2
    let s := univ.filter fun i ↦ b j i ≠ 0
    have hs : Subtype.val '' (s : Set M.E) = M.fundCircuit j.val B := by
      ext a
      constructor
      · rintro ⟨i, hi, rfl⟩
        simpa [s, b] using hi
      · intro ha
        exact ⟨⟨a, hc.subset_ground ha⟩, by simp [s, b, ha], rfl⟩
    refine (R.binary_cycleSpace_eq_ker.1 (b j)).mpr ⟨[s], ?_, by simp, by simp [s]⟩
    simpa [hs] using hc
  have image (j : ↥(M.E \ B)) : res ⟨b j, cycle j⟩ = Pi.single j 1 := by
    funext k
    have iff : k.val ∈ M.fundCircuit j.val B ↔ k = j := by
      constructor
      · intro hk
        have hin := Set.mem_insert_iff.mp (M.fundCircuit_subset_insert _ _ hk)
        exact Subtype.ext (hin.resolve_right k.property.2)
      · rintro rfl
        exact M.mem_fundCircuit _ _
    change b j (inc k) = _
    simp only [b, inc, iff, Pi.single_apply]
  have surj : Function.Surjective res := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun (ZMod 2)ᵐᵒᵖ ↥(M.E \ B)).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [Pi.basisFun_apply]
    exact ⟨_, image j⟩
  let φ := LinearEquiv.ofBijective res ⟨inj, surj⟩
  refine ⟨φ, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro j i
    have he : (Module.Basis.ofEquivFun φ) j = ⟨b j, cycle j⟩ := by
      rw [Module.Basis.coe_ofEquivFun]
      exact φ.symm_apply_eq.mpr (image j).symm
    rw [he]
  · rw [φ.finrank_eq, Module.finrank_pi, Set.fintypeCard_eq_ncard,
      Set.ncard_sdiff hB.subset_ground (M.ground_finite.subset hB.subset_ground)]

end Matroid.DivisionRingRepresentation
