/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PureFreeSubgroupDirectSummandKourovka3Problem22
import Mathlib.LinearAlgebra.Projection

/-!
# Tests of the locally pure-free counterexample

## Main results

The refutation implies that a nontrivial locally pure-free abelian group need not be free.
The concrete integral tests enclose the finite set `{-2, 3}` in a pure finitely generated free subgroup
(the whole group `ℤ`) and show that the subgroup of even integers is not pure.

A private argument constructs an integer summand in any nontrivial free abelian group.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.22 (V. I.
Kuz'minov).
-/

namespace MathlibExtTest.GroupTheory.PureFreeSubgroupDirectSummandKourovka3Problem22

open MathlibExt.GroupTheory.PureSubgroupShared
open MathlibExt.GroupTheory.PureFreeSubgroupDirectSummandKourovka3Problem22Wanted

private theorem free_hasIntSummand (A : Type) [AddCommGroup A] [Nontrivial A]
    [Module.Free ℤ A] :
    ∃ C D : AddSubgroup A, IsCompl C D ∧ Nonempty (C ≃+ ℤ) := by
  classical
  let b := Module.Free.chooseBasis ℤ A
  let i : Module.Free.ChooseBasisIndex ℤ A := Classical.arbitrary _
  let u := LinearMap.toSpanSingleton ℤ A (b i)
  let φ := b.coord i
  have hleft : Function.LeftInverse φ u := by
    intro z
    simp [φ, u, Module.Basis.coord_apply]
  let e := LinearEquiv.ofInjective u hleft.injective
  let ψ : A →ₗ[ℤ] u.range := e.toLinearMap.comp φ
  have hψ (x : u.range) : ψ x.val = x := by
    obtain ⟨z, rfl⟩ := e.surjective x
    change e (φ (u z)) = e z
    rw [hleft z]
  refine ⟨u.range.toAddSubgroup, ψ.ker.toAddSubgroup, ?_, ⟨e.symm.toAddEquiv⟩⟩
  exact AddSubgroup.toIntSubmodule.symm.isCompl (LinearMap.isCompl_of_proj hψ)

example : ¬ ∀ (A : Type) [AddCommGroup A], Nontrivial A →
    (∀ S : Finset A, ∃ B : AddSubgroup A, (S : Set A) ⊆ B ∧ IsPureSubgroup B ∧ B.FG ∧
      Module.Free ℤ B) → Module.Free ℤ A := by
  intro hfree
  apply locallyPureFreeHasIntSummand_refuted
  intro A _ hnontrivial hlocal
  let : Nontrivial A := hnontrivial
  let : Module.Free ℤ A := hfree A hnontrivial hlocal
  exact free_hasIntSummand A

example : ∃ B : AddSubgroup ℤ, (({-2, 3} : Finset ℤ) : Set ℤ) ⊆ B ∧
    IsPureSubgroup B ∧ B.FG ∧ Module.Free ℤ B := by
  refine ⟨⊤, fun _ _ ↦ trivial, ?_, ?_, ?_⟩
  · intro n a _
    exact ⟨a, trivial, rfl⟩
  · exact AddGroup.fg_def.mp inferInstance
  · exact Module.Free.of_equiv (AddSubgroup.topEquiv.toIntLinearEquiv.symm)

example : ¬ IsPureSubgroup (AddSubgroup.zmultiples (2 : ℤ)) := by
  intro h
  have hmem : (2 : ℤ) • (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := by
    apply AddSubgroup.mem_zmultiples_iff.mpr
    exact ⟨1, by simp⟩
  obtain ⟨b, hb, he⟩ := h 2 1 hmem
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  simp only [zsmul_eq_mul, Int.cast_id] at hk he
  omega


end MathlibExtTest.GroupTheory.PureFreeSubgroupDirectSummandKourovka3Problem22
