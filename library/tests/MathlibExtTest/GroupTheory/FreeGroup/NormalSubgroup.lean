/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.NormalSubgroup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for normal subgroups and finite index in free groups
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.NormalSubgroup

open _root_.FreeGroup (of lift)
open scoped commutatorElement

/- A subgroup on which a homomorphism to `ℤ` vanishes has infinite index if the homomorphism maps a
basis element to one. -/
private theorem not_finiteIndex {I : Type} {f : FreeGroup I →* Multiplicative ℤ} {i : I}
    (hi : f (of i) = Multiplicative.ofAdd 1) {N : Subgroup (FreeGroup I)} (h : N ≤ f.ker) :
    ¬ N.FiniteIndex := by
  intro hN
  have := Subgroup.finiteIndex_of_le h
  have hs : Function.Surjective f := fun m => ⟨of i ^ m.toAdd, by simp [hi, ← ofAdd_zsmul]⟩
  have := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv
  exact not_finite (Multiplicative ℤ)

/- The homomorphism to `ℤ` that maps every basis element to one. -/
private abbrev total (I : Type) : FreeGroup I →* Multiplicative ℤ :=
  lift fun _ => Multiplicative.ofAdd 1

/- Its kernel is not finitely generated if there are two basis elements. The rank may be
infinite. -/
example {I : Type} {i j : I} (hij : i ≠ j) : ¬ (total I).ker.FG := by
  refine IsFreeGroup.not_fg_of_normal (fun h => hij ?_) (not_finiteIndex (i := i) (by simp) le_rfl)
  have hm : of i * (of j)⁻¹ ∈ (total I).ker := by simp [MonoidHom.mem_ker]
  rw [h, Subgroup.mem_bot, mul_inv_eq_one] at hm
  exact FreeGroup.of_injective hm

/- The commutator subgroup of the free group of rank two is not finitely generated. -/
example : ¬ (commutator (FreeGroup (Fin 2))).FG := by
  refine IsFreeGroup.not_fg_of_normal (fun h => ?_) (not_finiteIndex (f := total _) (i := 0)
    (by simp) (Group.Abelianization.commutator_le_ker _))
  have hm : ⁅of (0 : Fin 2), of 1⁆ ∈ commutator (FreeGroup (Fin 2)) :=
    Subgroup.commutator_mem_commutator trivial trivial
  rw [h, Subgroup.mem_bot] at hm
  exact absurd hm (by decide)

/- In infinite rank, a finitely generated subgroup contains no nontrivial normal subgroup of the
whole group: some basis element does not occur in the generators. -/
example {H N : Subgroup (FreeGroup ℕ)} [N.Normal] (hNH : N ≤ H) (hH : H.FG) : N = ⊥ := by
  by_contra hN
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff H).mp hH
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (hS.toFinset.biUnion fun w => (w.toWord.map Prod.fst).toFinset)
  refine not_finiteIndex (f := lift (Pi.mulSingle n (Multiplicative.ofAdd 1))) (i := n) (by simp)
    ((Subgroup.closure_le _).mpr fun w hw => ?_)
    (IsFreeGroup.finiteIndex_of_normal_le hN hNH hH)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨⟨i, b⟩, hx, rfl⟩ := List.mem_map.mp hy
  have : i ≠ n := fun h => hn (Finset.mem_biUnion.mpr
    ⟨w, hS.mem_toFinset.mpr hw, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hx, h⟩)⟩)
  cases b <;> simp [this]

end MathlibExtTest.GroupTheory.FreeGroup.NormalSubgroup
