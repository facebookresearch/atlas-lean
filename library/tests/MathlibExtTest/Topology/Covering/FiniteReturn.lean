/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.FiniteReturn
import Mathlib.Tactic

noncomputable section

open Set MulAction Topology OrbitSlice
open scoped Pointwise Topology

namespace FiniteReturnTest

private lemma finiteSigns (x : ℚ) : FiniteReturn ℤˣ x := ⟨univ, Filter.univ_mem, Set.toFinite _⟩

-- Reflection fixes the center and acts nontrivially inside its slice. Its two representatives
-- 1 and -1 give one point, including after applying the inverse of the quotient chart.
private def atZero : Slice ℤˣ (0 : ℚ) where
  region := ⊤
  isOpen_region := isOpen_univ
  mem_region := trivial
  fix_of_return := fun {_} {_} _ _ ↦ by simp

private abbrev onePoint : atZero.region := ⟨(1 : ℚ), trivial⟩
private abbrev minusPoint : atZero.region := ⟨(-1 : ℚ), trivial⟩
private abbrev cls := Quotient.mk (orbitRel (stabilizer ℤˣ (0 : ℚ)) atZero.region)
private lemma same : cls minusPoint = cls onePoint := by
  apply Quotient.sound
  refine ⟨⟨-1, show (-1 : ℤˣ) • (0 : ℚ) = 0 by simp⟩, Subtype.ext ?_⟩
  change (-1 : ℤˣ) • (1 : ℚ) = -1
  simp [Units.smul_def]

example : onePoint ≠ minusPoint ∧ atZero.chart (cls minusPoint) = atZero.chart (cls onePoint) := by
  refine ⟨fun h ↦ (by norm_num : (1 : ℚ) ≠ -1) (congrArg Subtype.val h), congrArg atZero.chart same⟩

example : atZero.chart.symm (atZero.chart (cls minusPoint)) = cls onePoint := by
  rw [atZero.chart.symm_apply_apply]; exact same

example : (atZero.chart (cls minusPoint)).val = Quotient.mk (orbitRel ℤˣ ℚ) (-1 : ℚ) :=
  atZero.chart_mk minusPoint

-- At a nonfixed center, choose the slice within a prescribed positive neighborhood.
example : ∃ S : Slice ℤˣ (1 : ℚ), (S.region : Set ℚ) ⊆ Ioi 0 ∧
    Disjoint ((fun y : ℚ ↦ (-1 : ℤˣ) • y) '' (S.region : Set ℚ)) S.region := by
  obtain ⟨S, hs⟩ := exists_slice_subset (finiteSigns 1) (N := Ioi (0 : ℚ))
    (isOpen_Ioi.mem_nhds (by norm_num))
  refine ⟨S, hs, ?_⟩
  by_contra hh
  have h := (S.returns_iff (-1)).mp (not_disjoint_iff_nonempty_inter.mp hh)
  have he := mem_stabilizer_iff.mp h
  norm_num [Units.smul_def] at he

private abbrev Tr := Multiplicative ℤ
private instance : MulAction Tr ℚ where
  smul g y := (g.toAdd : ℚ) + y
  one_smul _ := by change (↑(0 : ℤ) : ℚ) + _ = _; simp
  mul_smul g h y := by
    change ((↑(g.toAdd + h.toAdd) : ℚ) + y) = (g.toAdd : ℚ) + ((h.toAdd : ℚ) + y)
    simp [add_assoc]
private instance : ContinuousConstSMul Tr ℚ := ⟨fun _ ↦ continuous_const.add continuous_id⟩
private instance : IsCancelSMul Tr ℚ := ⟨fun g h y he ↦ by
  have e : (g.toAdd : ℚ) = h.toAdd := add_right_cancel he
  exact Multiplicative.toAdd.injective (by exact_mod_cast e)⟩

-- The group of translations is infinite, but a rational interval of radius 1/4 has only
-- the identity as a returning integer translation. No locally compact space is needed.
private lemma finiteShifts (x : ℚ) : FiniteReturn Tr x := by
  let U := Ioo (x - 1/4) (x + 1/4)
  refine ⟨U, isOpen_Ioo.mem_nhds (show x ∈ U from ⟨by linarith, by linarith⟩), ?_⟩
  apply (Set.finite_singleton 1).subset
  rintro g ⟨_, ⟨y, hy, rfl⟩, hz⟩
  change x - 1/4 < (g.toAdd : ℚ) + y ∧ (g.toAdd : ℚ) + y < x + 1/4 at hz
  change x - 1/4 < y ∧ y < x + 1/4 at hy
  have h₁ : -1 < (g.toAdd : ℚ) := by linarith [hz.1, hy.2]
  have h₂ : (g.toAdd : ℚ) < 1 := by linarith [hz.2, hy.1]
  change g = 1
  apply Multiplicative.toAdd.injective
  change g.toAdd = 0
  have h₃ : -1 < g.toAdd := by exact_mod_cast h₁
  have h₄ : g.toAdd < 1 := by exact_mod_cast h₂
  omega

example : IsQuotientCoveringMap (Quotient.mk (orbitRel Tr ℚ)) Tr := quotientCovering finiteShifts


-- At a singleton every translate equals the same set. An infinite trivially acting group
-- still has infinitely many returning elements, and the existence of a slice alone is not enough.
private instance : MulAction Tr PUnit.{1} where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
private instance : ContinuousConstSMul Tr PUnit.{1} := ⟨fun _ ↦ continuous_id⟩

example : Nonempty (Slice Tr (PUnit.unit : PUnit.{1})) ∧
    ¬ FiniteReturn Tr (PUnit.unit : PUnit.{1}) := by
  refine ⟨⟨⟨⊤, isOpen_univ, trivial, fun _ _ ↦ rfl⟩⟩, fun h ↦ ?_⟩
  have hf := (finiteReturn_iff.mp h).1
  have he : (stabilizer Tr (PUnit.unit : PUnit.{1}) : Set Tr) = univ :=
    Set.eq_univ_of_forall fun _ ↦ rfl
  exact Set.infinite_univ (he ▸ hf)

end FiniteReturnTest
