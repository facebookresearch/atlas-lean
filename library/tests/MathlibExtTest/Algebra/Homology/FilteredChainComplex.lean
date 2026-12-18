/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.FilteredChainComplex

open CategoryTheory FilteredChainComplex

namespace FilteredChainComplexTest

private def singleArrow : ChainComplex (ModuleCat ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 1 ∧ j = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0
  shape i j hij := by
    have hn : ¬ (i = 1 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      exact hij (by decide)
    simp [hn]
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]

private def stair (s : ℤ) : Filtration singleArrow where
  level p n := if min n s ≤ p then ⊤ else ⊥
  mono_level {p r} h n := by
    by_cases hn : min n s ≤ p
    · simp [hn, hn.trans h]
    · simp [hn]
  d_mem p i j := by
    intro x hx
    by_cases h : i = 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      by_cases h1 : min (1 : ℤ) s ≤ p
      · have h0 : min (0 : ℤ) s ≤ p := (min_le_min_right s (by decide : (0 : ℤ) ≤ 1)).trans h1
        simp [h0]
      · have hx0 : x = 0 := by simpa [h1] using hx
        rw [hx0, map_zero]
        exact Submodule.zero_mem _
    · have hd : singleArrow.d i j = 0 := by
        change (if i = 1 ∧ j = 0 then 𝟙 (ModuleCat.of ℤ ℤ) else 0) = 0
        exact ite_eq_right h
      rw [hd]
      exact Submodule.zero_mem _

private def oneAt (s p n : ℤ) (h : min n s ≤ p) : (stair s).level p n :=
  ⟨(1 : ℤ), by
    change (1 : ℤ) ∈ (if min n s ≤ p then ⊤ else ⊥ : Submodule ℤ ℤ)
    rw [ite_eq_left h]
    trivial⟩

private theorem targetCycle (s : ℤ) (h : min 0 s ≤ 0) :
    (singleArrow.d 0 (0 - 1)).hom (oneAt s 0 0 h).val ∈
      (stair s).level (0 - 1) (0 - 1) := by
  change (0 : ℤ) ∈ _
  exact Submodule.zero_mem _

-- The unit at degree one has nonzero differential but is a cycle on the zeroth page.
example : ∃ x : (stair 1).level 1 1,
    (singleArrow.d 1 0).hom x.val ≠ 0 ∧
      (stair 1).d₀ 1 0 (((stair 1).previous 1 1).mkQ x) = 0 := by
  refine ⟨oneAt 1 1 1 (by decide), ?_, ?_⟩
  · change (1 : ℤ) ≠ 0
    decide
  · apply ((stair 1).gradedD_mk_eq_zero_iff 1 1 0 _).2
    change (1 : ℤ) ∈ (⊤ : Submodule ℤ ℤ)
    simp

-- With both ends at level zero, the unit is nonzero on E₀ but zero on E₁.
example : ((stair 0).previous 0 0).mkQ (oneAt 0 0 0 (by decide)) ≠ 0 ∧
    (stair 0).classOf 0 0 (oneAt 0 0 0 (by decide)) (targetCycle 0 (by decide)) = 0 := by
  constructor
  · intro hz
    have hm := (Submodule.Quotient.mk_eq_zero ((stair 0).previous 0 0)).1 hz
    change (1 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) at hm
    exact one_ne_zero hm
  · apply ((stair 0).classOf_eq_zero_iff 0 0 _ _).2
    refine ⟨oneAt 0 0 1 (by decide), ?_⟩
    change (1 : ℤ) - 1 ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _

-- Moving the primitive to level one changes the answer, although the ambient d is unchanged.
private theorem target_survives : (stair 1).classOf 0 0 (oneAt 1 0 0 (by decide))
    (targetCycle 1 (by decide)) ≠ 0 := by
  intro hz
  obtain ⟨y, hy⟩ := ((stair 1).classOf_eq_zero_iff 0 0 _ _).1 hz
  have hy0 : (y.val : ℤ) = 0 := by
    exact (show (y.val : ℤ) ∈ (⊥ : Submodule ℤ ℤ) from y.property)
  let z : ℤ := y.val
  have hzero : z = 0 := hy0
  have hm : (1 : ℤ) - z = 0 := hy
  rw [hzero, sub_zero] at hm
  exact one_ne_zero hm

-- Both ends enter level zero, so the bundled differential sends the unit to the nonzero unit.
example : let F := stair 0
    let u := (F.previous 0 1).mkQ (oneAt 0 0 1 (by decide))
    let v := (F.previous 0 0).mkQ (oneAt 0 0 0 (by decide))
    ((F.associatedGraded 0).d 1 0).hom u = v ∧ v ≠ 0 := by
  dsimp only
  constructor
  · rw [Filtration.associatedGraded_d]
    apply ((stair 0).gradedD_mk_eq_iff 0 1 0 _ _).2
    change (1 : ℤ) - 1 ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  · intro h
    have hm := (Submodule.Quotient.mk_eq_zero ((stair 0).previous 0 0)).1 h
    exact one_ne_zero (show (1 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) from hm)

-- Mathlib homology of the actual bundle, at an arbitrary bidegree, not a model complex.
noncomputable example {R : Type*} [Ring R] {C : ChainComplex (ModuleCat R) ℤ} (F : Filtration C) (p q : ℤ) :
    (F.associatedGraded p).homology (p + q) ≅ ModuleCat.of R (F.E₁ p q) :=
  F.associatedGradedHomologyIso p (p + q)

example {R : Type*} [Ring R] {C : ChainComplex (ModuleCat R) ℤ} (F : Filtration C) (p q : ℤ)
    (a : F.E₁ p q) : F.d₁ (p - 1) q (F.d₁ p q a) = 0 := F.d₁_comp_apply p q a

-- Here the source has filtration one and its differential is the surviving target unit.
example : ∃ a : (stair 1).E₁ 1 0, (stair 1).d₁ 1 0 a ≠ 0 := by
  have hx : (singleArrow.d 1 (1 - 1)).hom (oneAt 1 1 1 (by decide)).val ∈
      (stair 1).level (1 - 1) (1 - 1) := by
    change (1 : ℤ) ∈ (⊤ : Submodule ℤ ℤ)
    simp
  refine ⟨(stair 1).classOf 1 1 (oneAt 1 1 1 (by decide)) hx, ?_⟩
  intro h
  exact target_survives (((stair 1).d₁_classOf 1 0 (oneAt 1 1 1 (by decide)) hx).symm.trans h)

end FilteredChainComplexTest
