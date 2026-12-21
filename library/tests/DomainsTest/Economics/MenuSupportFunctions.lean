/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MenuSupportFunctions

/-!
# Tests for support functions of menus

Two lotteries concentrated on distinct outcomes have opposite support values
in a four-outcome utility direction. The tests specialize the attainment,
continuity, mixture, union, singleton and ball conclusions.
-/

namespace DomainsTest.Economics.MenuSupportFunctions

open MathlibExt.Economics.MenuSupportFunctionsWanted

private noncomputable def highLottery : Fin 4 → ℝ := fun z => if z = 0 then 1 else 0

private noncomputable def lowLottery : Fin 4 → ℝ := fun z => if z = 2 then 1 else 0

private noncomputable def direction : Fin 4 → ℝ :=
  fun z => if z.val < 2 then 1 / 2 else -(1 / 2)

private theorem high_mem : highLottery ∈ lotterySimplex (Fin 4) := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold highLottery
    split <;> norm_num
  · norm_num [highLottery, Fin.sum_univ_succ]

private theorem low_mem : lowLottery ∈ lotterySimplex (Fin 4) := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold lowLottery
    split <;> norm_num
  · norm_num [lowLottery, Fin.sum_univ_succ]

private theorem direction_mem : direction ∈ tangentSphere (Fin 4) := by
  constructor <;> norm_num [direction, Fin.sum_univ_succ]

private noncomputable def lotteryBall (eps : ℝ) : Set (Fin 4 → ℝ) :=
  {p ∈ lotterySimplex (Fin 4) |
    Real.sqrt (∑ z, (p z - uniformLottery (Fin 4) z) ^ 2) ≤ eps}

example :
    (∃ a ∈ ({highLottery} : Set (Fin 4 → ℝ)), (∑ z, direction z * a z) = 1 / 2 ∧
      supportFunction (Fin 4) {highLottery} direction = ∑ z, direction z * a z) ∧
    (∃ b ∈ ({lowLottery} : Set (Fin 4 → ℝ)), (∑ z, direction z * b z) = -(1 / 2) ∧
      supportFunction (Fin 4) {lowLottery} direction = ∑ z, direction z * b z) ∧
    ContinuousOn (supportFunction (Fin 4) {highLottery}) (tangentSphere (Fin 4)) ∧
    ContinuousOn (supportFunction (Fin 4) {lowLottery}) (tangentSphere (Fin 4)) ∧
    supportFunction (Fin 4) (menuMixture (Fin 4) {highLottery} {lowLottery} (3 / 4))
      direction = 1 / 4 ∧
    supportFunction (Fin 4) ({highLottery} ∪ {lowLottery}) direction = 1 / 2 ∧
    supportFunction (Fin 4) ({lowLottery} ∪ {highLottery}) direction = 1 / 2 ∧
    supportFunction (Fin 4) {uniformLottery (Fin 4)} direction = 0 ∧
    supportFunction (Fin 4) (lotteryBall 0) direction = 0 ∧
    supportFunction (Fin 4) (lotteryBall (1 / 8)) direction = 1 / 8 ∧
    supportFunction (Fin 4) (lotteryBall (1 / 4)) direction = 1 / 4 := by
  have menus (a b : Fin 4 → ℝ) (ha : a ∈ lotterySimplex (Fin 4))
      (hb : b ∈ lotterySimplex (Fin 4)) :=
    menuSupportFunctions_mixture_union_singleton_ball (Fin 4) (by decide) {a} {b}
      ⟨a, rfl⟩ isClosed_singleton (by simpa)
      ⟨b, rfl⟩ isClosed_singleton (by simpa)
      (3 / 4) (by constructor <;> norm_num) direction direction_mem
  obtain ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩, hhigh, hlow, hmix, hleft, hsingle, huniform, hball⟩ :=
    menus highLottery lowLottery high_mem low_mem
  obtain ⟨_, _, _, _, _, hright, _⟩ := menus lowLottery highLottery low_mem high_mem
  have hhigh_dot : (∑ z, direction z * highLottery z) = 1 / 2 := by
    norm_num [direction, highLottery, Fin.sum_univ_succ]
  have hlow_dot : (∑ z, direction z * lowLottery z) = -(1 / 2) := by
    norm_num [direction, lowLottery, Fin.sum_univ_succ]
  have hhigh_value := (hsingle highLottery high_mem).trans hhigh_dot
  have hlow_value := (hsingle lowLottery low_mem).trans hlow_dot
  refine ⟨⟨a, ha, ?_, hsa⟩, ⟨b, hb, ?_, hsb⟩, hhigh, hlow, ?_, ?_, ?_, huniform,
    hball 0 (by norm_num) (by norm_num), hball (1 / 8) (by norm_num) (by norm_num),
    hball (1 / 4) (by norm_num) (by norm_num)⟩
  · rwa [Set.mem_singleton_iff.mp ha]
  · rwa [Set.mem_singleton_iff.mp hb]
  · rw [hmix (convex_singleton _) (convex_singleton _), hhigh_value, hlow_value]
    norm_num
  · rw [hleft, hhigh_value, hlow_value]
    norm_num [max_def]
  · rw [hright, hhigh_value, hlow_value]
    norm_num [max_def]

end DomainsTest.Economics.MenuSupportFunctions
