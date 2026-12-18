/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Convex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.Compact
import MathlibExt.GroupTheory.DayFixedPoint
import MathlibExt.GroupTheory.LeftInvariantMeanFinite

/-! # Tests for Day's fixed-point theorem for amenable groups -/

open Equiv Equiv.Perm MetaMathlibExt MathlibExt.GroupTheory.DayFixedPointWanted

namespace MathlibExtTest.GroupTheory.DayFixedPoint

/-- Even permutations fix the interval pointwise; odd ones swap it end to end. -/
private def swapSmul (g : Perm (Fin 3)) (x : ↥(Set.Icc (0 : ℝ) 1)) : ↥(Set.Icc (0 : ℝ) 1) :=
  if g.sign = 1 then x
  else
    ⟨1 - x.val, Set.mem_Icc.mpr ⟨by have h := Set.mem_Icc.mp x.2; linarith,
      by have h := Set.mem_Icc.mp x.2; linarith⟩⟩

/-- The sign action of `S₃` on the unit interval by the swap involution. -/
private instance swapAction : MulAction (Perm (Fin 3)) ↥(Set.Icc (0 : ℝ) 1) where
  smul := swapSmul
  one_smul x := by
    change swapSmul 1 x = x
    simp [swapSmul, map_one]
  mul_smul g h x := by
    change swapSmul (g * h) x = swapSmul g (swapSmul h x)
    have hsg : g.sign = 1 ∨ g.sign = -1 := Int.units_eq_one_or _
    have hsh : h.sign = 1 ∨ h.sign = -1 := Int.units_eq_one_or _
    have hsgh : (g * h).sign = g.sign * h.sign := map_mul _ _ _
    have d2 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases hsg with hs1 | hs1 <;> rcases hsh with hs2 | hs2 <;>
      simp only [swapSmul, hs1, hs2, hsgh, mul_one, one_mul, neg_mul_neg, d2,
        ite_true, ite_false];
      ext; ring

/-- The swap action is continuous: each permutation acts by `x` or `1 - x`. -/
private theorem swapAct_cont : ∀ g : Perm (Fin 3),
    Continuous (fun x : ↥(Set.Icc (0 : ℝ) 1) ↦ (((g • x).val : ℝ))) := by
  intro g
  by_cases hg : g.sign = 1
  · change Continuous fun x : ↥(Set.Icc (0 : ℝ) 1) => (swapSmul g x).val
    simp only [swapSmul, hg, ite_true]
    exact continuous_subtype_val
  · change Continuous fun x : ↥(Set.Icc (0 : ℝ) 1) => (swapSmul g x).val
    simp only [swapSmul, hg, ite_false, Subtype.coe_mk]
    exact continuous_const.sub continuous_subtype_val

/-- The swap action is affine on each convex combination. -/
private theorem swapAct_affine : ∀ (g : Perm (Fin 3)) (x y : ↥(Set.Icc (0 : ℝ) 1))
    (t : ℝ) (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1)
    (hmem : t • x.val + (1 - t) • y.val ∈ Set.Icc (0 : ℝ) 1),
    (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : ↥(Set.Icc (0 : ℝ) 1)).val =
      t • (g • x : ↥(Set.Icc (0 : ℝ) 1)).val + (1 - t) • (g • y : ↥(Set.Icc (0 : ℝ) 1)).val := by
  intro g x y t _ _ hmem
  by_cases hg : g.sign = 1
  · change (swapSmul g ⟨t • x.val + (1 - t) • y.val, hmem⟩).val =
      t • (swapSmul g x).val + (1 - t) • (swapSmul g y).val
    simp only [swapSmul, hg, ite_true, Subtype.coe_mk]
  · change (swapSmul g ⟨t • x.val + (1 - t) • y.val, hmem⟩).val =
      t • (swapSmul g x).val + (1 - t) • (swapSmul g y).val
    simp only [swapSmul, hg, ite_false, Subtype.coe_mk, smul_eq_mul]
    ring

private theorem icc_nonempty : (Set.Icc (0 : ℝ) 1).Nonempty :=
  Set.nonempty_Icc.mpr (by norm_num)

private theorem icc_compact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc

private theorem icc_convex : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1

-- The averaging mean on `S₃` yields a fixed point of the swap action on the interval.
example : ∃ x : ↥(Set.Icc (0 : ℝ) 1), ∀ g : Perm (Fin 3), g • x = x :=
  (day_fixedPoint _).mp (nonempty_leftInvariantMean_of_finite _) ℝ (Set.Icc 0 1)
    icc_nonempty icc_compact icc_convex swapAct_cont swapAct_affine

-- Any fixed point of the swap action is the midpoint, by applying a transposition.
example (x : ↥(Set.Icc (0 : ℝ) 1)) (hx : ∀ g : Perm (Fin 3), g • x = x) :
    x.val = 1 / 2 := by
  have h := hx (Equiv.swap 0 1)
  have hs : (Equiv.swap (0 : Fin 3) 1).sign = -1 := sign_swap (by decide)
  have d2 : (-1 : ℤˣ) ≠ 1 := by decide
  change swapSmul (Equiv.swap 0 1) x = x at h
  simp only [swapSmul, hs, d2, ite_false, Subtype.ext_iff] at h
  linarith

-- On `S₃`, the fixed-point property for all actions yields a left-invariant mean.
example (hfp : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (K : Set E), K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ [MulAction (Perm (Fin 3)) K],
    (∀ g : Perm (Fin 3), Continuous (fun x : K ↦ (((g • x).val : E)))) →
    (∀ (g : Perm (Fin 3)) (x y : K) (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ 1)
      (hmem : t • x.val + (1 - t) • y.val ∈ K),
      (g • ⟨t • x.val + (1 - t) • y.val, hmem⟩ : K).val =
        t • (g • x : K).val + (1 - t) • (g • y : K).val) →
    ∃ x : K, ∀ g : Perm (Fin 3), g • x = x) :
    Nonempty (LeftInvariantMean (Perm (Fin 3))) :=
  (day_fixedPoint _).mpr hfp

end MathlibExtTest.GroupTheory.DayFixedPoint
