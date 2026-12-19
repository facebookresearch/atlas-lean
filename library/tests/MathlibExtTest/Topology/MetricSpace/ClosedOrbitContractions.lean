/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.ClosedOrbitContractions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Fixed-point tests on complete, incomplete and finite subspaces -/

open Set Metric Filter Topology Function
open scoped NNReal

namespace ClosedOrbitContractionsTest

private abbrev Ray := Set.Ioi (0 : ℝ)

private lemma ray_incomplete : ¬ CompleteSpace Ray := by
  intro hc
  have hC : IsComplete (Ioi (0:ℝ)) := completeSpace_coe_iff_isComplete.mp hc
  have h := hC.isClosed.closure_eq
  rw [closure_Ioi] at h
  have hmem : (0:ℝ) ∈ Ioi (0:ℝ) := h ▸ (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl)
  exact lt_irrefl _ hmem

-- Jiří Lebl, Basic Analysis I, v6.3, §7.6, Exercise 7.6.6(a,b), printed p. 300,
-- https://www.jirka.org/ra/. Part (a): halving positive reals misses its only ambient fixed point.
example : (¬ CompleteSpace Ray) ∧ ∃ f : Ray → Ray, ContractingWith (1/2) f ∧
    ∀ x, ¬ IsFixedPt f x := by
  let f (x : Ray) : Ray := ⟨x.val/2,half_pos x.property⟩
  refine ⟨ray_incomplete,f,⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩,?_⟩
  · intro x y; change |x.val/2-y.val/2| ≤ ((1/2:ℝ≥0):ℝ)*|x.val-y.val|
    rw [← sub_div,abs_div]; norm_num; linarith
  · intro x h; have H : x.val/2 = x.val := congrArg Subtype.val h
    have hx : 0 < x.val := x.property; linarith

-- Part (b): translation on the complete real line is an isometry without a fixed point.
example : CompleteSpace ℝ ∧ ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ ∀ x, ¬ IsFixedPt f x := by
  refine ⟨inferInstance,fun x ↦ x+1,lipschitzWith_iff_dist_le_mul.mpr ?_,?_⟩
  · intro x y; simp [Real.dist_eq]
  · intro x h; change x+1 = x at h; linarith

-- At a missing endpoint the orbit can be chosen much smaller than the whole set and
-- approach the specified endpoint, not merely an unspecified point of its boundary.
example : ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioi (0:ℝ)) ∧ Injective u ∧ Tendsto u atTop (𝓝 0) ∧
    (∀ i j, dist (u i) (u j) < 1/100) ∧
      ∀ i j, dist (u (i+1)) (u (j+1)) ≤ (1/7) * dist (u i) (u j) :=
  exists_contracting_sequence_to_boundary (by simp [closure_Ioi]) (by simp)
    (by norm_num) (by norm_num) (by norm_num)

-- The small obstruction in the open ray is a closed subspace in its own right;
-- the successor on its enumeration really is fixed-point-free.
example : ∃ s : Set Ray, IsClosed s ∧ (∀ x ∈ s, ∀ y ∈ s, dist x y < 1/100) ∧
    ∃ f : s → s, LipschitzWith (1/7) f ∧ ∀ x, ¬ IsFixedPt f x := by
  obtain ⟨s,hs,hd,e,hf⟩ := exists_closed_contracting_shift ray_incomplete
    (by norm_num : (0:ℝ≥0) < 1/7) (by norm_num) (by norm_num : (0:ℝ) < 1/100)
  refine ⟨s,hs,hd,_,hf,fun x hx ↦ ?_⟩
  have h : e.symm x + 1 = e.symm x := e.injective (hx.trans (e.apply_symm_apply x).symm)
  omega

-- Fix concrete bounds and read the characterization backwards: any metric satisfying
-- just this restricted family of tests must be complete.
example {X : Type*} [MetricSpace X]
    (h : ∀ s : Set X, s.Nonempty → s.Countable → IsClosed s →
      (∀ x ∈ s, ∀ y ∈ s, dist x y < 1/100) → ∀ f : s → s, LipschitzWith (1/7) f →
        ∃ x, IsFixedPt f x) : CompleteSpace X :=
  (completeSpace_iff_fixedPoint_small_countable_closed (by norm_num : (0:ℝ≥0) < 1/7)
    (by norm_num) (by norm_num : (0:ℝ) < 1/100)).mpr h

-- On a complete space the forward implication guarantees a fixed point even if no
-- compactness or finitely generated description of the test set is given.
example {s : Set ℝ} (hn : s.Nonempty) (hc : s.Countable) (hs : IsClosed s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y < 1/100) (f : s → s) (hf : LipschitzWith (1/7) f) :
    ∃ x, IsFixedPt f x :=
  (completeSpace_iff_fixedPoint_small_countable_closed (by norm_num : (0:ℝ≥0) < 1/7)
    (by norm_num) (by norm_num : (0:ℝ) < 1/100)).mp inferInstance s hn hc hs hd f hf

-- Replacing countable by finite loses the converse: every finite subspace passes,
-- including those of the incomplete positive ray.
example : (¬ CompleteSpace Ray) ∧ ∀ s : Set Ray, s.Nonempty → s.Finite →
    ∀ f : s → s, LipschitzWith (1/7) f → ∃ x, IsFixedPt f x := by
  refine ⟨ray_incomplete,fun s hn hfin f hf ↦ ?_⟩
  have : CompleteSpace s := hfin.isCompact.isComplete.completeSpace_coe
  have : Nonempty s := hn.to_subtype
  exact ⟨_,(show ContractingWith (1/7) f from ⟨by norm_num,hf⟩).fixedPoint_isFixedPt⟩

-- The lower endpoint K=0 is insufficient, even on arbitrary nonempty subspaces.
example : (¬ CompleteSpace Ray) ∧ ∀ s : Set Ray, s.Nonempty →
    ∀ f : s → s, LipschitzWith 0 f → ∃ x, IsFixedPt f x := by
  refine ⟨ray_incomplete,fun s ⟨x,hx⟩ f hf ↦ ?_⟩
  let a : s := ⟨x,hx⟩; refine ⟨f a,dist_le_zero.mp ?_⟩
  simpa using hf.dist_le_mul (f a) a

-- K=1 fails even on a small closed finite test set in the complete real line:
-- reflection exchanges the two elements and preserves their distance.
example : ∃ s : Set ℝ, s.Nonempty ∧ s.Countable ∧ IsClosed s ∧
    (∀ x ∈ s, ∀ y ∈ s, dist x y < 1/100) ∧
      ∃ f : s → s, LipschitzWith 1 f ∧ ∀ x, ¬ IsFixedPt f x := by
  let s : Set ℝ := {0,1/200}
  have fin : s.Finite := Set.toFinite _
  have cases' {x : ℝ} (hx : x ∈ s) : x = 0 ∨ x = 1/200 := by simpa [s] using hx
  have hmap (x : s) : 1/200 - x.val ∈ s := by
    rcases cases' x.property with h | h <;> simp [h,s]
  let f (x : s) : s := ⟨1/200 - x.val,hmap x⟩
  refine ⟨s,⟨0,by simp [s]⟩,fin.countable,fin.isClosed,?_,f,lipschitzWith_iff_dist_le_mul.mpr ?_,?_⟩
  · intro x hx y hy; rcases cases' hx with rfl | rfl <;> rcases cases' hy with rfl | rfl <;>
      norm_num [Real.dist_eq]
  · intro x y; change |(1/200-x.val)-(1/200-y.val)| ≤ (1:ℝ≥0)*|x.val-y.val|
    rw [sub_sub_sub_cancel_left,abs_sub_comm]; simp
  · intro x h; have H : 1/200-x.val = x.val := congrArg Subtype.val h
    rcases cases' x.property with hx | hx <;> rw [hx] at H <;> norm_num at H

end ClosedOrbitContractionsTest
