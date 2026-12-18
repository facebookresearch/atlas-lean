/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.TrapezoidalMapInsertion
import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMapSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Trapezoidal map insertion tests

`CSLibExtTest.ComputerScience.TrapezoidalMapInsertion.expected_total_created_le`
derives a uniform linear bound on the expected total number of newly created
faces from `Cslib.Algorithms.Lean.Geometry.expected_insertion_new_trapezoids_le`.
A horizontal and a diagonal segment share their left endpoint inside a square.
`CSLibExtTest.ComputerScience.TrapezoidalMapInsertion.first_insertion_created_le`
bounds the number of faces created by their first insertion by four.
-/

open Set
open scoped BigOperators
open Cslib.Algorithms.Lean.Geometry

namespace CSLibExtTest.ComputerScience.TrapezoidalMapInsertion

private def horizontal : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 1), (3, 1))
private def diagonal : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 1), (2, 2))

private noncomputable def input : TrapezoidalMapInput where
  segments := {horizontal, diagonal}
  lo := (0, 0)
  hi := (4, 4)
  width := by norm_num
  height := by norm_num
  ordered := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num [horizontal, diagonal]
  inside := by
    intro s hs p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have h := (mem_segment_iff_lineY (p := horizontal.1) (q := horizontal.2)
        (by norm_num [horizontal])).mp hp
      norm_num [horizontal, lineY] at h
      change (0 < p.1 ∧ p.1 < 4) ∧ (0 < p.2 ∧ p.2 < 4)
      constructor <;> constructor <;> linarith
    · have h := (mem_segment_iff_lineY (p := diagonal.1) (q := diagonal.2)
        (by norm_num [diagonal])).mp hp
      norm_num [diagonal, lineY] at h
      change (0 < p.1 ∧ p.1 < 4) ∧ (0 < p.2 ∧ p.2 < 4)
      constructor <;> constructor <;> linarith
  meet := by
    intro s hs t ht hne p hp
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hne rfl).elim
    · have hh := (mem_segment_iff_lineY (p := horizontal.1) (q := horizontal.2)
        (by norm_num [horizontal])).mp hp.1
      have hd := (mem_segment_iff_lineY (p := diagonal.1) (q := diagonal.2)
        (by norm_num [diagonal])).mp hp.2
      norm_num [horizontal, diagonal, lineY] at hh hd
      have he : p = (1, 1) := Prod.ext (by linarith) (by linarith)
      subst p
      simp [horizontal, diagonal]
    · have hd := (mem_segment_iff_lineY (p := diagonal.1) (q := diagonal.2)
        (by norm_num [diagonal])).mp hp.1
      have hh := (mem_segment_iff_lineY (p := horizontal.1) (q := horizontal.2)
        (by norm_num [horizontal])).mp hp.2
      norm_num [horizontal, diagonal, lineY] at hh hd
      have he : p = (1, 1) := Prod.ext (by linarith) (by linarith)
      subst p
      simp [horizontal, diagonal]
    · exact (hne rfl).elim
  endpoint_inj := by
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, horizontal, diagonal, InjOn, mem_union, mem_insert_iff,
      mem_singleton_iff, or_assoc]
    rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) h <;> norm_num at h <;> rfl

private def enumeration (i : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) :=
  if i = 0 then horizontal else diagonal

private theorem enumeration_injective : Function.Injective enumeration := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [enumeration, horizontal, diagonal]

private theorem enumeration_segments : input.segments = Finset.univ.image enumeration := by
  ext s
  simp [input, enumeration, Fin.exists_fin_two, eq_comm]

/-- `CSLibExtTest.ComputerScience.TrapezoidalMapInsertion.expected_total_created_le`
uses one positive constant to bound the expected total number of newly created
faces linearly for every input and injective enumeration. -/
private theorem expected_total_created_le : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (D : TrapezoidalMapInput)
      (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
      (hS : D.segments = Finset.univ.image S),
      Function.Injective S →
      (∑ i : Fin n, 𝔼 σ : Equiv.Perm (Fin n),
        (newTrapezoids D S hS σ i : ℝ)) ≤ C * n := by
  obtain ⟨C, hC, hbound⟩ := expected_insertion_new_trapezoids_le
  refine ⟨C, hC, ?_⟩
  intro n D S hS hInj
  calc
    (∑ i : Fin n, 𝔼 σ : Equiv.Perm (Fin n),
        (newTrapezoids D S hS σ i : ℝ)) ≤ ∑ _i : Fin n, C :=
      Finset.sum_le_sum fun i _ => hbound n D S hS hInj i
    _ = C * n := by simp [mul_comm]

/-- `CSLibExtTest.ComputerScience.TrapezoidalMapInsertion.first_insertion_created_le`
bounds the number of new faces created by the first insertion of the two
segments sharing an endpoint, for either insertion order. -/
private theorem first_insertion_created_le (σ : Equiv.Perm (Fin 2)) :
    newTrapezoids input enumeration enumeration_segments σ (0 : Fin 2) ≤ 4 := by
  classical
  let T := Finset.prefixSet (fun k => enumeration (σ k)) 1
  have hT : T ⊆ input.segments :=
    insertionPrefix_subset input enumeration enumeration_segments σ 1
  have hcard : T.card = 1 := by
    simp [T, Finset.prefixSet_succ_lt, Finset.prefixSet_zero]
  have hfaces := (prefixInput input T hT).ncard_trapezoidalMap_faces_le
  have hnew : newTrapezoids input enumeration enumeration_segments σ (0 : Fin 2) ≤
      (trapezoidalMap (prefixInput input T hT)).val.ncard := by
    apply Set.ncard_le_ncard Set.sdiff_subset hfaces.1
  have hsize : (trapezoidalMap (prefixInput input T hT)).val.ncard ≤ 4 := by
    simpa [prefixInput, hcard] using hfaces.2
  exact hnew.trans hsize

end CSLibExtTest.ComputerScience.TrapezoidalMapInsertion
