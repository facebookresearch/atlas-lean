/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.Pseudodisks
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.NormNum

/-! # Families of pseudodisks -/

open Cslib.Algorithms.Lean.Geometry

-- The empty family is a family of pseudodisks.
example : IsPseudodiskFamily (![] : Fin 0 → Set (ℝ × ℝ)) :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

-- A single convex set is a family of pseudodisks.
example : IsPseudodiskFamily ![(Set.univ : Set (ℝ × ℝ))] :=
  ⟨fun i ↦ by fin_cases i; exact convex_univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

-- Two equal convex sets impose no condition on each other: both differences are empty.
example (s : Set (ℝ × ℝ)) (hs : Convex ℝ s) : IsPseudodiskFamily ![s, s] := by
  refine ⟨fun i ↦ by fin_cases i <;> exact hs, fun i j _ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [isPreconnected_empty]

-- A nested pair: the inner set minus the outer one is empty.
example : IsPseudodiskFamily ![(∅ : Set (ℝ × ℝ)), Set.univ] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [convex_empty, convex_univ], fun i j _ ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [isPreconnected_empty, isPreconnected_univ]

-- A set that is not convex is rejected, even alone.
example : ¬ IsPseudodiskFamily ![({(0, 0), (1, 0)} : Set (ℝ × ℝ))] := by
  rintro ⟨h, -⟩
  have hc : Convex ℝ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)) := h 0
  have := hc (by simp : ((0 : ℝ), (0 : ℝ)) ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)))
    (by simp : ((1 : ℝ), (0 : ℝ)) ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff] at this
  norm_num at this

-- A crossing pair: a vertical rectangle cuts a horizontal one into two pieces.
example : ¬ IsPseudodiskFamily
    ![Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1, Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 2] := by
  rintro ⟨-, h⟩
  have hc := (h 0 1 (by decide)).image Prod.fst continuous_fst.continuousOn
  have h0 : (0 : ℝ) ∈ Prod.fst ''
      (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 \ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 2) :=
    ⟨(0, 0), by norm_num, rfl⟩
  have h3 : (3 : ℝ) ∈ Prod.fst ''
      (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 \ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 2) :=
    ⟨(3, 0), by norm_num, rfl⟩
  obtain ⟨p, hp, hp1⟩ := hc.Icc_subset h0 h3 (by norm_num : (3 / 2 : ℝ) ∈ Set.Icc 0 3)
  obtain ⟨⟨-, hy0, hy1⟩, hn⟩ := hp
  exact hn ⟨⟨by rw [hp1]; norm_num, by rw [hp1]; norm_num⟩, ⟨by linarith, by linarith⟩⟩
