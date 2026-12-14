/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.CesaroTransformRigidity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Powers respect ordinary limits but can destroy convergence of arithmetic means -/

open Filter Set Topology Real
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

namespace CesaroTransformRigidityTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.2, Exercise 2.2.3, p. 70, https://www.jirka.org/ra/.
-- The book suggests induction on the exponent; the limit law for powers supplies it directly.
example (x : ℕ → ℝ) {L : ℝ} (h : Tendsto x atTop (𝓝 L)) (k : ℕ) :
    Tendsto (fun n ↦ (x n)^k) atTop (𝓝 (L^k)) := h.pow k

-- In contrast one and the same three-valued sequence with mean 1/2 fails for every
-- exponent at least two. Its ordinary means converge but the means of the powers do not.
example : ∃ x : ℕ → ℝ, (∀ n, x n ∈ ({0,1/2,1} : Set ℝ)) ∧
    Tendsto (cesaroMean x) atTop (𝓝 (1/2)) ∧ ∀ k : ℕ, 2 ≤ k →
      ¬ ∃ M, Tendsto (cesaroMean (fun n ↦ (x n)^k)) atTop (𝓝 M) := by
  obtain ⟨x,hx,hm,H⟩ := exists_three_value_cesaro_test (1/2) (by norm_num)
  refine ⟨x,hx,hm,fun k hk h ↦ ?_⟩
  have he := (H (fun t ↦ t^k)).mp h
  have hl := pow_lt_self_of_lt_one₀ (by norm_num : 0 < (1/2:ℝ)) (by norm_num) (by omega : 1 < k)
  have hn : k ≠ 0 := by omega
  norm_num [hn] at he; exact hl.ne he

-- A function need only match the chord at the tested value. At t=1/2 the cubic perturbation
-- below vanishes at all three input values but not at 1/4.
example : ∃ x : ℕ → ℝ, Tendsto (cesaroMean x) atTop (𝓝 (1/2)) ∧
    ∃ M, Tendsto (cesaroMean (fun n ↦ x n + x n * (x n - 1/2) * (x n-1))) atTop (𝓝 M) := by
  obtain ⟨x,_,hm,H⟩ := exists_three_value_cesaro_test (1/2) (by norm_num)
  exact ⟨x,hm,(H (fun t ↦ t + t * (t-1/2) * (t-1))).mpr (by norm_num)⟩

-- A two-value test necessarily misses this failure: even on {2,5}, squaring always
-- preserves the existence of a mean, since it agrees there with 7t−10.
example (x : ℕ → ℝ) (hx : ∀ n, x n = 2 ∨ x n = 5) {L : ℝ}
    (hL : Tendsto (cesaroMean x) atTop (𝓝 L)) :
    ∃ M, Tendsto (cesaroMean (fun n ↦ (x n)^2)) atTop (𝓝 M) :=
  exists_cesaro_limit_of_two_values (fun t ↦ t^2) 2 5 x hx hL

-- The arbitrary-alphabet necessity also finds nonconvergence far from [0,1], without
-- silently introducing an intermediate value outside the allowed alphabet.
example : ∃ x : ℕ → ℝ, (∀ n, x n ∈ ({2,4,9} : Set ℝ)) ∧
    (∃ L, Tendsto (cesaroMean x) atTop (𝓝 L)) ∧
      ¬ ∃ M, Tendsto (cesaroMean (fun n ↦ (x n)^2)) atTop (𝓝 M) := by
  by_contra! h
  have H := (preserves_cesaro_convergence_on_iff ({2,4,9} : Set ℝ) (fun t ↦ t^2)).mp (by
    intro x hx hL; exact h x hx hL)
  obtain ⟨a,b,hab⟩ := H
  have h₂ := hab 2 (by simp); have h₄ := hab 4 (by simp); have h₉ := hab 9 (by simp)
  norm_num at h₂ h₄ h₉; linarith

-- On an unbounded half-line a globally nonaffine transformation may preserve means:
-- absolute value restricts to the identity on the allowed values.
example (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (hm : ∃ L, Tendsto (cesaroMean x) atTop (𝓝 L)) :
    ∃ M, Tendsto (cesaroMean (fun n ↦ |x n|)) atTop (𝓝 M) := by
  apply (preserves_cesaro_convergence_on_iff (Ici 0) abs).mpr _ x hx hm
  exact ⟨1,0,fun t ht ↦ by simp [abs_of_nonneg (mem_Ici.mp ht)]⟩

-- No regularity or nonemptiness of the alphabet is required by the characterization.
example (g : ℝ → ℝ) : ∃ a b : ℝ, ∀ t ∈ (∅ : Set ℝ), g t = a*t+b := by
  apply (preserves_cesaro_convergence_on_iff ∅ g).mp
  intro x hx _; exact (hx 0).elim

end CesaroTransformRigidityTest
