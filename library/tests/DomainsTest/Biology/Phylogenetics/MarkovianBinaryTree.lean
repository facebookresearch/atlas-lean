/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.MarkovianBinaryTree
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Tests for Markovian binary trees

Concrete checks of `Domains.Biology.Phylogenetics.MarkovianBinaryTree`:

* valid rates with one phase (the linear birth–death process with birth and death rates `1`)
  and with two phases (a model with the shape of the source's BiSSE example);
* for one phase, the solution `t / (1 + t)` of the extinction equation, the limit `1` of every
  solution, and the solution `1 / (1 + t) ^ 2` of the one-lineage equation;
* Newton's iteration: its first step for one phase, the iterates staying at `0` for valid rates
  with $-D_0$ singular, and, for reducible rates with $-D_0$ invertible, a first iterate that is a
  zero of the extinction field, with a singular Jacobian matrix there;
* the tree operations: tip lists, left-subtree counts, pruning at extinction, the placement of
  the continuing and daughter branches at a speciation, and event rates.
-/

namespace DomainsTest.Biology.Phylogenetics.MarkovianBinaryTree

open Set Filter Topology Matrix
open Domains.Biology.Phylogenetics.MarkovianBinaryTree
open Domains.Biology.Phylogenetics.MarkovianBinaryTree.ReconstructedTree

/-! ### Valid rates -/

/-- One phase: birth rate `1` and death rate `1`. -/
def birthDeath : Rates 1 where
  D₀ := !![-2]
  d := ![1]
  B := fun _ _ _ => 1

/-- The one-phase rates are valid. -/
theorem birthDeath_isValid : birthDeath.IsValid where
  offDiag_nonneg i j h := absurd (Subsingleton.elim i j) h
  d_nonneg i := by fin_cases i; simp [birthDeath]
  B_nonneg _ _ _ := zero_le_one
  rowSum_eq_zero i := by fin_cases i; norm_num [birthDeath]

/-- Two phases with phase-change rates `1` and `1/2`, extinction rates `2` and `1`, and
speciation rates `3` and `1` in which both branches keep the parent's phase. -/
noncomputable def twoPhase : Rates 2 where
  D₀ := !![-6, 1; 1 / 2, -5 / 2]
  d := ![2, 1]
  B := ![![![3, 0], ![0, 0]], ![![0, 0], ![0, 1]]]

/-- The two-phase rates are valid. -/
theorem twoPhase_isValid : twoPhase.IsValid where
  offDiag_nonneg i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [twoPhase]
  d_nonneg i := by fin_cases i <;> norm_num [twoPhase]
  B_nonneg i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [twoPhase]
  rowSum_eq_zero i := by fin_cases i <;> norm_num [twoPhase, Fin.sum_univ_two]

/-! ### The one-phase equations -/

/-- The one-phase extinction field is $(1 - x)^2$. -/
theorem birthDeath_extinctionField (x : Fin 1 → ℝ) :
    birthDeath.extinctionField x = fun _ => (1 - x 0) ^ 2 := by
  funext i
  fin_cases i
  simp [Rates.extinctionField, Rates.speciation, birthDeath, dotProduct]
  ring

/-- `t / (1 + t)` solves the one-phase extinction equation. -/
theorem birthDeath_isExtinctionSolution :
    birthDeath.IsExtinctionSolution fun t _ => t / (1 + t) := by
  refine ⟨by funext i; simp, fun t (ht : 0 ≤ t) => ?_⟩
  have h1 : (1 + t) ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ => s / (1 + s)) ((1 * (1 + t) - t * 1) / (1 + t) ^ 2) t :=
    (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1
  beta_reduce
  rw [birthDeath_extinctionField]
  refine hasDerivWithinAt_pi.2 fun i => ?_
  convert hd.hasDerivWithinAt using 1
  field_simp
  ring

/-- Every solution of the one-phase extinction equation tends to `1`. -/
example {E : ℝ → Fin 1 → ℝ} (hE : birthDeath.IsExtinctionSolution E) :
    Tendsto E atTop (𝓝 1) := by
  obtain ⟨L, hL, ⟨hL0, hLz⟩, -⟩ := hE.exists_tendsto_isLeast birthDeath_isValid
  have h1 : L = 1 := by
    funext i
    fin_cases i
    have h := congrFun hLz 0
    rw [birthDeath_extinctionField] at h
    have h2 : (1 - L 0) ^ 2 = 0 := h
    have h3 : 1 - L 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
    simp only [Fin.zero_eta, Fin.isValue, Pi.one_apply]
    linarith
  rwa [h1] at hL

/-- `1 / (1 + t) ^ 2` solves the one-phase one-lineage equation built on `t / (1 + t)`. -/
example : (fun _ : Fin 1 => (1 : ℝ) / (1 + 0) ^ 2) = 1 ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t (_ : Fin 1) => 1 / (1 + t) ^ 2)
      (birthDeath.D₀ *ᵥ (fun _ => 1 / (1 + t) ^ 2) +
        (birthDeath.speciation (fun _ => t / (1 + t)) (fun _ => 1 / (1 + t) ^ 2) +
          birthDeath.speciation (fun _ => 1 / (1 + t) ^ 2) (fun _ => t / (1 + t)))) (Ici 0) t := by
  refine ⟨by funext i; simp, fun t (ht : 0 ≤ t) => ?_⟩
  have h1 : (1 + t) ≠ 0 := by positivity
  have hd : HasDerivAt (fun s : ℝ => 1 / (1 + s) ^ 2) (-(2 * (1 + t) ^ (2 - 1) * 1) /
      ((1 + t) ^ 2) ^ 2) t := by
    simpa using (((hasDerivAt_id t).const_add 1).pow 2).inv (pow_ne_zero 2 h1) |>.const_mul 1
  refine hasDerivWithinAt_pi.2 fun i => ?_
  convert hd.hasDerivWithinAt using 1
  fin_cases i
  simp [Rates.speciation, birthDeath, dotProduct]
  field_simp
  ring

/-! ### Newton's iteration -/

/-- For the one-phase rates, the first Newton iterate is `1 / 2`. -/
example : birthDeath.newtonIterate 1 = fun _ => 1 / 2 := by
  have hJ : birthDeath.extinctionJacobian 0 = !![-2] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Rates.extinctionJacobian_apply, birthDeath]
  have hinv : (birthDeath.extinctionJacobian 0)⁻¹ = !![-1 / 2] := by
    rw [hJ]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply]
  rw [Rates.newtonIterate_succ, Rates.newtonIterate_zero, hinv, birthDeath_extinctionField]
  funext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct]

/-- Rates with $D_0 = \operatorname{diag}(-1, 0)$, $\mathbf d = (1, 0)$ and $B = 0$. -/
def stalled : Rates 2 where
  D₀ := !![-1, 0; 0, 0]
  d := ![1, 0]
  B := fun _ _ _ => 0

/-- These rates are valid. -/
theorem stalled_isValid : stalled.IsValid where
  offDiag_nonneg i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [stalled]
  d_nonneg i := by fin_cases i <;> simp [stalled]
  B_nonneg _ _ _ := le_rfl
  rowSum_eq_zero i := by fin_cases i <;> simp [stalled, Fin.sum_univ_two]

/-- For these rates $-D_0$ is singular. -/
example : ¬ IsUnit (-stalled.D₀) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [stalled, Matrix.det_fin_two]

/-- For these rates every Newton iterate is `0`. -/
example (k : ℕ) : stalled.newtonIterate k = 0 := by
  induction k with
  | zero => exact Rates.newtonIterate_zero _
  | succ k ih =>
    have hJ : stalled.extinctionJacobian 0 = !![-1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Rates.extinctionJacobian_apply, stalled]
    have hsing : ¬ IsUnit (stalled.extinctionJacobian 0).det := by
      rw [hJ]
      simp [Matrix.det_fin_two]
    rw [Rates.newtonIterate_succ, ih, Matrix.nonsing_inv_apply_not_isUnit _ hsing]
    simp

/-- For these rates the least solution with nonnegative entries is `(1, 0)`. -/
example : IsLeast {x | 0 ≤ x ∧ stalled.extinctionField x = 0} ![1, 0] := by
  refine ⟨⟨fun i => by fin_cases i <;> simp, ?_⟩, fun x hx i => ?_⟩
  · funext i
    fin_cases i <;>
      simp [Rates.extinctionField_def, Rates.speciation_apply, stalled, Matrix.vecHead,
        Matrix.vecTail]
  · have h0 := congrFun hx.2 0
    simp [Rates.extinctionField_def, Rates.speciation_apply, stalled, dotProduct, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail] at h0
    fin_cases i
    · simp
      linarith
    · simpa using hx.1 1

/-- Rates with $D_0 = -I$, $\mathbf d = (1, 0)$ and one speciation rate, $B_{1,0,1} = 1$: phase `0`
dies, and phase `1` speciates, continuing in phase `1` with a daughter in phase `0`. -/
def reducible : Rates 2 where
  D₀ := !![-1, 0; 0, -1]
  d := ![1, 0]
  B := ![![![0, 0], ![0, 0]], ![![0, 1], ![0, 0]]]

/-- These rates are valid. -/
theorem reducible_isValid : reducible.IsValid where
  offDiag_nonneg i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [reducible]
  d_nonneg i := by fin_cases i <;> simp [reducible]
  B_nonneg i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [reducible]
  rowSum_eq_zero i := by fin_cases i <;> simp [reducible, Fin.sum_univ_two]

/-- For these rates the first Newton iterate is `(1, 0)`, a zero of the extinction field, and the
Jacobian matrix there is singular. -/
example : reducible.newtonIterate 1 = ![1, 0] ∧ reducible.extinctionField ![1, 0] = 0 ∧
    ¬ IsUnit (reducible.extinctionJacobian ![1, 0]) := by
  have hJ0 : reducible.extinctionJacobian 0 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rates.extinctionJacobian_apply, reducible]
  have hinv : (reducible.extinctionJacobian 0)⁻¹ = -1 := by
    rw [hJ0]
    exact Matrix.inv_eq_left_inv (by simp)
  have hJ1 : reducible.extinctionJacobian ![1, 0] = !![-1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rates.extinctionJacobian_apply, reducible, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [Rates.newtonIterate_succ, Rates.newtonIterate_zero, hinv]
    funext i
    fin_cases i <;> simp [Rates.extinctionField_def, Rates.speciation_apply, reducible,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · funext i
    fin_cases i <;> simp [Rates.extinctionField_def, Rates.speciation_apply, reducible,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · rw [hJ1, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]

/-! ### Tree operations -/

example : (node (tip 0) (node (tip 1) (tip 0)) : ReconstructedTree 2).tips = [0, 1, 0] := rfl

example : (node (tip 0) (node (tip 1) (tip 0)) : ReconstructedTree 2).leftTips = 1 := rfl

example : (node (node (tip 1) (tip 1)) (tip 0) : ReconstructedTree 2).leftTips = 2 := rfl

/-- Extinction of the middle tip removes it and the node above it. -/
example : (node (tip 0) (node (tip 1) (tip 0)) : ReconstructedTree 2).replaceTip 1 empty =
    node (tip 0) (tip 0) := rfl

/-- Extinction of the first tip, which is the whole left subtree, leaves the right subtree. -/
example : (node (tip 0) (node (tip 1) (tip 0)) : ReconstructedTree 2).replaceTip 0 empty =
    node (tip 1) (tip 0) := rfl

/-- Extinction of the only tip leaves the empty tree. -/
example : (tip 1 : ReconstructedTree 2).replaceTip 0 empty = empty := rfl

/-- With an empty right subtree, an index past the last tip leaves the left subtree. -/
example : (node (tip 0) empty : ReconstructedTree 2).replaceTip 5 (tip 1) = tip 0 := rfl

/-- An empty left subtree is kept when the replacement is made in the right subtree. -/
example : (node empty (tip 0) : ReconstructedTree 2).replaceTip 0 (tip 1) = node empty (tip 1) :=
  rfl

/-- Putting a tip of phase `1` in place of the last tip, as a phase change does, keeps the shape. -/
example : (node (tip 0) (node (tip 1) (tip 0)) : ReconstructedTree 2).replaceTip 2 (tip 1) =
    node (tip 0) (node (tip 1) (tip 1)) := rfl

/-- A speciation with daughter phase `1` and continuing phase `0` puts the continuing branch on
the left. -/
example : Rates.successor (tip 0 : ReconstructedTree 2) (⟨0, by decide⟩, .inr (.inl (1, 0))) =
    node (tip 0) (tip 1) := rfl

/-- A speciation with daughter phase `0` and continuing phase `1` at the second tip of a cherry. -/
example : Rates.successor (node (tip 1) (tip 1) : ReconstructedTree 2)
    (⟨1, by decide⟩, .inr (.inl (0, 1))) = node (tip 1) (node (tip 1) (tip 0)) := rfl

/-- Extinction of the first tip of a cherry leaves the second tip. -/
example : Rates.successor (node (tip 1) (tip 0) : ReconstructedTree 2)
    (⟨0, by decide⟩, .inr (.inr ())) = tip 0 := rfl

example : twoPhase.eventRate (tip 0) (⟨0, by decide⟩, .inr (.inr ())) = 2 := by
  simp [Rates.eventRate, twoPhase, ReconstructedTree.tips]

example : twoPhase.eventRate (tip 0) (⟨0, by decide⟩, .inl 1) = 1 := by
  simp [Rates.eventRate, twoPhase, ReconstructedTree.tips]

example : twoPhase.eventRate (tip 0) (⟨0, by decide⟩, .inl 0) = 0 := by
  simp [Rates.eventRate, ReconstructedTree.tips]

example : twoPhase.eventRate (tip 1) (⟨0, by decide⟩, .inr (.inl (1, 1))) = 1 := by
  simp [Rates.eventRate, twoPhase, ReconstructedTree.tips]

end DomainsTest.Biology.Phylogenetics.MarkovianBinaryTree
