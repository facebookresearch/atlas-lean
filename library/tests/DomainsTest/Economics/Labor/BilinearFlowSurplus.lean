/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.BilinearFlowSurplus
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the bilinear flow surplus

The two cases of a bounded-below interval; an economy with one skill and one attribute that
meets every assumption of `bilinearFlowSurplus`, so that the assumptions can hold together, with
its surplus at a match and the derivative of its match output in the attribute direction; the
general identities on data that `bilinearFlowSurplus` cannot take, a zero shift and no skills;
and a constant surplus with a single-index representation.
-/

@[expose] public noncomputable section

open WantedExt.Economics.BilinearFlowSurplusWanted

namespace DomainsTest.Economics.Labor.BilinearFlowSurplus

example : boundedBelowInterval 0 none = Set.Ici 0 := rfl

example : boundedBelowInterval 0 (some 1) = Set.Icc 0 1 := rfl

-- One skill and one attribute, neither bounded above, with attribute lower bound `0`, shift
-- `a = 1`, technology `Q = 2` and unemployment technology `b = 1`; the attribute's marginal
-- output `2 (x + 1)` is positive for every skill `x ≥ 0`.
private def oneByOneSurplus :=
  bilinearFlowSurplus 1 1 le_rfl le_rfl (fun _ => none) (fun _ => 0) (fun _ => none)
    (fun _ _ h => by simp at h) (fun _ => le_rfl) (fun _ _ h => by simp at h)
    (fun _ _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => one_pos)
    ⟨0, fun x hx => by
      have h0 : (0 : ℝ) ≤ x 0 := hx 0 (Set.mem_univ 0)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      linarith⟩

private theorem one_mem_workerDomain : (fun _ => (1 : ℝ)) ∈ workerDomain (X := 1) (fun _ => none) :=
  fun _ _ => show (0 : ℝ) ≤ 1 from zero_le_one

private theorem three_mem_jobDomain :
    (fun _ => (3 : ℝ)) ∈ jobDomain (Y := 1) (fun _ => 0) (fun _ => none) :=
  fun _ _ => show (0 : ℝ) ≤ 3 by norm_num

-- The surplus of the match of skill `1` with attribute `3` is `(1 + 1) · 2 · (3 - 1) = 8`.
example : oneByOneSurplus.1 (fun _ => 1) (fun _ => 3) = 8 := by
  rw [(oneByOneSurplus.2 _ one_mem_workerDomain _ three_mem_jobDomain).2.2.1]
  simp [dotProduct, Matrix.mulVec]
  norm_num

-- The derivative of match output in the attribute direction is `2 · (1 + 1) = 4`.
example : fderiv ℝ (matchOutput (X := 1) (Y := 1) (fun _ _ => 2) (fun _ => 1) (fun _ => 1))
    (fun _ => 3) (Pi.single 0 1) = 4 := by
  rw [(oneByOneSurplus.2 _ one_mem_workerDomain _ three_mem_jobDomain).2.2.2 0]
  simp
  norm_num

-- A technology with one skill and one attribute and entry `2`.
private def techTwo : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 2

-- With the zero shift `a = 0`, which `bilinearFlowSurplus` excludes, match output is `2 · 1 · 3`.
example : matchOutput techTwo (fun _ => 0) (fun _ => 1) (fun _ => 3) = 6 := by
  rw [matchOutput_eq_sum]
  norm_num [techTwo]

-- With the zero shift, surplus is output minus nonemployment income: `2 · 1 · (3 - 1) = 4`.
example : matchOutput techTwo (fun _ => 0) (fun _ => 1) (fun _ => 3) -
    nonemploymentIncome techTwo (fun _ => 0) (fun _ => 1) (fun _ => 1) = 4 := by
  rw [matchOutput_sub_nonemploymentIncome]
  norm_num [techTwo, dotProduct, Matrix.mulVec]

-- With the zero shift, the marginal output of the attribute is `2 · 1`.
example : fderiv ℝ (matchOutput techTwo (fun _ => 0) (fun _ => 1)) (fun _ => 3)
    (Pi.single 0 1) = 2 := by
  rw [fderiv_matchOutput_single]
  norm_num [techTwo]

-- With no skills (`X = 0`), which `bilinearFlowSurplus` excludes, match output is the empty sum.
example (Q : Matrix (Fin 0) (Fin 1) ℝ) (a x : Fin 0 → ℝ) (y : Fin 1 → ℝ) :
    matchOutput Q a x y = 0 := by
  rw [matchOutput_eq_sum]
  simp

-- A constant surplus factors through constant indices.
example : HasSingleIndexRepresentation (X := 1) (Y := 1) (fun _ => none) (fun _ => 0)
    (fun _ => none) (fun _ _ => 0) := by
  have orthant (N : ℕ) : twiceDifferentiableOnOrthant N (fun _ => 0) := by
    refine ⟨differentiableOn_const _, ?_⟩
    have h : fderivWithin ℝ (fun _ : Fin N → ℝ => (0 : ℝ)) (nonnegativeOrthant N) = fun _ => 0 :=
      funext fun _ => fderivWithin_const_apply _
    rw [h]
    exact differentiableOn_const _
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, orthant 1, orthant 1, differentiable_const _, ?_,
    fun _ _ _ _ => rfl⟩
  have h : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 :=
    funext fun _ => fderiv_const_apply _
  rw [h]
  exact differentiable_const _

end DomainsTest.Economics.Labor.BilinearFlowSurplus
