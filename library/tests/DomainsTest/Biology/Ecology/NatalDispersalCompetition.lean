/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.NatalDispersalCompetition
import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Checks for two competing natal dispersal strategies

With the second species absent, `competitionField` is the single-species model `field`, and when
every patch fitness is `1`, ideal free dispersal is the equilibrium condition of that model. The
sedentary strategy is ideal free with respect to every vector, every symmetric matrix is
line-sum-symmetric, and the `2 × 2` matrix whose only nonzero entry is a `1` above the diagonal is
not.

Two two-patch landscapes with Beverton–Holt offspring rates `f_i(x) = a_i / (1 + x)` and unit
settlement survival and mortality satisfy every hypothesis of an item of the wanted theorem on
ideal free dispersal. With `a = (2, 2)` every patch is a source with carrying capacity `1`, a
home-biased symmetric dispersal matrix is ideal free and one that sends most offspring to the first
patch is not (item 1). With `a = (2, 1/2)` the second patch is a sink (item 3).
-/

open Matrix Filter Topology
open Domains.Biology.Ecology.NatalDispersal

/-! ### The competition model with one species absent -/

/-- At a state `(u, 0)` with no individuals of the second species, the first component of the
field is the single-species model `field` at `u`, and the second component of the field is zero at
`(u, 0)`. -/
example {ι : Type*} [Fintype ι] (d D : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) (u : ι → ℝ) :
    competitionField d D s f m (u, 0) = (field d s f m u, 0) := by
  ext i <;> simp [competitionField, field]

/-- When every patch fitness is `1` at `u`, `u` is an equilibrium of the single-species model
exactly when the dispersal matrix is ideal free with respect to `u`. -/
example {ι : Type*} [Fintype ι] (d : Matrix ι ι ℝ) (s f m : ι → ℝ → ℝ) (u : ι → ℝ)
    (hg : ∀ i, patchFitness s f m i (u i) = 1) :
    field d s f m u = 0 ↔ IsIdealFreeDispersal d f u :=
  (source_sink_dichotomy d s f m).2 u hg

/-! ### Sedentary and symmetric matrices -/

/-- The sedentary strategy, the identity matrix, is ideal free with respect to every vector. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ) (u : ι → ℝ) :
    IsIdealFreeDispersal (1 : Matrix ι ι ℝ) f u := by
  intro i
  simp [Matrix.one_apply]

/-- A symmetric matrix is line-sum-symmetric. -/
example {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : Aᵀ = A) : IsLineSumSymmetric A := by
  intro i
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (congrFun hA j) i
  rw [Matrix.transpose_apply] at h
  exact h

/-- The matrix with a single entry `1` above the diagonal is not line-sum-symmetric. -/
example : ¬ IsLineSumSymmetric !![(0 : ℝ), 1; 0, 0] := by
  -- Its first row sums to `1` and its first column to `0`.
  intro h
  have h0 := h 0
  simp [Fin.sum_univ_two] at h0

/-! ### Beverton–Holt landscapes of two patches -/

-- The offspring rate `f_i(x) = a_i / (1 + x)` of patch `i`.
private noncomputable def bhRate (a : Fin 2 → ℝ) : Fin 2 → ℝ → ℝ := fun i x => a i / (1 + x)

-- Settlement survival and mortality both equal to `1` in both patches, so that the patch
-- fitness is `f_i`.
local notation "unitRate" => fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)

-- A symmetric dispersal matrix that keeps two thirds of the offspring at home; it is doubly
-- stochastic, hence ideal free with respect to the carrying capacities `(1, 1)`.
private noncomputable def homeBiasedDispersal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 / 3, 1 / 3; 1 / 3, 2 / 3]

-- A column stochastic dispersal matrix that sends most offspring to the first patch; it is not
-- ideal free.
private noncomputable def firstPatchDispersal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![5 / 6, 1 / 3; 1 / 6, 2 / 3]

private theorem patchFitness_bh (a : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) :
    patchFitness unitRate (bhRate a) unitRate i x = a i / (1 + x) := by
  simp [patchFitness, bhRate]

/-- Both dispersal matrices satisfy (A1). -/
example : IsDispersalMatrix homeBiasedDispersal ∧ IsDispersalMatrix firstPatchDispersal := by
  -- Their columns sum to `1`, and their entries are positive, so they are irreducible.
  have hhome : ∀ i j, 0 < homeBiasedDispersal i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [homeBiasedDispersal]
  have hfirst : ∀ i j, 0 < firstPatchDispersal i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [firstPatchDispersal]
  refine ⟨⟨Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => (hhome i j).le, fun j => ?_⟩,
      MetaMathlibExt.Matrix.isIrreducible_of_pos hhome⟩,
    ⟨Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => (hfirst i j).le, fun j => ?_⟩,
      MetaMathlibExt.Matrix.isIrreducible_of_pos hfirst⟩⟩
  · fin_cases j <;> norm_num [homeBiasedDispersal, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [firstPatchDispersal, Fin.sum_univ_two]

/-- For positive `a_i`, the Beverton–Holt rates satisfy (A2)–(A4). -/
private theorem demographicAssumptions_bh (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
    DemographicAssumptions unitRate (bhRate a) unitRate where
  continuousOn_f _ := continuousOn_const.div (continuousOn_const.add continuousOn_id)
    fun x (hx : 0 ≤ x) => by positivity
  continuousOn_s _ := continuousOn_const
  continuousOn_m _ := continuousOn_const
  f_pos i x hx := by simp only [bhRate]; have := ha i; positivity
  s_pos _ _ _ := one_pos
  m_pos _ _ _ := one_pos
  antitoneOn_f i x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy := by
    simp only [bhRate]
    exact div_le_div_of_nonneg_left (ha i).le (by linarith) (by linarith)
  antitoneOn_s _ := antitoneOn_const
  monotoneOn_m _ := monotoneOn_const
  strictMonoOn_mul_f i x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy := by
    simp only [bhRate]
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ha i]
  strictAntiOn_patchFitness i x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy := by
    rw [patchFitness_bh, patchFitness_bh]
    exact div_lt_div_of_pos_left (ha i) (by linarith) (by linarith)
  exists_tendsto_patchFitness_lt_one i := ⟨0, zero_lt_one, by
    rw [show patchFitness unitRate (bhRate a) unitRate i = fun x => a i / (1 + x) from
      funext (patchFitness_bh a i)]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)⟩

/-- With `a = (2, 2)`: (A2)–(A4), every patch a source with carrying capacity `1`, the
home-biased matrix ideal free and the first-patch matrix not, as item 1 requires. -/
example : DemographicAssumptions unitRate (bhRate fun _ => 2) unitRate ∧
    (∀ i, 1 < patchFitness unitRate (bhRate fun _ => 2) unitRate i 0) ∧
    (∀ i, 0 < (1 : ℝ) ∧ patchFitness unitRate (bhRate fun _ => 2) unitRate i 1 = 1) ∧
    IsIdealFreeDispersal homeBiasedDispersal (bhRate fun _ => 2) (fun _ => 1) ∧
    ¬ IsIdealFreeDispersal firstPatchDispersal (bhRate fun _ => 2) (fun _ => 1) := by
  refine ⟨demographicAssumptions_bh _ fun _ => two_pos, fun i => ?_, fun i => ⟨one_pos, ?_⟩,
    fun i => ?_, fun h => ?_⟩
  · rw [patchFitness_bh]; norm_num
  · rw [patchFitness_bh]; norm_num
  · fin_cases i <;> norm_num [homeBiasedDispersal, bhRate, Fin.sum_univ_two]
  · -- The first patch receives `7/6` units of offspring and produces `1`.
    have h0 := h 0
    norm_num [firstPatchDispersal, bhRate, Fin.sum_univ_two] at h0

/-- With `a = (2, 1/2)`: (A2)–(A4), the second patch a sink, `u* = (1, 0)` the carrying capacity
in the source patch and `0` in the sink, as item 3 requires. -/
example : DemographicAssumptions unitRate (bhRate ![2, 1 / 2]) unitRate ∧
    (∃ i, patchFitness unitRate (bhRate ![2, 1 / 2]) unitRate i 0 < 1) ∧
    ∀ i, (1 < patchFitness unitRate (bhRate ![2, 1 / 2]) unitRate i 0 →
        0 < (![1, 0] : Fin 2 → ℝ) i ∧
          patchFitness unitRate (bhRate ![2, 1 / 2]) unitRate i ((![1, 0] : Fin 2 → ℝ) i) = 1) ∧
      (¬ 1 < patchFitness unitRate (bhRate ![2, 1 / 2]) unitRate i 0 →
        (![1, 0] : Fin 2 → ℝ) i = 0) := by
  refine ⟨demographicAssumptions_bh _ fun i => ?_, ⟨1, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> norm_num
  · rw [patchFitness_bh]; norm_num
  · fin_cases i <;> simp only [patchFitness_bh] <;> norm_num
