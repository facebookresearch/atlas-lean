/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MutationWeightedReproductiveValue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the mutation-weighted reproductive value

* Two sites that replace each other, each with probability `1 / 2` per step: every death
  probability is `1 / 2`, the ancestral walk is the periodic swap chain, site `0` propagates its
  offspring to both sites, and as `u → 0⁺` the mutation-weighted reproductive value tends to the
  classical one, `(1, 1)`.
* A root site `0` that replaces itself and site `1`, each with probability `1 / 2` per step, while
  site `1` never reproduces: the ancestral walk is absorbed at `0`, its stationary distribution is
  the point mass at `0`, and the mutation-weighted reproductive value tends to `(2, 0)` as
  `u → 0⁺`; at `u = 1` it is `1 / (N d°_i) = (1, 1)`. For `0 < u ≤ 1` the resolvent
  `u (1 - (1 - u) A)⁻¹` is `!![1, 0; 1 - u, u]`, so `z^mut = ((2 - u) / 2, u / 2)`, and the series
  `∑ₜ u (1 - u)ᵗ (Aᵗ) 1 0` sums to `1 - u`.
-/

open Filter Matrix Topology Domains.Biology.Ecology.MutationWeightedReproductiveValue

namespace DomainsTest.Biology.Ecology.MutationWeightedReproductiveValue

/-! ### Two sites that replace each other -/

private noncomputable def swapRepl : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]

private theorem swapRepl_nonneg (i j : Fin 2) : 0 ≤ swapRepl i j := by
  fin_cases i <;> fin_cases j <;> norm_num [swapRepl]

private theorem deathProb_swapRepl (i : Fin 2) : deathProb swapRepl i = 1 / 2 := by
  fin_cases i <;> norm_num [deathProb, swapRepl, Fin.sum_univ_two]

private theorem swapRepl_propagates :
    ∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < swapRepl a b) k j :=
  ⟨0, fun j => by
    fin_cases j
    · exact .refl
    · exact .single (by norm_num [swapRepl])⟩

/-- The ancestral walk of the swap model is the swap chain. -/
private theorem ancestralWalk_swapRepl : ancestralWalk swapRepl = !![0, 1; 1, 0] := by
  ext i j
  simp only [ancestralWalk, of_apply, deathProb_swapRepl]
  fin_cases i <;> fin_cases j <;> norm_num [swapRepl]

/-- For the swap model, `π^mut → (1, 1)` as `u → 0⁺`. -/
example : Tendsto (mutationWeightedReproductiveValue swapRepl) (𝓝[>] 0) (𝓝 fun _ => 1) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := mutationWeightedReproductiveValue_spec (N := 2)
    swapRepl_nonneg fun i => by rw [deathProb_swapRepl]; norm_num
  have h := (h7 swapRepl_propagates (fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) fun i => by
      fin_cases i <;> norm_num [ancestralWalk_swapRepl, Fin.sum_univ_two]).2
  have hπ : (fun i : Fin 2 => (fun _ : Fin 2 => (1 / 2 : ℝ)) i / deathProb swapRepl i) =
      fun _ => 1 := by
    funext i
    rw [deathProb_swapRepl]
    norm_num
  rwa [hπ] at h

/-! ### A root site -/

private noncomputable def rootRepl : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 0, 0]

private theorem rootRepl_nonneg (i j : Fin 2) : 0 ≤ rootRepl i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rootRepl]

private theorem deathProb_rootRepl (i : Fin 2) : deathProb rootRepl i = 1 / 2 := by
  fin_cases i <;> norm_num [deathProb, rootRepl, Fin.sum_univ_two]

/-- The ancestral walk of the root model moves every lineage to site `0`. -/
private theorem ancestralWalk_rootRepl : ancestralWalk rootRepl = !![1, 0; 1, 0] := by
  ext i j
  simp only [ancestralWalk, of_apply, deathProb_rootRepl]
  fin_cases i <;> fin_cases j <;> norm_num [rootRepl]

/-- For the root model, `π^mut → (2, 0)` as `u → 0⁺`, and `π^mut = (1, 1)` at `u = 1`. -/
example : Tendsto (mutationWeightedReproductiveValue rootRepl) (𝓝[>] 0) (𝓝 ![2, 0]) ∧
    mutationWeightedReproductiveValue rootRepl 1 = fun _ => 1 := by
  obtain ⟨-, -, -, -, -, -, h7, -, h8, -⟩ := mutationWeightedReproductiveValue_spec (N := 2)
    rootRepl_nonneg fun i => by rw [deathProb_rootRepl]; norm_num
  have hprop : ∃ k, ∀ j, Relation.ReflTransGen (fun a b => 0 < rootRepl a b) k j :=
    ⟨0, fun j => by
      fin_cases j
      · exact .refl
      · exact .single (by norm_num [rootRepl])⟩
  have h := (h7 hprop ![1, 0] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) fun i => by
      fin_cases i <;> norm_num [ancestralWalk_rootRepl, Fin.sum_univ_two]).2
  have hπ : (fun i : Fin 2 => (![1, 0] : Fin 2 → ℝ) i / deathProb rootRepl i) = ![2, 0] := by
    funext i
    fin_cases i <;> norm_num [deathProb_rootRepl]
  refine ⟨by rwa [hπ] at h, ?_⟩
  rw [h8]
  funext i
  rw [deathProb_rootRepl]
  norm_num

/-- For the root model and `0 < u`, the resolvent `u (1 - (1 - u) A)⁻¹` is
`!![1, 0; 1 - u, u]`. -/
private theorem resolvent_rootRepl {u : ℝ} (hu0 : 0 < u) :
    u • (1 - (1 - u) • ancestralWalk rootRepl)⁻¹ = !![1, 0; 1 - u, u] := by
  have hu : u ≠ 0 := hu0.ne'
  have hinv : (1 - (1 - u) • ancestralWalk rootRepl)⁻¹ = !![1 / u, 0; (1 - u) / u, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [ancestralWalk_rootRepl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · exact mul_inv_cancel₀ hu
    · rw [div_eq_mul_inv]
      ring
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact mul_inv_cancel₀ hu
  · field_simp

/-- For the root model and `0 < u ≤ 1`, `z^mut = ((2 - u) / 2, u / 2)`, and the series
`∑ₜ u (1 - u)ᵗ (Aᵗ) 1 0` of item 4 sums to the `(1, 0)` entry `1 - u` of the resolvent. -/
example {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    meanFirstMutationWeight rootRepl u = ![(2 - u) / 2, u / 2] ∧
      HasSum (fun t : ℕ => u * (1 - u) ^ t * (ancestralWalk rootRepl ^ t) 1 0) (1 - u) := by
  obtain ⟨-, -, -, h4, -⟩ := mutationWeightedReproductiveValue_spec (N := 2)
    rootRepl_nonneg fun i => by rw [deathProb_rootRepl]; norm_num
  refine ⟨?_, ?_⟩
  · funext i
    simp only [meanFirstMutationWeight, resolvent_rootRepl hu0]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> ring
  · have h := h4 u hu0 hu1 1 0
    rw [resolvent_rootRepl hu0] at h
    simpa using h

end DomainsTest.Biology.Ecology.MutationWeightedReproductiveValue
