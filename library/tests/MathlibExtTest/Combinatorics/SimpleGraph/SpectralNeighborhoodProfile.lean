/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SpectralNeighborhoodProfile
import Mathlib.Data.Fin.VecNotation

/-! # A directed, labeled three-cycle with holding loops -/

namespace SpectralNeighborhoodProfileTests

open Finset Matrix MathlibExt.Combinatorics.NeighborhoodProfile
open MathlibExt.Combinatorics.SpectralExpander MathlibExt.Combinatorics.MixingBlockHitting

private abbrev V := Fin 3
private def g (v : V) (l : Fin 4) : V := if l.val < 2 then v else v + 1
private def S : Finset V := {0}
private lemma indeg : ∀ w, ∑ v, #{l | g v l = w} = Fintype.card (Fin 4) := by decide +kernel

-- Columns, not rows, are the forward laws. Each stay and each clockwise edge has two labels.
private noncomputable def M : Matrix V V ℝ := !![1 / 2, 0, 1 / 2; 1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2]
private lemma mat : forward g = M := by
  let m : Matrix V V ℕ := !![2, 0, 2; 2, 2, 0; 0, 2, 2]
  have h (i j : V) : #{l | g j l = i} = m i j := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  ext i j; simp only [forward, transition, of_apply, h]; fin_cases i <;> fin_cases j <;> norm_num [m, M]

private lemma half : IsSpectralBound (forward g) (1 / 2) := by
  rw [mat]; intro x hx
  rw [Fin.sum_univ_three] at hx
  have h : x 2 = -(x 0 + x 1) := by linarith
  simp [M, mulVec, dotProduct, Fin.sum_univ_three, h]; nlinarith

-- Exact equality at one step: the singleton's endpoint is uniform on {0,1}, not {0,2}.
example : reachable g S 1 = {0, 1} ∧
    ∀ i ∈ reachable g S 1, (forward g *ᵥ (fun v ↦ if v ∈ S then 1 else 0)) i = 1 / 2 := by
  refine ⟨by decide, ?_⟩
  have he := (reachable_profile g indeg (by norm_num) half S (by decide) 1).2
  have hS : S.card = 1 := by decide
  have hT : (reachable g S 1).card = 2 := by decide
  have h := (he.mp (by norm_num [hS, hT])).1
  simpa [hS, hT] using h

-- Two steps reach all three vertices. The bound is 8/3, strictly below the actual size:
-- clockwise paths now give endpoint masses (1/4,1/2,1/4), which are not flat.
example : (8 / 3 : ℝ) ≤ (reachable g S 2).card ∧
    (forward g ^ 2) *ᵥ (![1, 0, 0] : V → ℝ) = ![1 / 4, 1 / 2, 1 / 4] := by
  constructor
  · have h := (reachable_profile g indeg (by norm_num) half S (by decide) 2).1
    norm_num [S] at h ⊢; linarith
  · rw [mat, pow_two, ← mulVec_mulVec]; funext i; fin_cases i <;>
      norm_num [mulVec, M, dotProduct, Fin.sum_univ_three]

-- The half-set consequence includes the empty set, without a nonempty-support assumption.
example : (2 - (1 / 2 : ℝ)) * (∅ : Finset V).card ≤ (reachable g ∅ 1).card :=
  (neighborhood_at_density g indeg (by norm_num) (by norm_num) half ∅).2 (by decide)

-- A nonempty density cutoff: `{0}` has density `1/3`, and at `α = 1/3` the bound is `2`,
-- the actual size of its neighborhood.
example : (S.card : ℝ) / (1 / 3 + (1 - 1 / 3) * (1 / 2) ^ 2) ≤ (reachable g S 1).card ∧
    (reachable g S 1).card = 2 := by
  refine ⟨(neighborhood_at_density g indeg (by norm_num) (by norm_num) half S).1 (1 / 3)
    (by norm_num) (by norm_num [S]), by decide⟩

/-! # Unequal label counts and no holding loop on `Fin 5` -/

-- Two labels go from `v` to `v + 1` and one goes to `v + 2`.
private def g₅ (v : Fin 5) (l : Fin 3) : Fin 5 := if l.val < 2 then v + 1 else v + 2

-- One step from `{0}` puts mass `2/3` at `1` and `1/3` at `2`, not a uniform law on `{1, 2}`.
example : (forward g₅ *ᵥ (fun v ↦ if v ∈ ({0} : Finset (Fin 5)) then 1 else 0)) 1 = 2 / 3 ∧
    (forward g₅ *ᵥ (fun v ↦ if v ∈ ({0} : Finset (Fin 5)) then 1 else 0)) 2 = 1 / 3 := by
  have h1 : #{l | g₅ 0 l = 1} = 2 := by decide
  have h2 : #{l | g₅ 0 l = 2} = 1 := by decide
  constructor <;> simp [mulVec, dotProduct, forward, transition, h1, h2]

-- Without holding loops, exactly two steps from `{0}` reach `{2, 3, 4}` and not `0` or `1`.
example : reachable g₅ {0} 2 = {2, 3, 4} := by decide

end SpectralNeighborhoodProfileTests
