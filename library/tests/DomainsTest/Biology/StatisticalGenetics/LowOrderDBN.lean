/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LowOrderDBN
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for low-order conditional dependence DAGs
-/

open Finset MetaMathlibExt.FiniteWeight Domains.Biology.StatisticalGenetics.LowOrderDBN

-- A probability law on four binary genes (the target `0` and three previous genes `1, 2, 3`) in
-- which the target copies gene `1`: weight `1/8` on each of the eight configurations with
-- `x 0 = x 1`.
private noncomputable def lawDep : (Fin 4 → Fin 2) → ℝ := fun x => if x 0 = x 1 then 1 / 8 else 0

private theorem lawDep_nonneg : ∀ x, 0 ≤ lawDep x := by
  intro x; unfold lawDep; split_ifs <;> norm_num

-- The local Markov premise is verified, not assumed: the law factors as a function of genes
-- `{0, 1}` times a constant, so gene `0` is independent of genes `{2, 3}` given gene `1`.
private theorem lawDep_loc :
    CondIndep lawDep {0} (↑(({1, 2, 3} : Finset (Fin 4)) \ {1})) ↑({1} : Finset (Fin 4)) := by
  have hf : DependsOn
      (fun x : Fin 4 → Fin 2 => if x 0 = x 1 then (1 / 8 : ℝ) else 0) ({0, 1} : Set (Fin 4)) := by
    intro x y h
    simp only [h 0 (by simp), h 1 (by simp)]
  have hg : DependsOn (fun _ : Fin 4 → Fin 2 => (1 : ℝ)) ({1, 2, 3} : Set (Fin 4)) :=
    fun _ _ _ => rfl
  have h := condIndep_of_dependsOn hf hg
    (by intro v; fin_cases v <;> simp (config := { decide := true }))
    (A := ({0} : Set (Fin 4))) (B := ({2, 3} : Set (Fin 4)))
    (by intro v hv; simp at hv; subst hv; simp (config := { decide := true }))
    (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> simp (config := { decide := true }))
  have e1 : (fun x : Fin 4 → Fin 2 => if x 0 = x 1 then (1 / 8 : ℝ) else 0) *
      (fun _ => (1 : ℝ)) = lawDep := by
    funext x; simp [lawDep]
  have e2 : ({0, 1} : Set (Fin 4)) ∩ {1, 2, 3} = ↑({1} : Finset (Fin 4)) := by
    ext v; fin_cases v <;> simp (config := { decide := true })
  have e3 : ({2, 3} : Set (Fin 4)) = ↑(({1, 2, 3} : Finset (Fin 4)) \ {1}) := by
    ext v; fin_cases v <;> simp (config := { decide := true })
  rw [e1, e2, e3] at h
  exact h

-- Gene `3` is then a low-order non-edge (a conditioning set of size `1` containing the parent)
-- and a full-order non-edge.
example : ∃ Q : Finset (Fin 4), Q ⊆ ({1, 2, 3} : Finset (Fin 4)).erase 3 ∧ Q.card = 1 ∧
    ({1} : Finset (Fin 4)) ⊆ Q ∧ CondIndep lawDep {0} {3} ↑Q :=
  nonParent_lowOrder lawDep_nonneg (by decide) (by decide) lawDep_loc (by decide) (by decide)
    (by decide) (by decide)

example : CondIndep lawDep {0} {3} ↑(({1, 2, 3} : Finset (Fin 4)).erase 3) :=
  nonParent_fullOrder lawDep_nonneg (by decide) (by decide) lawDep_loc (by decide) (by decide)

-- The XOR law: every pairwise marginal is `1/4`, yet the joint mass at `(0, 0, 0)` is `1/4`, not
-- the product `1/8` of the single-gene marginals.
example : ∑ c, xorLaw 0 1 c = 1 / 4 := xorLaw_pairwise.1 0 1

example : xorLaw 0 0 0 = 1 / 4 := by simp [xorLaw]

example : xorLaw 0 0 0 ≠ 1 / 8 := by
  have := xorLaw_not_product; norm_num at this ⊢; exact this

-- A non-XOR pattern has mass zero.
example : xorLaw 1 1 1 = 0 := by unfold xorLaw; simp (config := { decide := true })
