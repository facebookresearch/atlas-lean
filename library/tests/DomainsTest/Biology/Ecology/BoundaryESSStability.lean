/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BoundaryESSStability
import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for boundary ESS asymptotic stability and the four-member hypercycle

Exercises:
* Positive boundary-ESS case: `(1, 0)` is a boundary ESS of `[[2, 0], [0, 1]]`, hence
  asymptotically stable for its replicator dynamics.
* Negative stability case: `(1, 0)` is a boundary rest point of `[[0, 3], [1, 2]]` that is not a
  Nash equilibrium (beaten by `(0, 1)`), hence not asymptotically stable.
* Hypercycle definition and converse failure: `hypercycle` places `k_i` at `(i, i - 1)` mod 4,
  and for both equal rates `(1, 1, 1, 1)` and distinct rates `(1, 2, 3, 4)` it has an interior
  asymptotically stable rest point that is not an ESS.
-/

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
  (simplex replicatorField IsESS)
open Domains.Biology.Ecology.BoundaryESSStability

namespace DomainsTest.Biology.Ecology.BoundaryESSStability

private lemma mem_p : (![1, 0] : Fin 2 → ℝ) ∈ simplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

private lemma mem_q : (![0, 1] : Fin 2 → ℝ) ∈ simplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

private lemma ess_boundary : IsESS (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] := by
  refine ⟨mem_p, fun q hq hqp => Or.inl ?_⟩
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hq0le : q 0 ≤ 1 := by linarith [hq.1 0, hq.1 1, hsum]
  have hq0ne : q 0 ≠ 1 := by
    intro h0
    apply hqp
    ext i
    fin_cases i
    · simpa using h0
    · change q 1 = 0; linarith
  have hlt : q 0 < 1 := lt_of_le_of_ne hq0le hq0ne
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val']
  linarith

/-- Positive boundary-ESS test: `(1, 0)` is asymptotically stable for `[[2, 0], [0, 1]]`. -/
example : IsAsymptoticallyStable (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] :=
  isAsymptoticallyStable_of_isESS ess_boundary

/-- Negative test: `(1, 0)` is a rest point of `[[0, 3], [1, 2]]` that is not asymptotically
stable, because it fails to be a Nash equilibrium. -/
example : ¬ IsAsymptoticallyStable (!![0, 3; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] := by
  intro hasym
  have hrest : replicatorField (!![0, 3; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = 0 := by
    funext i
    fin_cases i <;>
      simp [replicatorField, dotProduct, mulVec, Fin.sum_univ_two]
  have hnash := WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted.isNash_of_isLyapunovStable
    mem_p hrest ⟨hasym.1, hasym.2.2.1⟩
  have hq := hnash.2 ![0, 1] mem_q
  norm_num [dotProduct, mulVec, Fin.sum_univ_two] at hq

/-- Matrix entries of `hypercycle`: nonzero on the cyclic subdiagonal `(i, i - 1)` and zero
elsewhere. -/
example : hypercycle ![1, 2, 3, 4] 0 3 = 1 ∧ hypercycle ![1, 2, 3, 4] 2 1 = 3 ∧
    hypercycle ![1, 2, 3, 4] 0 0 = 0 := by
  have h0 : ((0 : Fin 4) - 1) = 3 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [hypercycle, h0]

/-- Four-member hypercycle with equal positive rates has an interior asymptotically stable
rest point that is not an ESS. -/
example : ∃ p : Fin 4 → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    replicatorField (hypercycle ![1, 1, 1, 1]) p = 0 ∧
    IsAsymptoticallyStable (hypercycle ![1, 1, 1, 1]) p ∧
    ¬ IsESS (hypercycle ![1, 1, 1, 1]) p :=
  hypercycle_not_isESS ![1, 1, 1, 1] (fun i => by fin_cases i <;> norm_num)

/-- Four-member hypercycle with distinct positive rates `(1, 2, 3, 4)`. -/
example : ∃ p : Fin 4 → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    replicatorField (hypercycle ![1, 2, 3, 4]) p = 0 ∧
    IsAsymptoticallyStable (hypercycle ![1, 2, 3, 4]) p ∧
    ¬ IsESS (hypercycle ![1, 2, 3, 4]) p :=
  hypercycle_not_isESS ![1, 2, 3, 4] (fun i => by fin_cases i <;> norm_num)

end DomainsTest.Biology.Ecology.BoundaryESSStability
