/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Laplacian dynamics and matrix-tree steady states

An asymmetric two-state chain has a nonconstant mass-conserving trajectory. A directed
three-cycle has no reverse edges, and spanning in-trees witness its strong connectivity.
Two parallel reversible pairs give the same path weight.
A reducible chain has a transient vertex, a two-state terminal component, and a singleton
terminal component; a signed stationary vector exercises both terminal restrictions.

Source: T. Ahsendorf, F. Wong, R. Eils, J. Gunawardena, "A framework for modelling gene
regulation which accommodates non-equilibrium mechanisms", BMC Biology (2014), Results,
"Laplacian dynamics" (Eqs. 1–4), "At thermodynamic equilibrium" (Eqs. 5–6), "Away from
equilibrium" (Eq. 7), "Non-strongly connected graphs",
https://doi.org/10.1186/s12915-014-0102-4.
-/

namespace DomainsTest.Biology.Dynamics.LaplacianDynamicsMatrixTree

open Matrix Finset
open scoped BigOperators
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
open MathlibExt.Biology.Dynamics.SystemsBiology

private noncomputable def twoRates (i j : Fin 2) : ℝ :=
  if i = j then 0 else if i = 0 then 1 else 2

private theorem twoDiag (i : Fin 2) : twoRates i i = 0 := by simp [twoRates]

private theorem twoNonneg (i j : Fin 2) : 0 ≤ twoRates i j := by
  unfold twoRates
  split_ifs <;> norm_num

private theorem twoIrreducible : IsIrreducible (rateMatrix twoRates) := by
  intro i j
  by_cases hij : i = j
  · subst j; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨hij, ?_⟩
    simp only [rateMatrix, hij, ↓reduceIte, twoRates]
    split_ifs <;> norm_num

private noncomputable def trajectory (t : ℝ) : Fin 2 → ℝ :=
  ![2 + Real.exp (-3 * t), 1 - Real.exp (-3 * t)]

private theorem trajectorySolution : IsMasterSolution twoRates trajectory := by
  intro t j
  have he := (Real.hasDerivAt_exp (-3 * t)).comp t ((hasDerivAt_id t).const_mul (-3))
  fin_cases j
  · convert he.const_add 2 using 1
    · funext s
      simp [trajectory]
    · simp [trajectory, laplacian, twoRates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · convert (hasDerivAt_const t (1 : ℝ)).sub he using 1
    · funext s
      simp [trajectory]
    · simp [trajectory, laplacian, twoRates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

example (t₁ t₂ : ℝ) : ∑ j, trajectory t₁ j = ∑ j, trajectory t₂ j := by
  exact (laplacian_dynamics_matrix_tree_steady_states.{0, 0} 0 twoRates twoDiag twoNonneg).2.1
    trajectory trajectorySolution t₁ t₂

example : laplacian twoRates *ᵥ ![-2, -1] = 0 ∧
    ∃ c : ℝ, ∀ j, (![-2, -1] : Fin 2 → ℝ) j = c * treeWeight (rateMatrix twoRates) j := by
  have hu : laplacian twoRates *ᵥ ![-2, -1] = 0 := by
    ext j
    fin_cases j <;> norm_num [laplacian, twoRates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hu, ((laplacian_dynamics_matrix_tree_steady_states.{0, 0}
    0 twoRates twoDiag twoNonneg).2.2.1
    twoIrreducible).2.2.1 _ hu⟩

example : ∃! u : Fin 2 → ℝ, (∀ j, 0 < u j) ∧ ∑ j, u j = 1 ∧
    laplacian twoRates *ᵥ u = 0 ∧
    ∀ j, u j = treeWeight (rateMatrix twoRates) j / ∑ k, treeWeight (rateMatrix twoRates) k := by
  exact ((laplacian_dynamics_matrix_tree_steady_states.{0, 0} 0 twoRates twoDiag twoNonneg).2.2.1
    twoIrreducible).2.2.2

private noncomputable def cycleRates (i j : Fin 3) : ℝ := if j = i + 1 then 1 else 0

private theorem cycleDiag (i : Fin 3) : cycleRates i i = 0 := by
  fin_cases i <;> norm_num [cycleRates]

private theorem cycleNonneg (i j : Fin 3) : 0 ≤ cycleRates i j := by
  unfold cycleRates
  split_ifs <;> norm_num

private theorem cycleIrreducible : IsIrreducible (rateMatrix cycleRates) := by
  have h01 : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < rateMatrix cycleRates a b) 0 1 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num [rateMatrix, cycleRates]⟩
  have h12 : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < rateMatrix cycleRates a b) 1 2 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num [rateMatrix, cycleRates]⟩
  have h20 : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < rateMatrix cycleRates a b) 2 0 :=
    Relation.ReflTransGen.single ⟨by decide, by norm_num [rateMatrix, cycleRates]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> first
  | exact Relation.ReflTransGen.refl
  | exact h01
  | exact h12
  | exact h20
  | exact h01.trans h12
  | exact h12.trans h20
  | exact h20.trans h01

example : (∀ j, ∃ t, IsInTree j t ∧ ∀ i, i ≠ j → 0 < rateMatrix cycleRates i (t i)) ∧
    laplacian cycleRates *ᵥ treeWeight (rateMatrix cycleRates) = 0 ∧
    (∀ j, 0 < treeWeight (rateMatrix cycleRates) j) := by
  have h := laplacian_dynamics_matrix_tree_steady_states.{0, 0} 0 cycleRates cycleDiag cycleNonneg
  exact ⟨h.2.2.2.1.mp cycleIrreducible, (h.2.2.1 cycleIrreducible).2.1,
    (h.2.2.1 cycleIrreducible).1⟩

example : cycleRates 0 1 = 1 ∧ cycleRates 1 0 = 0 := by
  norm_num [cycleRates]

example : IsIrreducible (rateMatrix cycleRates) := by
  have h := (laplacian_dynamics_matrix_tree_steady_states.{0, 0}
    0 cycleRates cycleDiag cycleNonneg).2.2.2.1
  apply h.mpr
  intro j
  fin_cases j
  · refine ⟨![0, 2, 0], ⟨?_, ?_⟩, ?_⟩
    · simp
    · intro i
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · norm_num [rateMatrix, cycleRates]
      · norm_num [rateMatrix, cycleRates]
  · refine ⟨![1, 1, 0], ⟨?_, ?_⟩, ?_⟩
    · simp
    · intro i
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, by decide⟩
    · intro i hi
      fin_cases i
      · norm_num [rateMatrix, cycleRates]
      · exact (hi rfl).elim
      · norm_num [rateMatrix, cycleRates]
  · refine ⟨![1, 2, 2], ⟨?_, ?_⟩, ?_⟩
    · simp
    · intro i
      fin_cases i
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, rfl⟩
    · intro i hi
      fin_cases i
      · norm_num [rateMatrix, cycleRates]
      · norm_num [rateMatrix, cycleRates]
      · exact (hi rfl).elim

private def edgeSrc : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private def edgeTgt : Fin 4 → Fin 2 := ![1, 0, 1, 0]
private def edgeRev : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private noncomputable def edgeRate : Fin 4 → ℝ := ![1, 2, 2, 4]
private noncomputable def parallelRates (i j : Fin 2) : ℝ := 3 * twoRates i j
private noncomputable def equilibrium : Fin 2 → ℝ := ![1, 1 / 2]

private theorem parallelIrreducible : IsIrreducible (rateMatrix parallelRates) := by
  intro i j
  by_cases hij : i = j
  · subst j; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨hij, ?_⟩
    simp only [rateMatrix, hij, ↓reduceIte, parallelRates, twoRates]
    split_ifs <;> norm_num

private theorem parallelPath (a : Fin 4) (ha : a = 0 ∨ a = 2) :
    equilibrium 1 = edgePathWeight edgeRate edgeRev 1 (fun _ => a) := by
  have h := (laplacian_dynamics_matrix_tree_steady_states.{0, 0} 0 parallelRates
    (fun i => by simp [parallelRates, twoDiag])
    (fun i j => mul_nonneg (by norm_num) (twoNonneg i j))).2.2.2.2.1 parallelIrreducible
  apply h (Fin 4) edgeSrc edgeTgt edgeRate edgeRev
    (by intro e; fin_cases e <;> norm_num [edgeRate])
    (by intro e; fin_cases e <;> decide)
    (by constructor; intro e; fin_cases e <;> rfl
        constructor <;> intro e <;> fin_cases e <;> rfl)
    (by unfold IsSummedRates
        intro i j hij
        rw [Finset.sum_filter]
        fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim |
          norm_num [parallelRates, twoRates, edgeSrc, edgeTgt, edgeRate,
            Finset.sum_filter, Fin.sum_univ_succ])
    equilibrium
    (by intro j; fin_cases j <;> norm_num [equilibrium])
    (by norm_num [equilibrium])
    (by ext j; fin_cases j <;> norm_num [laplacian, parallelRates, twoRates,
        equilibrium, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by intro e; fin_cases e <;> norm_num [equilibrium, edgeSrc, edgeTgt, edgeRev, edgeRate])
    1 1 ![0, 1] (fun _ => a)
  rcases ha with rfl | rfl <;>
    refine ⟨rfl, rfl, ?_⟩ <;> intro k <;> fin_cases k <;> constructor <;> rfl

example : edgePathWeight edgeRate edgeRev 1 (fun _ => 0) =
    edgePathWeight edgeRate edgeRev 1 (fun _ => 2) := by
  exact (parallelPath 0 (Or.inl rfl)).symm.trans (parallelPath 2 (Or.inr rfl))

private noncomputable def reducibleRates : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 1; 0, 0, 2, 0; 0, 3, 0, 0; 0, 0, 0, 0]

private theorem reducibleDiag (i : Fin 4) : reducibleRates i i = 0 := by
  fin_cases i <;> norm_num [reducibleRates]

private theorem reducibleNonneg (i j : Fin 4) : 0 ≤ reducibleRates i j := by
  fin_cases i <;> fin_cases j <;> norm_num [reducibleRates]

private theorem pairTerminal : IsTerminal reducibleRates ({1, 2} : Set (Fin 4)) := by
  have h12 : Relation.ReflTransGen (fun a b => 0 < reducibleRates a b) 1 2 :=
    Relation.ReflTransGen.single (by norm_num [reducibleRates])
  have h21 : Relation.ReflTransGen (fun a b => 0 < reducibleRates a b) 2 1 :=
    Relation.ReflTransGen.single (by norm_num [reducibleRates])
  have hreach : ∀ i : Fin 4, Relation.ReflTransGen (fun a b => 0 < reducibleRates a b) 1 i →
      i ∈ ({1, 2} : Set (Fin 4)) := by
    intro i hi
    induction hi with
    | refl => simp
    | @tail b c _ hbc ih =>
      fin_cases b <;> fin_cases c <;> norm_num [reducibleRates] at *
  refine ⟨⟨⟨1, by simp⟩, ?_, ?_⟩, ?_⟩
  · intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨.refl, .refl⟩
    · exact ⟨h12, h21⟩
    · exact ⟨h21, h12⟩
    · exact ⟨.refl, .refl⟩
  · intro i hi k hik
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact hreach k hik.1
    · exact hreach k (h12.trans hik.1)
  · intro i hi k hik
    fin_cases i <;> fin_cases k <;> norm_num [reducibleRates] at *

private theorem singletonTerminal : IsTerminal reducibleRates ({3} : Set (Fin 4)) := by
  have hr : ∀ i : Fin 4, Relation.ReflTransGen (fun a b => 0 < reducibleRates a b) 3 i → i = 3 := by
    intro i hi
    induction hi with
    | refl => rfl
    | @tail b c _ hbc ih => subst b; fin_cases c <;> norm_num [reducibleRates] at hbc
  refine ⟨⟨⟨3, by simp⟩, ?_, ?_⟩, ?_⟩
  · intro i hi j hj
    simp only [Set.mem_singleton_iff] at hi hj
    subst i; subst j
    exact ⟨.refl, .refl⟩
  · intro i hi k hik
    simp only [Set.mem_singleton_iff] at hi ⊢
    subst i
    exact hr k hik.1
  · intro i hi k hik
    simp only [Set.mem_singleton_iff] at hi
    subst i
    fin_cases k <;> norm_num [reducibleRates] at hik

private theorem transientZero : ∀ C, IsTerminal reducibleRates C → (0 : Fin 4) ∉ C := by
  intro C hC h0
  have h1 := hC.2 0 h0 1 (by norm_num [reducibleRates])
  have hp := (hC.1.2.1 1 h1 0 h0).1
  have hr : ∀ i : Fin 4, Relation.ReflTransGen (fun a b => 0 < reducibleRates a b) 1 i →
      i ∈ ({1, 2} : Set (Fin 4)) := by
    intro i hi
    induction hi with
    | refl => simp
    | @tail b c _ hbc ih =>
      fin_cases b <;> fin_cases c <;> norm_num [reducibleRates] at *
  simpa using hr 0 hp

example : (∀ i, ∑ j, laplacian reducibleRates j i = 0) ∧
    (∃ C, IsTerminal reducibleRates C) ∧
    Disjoint ({1, 2} : Set (Fin 4)) ({3} : Set (Fin 4)) ∧
    (∀ j ∈ ({1, 2} : Set (Fin 4)), 0 < terminalBasis reducibleRates {1, 2} j) ∧
    terminalBasis reducibleRates {1, 2} 0 = 0 ∧
    laplacian reducibleRates *ᵥ terminalBasis reducibleRates {1, 2} = 0 := by
  have h := laplacian_dynamics_matrix_tree_steady_states.{0, 0}
    0 reducibleRates reducibleDiag reducibleNonneg
  have hb := h.2.2.2.2.2.2.2.1 {1, 2} pairTerminal
  refine ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1 _ _ pairTerminal singletonTerminal
    (by intro he
        have hm : (1 : Fin 4) ∈ ({3} : Set (Fin 4)) := he ▸ (by simp)
        simp at hm), hb.1, hb.2.1 0 (by decide), hb.2.2⟩

example : laplacian reducibleRates *ᵥ ![0, 3, 2, -5] = 0 ∧
    (∀ u : Fin 4 → ℝ, laplacian reducibleRates *ᵥ u = 0 → u 0 = 0) ∧
    (∃ c, ∀ j ∈ ({1, 2} : Set (Fin 4)),
      (![0, 3, 2, -5] : Fin 4 → ℝ) j = c * terminalBasis reducibleRates {1, 2} j) ∧
    (∃ c, ∀ j ∈ ({3} : Set (Fin 4)),
      (![0, 3, 2, -5] : Fin 4 → ℝ) j = c * terminalBasis reducibleRates {3} j) := by
  have hu : laplacian reducibleRates *ᵥ ![0, 3, 2, -5] = 0 := by
    ext j
    fin_cases j <;> norm_num [laplacian, reducibleRates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Finset.sum_filter]
  have h := laplacian_dynamics_matrix_tree_steady_states.{0, 0}
    0 reducibleRates reducibleDiag reducibleNonneg
  exact ⟨hu, fun u hu => h.2.2.2.2.2.2.2.2.1 u hu 0 transientZero,
    h.2.2.2.2.2.2.2.2.2 _ hu _ pairTerminal,
    h.2.2.2.2.2.2.2.2.2 _ hu _ singletonTerminal⟩

end DomainsTest.Biology.Dynamics.LaplacianDynamicsMatrixTree
