/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.BlockSolutionEquiv
public import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Support of inverses and effective networks

In a real matrix with edges directed from columns to rows, inverse entries are supported
on reachability. Eliminating hidden coordinates gives a Schur complement whose edges require
direct edges or paths with hidden interiors. The converse and recovery of the blocks fail.
-/

open MathlibExt.LinearAlgebra.Matrix.BlockSolutionEquiv Relation

namespace Matrix

private theorem reachable_of_inv_ne_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    [Invertible W] (i j : Fin n) (h : W⁻¹ i j ≠ 0) :
    ReflTransGen (fun a b => W b a ≠ 0) j i := by
  classical
  -- Put the reachable vertices in the first block. No edge can leave this block.
  let R := ReflTransGen (fun a b => W b a ≠ 0) j
  let block (a : Fin n) := if R a then 0 else 1
  have ht : W.BlockTriangular block := by
    intro a b hab
    by_contra he
    by_cases hb : R b
    · have ha : R a := hb.tail he
      simp [block, ha, hb] at hab
    · by_cases ha : R a <;> simp [block, hb, ha] at hab
  by_contra hi
  have hj : R j := .refl
  exact h (blockTriangular_inv_of_blockTriangular ht (by simp [block, hj, show ¬R i from hi]))

attribute [local instance] invertibleOne

/-- Give a real square matrix an edge from $j$ to $i$ for each nonzero entry in row $i$,
column $j$. If the matrix is invertible, a nonzero inverse entry requires a path in the
same direction, allowing the empty path. For real blocks $A,B,C,D$ on finite observed and
hidden index sets with $D$ invertible, the observed pairs $(x,u)$ admitting a hidden $y$
with $Ax+By=u$ and $Cx+Dy=0$ form the graph of the unique matrix $S=A-BD^{-1}C$.
Each nonzero $S_{ij}$ requires a direct edge or a path from $j$ to $i$ with only hidden
interior vertices. Two paths through different hidden vertices can cancel even without a
direct edge. The same two-dimensional identity $S$ is possible with all four blocks changed
and also with a different hidden dimension. The examples are derived here.

Source: [F. Steinke, M. Seeger and K. Tsuda, *Experimental design for efficient identification
of gene regulatory networks using sparse Bayesian models* (Unobserved variables, Lemma 1)
(not read; unverified)][steinke2007experimental]. -/
public theorem inverseSupport_and_effectiveNetwork :
    (∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) [Invertible W] (i j : Fin n),
      W⁻¹ i j ≠ 0 → ReflTransGen (fun a b => W b a ≠ 0) j i) ∧
    (∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (C : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) [Invertible D],
      (∀ K : Matrix (Fin n) (Fin n) ℝ,
        (∀ x u, (∃ y, A *ᵥ x + B *ᵥ y = u ∧ C *ᵥ x + D *ᵥ y = 0) ↔ K *ᵥ x = u) ↔
          K = schur A B C D) ∧
      (∀ i j, schur A B C D i j ≠ 0 → A i j ≠ 0 ∨
        ∃ l k, C l j ≠ 0 ∧ ReflTransGen (fun a b => D b a ≠ 0) l k ∧ B i k ≠ 0)) ∧
    (∃ B C A' B' C' D' : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k, C k 0 ≠ 0 ∧ B 1 k ≠ 0) ∧ schur 1 B C 1 = 1 ∧
      A' ≠ 1 ∧ B' ≠ B ∧ C' ≠ C ∧ D' ≠ 1 ∧ IsUnit D' ∧ A' - B' * D'⁻¹ * C' = 1) ∧
    (∃ m : ℕ, m ≠ 2 ∧ ∃ (B : Matrix (Fin 2) (Fin m) ℝ) (C : Matrix (Fin m) (Fin 2) ℝ),
      schur 1 B C 1 = 1) := by
  refine ⟨fun _ W _ => reachable_of_inv_ne_zero W, ?_, ?_, ?_⟩
  · intro n m A B C D hD
    constructor
    · have he (x u : Fin n → ℝ) :
          (∃ y, A *ᵥ x + B *ᵥ y = u ∧ C *ᵥ x + D *ᵥ y = 0) ↔ schur A B C D *ᵥ x = u := by
        simp only [elim_iff, mulVec_zero, sub_zero, exists_eq_right]
      intro K
      constructor
      · intro h
        exact mulVec_injective (funext fun x => (h x _).mp ((he x _).mpr rfl))
      · rintro rfl
        exact he
    · intro i j hij
      by_cases ha : A i j ≠ 0
      · exact Or.inl ha
      right
      have hn : (B * D⁻¹ * C) i j ≠ 0 := by
        intro hz
        exact hij (by rw [schur, Matrix.sub_apply, not_ne_iff.mp ha, hz, sub_zero])
      rw [Matrix.mul_apply] at hn
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨hBD, hC⟩ := mul_ne_zero_iff.mp hl
      rw [Matrix.mul_apply] at hBD
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBD
      obtain ⟨hB, hinv⟩ := mul_ne_zero_iff.mp hk
      exact ⟨l, k, hC, reachable_of_inv_ne_zero D k l hinv, hB⟩
  · -- The two hidden contributions to entry (1,0) are +1 and -1.
    refine ⟨!![0, 0; 1, 1], !![1, 0; -1, 0], !![1, 0; 2, 1], !![0, 0; 2, 0],
      !![1, 0; 0, 0], !![1, 1; 0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [schur, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
    · intro h
      have he := congrArg (fun M => M 1 0) h
      norm_num [one_apply] at he
    · intro h
      have he := congrArg (fun M => M 1 1) h
      norm_num at he
    · intro h
      have he := congrArg (fun M => M 1 0) h
      norm_num at he
    · intro h
      have he := congrArg (fun M => M 0 1) h
      norm_num [one_apply] at he
    · norm_num [isUnit_iff_isUnit_det, det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, one_apply]
  · exact ⟨1, by decide, 0, 0, by simp [schur]⟩

end Matrix
