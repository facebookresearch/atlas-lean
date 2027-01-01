/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Bilinear systems and their growth rate

Evaluate all ordered bracketings of repeated copies of a seed under a bilinear map. The growth
rate in the nonnegative setting is the limsup of the roots of the largest attainable coordinate.

## References

* Vuong Bui, *Growth of bilinear maps III: Decidability*, §1,
  <https://arxiv.org/abs/2201.09850v3>.
-/

@[expose] public section

open Filter

namespace BilinearGrowth

/-- A bilinear operation on a finite-dimensional real coordinate space and its starting vector.
Bilinearity is represented by a curried continuous linear map. -/
structure System (ι : Type*) [Fintype ι] where
  /-- The ordered operation used at each internal node. -/
  mul : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ)
  /-- The vector placed at every leaf. -/
  seed : ι → ℝ

namespace System

variable {ι : Type*} [Fintype ι] (S : System ι)

/-- Evaluate a bracketing, using one copy of the seed for each leaf. -/
def eval : BinaryTree Unit → ι → ℝ
  | .nil => S.seed
  | .node _ l r => S.mul (eval l) (eval r)

/-- The seed is nonnegative and the operation preserves nonnegativity in both inputs together. -/
def IsNonnegative : Prop :=
  0 ≤ S.seed ∧ ∀ x y : ι → ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ S.mul x y

/-- The operation preserves nonnegativity and the seed is positive at every coordinate. -/
def IsPositive : Prop :=
  S.IsNonnegative ∧ ∀ i, 0 < S.seed i

/-- Some nonempty bracketing of copies of the seed evaluates to the zero vector. -/
def CanProduceZero : Prop := ∃ t : BinaryTree Unit, S.eval t = 0

theorem eval_nonneg (hS : S.IsNonnegative) (t : BinaryTree Unit) : 0 ≤ S.eval t := by
  induction t with
  | nil => exact hS.1
  | node _ l r hl hr => exact hS.2 (S.eval l) (S.eval r) hl hr

/-- The attainable entries using `n + 1` copies of the seed, across all coordinates. -/
noncomputable def entries (n : ℕ) : Finset ℝ := by
  classical
  exact ((BinaryTree.treesOfNumNodesEq n) ×ˢ (Finset.univ : Finset ι)).image
    (fun (t, i) => S.eval t i)

/-- An entry is attainable exactly when it occurs at a coordinate of a bracketing of `n + 1`
seed copies. -/
theorem mem_entries_iff {n : ℕ} {a : ℝ} :
    a ∈ S.entries n ↔ ∃ t : BinaryTree Unit, t.numLeaves = n + 1 ∧ ∃ i, S.eval t i = a := by
  classical
  constructor
  · intro ha
    obtain ⟨⟨t, i⟩, hp, rfl⟩ := Finset.mem_image.mp ha
    have ht := BinaryTree.mem_treesOfNumNodesEq.mp (Finset.mem_product.mp hp).1
    exact ⟨t, by rw [BinaryTree.numLeaves_eq_numNodes_succ, ht], i, rfl⟩
  · rintro ⟨t, ht, i, rfl⟩
    rw [BinaryTree.numLeaves_eq_numNodes_succ] at ht
    exact Finset.mem_image.mpr ⟨(t, i), Finset.mem_product.mpr
      ⟨BinaryTree.mem_treesOfNumNodesEq.mpr (Nat.succ.inj ht), Finset.mem_univ i⟩, rfl⟩

private theorem exists_numNodes (n : ℕ) : ∃ t : BinaryTree Unit, t.numNodes = n := by
  induction n with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.node () t .nil, by simp [ht]⟩

variable [Nonempty ι]

theorem entries_nonempty (n : ℕ) : (S.entries n).Nonempty := by
  obtain ⟨t, ht⟩ := exists_numNodes n
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨S.eval t i, S.mem_entries_iff.mpr
    ⟨t, by rw [BinaryTree.numLeaves_eq_numNodes_succ, ht], i, rfl⟩⟩

/-- The largest attainable coordinate over all bracketings of `n + 1` seed copies. -/
noncomputable def largestEntry (n : ℕ) : ℝ := (S.entries n).max' (S.entries_nonempty n)

theorem largestEntry_nonneg (hS : S.IsNonnegative) (n : ℕ) : 0 ≤ S.largestEntry n := by
  obtain ⟨t, _, i, hi⟩ :=
    S.mem_entries_iff.mp (show S.largestEntry n ∈ S.entries n from Finset.max'_mem _ _)
  rw [← hi]
  exact S.eval_nonneg hS t i

/-- The `(n + 1)`st root of the largest attainable coordinate, in the nonnegative setting. -/
noncomputable def rootEntry (n : ℕ) : ℝ := S.largestEntry n ^ (↑(n + 1) : ℝ)⁻¹

/-- The upper limit of the roots of the largest coordinates in the nonnegative setting. -/
noncomputable def growthRate : ℝ := limsup S.rootEntry atTop

omit [Nonempty ι] in
private theorem norm_eval_le {K : ℝ} (hm : ‖S.mul‖ ≤ K) (hs : ‖S.seed‖ ≤ K)
    (t : BinaryTree Unit) : ‖S.eval t‖ ≤ K ^ (2 * t.numNodes + 1) := by
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hs
  induction t with
  | nil => simpa [eval] using hs
  | node v l r hl hr =>
    rw [eval]
    calc
      ‖S.mul (S.eval l) (S.eval r)‖ ≤ ‖S.mul (S.eval l)‖ * ‖S.eval r‖ :=
        (S.mul (S.eval l)).le_opNorm _
      _ ≤ (‖S.mul‖ * ‖S.eval l‖) * ‖S.eval r‖ :=
        mul_le_mul_of_nonneg_right (S.mul.le_opNorm _) (norm_nonneg _)
      _ ≤ (K * K ^ (2 * l.numNodes + 1)) * K ^ (2 * r.numNodes + 1) :=
        mul_le_mul (mul_le_mul hm hl (norm_nonneg _) hK₀) hr (norm_nonneg _)
          (mul_nonneg hK₀ (pow_nonneg hK₀ _))
      _ = K ^ (2 * (BinaryTree.node v l r).numNodes + 1) := by
        rw [← pow_succ' K, ← pow_add]
        congr 1
        simp only [BinaryTree.numNodes]
        omega

/-- The roots defining the growth rate are bounded above, so their limsup is an ordinary real
limsup. No sign condition is needed; the nonnegative setting of Bui §1 is the special case. -/
theorem exists_rootEntry_bound : ∃ b : ℝ, ∀ n, S.rootEntry n ≤ b := by
  let K : ℝ := max 1 (max ‖S.mul‖ ‖S.seed‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hm : ‖S.mul‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hs : ‖S.seed‖ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K ^ 2, fun n => ?_⟩
  obtain ⟨t, ht, i, hi⟩ :=
    S.mem_entries_iff.mp (show S.largestEntry n ∈ S.entries n from Finset.max'_mem _ _)
  rw [BinaryTree.numLeaves_eq_numNodes_succ] at ht
  have hN : t.numNodes = n := Nat.succ.inj ht
  have hle : |S.largestEntry n| ≤ (K ^ 2) ^ (n + 1) := calc
    |S.largestEntry n| = ‖S.eval t i‖ := by rw [← hi, Real.norm_eq_abs]
    _ ≤ ‖S.eval t‖ := norm_le_pi_norm _ i
    _ ≤ K ^ (2 * t.numNodes + 1) := S.norm_eval_le hm hs t
    _ ≤ (K ^ 2) ^ (n + 1) := by
      rw [hN, ← pow_mul]
      exact pow_le_pow_right₀ hK (by omega)
  unfold rootEntry
  calc
    _ ≤ |S.largestEntry n ^ ((↑(n + 1) : ℝ)⁻¹)| := le_abs_self _
    _ ≤ |S.largestEntry n| ^ ((↑(n + 1) : ℝ)⁻¹) := Real.abs_rpow_le_abs_rpow _ _
    _ ≤ ((K ^ 2) ^ (n + 1) : ℝ) ^ ((↑(n + 1) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)
    _ = K ^ 2 := by
      rw [← Real.rpow_natCast_mul (sq_nonneg K),
        mul_inv_cancel₀ (by positivity : (↑(n + 1) : ℝ) ≠ 0), Real.rpow_one]

end System

end BilinearGrowth
