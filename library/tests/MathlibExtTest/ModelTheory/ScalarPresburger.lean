/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.ScalarPresburger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FirstOrder.ScalarPresburger.Tests

private def before : Matrix ℝ 2 :=
  .leZero ⟨fun i => if i = 0 then 1 else -1, 0⟩

private theorem before_realize (x y : ℤ) :
    before.Realize id (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) ↔ x ≤ y := by
  change (0 + ∑ i : Fin 2, (if i = 0 then 1 else -1) *
    ((Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) i : ℤ) : ℝ)) ≤ 0 ↔ x ≤ y
  rw [Fin.sum_univ_two]
  have h₀ : Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (0 : Fin 2) = x :=
    Fin.append_left _ _ 0
  have h₁ : Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) (1 : Fin 2) = y :=
    Fin.append_right _ _ 0
  rw [h₀, h₁]
  have hone : (1 : Fin 2) ≠ 0 := by decide
  simp [hone, ← sub_eq_add_neg]

private def allEx : Prenex ℝ 0 := .block ⟨.all, 1⟩ (.block ⟨.ex, 1⟩ (.matrix before))
private def exAll : Prenex ℝ 0 := .block ⟨.ex, 1⟩ (.block ⟨.all, 1⟩ (.matrix before))

private theorem initialTuple (x : Fin 1 → ℤ) :
    (Fin.append Fin.elim0 x : Fin 1 → ℤ) = fun _ => x 0 := by
  funext i
  have hi : i = Fin.natAdd 0 (0 : Fin 1) :=
    show (_ : Fin 1) = (_ : Fin 1) from Subsingleton.elim _ _
  rw [hi, Fin.append_right]

private theorem allEx_true : allEx.Realize id Fin.elim0 := by
  change ∀ (x : Fin 1 → ℤ), ∃ y : Fin 1 → ℤ,
    before.Realize id (Fin.append (Fin.append Fin.elim0 x) y)
  intro x
  refine ⟨fun _ => x 0, ?_⟩
  rw [initialTuple]
  exact (before_realize _ _).mpr le_rfl

private theorem exAll_false : ¬ exAll.Realize id Fin.elim0 := by
  change ¬ ∃ x : Fin 1 → ℤ, ∀ y : Fin 1 → ℤ,
    before.Realize id (Fin.append (Fin.append Fin.elim0 x) y)
  rintro ⟨x, hx⟩
  have h := hx (fun _ => x 0 - 1)
  rw [initialTuple] at h
  have bad := (before_realize _ _).mp h
  omega

private def twoXLeOne : Matrix ℝ 1 := .leZero ⟨fun _ => 2, -1⟩
private def oneLeTwoX : Matrix ℝ 1 := .leZero ⟨fun _ => -2, 1⟩

-- The two inequalities allow x = 1/2 over the reals, but a block binds integers only.
example : ¬ (Prenex.block (n := 0) ⟨.ex, 1⟩
    (.matrix (.conj twoXLeOne oneLeTwoX))).Realize id Fin.elim0 := by
  rintro ⟨x, h₁, h₂⟩
  change -1 + ∑ i : Fin 1, 2 * ((Fin.append Fin.elim0 x i : ℤ) : ℝ) ≤ 0 at h₁
  change 1 + ∑ i : Fin 1, -2 * ((Fin.append Fin.elim0 x i : ℤ) : ℝ) ≤ 0 at h₂
  rw [Fin.sum_univ_one] at h₁ h₂
  have hzero : (0 : Fin 1) = Fin.natAdd 0 (0 : Fin 1) := rfl
  rw [hzero, Fin.append_right] at h₁ h₂
  have hR : (2 : ℝ) * (x 0 : ℝ) = 1 := by linarith
  have hZ : 2 * x 0 = 1 := by exact_mod_cast hR
  omega

-- Negating the first inequality is false below its threshold, and true above it.
example : ¬ (Matrix.neg twoXLeOne).Realize id (fun _ => 0) := by
  change ¬ ¬ (-1 + ∑ _i : Fin 1, 2 * ((0 : ℤ) : ℝ) ≤ 0)
  norm_num

example : (Matrix.neg twoXLeOne).Realize id (fun _ => 1) := by
  change ¬ (-1 + ∑ _i : Fin 1, 2 * ((1 : ℤ) : ℝ) ≤ 0)
  norm_num

private def sameKind : Prenex ℝ 0 := .block ⟨.all, 1⟩ (.block ⟨.all, 1⟩ (.matrix before))

example : ¬ sameKind.prefix.IsChain (fun a b => a.quantifier ≠ b.quantifier) := by
  simp [sameKind, Prenex.prefix]

example : allEx.prefix.IsChain (fun a b => a.quantifier ≠ b.quantifier) := by
  simp [allEx, Prenex.prefix]

private def allExAll : Prenex ℝ 0 :=
  .block ⟨.all, 1⟩ (.block ⟨.ex, 1⟩ (.block ⟨.all, 1⟩ (.matrix (.leZero ⟨fun _ => 0, 0⟩))))

-- Alternation compares neighbors, not every pair of blocks.
example : allExAll.prefix.IsChain (fun a b => a.quantifier ≠ b.quantifier) := by
  simp [allExAll, Prenex.prefix]

private def allExSentence : Sentence ℝ := ⟨allEx, by simp [allEx, Prenex.prefix]⟩
private def exAllSentence : Sentence ℝ := ⟨exAll, by simp [exAll, Prenex.prefix]⟩

example : letI := integerStructure (id : ℝ → ℝ); allExSentence.toSentence.Realize ℤ :=
  (allExSentence.realize_toSentence id).mpr allEx_true

example : letI := integerStructure (id : ℝ → ℝ); ¬ exAllSentence.toSentence.Realize ℤ :=
  fun h => exAll_false ((exAllSentence.realize_toSentence id).mp h)

private def alphaConstant (α : ℝ) : Algebra.adjoin ℤ {α} :=
  ⟨α, Algebra.subset_adjoin (Set.mem_singleton α)⟩

private def alphaTest (α : ℝ) : AlphaSentence α :=
  ⟨.matrix (.leZero ⟨Fin.elim0, alphaConstant α⟩), by simp [Prenex.prefix]⟩

example (α : ℝ) : alphaTest α ∈ alphaTheory α ↔ α ≤ 0 := by
  change α + ∑ i : Fin 0, (Fin.elim0 i : Algebra.adjoin ℤ {α}).val *
    (Fin.elim0 i : ℤ) ≤ 0 ↔ α ≤ 0
  simp

private noncomputable def negativeConstant (K : Subfield ℝ) : SubfieldSentence K :=
  ⟨.matrix (.leZero ⟨Fin.elim0, -1⟩), by simp [Prenex.prefix]⟩

example (K : Subfield ℝ) : negativeConstant K ∈ subfieldTheory K := by
  change ((-1 : K) : ℝ) + ∑ i : Fin 0, (Fin.elim0 i : K).val * (Fin.elim0 i : ℤ) ≤ 0
  norm_num

-- A translated formula can be used in the standard model-theoretic interface.
example (x y : ℤ) :
    letI := integerStructure (id : ℝ → ℝ)
    before.toFormula.Realize (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) ↔ x ≤ y := by
  let _ := integerStructure (id : ℝ → ℝ)
  exact (before.realize_toFormula id _).trans (before_realize _ _)

end FirstOrder.ScalarPresburger.Tests
