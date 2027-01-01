/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.ScalarPresburgerPresentation
import Mathlib.Algebra.BigOperators.Fin

namespace MathlibExt.Logic.ScalarPresburgerArithmeticWanted.Tests

open FirstOrder.ScalarPresburger

local notation "P" => presburgerArithmeticWithScalarMultiplications

private def generator (α : ℝ) : Algebra.adjoin ℤ {α} :=
  ⟨α, Algebra.subset_adjoin (Set.mem_singleton α)⟩

-- A mixed coefficient requires both repeated scalar multiplication and subtraction.
private noncomputable def quadratic (α : ℝ) : Affine (Algebra.adjoin ℤ {α}) 1 :=
  ⟨fun _ => generator α * generator α - 1, -generator α⟩

example (α : ℝ) (x : Fin 1 → ℤ) :
    letI := realStructure α
    ((P).affineToReal α 1 (quadratic α)).Realize (fun i => (x i : ℝ)) ↔
      -α + (α * α - 1) * (x 0 : ℝ) ≤ 0 := by
  let _ := realStructure α
  rw [(P).affineToReal_spec, Affine.eval, Fin.sum_univ_one]
  rfl

-- Four empty blocks still leave a genuine constant inequality, including its equality case.
example (α : ℝ) :
    letI := realStructure α
    (sentenceToReal α ((P).affineToReal α)
      (fourBlockSentence _ 0 (.leZero ⟨Fin.elim0, generator α⟩))).Realize ℝ ↔ α ≤ 0 := by
  let _ := realStructure α
  rw [(P).sentenceToReal_spec, (P).alphaTheory_spec, (P).fourBlocks_spec]
  simp [Matrix.Realize, Affine.eval, generator]

-- The open interval (0, 1) would have witnesses if the block quantified over all reals.
private noncomputable def gap (α : ℝ) : AlphaSentence α where
  formula := .block ⟨.ex, 1⟩ (.matrix (.conj (.neg (.leZero ⟨fun _ => 1, 0⟩))
    (.neg (.leZero ⟨fun _ => -1, 1⟩))))
  alternating := by simp [Prenex.prefix]

example (α : ℝ) :
    letI := realStructure α
    ¬ (sentenceToReal α ((P).affineToReal α) (gap α)).Realize ℝ := by
  let _ := realStructure α
  rw [(P).sentenceToReal_spec, (P).alphaTheory_spec]
  rintro ⟨x, hpos, hlt⟩
  change ¬ (0 : ℝ) + ∑ i : Fin 1, 1 * ((Fin.append (Fin.elim0 : Fin 0 → ℤ) x i : ℤ) : ℝ) ≤ 0 at hpos
  change ¬ (1 : ℝ) + ∑ i : Fin 1, -1 * ((Fin.append (Fin.elim0 : Fin 0 → ℤ) x i : ℤ) : ℝ) ≤ 0 at hlt
  rw [Fin.sum_univ_one, one_mul, zero_add, not_le, Int.cast_pos] at hpos
  rw [Fin.sum_univ_one, neg_one_mul, ← sub_eq_add_neg, not_le, sub_pos] at hlt
  exact hlt.not_ge (Int.cast_one_le_of_pos hpos)

-- Quantifier order and tuple order matter: each integer has a double, but not every integer
-- is a double. The universal guard is essential too, since twice a real need not be integral.
private noncomputable def doubling (α : ℝ) : AlphaSentence α where
  formula := .block ⟨.all, 1⟩ (.block ⟨.ex, 1⟩ (.matrix (.conj
    (.leZero ⟨fun i => if i = 0 then 2 else -1, 0⟩)
    (.leZero ⟨fun i => if i = 0 then -2 else 1, 0⟩))))
  alternating := by simp [Prenex.prefix]

example (α : ℝ) :
    letI := realStructure α
    (sentenceToReal α ((P).affineToReal α) (doubling α)).Realize ℝ := by
  let _ := realStructure α
  rw [(P).sentenceToReal_spec, (P).alphaTheory_spec]
  simp only [Sentence.TrueIn, doubling, Prenex.Realize, FirstOrder.Language.PrenexQuantifier.Holds]
  intro x
  let y : Fin 1 → ℤ := fun _ => 2 * x 0
  have h₀ : Fin.append x y (0 : Fin 2) = x 0 := Fin.append_left _ _ 0
  have h₁ : Fin.append x y (1 : Fin 2) = 2 * x 0 := Fin.append_right _ _ 0
  have htwo : ((2 : Algebra.adjoin ℤ {α}) : ℝ) = 2 := rfl
  refine ⟨y, ?_⟩
  simp [Matrix.Realize, Affine.eval, Fin.sum_univ_two, h₀, h₁, htwo]

end MathlibExt.Logic.ScalarPresburgerArithmeticWanted.Tests
