/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.RememberingByRewriting
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for remembering a bit by writing it down again

* Copies without errors: the bit is never lost. Fair flips: one copy is already a fair coin.
* The numbers of the overview, with flips of probability `1/10`: a wrong majority of three copies
  has probability `7/250`; after ten single copies the bit is right with probability
  `(1 + (4/5)^10)/2 ∈ (0.55, 0.56)`, after ten blocks of three copies with probability
  `(1 + (118/125)^10)/2 ∈ (0.78, 0.79)`; seventeen copies per block keep the bit through ten
  blocks with probability at least `9/10`.
* A fair bit and a token drawn independently of it: the answer that repeats the token is right with
  probability `1/2`.
All flips are coordinates of a product of laws on a countable product, so every hypothesis of the
theorems is proved.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Cslib.CodingTheory.BoundedDistanceBSC Cslib.CodingTheory.RememberingByRewriting

namespace CSLibExtTest.Coding.RememberingByRewriting

/-! ### Flips with a given probability -/

-- The law of a flip that is `true` with probability `p`.
@[nolint docBlame]
private noncomputable abbrev flipLaw (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p

-- Independent flips, all with the law `flipLaw p`.
@[nolint docBlame]
private noncomputable abbrev flips (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ flipLaw p

-- The flips are independent.
private theorem iIndepFun_flips (p : unitInterval) :
    iIndepFun (fun n (ω : ℕ → Bool) ↦ ω n) (flips p) :=
  iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id

-- Each flip is `true` with probability `p`.
private theorem flips_true (p : unitInterval) (n : ℕ) :
    (flips p).real {ω | ω n = true} = p := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ flipLaw p) n
  have hS : MeasurableSet {b : Bool | b = true} := measurableSet_singleton true
  change (flips p).real (Function.eval n ⁻¹' {b : Bool | b = true}) = p
  rw [← map_measureReal_apply (measurable_pi_apply n) hS, flips, h.map_eq, flipLaw,
    bernoulliMeasure_real_apply_of_mem_of_notMem p hS rfl (by simp)]

/-! ### Copies without errors and fair copies -/

-- Without errors the bit is never lost.
example (b : Bool) (n : ℕ) :
    bitAfterCopies (fun _ : Unit ↦ b) (fun _ _ ↦ false) n = fun _ ↦ b :=
  bitAfterCopies_eq_self _ (fun _ _ ↦ rfl) n

-- With fair flips one copy is already a fair coin.
example :
    (flips ⟨1 / 2, by norm_num, by norm_num⟩).real
      {ω | bitAfterCopies (fun _ ↦ true) (fun n ω ↦ ω n) 1 ω = true} = 1 / 2 := by
  have h := (measureReal_bitAfterCopies_eq (μ := flips ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun _ ↦ true) (fun n ↦ measurable_pi_apply n) (iIndepFun_flips _)
    (fun n ↦ flips_true _ n)).1 1
  rw [h]
  norm_num

/-! ### The numbers of the overview -/

-- The probability of a wrong majority of three copies with flips of probability `1/10`.
example : binomTail 3 ((3 + 1) / 2) (1 / 10 : ℝ) = 7 / 250 := by
  simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num

-- After ten single copies with flips of probability `1/10` the bit is right with probability
-- `(1 + (4/5)^10)/2`, between `0.55` and `0.56`.
example :
    (flips ⟨1 / 10, by norm_num, by norm_num⟩).real
      {ω | bitAfterCopies (fun _ ↦ true) (fun n ω ↦ ω n) 10 ω = true} = (1 + (4 / 5) ^ 10) / 2 ∧
      (55 / 100 : ℝ) < (1 + (4 / 5) ^ 10) / 2 ∧ (1 + (4 / 5 : ℝ) ^ 10) / 2 < 56 / 100 := by
  have h := (measureReal_bitAfterCopies_eq (μ := flips ⟨1 / 10, by norm_num, by norm_num⟩)
    (fun _ ↦ true) (fun n ↦ measurable_pi_apply n) (iIndepFun_flips _)
    (fun n ↦ flips_true _ n)).1 10
  refine ⟨by rw [h]; norm_num, by norm_num, by norm_num⟩

/-! ### Blocks of copies -/

-- The law of the flips of one block is a probability measure.
private instance (k : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsProbabilityMeasure (bscMeasure k ε h0 h1) := by
  unfold bscMeasure
  infer_instance

-- Independent blocks of `k` flips of probability `ε`.
@[nolint docBlame]
private noncomputable abbrev blockFlips (k : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Measure (ℕ → Fin k → ZMod 2) :=
  Measure.infinitePi fun _ ↦ bscMeasure k ε h0 h1

-- The blocks are independent.
private theorem iIndepFun_blockFlips (k : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    iIndepFun (fun n (ω : ℕ → Fin k → ZMod 2) ↦ ω n) (blockFlips k ε h0 h1) :=
  iIndepFun_infinitePi (X := fun _ (b : Fin k → ZMod 2) ↦ b) fun _ ↦ measurable_id

-- Each block has the law of `k` independent flips of probability `ε`.
private theorem blockFlips_law (k : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    (blockFlips k ε h0 h1).map (fun ω ↦ ω n) = bscMeasure k ε h0 h1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bscMeasure k ε h0 h1) n).map_eq

-- After ten blocks of three copies with flips of probability `1/10` the majority is right with
-- probability `(1 + (118/125)^10)/2`, between `0.78` and `0.79`.
example :
    (blockFlips 3 (1 / 10) (by norm_num) (by norm_num)).real
      {ω | bitAfterBlocks (fun _ ↦ true) (fun n ω ↦ ω n) 10 ω = true} =
        (1 + (118 / 125) ^ 10) / 2 ∧
      (78 / 100 : ℝ) < (1 + (118 / 125) ^ 10) / 2 ∧ (1 + (118 / 125 : ℝ) ^ 10) / 2 < 79 / 100 := by
  have h := (measureReal_bitAfterBlocks_eq
    (μ := blockFlips 3 (1 / 10) (by norm_num) (by norm_num)) (k := 3) (by decide) (fun _ ↦ true)
    (fun n ↦ measurable_pi_apply n) (iIndepFun_blockFlips _ _ _ _) (by norm_num) (by norm_num)
    (blockFlips_law _ _ _ _) 10).1
  have he : binomTail 3 ((3 + 1) / 2) (1 / 10 : ℝ) = 7 / 250 := by
    simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]
    norm_num
  refine ⟨by rw [h, he]; norm_num, by norm_num, by norm_num⟩

-- Seventeen copies per block keep the bit through ten blocks with probability at least `9/10`
-- when the flips have probability `1/10`.
example :
    9 / 10 ≤ (blockFlips 17 (1 / 10) (by norm_num) (by norm_num)).real
      {ω | bitAfterBlocks (fun _ ↦ true) (fun n ω ↦ ω n) 10 ω = true} := by
  have h := measureReal_bitAfterBlocks_ge
    (μ := blockFlips 17 (1 / 10) (by norm_num) (by norm_num)) (k := 17) (n := 10) (by decide)
    (fun _ ↦ true)
    (fun n ↦ measurable_pi_apply n) (iIndepFun_blockFlips _ _ _ _) (by norm_num) (by norm_num)
    (blockFlips_law _ _ _ _) (by norm_num) (δ := 1 / 10) (by norm_num) (by norm_num) ?_
  · have h' : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    rw [h'] at h
    exact h
  · -- `log 100 < 5`, since `e > 2.7`.
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h5 : (100 : ℝ) < Real.exp 5 := by
      have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (100 : ℝ) < 2.7 ^ 5 := by norm_num
        _ < Real.exp 1 ^ 5 := by gcongr
    have hlog : Real.log ((10 : ℕ) / (1 / 10)) < 5 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      norm_num
      exact h5
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    nlinarith

/-! ### A bit no longer in the window -/

-- The fair law on `Bool`.
@[nolint docBlame]
private noncomputable abbrev fair : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

-- A fair bit and a token drawn independently of it: every answer that uses only the token is
-- right with probability `1/2`, for instance the answer that repeats the token.
example : (fair.prod fair).real {ω : Bool × Bool | id ω.2 = ω.1} = 1 / 2 := by
  have hX : (fair.prod fair).real {ω : Bool × Bool | ω.1 = true} = 1 / 2 := by
    have : {ω : Bool × Bool | ω.1 = true} = {true} ×ˢ Set.univ := by ext ω; simp
    rw [this, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, fair,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  exact measureReal_guess_eq_half measurable_fst measurable_snd hX
    (indepFun_prod measurable_id measurable_id) measurable_id

end CSLibExtTest.Coding.RememberingByRewriting
