/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.SoftAttentionSensitivity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Tests for the sensitivity of soft-attention transformers to one input symbol

* The hypotheses hold for a transformer with scaled dot-product logits, additive positional
  embeddings and residual connections, of any depth and number of heads.
* Bounded logits alone do not suffice: a two-layer transformer whose second-layer logits take only
  the values `0` and `1`, but jump when the mean of the input reaches `1/2`, violates every bound
  `C / N`.
-/

open Bornology Finset Matrix
open Cslib.MachineLearning
open Cslib.MachineLearning.TransformerRecognizer

namespace CSLibExtTest.MachineLearning.Attention.SoftAttentionSensitivityTests

/-! ### Scaled dot-product attention with residual connections -/

/-- A transformer with additive positional embeddings, scaled dot-product logits in every layer
and head, and activation map `y + b₁ + ⋯ + b_H`. -/
noncomputable def residual {m dk L H : ℕ} (e : Option Bool → Fin m → ℝ) (p : ℕ → Fin m → ℝ)
    (WQ WK : Fin L → Fin H → Matrix (Fin m) (Fin dk) ℝ) : HahnTransformer Bool m m L H where
  embed := e
  pos := p
  combine v q := v + q
  score l h y y' := (y ᵥ* WQ l h) ⬝ᵥ (y' ᵥ* WK l h) / √(dk : ℝ)
  act y b := y + ∑ h, b h
  out _ := true

/-- With bounded positional embeddings, changing one symbol before the last position changes the
last activation of `residual` by at most `C / N` on strings of length `N`. -/
theorem residual_sensitivity {m dk L H : ℕ} (e : Option Bool → Fin m → ℝ) (p : ℕ → Fin m → ℝ)
    (WQ WK : Fin L → Fin H → Matrix (Fin m) (Fin dk) ℝ) (hp : IsBounded (Set.range p)) :
    ∃ C, 0 < C ∧ ∀ (n : ℕ) (w w' : Fin (n + 1) → Bool) (j : Fin (n + 1)),
      j ≠ Fin.last n → (∀ i, i ≠ j → w i = w' i) →
        ‖(residual e p WQ WK).activations .soft (fun i => some (w i)) L (Fin.last n) -
          (residual e p WQ WK).activations .soft (fun i => some (w' i)) L (Fin.last n)‖ ≤
            C / (n + 1) := by
  obtain ⟨C, hC, h⟩ := (residual e p WQ WK).exists_norm_activations_soft_last_sub_le hp
    (by simp only [residual, Function.uncurry_def]; fun_prop)
    (fun l h => locallyLipschitz_scaledDotProduct (WQ l h) (WK l h))
    (ContDiff.locallyLipschitz (𝕂 := ℝ) (by
      simp only [residual, Function.uncurry_def]; fun_prop))
  exact ⟨C, hC, fun n w w' j hj hw => (h n w w' j hj hw).1⟩

/-! ### Bounded logits do not suffice -/

/-- The symbol `true` as `1` and any other symbol as `0`. -/
def bit : Option Bool → ℝ
  | some true => 1
  | _ => 0

/-- Every symbol is read as `0` or as `1`. -/
private theorem bit_eq_zero_or_one (a : Option Bool) : bit a = 0 ∨ bit a = 1 := by
  rcases a with _ | _ | _ <;> simp [bit]

open Classical in
/-- A two-layer transformer with activations in `ℝ²`. The first layer stores the mean of the
bits in the second coordinate. In the second layer the logit of a position is `1` when that mean
is at least `1/2` and the position holds a `1`, and `0` otherwise. -/
noncomputable def jump : HahnTransformer Bool 1 2 2 1 where
  embed a := fun _ => bit a
  pos _ := 0
  combine v _ := ![v 0, 0]
  score l _ y y' := if l = 1 ∧ 1 / 2 ≤ y 1 ∧ y' 0 = 1 then 1 else 0
  act y b := ![y 0, b 0 0]
  out _ := true

/-- After the first layer of `jump`, position `i` holds its own bit and the mean of all bits. -/
private theorem jump_one {n : ℕ} (x : Fin (n + 1) → Option Bool) (i : Fin (n + 1)) :
    jump.activations .soft x 1 i = ![bit (x i), (∑ j, bit (x j)) / (n + 1)] := by
  have h : ∀ j, softmax (fun _ : Fin (n + 1) => (0 : ℝ)) j = 1 / (n + 1) := fun j => by
    simp [softmax, Real.softmax]
  simp [HahnTransformer.activations, jump, HahnAttention.weights, h, div_eq_inv_mul, mul_sum]

/-- With `S` ones on a string of length `N`, the second coordinate after the second layer of `jump`
is `S e / (N + S (e - 1))` if `S / N ≥ 1/2`, and `S / N` otherwise. -/
private theorem jump_two {n : ℕ} (x : Fin (n + 1) → Option Bool) (i : Fin (n + 1)) :
    jump.activations .soft x 2 i 1 =
      if 1 / 2 ≤ (∑ j, bit (x j)) / (n + 1) then
        (∑ j, bit (x j)) * Real.exp 1 / (n + 1 + (∑ j, bit (x j)) * (Real.exp 1 - 1))
      else (∑ j, bit (x j)) / (n + 1) := by
  classical
  have h2 : jump.activations .soft x 2 i 1 = ∑ j, softmax (fun q =>
      if 1 / 2 ≤ (∑ j, bit (x j)) / (n + 1) then bit (x q) else 0) j * bit (x j) := by
    have hscore (q : Fin (n + 1)) : jump.score ⟨1, one_lt_two⟩ 0 (jump.activations .soft x 1 i)
        (jump.activations .soft x 1 q) =
          if 1 / 2 ≤ (∑ j, bit (x j)) / (n + 1) then bit (x q) else 0 := by
      rw [jump_one, jump_one]
      rcases bit_eq_zero_or_one (x q) with h | h <;> simp [jump, h]
    rw [HahnTransformer.activations]
    simp only [one_lt_two, ↓reduceDIte, HahnAttention.weights]
    change (∑ j, softmax (fun q => jump.score ⟨1, one_lt_two⟩ 0 (jump.activations .soft x 1 i)
      (jump.activations .soft x 1 q)) j • jump.activations .soft x 1 j) 0 = _
    simp only [hscore]
    simp only [Finset.sum_apply, jump_one, Pi.smul_apply, smul_eq_mul, cons_val_zero]
  rw [h2]
  split_ifs with hS
  · have hexp (a : Option Bool) : Real.exp (bit a) = 1 + bit a * (Real.exp 1 - 1) := by
      rcases bit_eq_zero_or_one a with h | h <;> simp [h]
    have hsum : ∑ q, Real.exp (bit (x q)) = n + 1 + (∑ j, bit (x j)) * (Real.exp 1 - 1) := by
      simp [hexp, sum_add_distrib, sum_mul]
    rw [← hsum, sum_mul, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rcases bit_eq_zero_or_one (x j) with h | h <;> simp [softmax, Real.softmax, h]
  · rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp [softmax, Real.softmax, div_eq_inv_mul]

/-- The logits of `jump` lie in `[-1, 1]` on all activations, its remaining maps satisfy the
hypotheses of the sensitivity bound, and still no constant `C` bounds the effect of one input
symbol on its last activation by `C / N` for all lengths `N`. -/
theorem jump_unbounded_sensitivity :
    IsBounded (Set.range jump.pos) ∧ Continuous (Function.uncurry jump.combine) ∧
      (∀ l h y y', |jump.score l h y y'| ≤ 1) ∧
      LocallyLipschitz (Function.uncurry jump.act) ∧
      ¬ ∃ C : ℝ, ∀ (n : ℕ) (w w' : Fin (n + 1) → Bool) (j : Fin (n + 1)),
        j ≠ Fin.last n → (∀ i, i ≠ j → w i = w' i) →
          ‖jump.activations .soft (fun i => some (w i)) 2 (Fin.last n) -
            jump.activations .soft (fun i => some (w' i)) 2 (Fin.last n)‖ ≤ C / (n + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.finite_range_const (c := (0 : Fin 1 → ℝ))).isBounded
  · simp only [jump, Function.uncurry_def]
    fun_prop
  · intro l h y y'
    simp only [jump]
    split_ifs <;> simp
  · refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
    simp only [jump, Function.uncurry_def]
    refine contDiff_pi.2 fun t => ?_
    fin_cases t <;> simp <;> fun_prop
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_nat_gt (3 * C)
  -- the strings `1^(c+1) 0^(c+1)` and `0 1^c 0^(c+1)`, of length `2(c+1)`
  have h := hC (2 * c + 1) (fun i => decide (i.val < c + 1))
    (fun i => decide (1 ≤ i.val ∧ i.val < c + 1)) 0 (by simp [Fin.ext_iff]) fun i hi => by
      have : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 fun h0 => hi (Fin.ext h0)
      simp [this]
  have hs : ∑ i : Fin (2 * c + 1 + 1), bit (some (decide (i.val < c + 1))) = c + 1 := by
    have hb (i : ℕ) : bit (some (decide (i < c + 1))) = if i < c + 1 then 1 else 0 := by
      by_cases hi : i < c + 1 <;> simp [bit, hi]
    rw [Fin.sum_univ_eq_sum_range fun i => bit (some (decide (i < c + 1)))]
    simp only [hb, sum_boole]
    rw [show (range (2 * c + 1 + 1)).filter (· < c + 1) = range (c + 1) by
      ext i; simp only [mem_filter, mem_range]; omega]
    simp
  have hs' : ∑ i : Fin (2 * c + 1 + 1), bit (some (decide (1 ≤ i.val ∧ i.val < c + 1))) = c := by
    have hb (i : ℕ) : bit (some (decide (1 ≤ i ∧ i < c + 1))) =
        if 1 ≤ i ∧ i < c + 1 then 1 else 0 := by
      by_cases hi : 1 ≤ i ∧ i < c + 1 <;> simp only [hi, decide_false] <;> simp [bit]
    rw [Fin.sum_univ_eq_sum_range fun i => bit (some (decide (1 ≤ i ∧ i < c + 1)))]
    simp only [hb, sum_boole]
    rw [show (range (2 * c + 1 + 1)).filter (fun i => 1 ≤ i ∧ i < c + 1) = Ico 1 (c + 1) by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega]
    simp
  replace h := (norm_le_pi_norm _ 1).trans h
  have hc0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have hN : ((2 * c + 1 : ℕ) : ℝ) + 1 = 2 * (c + 1) := by push_cast; ring
  rw [Pi.sub_apply, jump_two, jump_two, hs, hs', hN, ite_eq_left (by field_simp; rfl),
    ite_eq_right (by rw [not_le, div_lt_div_iff₀ (by positivity) two_pos]; linarith)] at h
  have he := Real.exp_one_gt_d9
  have h1 : ((c : ℝ) + 1) * Real.exp 1 / (2 * (c + 1) + (c + 1) * (Real.exp 1 - 1)) =
      Real.exp 1 / (Real.exp 1 + 1) := by
    rw [show 2 * ((c : ℝ) + 1) + (c + 1) * (Real.exp 1 - 1) = (c + 1) * (Real.exp 1 + 1) by ring]
    exact mul_div_mul_left _ _ (by positivity)
  have h2 : 2 / 3 ≤ Real.exp 1 / (Real.exp 1 + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h3 : (c : ℝ) / (2 * (c + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [h1] at h
  have h4 : 1 / 6 ≤ C / (2 * (c + 1)) := by
    linarith [(le_abs_self _).trans h]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h4
  linarith

end CSLibExtTest.MachineLearning.Attention.SoftAttentionSensitivityTests
