/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.GrowthFunction
public import CSLibExt.MachineLearning.PACLearning.SignNetworkGrowth
public import CSLibExt.MachineLearning.PACLearning.TraceCard
public import Cslib.MachineLearning.PACLearning.VCDimension

/-!
# VC dimension of sign-activation networks

The VC-dimension corollary of the network growth bound, after
Shalev-Shwartz and Ben-David, *Understanding Machine Learning:
From Theory to Algorithms*, Theorem 20.6: inverting
`2 ^ m ≤ (e * m) ^ E` bounds every shattered sample size by
`4 * E * log (2 * E) / log 2`, where `E = paramCount` counts the
weights and biases of the architecture. Hidden layers are assumed
to have at least one neuron, as in the source.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- Inversion of the exponential-polynomial bound: if
`2 ^ m ≤ (e * m) ^ E` with `1 ≤ E`, then
`m ≤ 4 * E * log (2 * E) / log 2`. -/
private theorem le_of_two_pow_le_exp_mul_pow (E m : ℕ) (hE : 1 ≤ E)
    (h : (2 : ℝ) ^ m ≤ (Real.exp 1 * (m : ℝ)) ^ E) :
    (m : ℝ) ≤ 4 * (E : ℝ) * Real.log (2 * (E : ℝ)) / Real.log 2 := by
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := zero_lt_one.trans_le hE1
  have hl : 1 ≤ 2 * Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ))]
  have ht : Real.log 2 ≤ Real.log (2 * E) := Real.log_le_log two_pos (by linarith)
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, zero_mul]
    have := (Real.log_pos one_lt_two).trans_le ht
    positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hle := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_mul (Real.exp_ne_zero 1) hm0.ne', Real.log_exp] at hle
  -- The tangent to log at 4E bounds E(1 + log m) by m/4 + E log(4E).
  have hbound : (m : ℝ) * Real.log 2 ≤ m / 4 + E * Real.log (4 * E) := by
    have htan := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / (4 * E) by positivity)
    rw [Real.log_div hm0.ne' (by positivity)] at htan
    have hcancel : (E : ℝ) * ((m : ℝ) / (4 * E)) = m / 4 := by field_simp
    linarith only [hle, hcancel, mul_le_mul_of_nonneg_left htan hE0.le]
  rw [show (4 : ℝ) * E = 2 * (2 * E) by ring, Real.log_mul two_ne_zero (by positivity)] at hbound
  linarith only [hbound, mul_le_mul_of_nonneg_left hl hm0.le, mul_le_mul_of_nonneg_left ht hE0.le]

/-- The VC bound at `E = 2`: `4 * 2 * log (2 * 2) / log 2 = 16`. -/
private theorem vcBound_two_eq :
    4 * (2 : ℝ) * Real.log (2 * 2) / Real.log 2 = 16 := by
  have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.log_mul two_ne_zero two_ne_zero]
  field_simp
  norm_num

/-- Below threshold: at `E = 2`, `m = 8` the hypothesis holds, so the
inversion gives `8 ≤ 16`. -/
example : (8 : ℝ) ≤ 16 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [vcBound_two_eq] using le_of_two_pow_le_exp_mul_pow 2 8 one_le_two (by push_cast; nlinarith)

/-- Above threshold: at `E = 2`, `m = 20` the conclusion fails, so the
hypothesis fails by contrapositive. -/
example : ¬ (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1 * (20 : ℝ)) ^ (2 : ℕ) := fun h => by
  have := le_of_two_pow_le_exp_mul_pow 2 20 one_le_two (by exact_mod_cast h)
  rw [Nat.cast_ofNat, Nat.cast_ofNat, vcBound_two_eq] at this
  norm_num at this

/-- Each layer's summand `(fanIn i + 1) * widthAt i`, for `i ≤ L`, is at most
the parameter count. -/
private theorem summand_le_paramCount (d : ℕ) (w : ℕ → ℕ) (L i : ℕ) (hi : i ≤ L) :
    (fanIn d w i + 1) * widthAt w L i ≤ paramCount d w L :=
  Finset.single_le_sum_of_canonicallyOrdered
    (f := fun j => (fanIn d w j + 1) * widthAt w L j) (Finset.mem_range_succ_iff.2 hi)

/-- The parameter count is positive: the output summand alone contributes
`fanIn + 1 ≥ 1`. -/
private theorem one_le_paramCount (d : ℕ) (w : ℕ → ℕ) (L : ℕ) :
    1 ≤ paramCount d w L := by
  have := summand_le_paramCount d w L L le_rfl
  simp only [widthAt, lt_irrefl, ↓reduceIte, mul_one] at this
  omega

/-- The parameter count is below the VC bound: `E ≤ 4 * E * log (2 * E) /
log 2` since `log 2 ≤ log (2 * E)`. -/
private theorem paramCount_le_vcBound (d : ℕ) (w : ℕ → ℕ) (L : ℕ) :
    (paramCount d w L : ℝ) ≤
      4 * (paramCount d w L : ℝ) *
        Real.log (2 * (paramCount d w L : ℝ)) / Real.log 2 := by
  have hE : (1 : ℝ) ≤ paramCount d w L := by exact_mod_cast one_le_paramCount d w L
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht : Real.log 2 ≤ Real.log (2 * paramCount d w L) := Real.log_le_log two_pos (by linarith)
  rw [le_div_iff₀ hl]
  nlinarith

/-- For a sign network with nonempty hidden layers and `E` weights and biases,
every finite input set shattered by the network class has size at most
`4 * E * log (2 * E) / log 2`. -/
private theorem card_le_bound_of_shatters (d : ℕ) (w : ℕ → ℕ) (L : ℕ)
    (hw : ∀ i, i < L → 0 < w i) (W : Finset (layerTy d w 0))
    (hW : SetShatters (networkClass d w L) ↑W) :
    (W.card : ℝ) ≤
      4 * (paramCount d w L : ℝ) *
        Real.log (2 * (paramCount d w L : ℝ)) / Real.log 2 := by
  by_cases hfan : ∀ i, i ≤ L → fanIn d w i + 1 ≤ W.card
  · have h := traceFamily_card_le_growthFunction (networkClass d w L) W
    rw [setShatters_iff_card_traceFamily.1 hW, ← growthFunctionVec_bool_eq] at h
    refine le_of_two_pow_le_exp_mul_pow _ _ (one_le_paramCount d w L)
      (le_trans ?_ (growthFunctionVec_networkClass_le_exp_pow d w L W.card hfan))
    exact_mod_cast h
  · push Not at hfan
    obtain ⟨i, hiL, hi⟩ := hfan
    have hwi : 0 < widthAt w L i := by
      unfold widthAt
      split_ifs with h
      exacts [hw i h, one_pos]
    refine le_trans (Nat.cast_le.2 ?_) (paramCount_le_vcBound d w L)
    exact hi.le.trans ((Nat.le_mul_of_pos_right _ hwi).trans (summand_le_paramCount d w L i hiL))

/-- A sign-activation network with nonempty hidden layers has
finite VC dimension. -/
theorem networkClass_hasFiniteVCDim (d : ℕ) (w : ℕ → ℕ) (L : ℕ)
    (hw : ∀ i, i < L → 0 < w i) :
    HasFiniteVCDim (networkClass d w L) :=
  hasFiniteVCDim_iff.2 ⟨_, fun W hW => Nat.le_floor (card_le_bound_of_shatters d w L hw W hW)⟩

/-- The VC dimension of a sign-activation network is
`O(E log E)` in its parameter count `E`. -/
theorem vcDim_networkClass_le (d : ℕ) (w : ℕ → ℕ) (L : ℕ)
    (hw : ∀ i, i < L → 0 < w i) :
    (vcDim (networkClass d w L) : ℝ) ≤
      4 * (paramCount d w L : ℝ) *
        Real.log (2 * (paramCount d w L : ℝ)) / Real.log 2 := by
  refine (Nat.cast_le.2 (csSup_le' ?_)).trans
    (Nat.floor_le ((Nat.cast_nonneg _).trans (paramCount_le_vcBound d w L)))
  rintro _ ⟨W, rfl, hW⟩
  exact Nat.le_floor (card_le_bound_of_shatters d w L hw W hW)

/-- Consistency at zero hidden layers: a single neuron is a
halfspace, of VC dimension `d + 1`. -/
theorem vcDim_networkClass_zero (d : ℕ) (w : ℕ → ℕ) :
    vcDim (networkClass d w 0) = d + 1 := by
  exact halfspaceClass_vcDim d

end Cslib.MachineLearning.PACLearning
