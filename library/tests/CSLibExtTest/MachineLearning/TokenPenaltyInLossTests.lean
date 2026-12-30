/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenPenaltyInLoss
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for a KL penalty in the loss of every token

* One token: the fixed point is the best law.
* `β = 0`: the reference is the fixed point.
* Two tokens with `N = 81` and `c = 1/4` (`N^{1/2} = 9`, `N^{1/4} = 3`): the fixed point is right
  after `A` with probability `1/2` and takes `A` with probability `3/4`, while the best law gives
  `A` the probability `27/68`; the two penalties prefer opposite first tokens.
-/

open MeasureTheory InformationTheory
open Real (log exp rpow_mul exp_zero)
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.TokenLevelKL
open Cslib.MachineLearning.TokenPenaltyInLoss

namespace CSLibExtTest.MachineLearning.TokenPenaltyInLoss

-- The law of a bit that is `true` with probability `p`.
private noncomputable def bern (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)

private theorem bern_toReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    (bern p h0 h1 b).toReal = if b then p else 1 - p := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-! ### One token -/

-- The uniform reference.
private noncomputable def unif : (t : ℕ) → (Fin t → Bool) → PMF Bool := fun _ _ ↦
  bern (1 / 2) (by norm_num) (by norm_num)

-- With one token the fixed point is the best law.
example : ∃ π : (t : ℕ) → (Fin t → Bool) → PMF Bool,
    IsLossFixedPoint unif π (fun o : Fin 1 → Bool ↦ if o 0 then 1 else 0) 1 ∧
    seqLaw π 1 = optimalPolicy (fun p : Unit × (Fin 1 → Bool) ↦ if p.2 0 then 1 else 0)
      (fun _ ↦ seqLaw unif 1) 1 () := by
  obtain ⟨π, hπ⟩ := (existsUnique_isLossFixedPoint unif
    (fun o : Fin 1 → Bool ↦ if o 0 then 1 else 0) 1).1
  exact ⟨π, hπ, (objective_eq_log_partitionFunction_sub_klDiv unif π _ one_pos).2.2.2 rfl hπ⟩

-- At the fixed point, the gradient with the penalty in the loss vanishes in the logits
-- `log π(v | h)`.
example (π : (t : ℕ) → (Fin t → Bool) → PMF Bool)
    (hπ : IsLossFixedPoint unif π (fun o : Fin 1 → Bool ↦ if o 0 then 1 else 0) 1)
    (h : Fin 0 → Bool) (v : Bool) :
    Cslib.MachineLearning.SoftmaxBandit.gradient 1
      (fun v ↦ prefixValue π (fun o : Fin 1 → Bool ↦ if o 0 then 1 else 0)
        (Fin.snoc (α := fun _ ↦ Bool) h v) + 1 * log (unif 0 h v).toReal)
      (fun v ↦ log (π 0 h v).toReal) v = 0 := by
  have hu : ∀ v, unif 0 h v ≠ 0 := fun v hv ↦ by
    have := bern_toReal (1 / 2) (by norm_num) (by norm_num) v
    simp only [unif] at hv
    rw [hv, ENNReal.toReal_zero] at this
    cases v <;> norm_num at this
  have hpos : ∀ v, 0 < (π 0 h v).toReal := fun v ↦ by
    refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    rw [hπ 0 one_pos h, Ne, optimalPolicy_eq_zero_iff]
    exact hu v
  have hsum : ∑ w, (π 0 h w).toReal = 1 :=
    MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one (π 0 h)
  have hsoft : ∀ w, (π 0 h w).toReal = Real.softmax (fun v ↦ log (π 0 h v).toReal) w := by
    intro w
    simp only [Real.softmax, Real.exp_log (hpos _), hsum, div_one]
  have H := (existsUnique_isLossFixedPoint unif
    (fun o : Fin 1 → Bool ↦ if o 0 then 1 else 0) 1).2.2 one_pos π 0 h _ hu hsoft
  exact H.2 (hπ 0 one_pos h) v

/-! ### `β = 0` -/

-- For `β = 0` the tilted law is the reference, so the reference is the fixed point, and every
-- fixed point agrees with it on the prefixes of the answers.
example {T : ℕ} (r : (Fin T → Bool) → ℝ) (π : (t : ℕ) → (Fin t → Bool) → PMF Bool)
    (hπ : IsLossFixedPoint unif π r 0) : ∀ t < T, ∀ h : Fin t → Bool, π t h = unif t h := by
  have hu : IsLossFixedPoint unif unif r 0 := by
    intro t _ h
    refine PMF.ext fun v ↦ ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      optimalPolicy_toReal, partitionFunction]
    simp only [div_zero, exp_zero, mul_one, Fintype.sum_bool, unif, bern_toReal]
    norm_num
  exact (existsUnique_isLossFixedPoint unif r 0).2.1 π unif hπ hu

/-! ### Two tokens -/

-- The reference: `A` and `B` with probability `1/2`, then right with probability `1/82` after
-- `A` and a fair bit after `B`.
private noncomputable def ref81 : (t : ℕ) → (Fin t → Bool) → PMF Bool := fun t h ↦
  if ht : t = 1 then
    (if h (Fin.cast ht.symm 0) then bern (1 / 82) (by norm_num) (by norm_num)
      else bern (1 / 2) (by norm_num) (by norm_num))
  else bern (1 / 2) (by norm_num) (by norm_num)

private theorem ref81_zero (h : Fin 0 → Bool) (v : Bool) : (ref81 0 h v).toReal = 1 / 2 := by
  simp only [ref81, zero_ne_one, ↓reduceDIte, bern_toReal]
  cases v <;> norm_num

private theorem ref81_one (h : Fin 1 → Bool) (hh : h 0 = true) :
    (ref81 1 h true).toReal = 1 / (81 + 1) ∧ (ref81 1 h false).toReal = 81 / (81 + 1) := by
  simp only [ref81, ↓reduceDIte, Fin.cast_eq_self, hh, ↓reduceIte, bern_toReal]
  norm_num

private theorem sqrt81 : (81 : ℝ) ^ (1 / 2 : ℝ) = 9 := by
  rw [show (81 : ℝ) = 9 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
  norm_num

private theorem root81 : (81 : ℝ) ^ (1 / 4 : ℝ) = 3 := by
  rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
  norm_num

-- The fixed point is right after `A` with probability `1/2`, takes `A` with probability `3/4`,
-- the best law gives `A` the probability `27/68`, and the two prefer opposite first tokens.
example (π : (t : ℕ) → (Fin t → Bool) → PMF Bool)
    (hπ : IsLossFixedPoint ref81 π
      (fun o : Fin 2 → Bool ↦ if o 0 then (if o 1 then 1 else 0) else 1 / 4) (1 / log 81)) :
    let πstar := optimalPolicy (fun p : Unit × (Fin 2 → Bool) ↦
      if p.2 0 then (if p.2 1 then 1 else 0) else (1 / 4 : ℝ)) (fun _ ↦ seqLaw ref81 2)
        (1 / log 81) ()
    (π 1 (fun _ ↦ true) true).toReal = 1 / 2 ∧
    (π 0 (fun i ↦ Fin.elim0 i) true).toReal = 3 / 4 ∧
    ∑ o with o 0 = true, (πstar o).toReal = 27 / 68 ∧
    ∑ o with o 0 = true, (πstar o).toReal < 1 / 2 ∧
    1 / 2 < ∑ o with o 0 = true, (seqLaw π 2 o).toReal := by
  intro πstar
  have h := lossFixedPoint_example (N := 81) (c := 1 / 4) (by norm_num) ref81 ref81_zero
    ref81_one π hπ
  obtain ⟨hA, -, hroot, hodds, hstar, hfix, -⟩ := h
  have hroot' := hroot (fun i ↦ Fin.elim0 i)
  rw [sqrt81, root81] at hroot'
  rw [root81] at hodds hstar
  have hstar' : ∑ o with o 0 = true, (πstar o).toReal = 27 / 68 := by
    change (∑ o with o 0 = true, (πstar o).toReal) * 3 =
      2 * 81 / (81 + 1) * (1 - ∑ o with o 0 = true, (πstar o).toReal) at hodds
    generalize ∑ o with o 0 = true, (πstar o).toReal = x at hodds ⊢
    linarith
  refine ⟨(hA _ rfl).1, by rw [hroot']; norm_num, hstar', ?_, ?_⟩
  · rw [hstar']
    norm_num
  · exact hfix.2 (by norm_num)

end CSLibExtTest.MachineLearning.TokenPenaltyInLoss
