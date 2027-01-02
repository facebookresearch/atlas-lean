/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BroadcastChannel
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Two-receiver broadcast channel tests -/

namespace InformationTheory

open Filter Topology
open MathlibExt.InformationTheory.RandomCodingBound
open scoped BigOperators

-- The input alphabet and both output alphabets must be finite.
#check_failure broadcastCapacityRegion (fun _ : ℕ => PMF.pure ((), ()))
#check_failure broadcastCapacityRegion (fun _ : Unit => PMF.pure ((0 : ℕ), ()))
#check_failure broadcastCapacityRegion (fun _ : Unit => PMF.pure ((), (0 : ℕ)))

-- A code needs a positive block length.
example (c : BroadcastCode Unit Unit Unit 0 1 1) : False :=
  (Nat.lt_irrefl 0) c.blocklength_pos

/-- The noiseless channel whose input is a pair of bits and whose receivers see one bit each. -/
private noncomputable def noiseless : Fin 2 × Fin 2 → PMF (Fin 2 × Fin 2) := PMF.pure

/-- At block length `n`, message `m` of receiver `j` (at most `2 ^ n` of them) is sent as the
binary digits of `m` on the `j`-th input bit, and decoder `j` reads its digits back, returning
the error symbol on a number that is not a message. -/
private def binaryCode (n M₁ M₂ : ℕ) (hn : 0 < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h₁ : M₁ ≤ 2 ^ n) (h₂ : M₂ ≤ 2 ^ n) :
    BroadcastCode (Fin 2 × Fin 2) (Fin 2) (Fin 2) n M₁ M₂ where
  blocklength_pos := hn
  messages₁_pos := hM₁
  messages₂_pos := hM₂
  encode m i := (finFunctionFinEquiv.symm (Fin.castLE h₁ m.1) i,
    finFunctionFinEquiv.symm (Fin.castLE h₂ m.2) i)
  decode₁ y := if h : (finFunctionFinEquiv y : ℕ) < M₁ then some ⟨_, h⟩ else none
  decode₂ y := if h : (finFunctionFinEquiv y : ℕ) < M₂ then some ⟨_, h⟩ else none

-- On the noiseless channel only the sent word has positive probability, and both decoders read
-- their messages from it, so the binary codes never err.
private theorem binaryCode_averageError (n M₁ M₂ : ℕ) (hn : 0 < n) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (h₁ : M₁ ≤ 2 ^ n) (h₂ : M₂ ≤ 2 ^ n) :
    (binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).averageError noiseless = 0 := by
  rw [BroadcastCode.averageError_eq]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun m _ =>
    Finset.sum_eq_zero fun y _ => ?_))
  by_cases hy : y = (binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).encode m
  · subst hy
    have e₁ : (binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).decode₁
        (fun i => ((binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).encode m i).1) = some m.1 := by
      show (if h : ((finFunctionFinEquiv (finFunctionFinEquiv.symm (Fin.castLE h₁ m.1)) : ℕ)) < M₁
        then some ⟨_, h⟩ else none) = some m.1
      rw [Equiv.apply_symm_apply]
      simp
    have e₂ : (binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).decode₂
        (fun i => ((binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).encode m i).2) = some m.2 := by
      show (if h : ((finFunctionFinEquiv (finFunctionFinEquiv.symm (Fin.castLE h₂ m.2)) : ℕ)) < M₂
        then some ⟨_, h⟩ else none) = some m.2
      rw [Equiv.apply_symm_apply]
      simp
    simp [e₁, e₂]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hzero : blockTransition noiseless ((binaryCode n M₁ M₂ hn hM₁ hM₂ h₁ h₂).encode m) y =
        0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [noiseless, PMF.pure_apply, hi]
    split_ifs <;> simp [hzero]

-- Every pair of rates in `[0, 1] × [0, 1]` is achievable on the noiseless channel.
private theorem mem_achievable_of_le_one {R : ℝ × ℝ} (h₁ : 0 ≤ R.1) (h₂ : 0 ≤ R.2)
    (h₁' : R.1 ≤ 1) (h₂' : R.2 ≤ 1) : R ∈ broadcastAchievableRates noiseless := by
  have hle (n : ℕ) {r : ℝ} (hr : r ≤ 1) : 2 ^ ⌈((n + 1 : ℕ) : ℝ) * r⌉₊ ≤ 2 ^ (n + 1) := by
    refine Nat.pow_le_pow_right (by norm_num) (Nat.ceil_le.mpr ?_)
    calc ((n + 1 : ℕ) : ℝ) * r ≤ ((n + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      _ = ((n + 1 : ℕ) : ℝ) := mul_one _
  refine mem_broadcastAchievableRates_iff.mpr ⟨h₁, h₂, fun n =>
    binaryCode (n + 1) _ _ n.succ_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _) (hle n h₁')
      (hle n h₂'), ?_⟩
  simp only [binaryCode_averageError]
  exact tendsto_const_nhds

example : ((1 : ℝ), (1 : ℝ)) ∈ broadcastAchievableRates noiseless :=
  mem_achievable_of_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The achievable pair `(1/2, 0)` lies in the capacity region.
example : ((1 / 2 : ℝ), (0 : ℝ)) ∈ broadcastCapacityRegion noiseless := by
  rw [broadcastCapacityRegion_eq]
  exact subset_closure
    (mem_achievable_of_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- A code of block length one in which decoder 1 reads its message from the one output letter and
decoder 2 always returns the error symbol `none`. -/
private def blindCode : BroadcastCode (Fin 2 × Fin 2) (Fin 2) (Fin 2) 1 2 2 where
  blocklength_pos := by decide
  messages₁_pos := by decide
  messages₂_pos := by decide
  encode m _ := (m.1, m.2)
  decode₁ y := some (y 0)
  decode₂ _ := none

-- On the noiseless channel `blindCode` has average error `1`: every message pair counts as
-- decoded wrongly because decoder 2 errs, and the sum is divided by the four message pairs.
example : blindCode.averageError noiseless = 1 := by
  have hblock (x : Fin 1 → Fin 2 × Fin 2) :
      ∑ y : Fin 1 → Fin 2 × Fin 2, blockTransition noiseless x y = 1 := by
    simp only [blockTransition]
    rw [← Fintype.prod_sum (fun (i : Fin 1) (z : Fin 2 × Fin 2) => ((noiseless (x i)) z).toReal)]
    simp only [MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one,
      Finset.prod_const_one]
  rw [BroadcastCode.averageError_eq]
  simp [blindCode, hblock]
  norm_num

-- The pair `(-1, 0)` is not achievable: its first rate is negative.
example : ((-1 : ℝ), (0 : ℝ)) ∉ broadcastAchievableRates noiseless :=
  fun h => absurd (mem_broadcastAchievableRates_iff.mp h).1 (by norm_num)

end InformationTheory
