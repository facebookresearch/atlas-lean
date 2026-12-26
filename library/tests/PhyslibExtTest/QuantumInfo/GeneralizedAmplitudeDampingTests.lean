/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping

/-!
# Tests for generalized amplitude damping

Endpoint and basis-index checks for the channel and a one-message code.
-/

namespace PhyslibExtTest.QuantumInfo.GeneralizedAmplitudeDamping

open PhyslibExt.QuantumInfo.GeneralizedAmplitudeDamping
open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

/-- Parameters with no damping and zero excitation. -/
private def noDamping : Parameters := ⟨0, 0, by simp, by simp⟩

/-- Parameters for complete downward damping. -/
private def down : Parameters := ⟨1, 0, by simp, by simp⟩

/-- Parameters for complete upward damping. -/
private def up : Parameters := ⟨1, 1, by simp, by simp⟩

example : noDamping.kraus 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Parameters.kraus, noDamping, Matrix.one_apply]

example : down.kraus 1 = Matrix.single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Parameters.kraus, down, Matrix.single_apply]

example : up.kraus 3 = Matrix.single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Parameters.kraus, up, Matrix.single_apply]

-- Distinct jumps at the two sites probe the indexing and the input/output orientation.
example (p : Parameters) :
    p.tensorKraus ![1, 3] (![0, 1] : Basis 2) ![1, 0] =
      (Real.sqrt (p.γ * (1 - p.ν)) * Real.sqrt (p.γ * p.ν) : ℂ) := by
  norm_num [Parameters.tensorKraus, Parameters.kraus, Fin.prod_univ_two]

-- The empty tensor acts on the one-dimensional matrix algebra as the identity.
example (p : Parameters) (A : Matrix (Basis 0) (Basis 0) ℂ) : (p.channel 0).map A = A := by
  rw [p.channel_map]
  have h (r : Fin 0 → Fin 4) : p.tensorKraus r = (1 : Matrix (Basis 0) (Basis 0) ℂ) := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst j
    simp [Parameters.tensorKraus]
  simp [h]

/-- The decoder always returns the unique message, and its sole effect is the identity. -/
private def oneMessage (n : ℕ) : Code n where
  messages := 1
  messages_pos := Nat.one_pos
  encoding := fun _ ↦ MState.uniform
  decoding :=
    { mats := fun _ ↦ 1
      nonneg := fun _ ↦ zero_le_one
      normalized := by simp }

private lemma oneMessage_error (p : Parameters) (n : ℕ) : p.averageError (oneMessage n) = 0 := by
  let dist : ProbDistribution (Fin 1) :=
    (oneMessage n).decoding.measure (p.channel n (MState.uniform : MState (Basis n)))
  have h := dist.normalized
  rw [Fin.sum_univ_one] at h
  change 1 - (∑ a : Fin 1, (dist a : ℝ)) / ((1 : ℕ) : ℝ) = 0
  rw [Fin.sum_univ_one, h]
  norm_num

-- With two identical input states, any collective decoder has uniform-message error one half.
example (p : Parameters) (n : ℕ) (ρ : MState (Basis n)) (D : POVM (Fin 2) (Basis n)) :
    p.averageError (⟨2, by decide, fun _ ↦ ρ, D⟩ : Code n) = 1 / 2 := by
  change 1 - (∑ a : Fin 2, (D.measure (p.channel n ρ) a : ℝ)) / ((2 : ℕ) : ℝ) = 1 / 2
  rw [(D.measure (p.channel n ρ)).normalized]
  norm_num

-- Output signals are mapped individually, including the signal of weight zero.
example (p : Parameters) (n : ℕ) (ρ₀ ρ₁ : MState (Basis n)) :
    let e : MEnsemble (Basis n) (Fin 2) := ⟨![ρ₀, ρ₁], ProbDistribution.constant 0⟩
    let out := p.outputEnsemble e
    (out.distr 0 : ℝ) = 1 ∧ (out.distr 1 : ℝ) = 0 ∧
      out.states 0 = p.channel n ρ₀ ∧ out.states 1 = p.channel n ρ₁ := by
  simp [Parameters.outputEnsemble, MEnsemble.states]

-- The output of a one-point ensemble is its own mean, so the entropy difference is zero.
example (p : Parameters) (n : ℕ) (ρ : MState (Basis n)) :
    p.ensembleValue (⟨fun _ ↦ ρ, ProbDistribution.constant 0⟩ :
      MEnsemble (Basis n) (Fin 1)) = 0 := by
  let e : MEnsemble (Basis n) (Fin 1) := ⟨fun _ ↦ ρ, ProbDistribution.constant 0⟩
  have h : Ensemble.mix (p.outputEnsemble e) = p.channel n ρ := by
    apply MState.ext_m
    rw [Ensemble.mix_of, Fin.sum_univ_one]
    simp [Parameters.outputEnsemble, e]
  change p.ensembleValue e = 0
  rw [Parameters.ensembleValue]
  dsimp only
  rw [h, Fin.sum_univ_one]
  simp [e, Parameters.outputEnsemble, MEnsemble.states]

-- All output states on the empty block have zero entropy, and the supremum is nonempty.
example (p : Parameters) : p.holevo 0 = 0 := by
  let : Unique (Basis 0) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 ↦ Fin 2)
  let e : MEnsemble (Basis 0) (Fin 1) := ⟨fun _ ↦ MState.uniform, ProbDistribution.constant 0⟩
  have h (m : ℕ) (s : MEnsemble (Basis 0) (Fin m)) : p.ensembleValue s = 0 := by
    simp [Parameters.ensembleValue]
  have hRange : (Set.range fun s : Σ m : ℕ, MEnsemble (Basis 0) (Fin m) ↦
      p.ensembleValue s.2) = {0} := by
    ext x
    constructor
    · rintro ⟨⟨m, s⟩, rfl⟩
      exact Set.mem_singleton_iff.mpr (h m s)
    · intro hx
      exact ⟨⟨1, e⟩, (h 1 e).trans (Set.mem_singleton_iff.mp hx).symm⟩
  rw [Parameters.holevo, hRange, csSup_singleton]

/-- Label the four two-qubit basis words by four classical messages. -/
private def word : Fin 4 ≃ Basis 2 :=
  (Fintype.equivFinOfCardEq (by simp [Basis])).symm

/-- Encode each of four messages as a different basis state and measure in that basis. -/
private def basisCode : Code 2 where
  messages := 4
  messages_pos := by decide
  encoding a := MState.ofClassical (ProbDistribution.constant (word a))
  decoding := {
    mats a := HermitianMat.diagonal ℂ (fun i ↦ if word a = i then 1 else 0)
    nonneg a := HermitianMat.diagonal_nonneg.mpr fun i ↦ by split <;> norm_num
    normalized := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.sum_apply, HermitianMat.diagonal_mat, ← word.eq_symm_apply]
      · simp [Matrix.sum_apply, HermitianMat.diagonal_mat, hij] }

example : basisCode.rate = 1 := by
  change Real.log 4 / Real.log 2 / (2 : ℝ) = 1
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  norm_num

-- A zero-rate witness uses one message at every block length, not only at an isolated length.
private lemma achievable_zero (p : Parameters) : p.Achievable 0 := by
  refine ⟨oneMessage, ?_, ?_⟩
  · have h (n : ℕ) : p.averageError (oneMessage n) = 0 := oneMessage_error p n
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  · intro ε hε
    exact Eventually.of_forall fun n ↦ by
      simpa [Code.rate, oneMessage] using hε.le

example (p : Parameters) : p.Achievable 0 := achievable_zero p

-- A collective decoder's total correct-decision probability (before averaging) is at most
-- the block dimension: each Born probability is at most the trace of its effect.
private lemma successSum_le_dimension (p : Parameters) {n : ℕ} (c : Code n) :
    (∑ a, (c.decoding.measure (p.channel n (c.encoding a)) a : ℝ)) ≤ (2 : ℝ) ^ n := by
  calc
    _ ≤ ∑ a, (c.decoding.mats a).trace := by
      apply Finset.sum_le_sum
      intro a _
      let ρ := p.channel n (c.encoding a)
      change ⟪c.decoding.mats a, ρ.M⟫ ≤ _
      simpa only [ρ.tr, mul_one] using
        HermitianMat.inner_le_mul_trace (c.decoding.nonneg a) ρ.nonneg
    _ = _ := by
      rw [← HermitianMat.trace_sum, c.decoding.normalized, HermitianMat.trace_one]
      simp [Basis]

-- Eventually the error is below one half. The success-sum bound then gives
-- M ≤ 2^(n+1), hence a uniform rate bound of 2 for n ≥ 1.
private lemma achievable_le_two (p : Parameters) {R : ℝ} (hR : p.Achievable R) : R ≤ 2 := by
  obtain ⟨c, hError, hRate⟩ := hR
  have hSmall := (tendsto_order.mp hError).2 (1 / 2) (by norm_num)
  by_contra! h
  have hε : 0 < (R - 2) / 2 := by linarith
  have hEvents : ∀ᶠ n in atTop,
      p.averageError (c n) < 1 / 2 ∧ 1 ≤ n ∧ R - (R - 2) / 2 ≤ (c n).rate :=
    hSmall.and ((eventually_ge_atTop 1).and (hRate _ hε))
  obtain ⟨n, he, hn, hr⟩ := hEvents.exists
  have hM : 0 < ((c n).messages : ℝ) := by exact_mod_cast (c n).messages_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hComb : ((c n).messages : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    rw [Parameters.averageError] at he
    have havg : (1 / 2 : ℝ) <
        (∑ a, ((c n).decoding.measure (p.channel n ((c n).encoding a)) a : ℝ)) /
          ((c n).messages : ℝ) := by linarith only [he]
    have hs := (lt_div_iff₀ hM).mp havg
    rw [pow_succ]
    linarith only [hs, successSum_le_dimension p (c n)]
  have hLog := Real.log_le_log hM hComb
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hLog
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hUpper : (c n).rate ≤ 2 := by
    unfold Code.rate
    calc
      _ ≤ ((n : ℝ) + 1) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ h₂).mpr hLog
      _ ≤ 2 := (div_le_iff₀ (by linarith : 0 < (n : ℝ))).mpr (by linarith)
  linarith

-- The real supremum lies between the feasible zero rate and the proved rate bound.
example (p : Parameters) : 0 ≤ p.capacity ∧ p.capacity ≤ 2 := by
  have h : (0 : ℝ) ∈ {R | p.Achievable R} := achievable_zero p
  exact ⟨le_csSup ⟨2, fun _ hx ↦ achievable_le_two p hx⟩ h,
    csSup_le ⟨0, h⟩ fun _ hx ↦ achievable_le_two p hx⟩

end

end PhyslibExtTest.QuantumInfo.GeneralizedAmplitudeDamping
