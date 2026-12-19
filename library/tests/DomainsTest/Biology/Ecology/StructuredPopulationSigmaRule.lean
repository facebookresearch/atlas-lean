/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.StructuredPopulationSigmaRule
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tests for the sigma rule for strategy selection under weak selection

* The Moran process with mutation in a well-mixed population of two individuals. The state is the
  number `i ∈ {0, 1, 2}` of `A`-players, the frequency of `A` is `i / 2`, and relabelling maps
  `i` to `2 - i`. A player is chosen to reproduce with probability proportional to its fitness
  `1 + w · payoff`; its offspring keeps its strategy with probability `1 - μ/2` and takes the
  other one otherwise, and replaces the other player. Only the payoffs `S` and `T` of the mixed
  state matter. The stationary distribution is explicit, the average frequency of `A` is
  `μ/4 + (1 - μ/2) (1 + wS) / (2 + wS + wT)`, and its derivative at `w = 0` is
  `(1 - μ/2) (S - T) / 4`. `exists_sigma_rule` applies, with `k = 0` and `k' = (1 - μ/2) / 4`, so
  `σ = 0`: `A` is favoured if and only if `S > T`.
* The neutral process, which ignores the payoffs, satisfies every hypothesis of
  `exists_sigma_rule`; the derivative of the average frequency of `A` is `0` in every game, so no
  structure coefficient `σ ∈ ℝ ∪ {∞}` exists.
-/

open Matrix Filter Topology Domains.Biology.Ecology.StructuredPopulationSigmaRule

namespace DomainsTest.Biology.Ecology.StructuredPopulationSigmaRule

/-- The frequency `i / 2` of `A` when `i` of the two players play `A`. -/
noncomputable def freqA (i : Fin 3) : ℝ := (i : ℝ) / 2

/-- The Moran chain with mutation probability `μ` at the scaled payoffs `v = (wR, wS, wT, wP)`. -/
noncomputable def moranChain (μ : ℝ) (v : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - μ / 2, μ / 2, 0;
    (1 - μ / 2) * ((1 + v 2) / (2 + v 1 + v 2)), μ / 2,
      (1 - μ / 2) * ((1 + v 1) / (2 + v 1 + v 2));
    0, μ / 2, 1 - μ / 2]

/-- The stationary distribution of the Moran chain. -/
noncomputable def moranStat (μ : ℝ) (v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![(1 - μ / 2) * ((1 + v 2) / (2 + v 1 + v 2)), μ / 2,
    (1 - μ / 2) * ((1 + v 1) / (2 + v 1 + v 2))]

theorem freqA_rev (i : Fin 3) : freqA (Fin.revPerm i) = 1 - freqA i := by
  fin_cases i <;> norm_num [freqA, Fin.rev]

theorem moranChain_mem {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) {v : Fin 4 → ℝ} (h1 : 0 < 1 + v 1)
    (h2 : 0 < 1 + v 2) : moranChain μ v ∈ rowStochastic ℝ (Fin 3) := by
  have hD : 0 < 2 + v 1 + v 2 := by linarith
  have hμ : 0 ≤ 1 - μ / 2 := by linarith
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [moranChain] <;> first
      | linarith
      | exact mul_nonneg hμ (div_nonneg h2.le hD.le)
      | exact mul_nonneg hμ (div_nonneg h1.le hD.le)
  · fin_cases i <;> simp [moranChain, Fin.sum_univ_three]
    field_simp
    ring

theorem eventually_moranChain_mem {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) :
    ∀ᶠ v in 𝓝 (0 : Fin 4 → ℝ), moranChain μ v ∈ rowStochastic ℝ (Fin 3) := by
  have hc : ∀ m : Fin 4, ∀ᶠ v in 𝓝 (0 : Fin 4 → ℝ), 0 < 1 + v m := fun m =>
    ((continuous_const.add (continuous_apply m)).tendsto 0).eventually
      (lt_mem_nhds (by simp))
  filter_upwards [hc 1, hc 2] with v h1 h2
  exact moranChain_mem hμ0 hμ2 h1 h2

theorem moranChain_differentiableAt (μ : ℝ) (i j : Fin 3) :
    DifferentiableAt ℝ (fun v => moranChain μ v i j) 0 := by
  fin_cases i <;> fin_cases j <;> simp only [moranChain, of_apply, cons_val', empty_val',
    cons_val_fin_one, cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail,
    Function.comp_apply, Fin.mk_one, Fin.reduceFinMk, Fin.succ_zero_eq_one]
  all_goals first
    | exact differentiableAt_const _
    | (simp only [div_eq_mul_inv]
       fun_prop (disch := norm_num))

theorem moranChain_symm (μ R S T P : ℝ) (i j : Fin 3) :
    moranChain μ ![P, T, S, R] (Fin.revPerm i) (Fin.revPerm j) =
      moranChain μ ![R, S, T, P] i j := by
  fin_cases i <;> fin_cases j <;> simp [moranChain, Fin.rev, -mul_eq_mul_left_iff] <;> ring_nf

theorem moranStat_spec {μ : ℝ} {v : Fin 4 → ℝ} (hD : 2 + v 1 + v 2 ≠ 0) :
    ∑ i, moranStat μ v i = 1 ∧ moranStat μ v ᵥ* moranChain μ v = moranStat μ v := by
  refine ⟨?_, ?_⟩
  · simp [moranStat, Fin.sum_univ_three]
    field_simp
    ring
  · funext j
    fin_cases j <;> simp [moranStat, moranChain, vecMul, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring

theorem moranStat_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) {v : Fin 4 → ℝ} (h1 : 0 < 1 + v 1)
    (h2 : 0 < 1 + v 2) (i : Fin 3) : 0 ≤ moranStat μ v i := by
  have hD : 0 < 2 + v 1 + v 2 := by linarith
  have hμ : 0 ≤ 1 - μ / 2 := by linarith
  fin_cases i <;> simp [moranStat]
  · exact mul_nonneg hμ (div_nonneg h2.le hD.le)
  · linarith
  · exact mul_nonneg hμ (div_nonneg h1.le hD.le)

/-- For `μ ≠ 0` the Moran chain has no other stationary vector of total mass `1`. -/
theorem eq_moranStat {μ : ℝ} (hμ : μ ≠ 0) {v : Fin 4 → ℝ} {κ : Fin 3 → ℝ} (h1 : ∑ i, κ i = 1)
    (hP : κ ᵥ* moranChain μ v = κ) : κ = moranStat μ v := by
  have e0 := congrFun hP 0
  have e1 := congrFun hP 1
  have e2 := congrFun hP 2
  simp [moranChain, vecMul, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  simp [Fin.sum_univ_three] at h1
  have hk1 : κ 1 = μ / 2 := by linear_combination (-1 : ℝ) * e1 + μ / 2 * h1
  have hμ2 : μ / 2 ≠ 0 := by positivity
  funext i
  fin_cases i <;> simp [moranStat]
  · apply mul_left_cancel₀ hμ2
    rw [hk1] at e0
    linear_combination (-1 : ℝ) * e0
  · exact hk1
  · apply mul_left_cancel₀ hμ2
    rw [hk1] at e2
    linear_combination (-1 : ℝ) * e2

/-- Near `w = 0`, every family of stationary distributions of the Moran chain is `moranStat`. -/
theorem eventually_eq_moranStat {μ : ℝ} (hμ : μ ≠ 0) (R S T P : ℝ) {κ : ℝ → Fin 3 → ℝ}
    (hκ : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
      κ w ᵥ* moranChain μ ![w * R, w * S, w * T, w * P] = κ w) :
    ∀ᶠ w in 𝓝 0, κ w = moranStat μ ![w * R, w * S, w * T, w * P] := by
  filter_upwards [hκ] with w ⟨_, h1, hP⟩
  exact eq_moranStat hμ h1 hP

theorem moranStat_freqA (μ : ℝ) (v : Fin 4 → ℝ) :
    moranStat μ v ⬝ᵥ freqA = μ / 4 + (1 - μ / 2) * ((1 + v 1) / (2 + v 1 + v 2)) := by
  simp [moranStat, freqA, dotProduct, Fin.sum_univ_three]
  ring

/-- The derivative of the average frequency of `A` in the Moran process at `w = 0`. -/
theorem moran_hasDerivAt {μ : ℝ} (hμ : μ ≠ 0) (R S T P : ℝ) {κ : ℝ → Fin 3 → ℝ}
    (hκ : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
      κ w ᵥ* moranChain μ ![w * R, w * S, w * T, w * P] = κ w) :
    HasDerivAt (fun w => κ w ⬝ᵥ freqA) ((1 - μ / 2) * (S - T) / 4) 0 := by
  have hq : HasDerivAt (fun w : ℝ => (1 + w * S) / (2 + w * S + w * T)) ((S - T) / 4) 0 := by
    have hn : HasDerivAt (fun w : ℝ => 1 + w * S) S 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const S).const_add 1
    have hd : HasDerivAt (fun w : ℝ => 2 + w * S + w * T) (S + T) 0 := by
      simpa [add_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const S).add
        ((hasDerivAt_id (0 : ℝ)).mul_const T)).const_add 2
    convert hn.div hd (by norm_num) using 1
    norm_num
    ring
  have hf : HasDerivAt (fun w : ℝ => μ / 4 + (1 - μ / 2) * ((1 + w * S) / (2 + w * S + w * T)))
      ((1 - μ / 2) * (S - T) / 4) 0 := by
    convert (hq.const_mul (1 - μ / 2)).const_add (μ / 4) using 1
    ring
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eq_moranStat hμ R S T P hκ] with w hw
  rw [hw, moranStat_freqA]
  simp

/-- The neutral Moran chain has exactly one stationary distribution. -/
theorem moranChain_existsUnique {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) :
    ∃! κ₀ : Fin 3 → ℝ, (∀ i, 0 ≤ κ₀ i) ∧ ∑ i, κ₀ i = 1 ∧ κ₀ ᵥ* moranChain μ 0 = κ₀ := by
  have hD : (2 : ℝ) + (0 : Fin 4 → ℝ) 1 + (0 : Fin 4 → ℝ) 2 ≠ 0 := by norm_num
  refine ⟨moranStat μ 0, ⟨moranStat_nonneg hμ0.le hμ2 (by simp) (by simp), moranStat_spec hD⟩,
    fun κ ⟨_, h1, hP⟩ => eq_moranStat hμ0.ne' h1 hP⟩

/-- Hypothesis (iii) for the Moran process: the derivative in the game `S = 1`,
`R = T = P = 0` is `(1 - μ/2) / 4 ≥ 0`. -/
theorem moran_iii {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) (κ : ℝ → Fin 3 → ℝ)
    (hκ : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧ κ w ᵥ* moranChain μ ![0, w, 0, 0] = κ w)
    (D : ℝ) (hD : HasDerivAt (fun w => κ w ⬝ᵥ freqA) D 0) : 0 ≤ D := by
  have hκ' : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
      κ w ᵥ* moranChain μ ![w * 0, w * 1, w * 0, w * 0] = κ w := by
    filter_upwards [hκ] with w hw
    simpa using hw
  have := hD.unique (moran_hasDerivAt hμ0.ne' 0 1 0 0 hκ')
  rw [this]
  have : 0 ≤ 1 - μ / 2 := by linarith
  positivity

/-- The family `moranStat` of stationary distributions of the game `(R, S, T, P)`. -/
theorem moranStat_family {μ : ℝ} (hμ0 : 0 < μ) (hμ2 : μ ≤ 2) (R S T P : ℝ) :
    ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ moranStat μ ![w * R, w * S, w * T, w * P] i) ∧
      ∑ i, moranStat μ ![w * R, w * S, w * T, w * P] i = 1 ∧
      moranStat μ ![w * R, w * S, w * T, w * P] ᵥ* moranChain μ ![w * R, w * S, w * T, w * P] =
        moranStat μ ![w * R, w * S, w * T, w * P] := by
  have hc : ∀ c : ℝ, ∀ᶠ w in 𝓝 (0 : ℝ), 0 < 1 + w * c := fun c =>
    ((by fun_prop : Continuous fun w : ℝ => 1 + w * c).tendsto 0).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [hc S, hc T] with w hS hT
  have h1 : 0 < 1 + (![w * R, w * S, w * T, w * P] : Fin 4 → ℝ) 1 := by simpa using hS
  have h2 : 0 < 1 + (![w * R, w * S, w * T, w * P] : Fin 4 → ℝ) 2 := by simpa using hT
  exact ⟨moranStat_nonneg hμ0.le hμ2 h1 h2, moranStat_spec (by linarith)⟩

/-- **The Moran process with two players has `σ = 0`.** `exists_sigma_rule` applies, and its
coefficients are `k = 0` and `k' = (1 - μ/2) / 4`. -/
theorem moran_sigma_rule {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ k k' : ℝ, k = 0 ∧ k' = (1 - μ / 2) / 4 ∧
      (∃ σ : ℝ, σ = 0 ∧ ∀ R S T P : ℝ, (0 < k * (R - P) + k' * (S - T) ↔
        T + σ * P < σ * R + S)) ∧
      ∀ (R S T P : ℝ) (κ : ℝ → Fin 3 → ℝ), (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧
          ∑ i, κ w i = 1 ∧ κ w ᵥ* moranChain μ ![w * R, w * S, w * T, w * P] = κ w) →
        HasDerivAt (fun w => κ w ⬝ᵥ freqA) (k * (R - P) + k' * (S - T)) 0 := by
  have hμ2 : μ ≤ 2 := by linarith
  obtain ⟨k, k', -, hfam, -⟩ := exists_sigma_rule freqA Fin.revPerm freqA_rev (moranChain μ)
    (eventually_moranChain_mem hμ0.le hμ2) (moranChain_differentiableAt μ) (moranChain_symm μ)
    (moranChain_existsUnique hμ0 hμ2) (moran_iii hμ0 hμ2)
  have hk : k = 0 := by
    have h := (hfam 1 0 0 0 _ (moranStat_family hμ0 hμ2 1 0 0 0)).1.unique
      (moran_hasDerivAt hμ0.ne' 1 0 0 0 (moranStat_family hμ0 hμ2 1 0 0 0))
    linarith
  have hk' : k' = (1 - μ / 2) / 4 := by
    have h := (hfam 0 1 0 0 _ (moranStat_family hμ0 hμ2 0 1 0 0)).1.unique
      (moran_hasDerivAt hμ0.ne' 0 1 0 0 (moranStat_family hμ0 hμ2 0 1 0 0))
    linarith
  have hpos : 0 < k' := by
    rw [hk']
    linarith
  refine ⟨k, k', hk, hk', ⟨0, rfl, fun R S T P => ?_⟩, fun R S T P κ hκ => (hfam R S T P κ hκ).1⟩
  rw [hk, zero_mul, zero_add, zero_mul, zero_mul, add_zero, zero_add, mul_pos_iff_of_pos_left hpos,
    sub_pos]

/-- The neutral process: the Moran chain with the payoffs ignored. -/
noncomputable def neutralChain (μ : ℝ) (_ : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  moranChain μ 0

/-- **The neutral process satisfies the hypotheses of `exists_sigma_rule`, with `k = k' = 0`.**
Then no structure coefficient exists. -/
theorem neutral_no_sigma {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ k k' : ℝ, k = 0 ∧ k' = 0 ∧
      ¬((∃ σ : ℝ, ∀ R S T P : ℝ, (0 < k * (R - P) + k' * (S - T) ↔ T + σ * P < σ * R + S)) ∨
        ∀ R S T P : ℝ, (0 < k * (R - P) + k' * (S - T) ↔ P < R)) ∧
      ∀ (R S T P : ℝ) (κ : ℝ → Fin 3 → ℝ), (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧
          ∑ i, κ w i = 1 ∧ κ w ᵥ* neutralChain μ ![w * R, w * S, w * T, w * P] = κ w) →
        HasDerivAt (fun w => κ w ⬝ᵥ freqA) (k * (R - P) + k' * (S - T)) 0 := by
  have hμ2 : μ ≤ 2 := by linarith
  have hD : (2 : ℝ) + (0 : Fin 4 → ℝ) 1 + (0 : Fin 4 → ℝ) 2 ≠ 0 := by norm_num
  -- Every family of stationary distributions is constant near `w = 0`.
  have hconst : ∀ (R S T P : ℝ) (κ : ℝ → Fin 3 → ℝ), (∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧
      ∑ i, κ w i = 1 ∧ κ w ᵥ* neutralChain μ ![w * R, w * S, w * T, w * P] = κ w) →
      HasDerivAt (fun w => κ w ⬝ᵥ freqA) 0 0 := by
    intro R S T P κ hκ
    refine (hasDerivAt_const (0 : ℝ) (moranStat μ 0 ⬝ᵥ freqA)).congr_of_eventuallyEq ?_
    filter_upwards [hκ] with w ⟨_, h1, hP⟩
    rw [eq_moranStat hμ0.ne' h1 hP]
  obtain ⟨k, k', -, hfam, hiff⟩ := exists_sigma_rule freqA Fin.revPerm freqA_rev
    (neutralChain μ) (Eventually.of_forall fun _ => moranChain_mem hμ0.le hμ2 (by simp) (by simp))
    (fun _ _ => differentiableAt_const _)
    (fun R S T P i j => by
      have hz : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by
        ext m
        fin_cases m <;> rfl
      simpa [neutralChain, hz] using moranChain_symm μ 0 0 0 0 i j)
    (moranChain_existsUnique hμ0 hμ2)
    (fun κ hκ D hDκ => by
      have hκ' : ∀ᶠ w in 𝓝 0, (∀ i, 0 ≤ κ w i) ∧ ∑ i, κ w i = 1 ∧
          κ w ᵥ* neutralChain μ ![w * 0, w * 1, w * 0, w * 0] = κ w := by
        filter_upwards [hκ] with w hw
        simpa [neutralChain] using hw
      rw [hDκ.unique (hconst 0 1 0 0 κ hκ')])
  -- The constant family `moranStat μ 0`.
  have hfam0 : ∀ R S T P : ℝ, ∀ᶠ w in 𝓝 (0 : ℝ), (∀ i, 0 ≤ moranStat μ 0 i) ∧
      ∑ i, moranStat μ 0 i = 1 ∧
      moranStat μ 0 ᵥ* neutralChain μ ![w * R, w * S, w * T, w * P] = moranStat μ 0 :=
    fun R S T P => Eventually.of_forall fun _ =>
      ⟨moranStat_nonneg hμ0.le hμ2 (by simp) (by simp), moranStat_spec hD⟩
  have hk : k = 0 := by
    have h := (hfam 1 0 0 0 _ (hfam0 1 0 0 0)).1.unique (hconst 1 0 0 0 _ (hfam0 1 0 0 0))
    linarith
  have hk' : k' = 0 := by
    have h := (hfam 0 1 0 0 _ (hfam0 0 1 0 0)).1.unique (hconst 0 1 0 0 _ (hfam0 0 1 0 0))
    linarith
  refine ⟨k, k', hk, hk', fun h => ?_, fun R S T P κ hκ => (hfam R S T P κ hκ).1⟩
  rcases hiff.mp h with h | h <;> linarith

end DomainsTest.Biology.Ecology.StructuredPopulationSigmaRule
