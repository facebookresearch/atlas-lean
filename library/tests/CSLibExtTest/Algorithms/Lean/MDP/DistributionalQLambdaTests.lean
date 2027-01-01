/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DistributionalQLambda
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic

/-!
# Tests for off-policy distributional Q(λ)

* With `λ = 0`, `A_0 F = T_π F`, and the constant is `γ^{1/p}`.
* With `π = μ` and `λ = 1`, the constant is `0`: `A_1 F` is the fixed point of `T_π` for every
  family `F`.
* For `p = 2`, `γ = 1/4`, `λ = 15/16` and `ε = 1`, the constant is `16/17 < 1`, while the constant
  of the source is `16/7 > 1`.
-/

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.DistributionalQLambda
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)
open scoped ENNReal

namespace CSLibExtTest.Algorithms.Lean.MDP.DistributionalQLambda

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **No traces.** With `λ = 0`, `U = A_0 F` means `U = T_π F` almost everywhere. -/
example (M : MDP S A ℝ) (γ : ℝ) (π μ : StochasticPolicy S A) (F U : S → A → ℝ → ℝ) :
    QLambda M γ 0 π μ F U ↔ ∀ x a, U x a =ᵐ[volume] bellmanCDF M γ π.prob F x a := by
  simp only [QLambda, zero_mul, add_zero]

/-- **No traces: the constant is `γ^{1/p}`.** With `λ = 0`,
`d_p(A_0 F, A_0 G) ≤ γ^{1/p} d_p(F, G)`. -/
example {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (π μ : StochasticPolicy S A) {F G U V : S → A → ℝ → ℝ}
    (hF : MemFamily p F) (hG : MemFamily p G) (hU : MemFamily p U) (hV : MemFamily p V)
    (hFU : QLambda M γ 0 π μ F U) (hGV : QLambda M γ 0 π μ G V) {d : ℝ}
    (hd : ∀ x a, eLpNorm (fun z => F x a z - G x a z) p volume ≤ ENNReal.ofReal d) (x : S)
    (a : A) :
    eLpNorm (fun z => U x a z - V x a z) p volume ≤
      ENNReal.ofReal (γ ^ (1 / p.toReal) * d) := by
  have h := (distributional_q_lambda_spec hM hγ0 hγ1 le_rfl zero_le_one hp1 hp π μ).2.1
    F G U V hF hG hU hV hFU hGV 1 d (fun y => by
      simp [abs_of_nonneg (π.prob_nonneg y _), π.sum_prob]) hd x a
  simpa using h

/-- **On-policy, full traces.** With `π = μ` and `λ = 1`, every value `A_1 F` equals the fixed
point `F^π` of `T_π` almost everywhere, whatever the family `F`. -/
example {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (π : StochasticPolicy S A) {Fπ F U : S → A → ℝ → ℝ}
    (hFπ : MemFamily p Fπ) (hfix : ∀ x a, Fπ x a =ᵐ[volume] bellmanCDF M γ π.prob Fπ x a)
    (hF : MemFamily p F) (hU : MemFamily p U) (hFU : QLambda M γ 1 π π F U) (x : S) (a : A) :
    U x a =ᵐ[volume] Fπ x a := by
  obtain ⟨-, hlip, hfixed, -⟩ := distributional_q_lambda_spec hM hγ0 hγ1 zero_le_one le_rfl
    hp1 hp π π
  set d := ∑ q : S × A, (eLpNorm (fun z => F q.1 q.2 z - Fπ q.1 q.2 z) p volume).toReal
  have hd : ∀ x a, eLpNorm (fun z => F x a z - Fπ x a z) p volume ≤ ENNReal.ofReal d :=
    fun x a => by
      have hsub : MemLp (fun z => F x a z - Fπ x a z) p volume := by
        have e : (fun z => F x a z - Fπ x a z) =
            (fun z => F x a z - heaviside z) - fun z => Fπ x a z - heaviside z := by
          funext z
          simp only [Pi.sub_apply]
          ring
        rw [e]
        exact MemLp.sub (hF x a) (hFπ x a)
      rw [← ENNReal.ofReal_toReal hsub.ne]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum
        (f := fun q : S × A => (eLpNorm (fun z => F q.1 q.2 z - Fπ q.1 q.2 z) p volume).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (x, a)))
  have h0 : ∀ x a, eLpNorm (fun z => U x a z - Fπ x a z) p volume = 0 := fun x a => by
    have h := hlip F Fπ U Fπ hF hFπ hU hFπ hFU (hfixed Fπ hFπ hfix).1 0 d
      (fun y => by simp) hd x a
    simpa using h
  have h := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp1).ne').1 (h0 x a)
  filter_upwards [h] with z hz
  simpa [sub_eq_zero] using hz

-- `(1/4)^{1/2} = 1/2`, `(1/16)^{1/2} = 1/4` and `(49/64)^{1/2} = 7/8`.
private lemma sq_rpow_half {c : ℝ} (hc : 0 ≤ c) : (c ^ 2) ^ (1 / 2 : ℝ) = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

/-- **A number.** For `p = 2`, `γ = 1/4`, `λ = 15/16` and `ε = 1`, the constant
`γ^{1/p}(1 - λ + λ ε)/(1 - λ γ^{1/p})` is `16/17 < 1`, while the constant
`γ^{1/p}(1 - λ + λ ε)/((1 - λ)^{1 - 1/p}(1 - λ γ)^{1/p})` of the source is `16/7 > 1`. -/
example :
    (1 / 4 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) * (1 - 15 / 16 + 15 / 16 * 1) /
        (1 - 15 / 16 * (1 / 4 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal)) = 16 / 17 ∧
      (1 / 4 : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal) * (1 - 15 / 16 + 15 / 16 * 1) /
        ((1 - 15 / 16 : ℝ) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) *
          (1 - 15 / 16 * (1 / 4) : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal)) = 16 / 7 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have r1 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have r2 : (1 - 15 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 - 15 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have r3 : (1 - 15 / 16 * (1 / 4) : ℝ) ^ (1 / 2 : ℝ) = 7 / 8 := by
    rw [show (1 - 15 / 16 * (1 / 4) : ℝ) = (7 / 8) ^ 2 by norm_num, sq_rpow_half (by norm_num)]
  have e4 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h2, e4, r1, r2, r3]
  norm_num

end CSLibExtTest.Algorithms.Lean.MDP.DistributionalQLambda
