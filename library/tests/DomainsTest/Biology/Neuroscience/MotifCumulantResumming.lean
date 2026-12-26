/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.MotifCumulantResumming

/-! # Tests for the motif-cumulant resumming formula

General corollaries of `meanCoherence_eq_motifCumulantResummation`, and a concrete network: a
single unit with a self-loop, response `a = 1/2` and unit weight. Its motif moments are all `1`,
its only nonzero chain cumulant is `κ(1) = 1`, and every two-branch cumulant vanishes, so the
mean coherence is `(1 - 1/2)⁻² = 4`.
-/

namespace DomainsTest.Biology.Neuroscience.MotifCumulantResumming

open WantedExt.Biology.MotifCumulantResummingWanted

open scoped Matrix

section General

variable (N : ℕ) (hN : 0 < N) (W₀ Sᵧ : Matrix (Fin N) (Fin N) ℝ)
    (a w Sₓ g : ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hbinary : ∀ i j, W₀ i j = 0 ∨ W₀ i j = 1)
    (hbaseline : 0 < Sₓ) (hg : g = (N : ℝ) * a * w)
    (hstable : spectralRadius ℂ (((a * w) • W₀).map Complex.ofReal) < 1)
    (hcovariance : Sᵧ = (1 - (a * w) • W₀)⁻¹ * (Sₓ • 1) * (1 - (a * w) • W₀ᵀ)⁻¹)
    (hcumulants : IsMotifCumulant W₀ κ κ₂)
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hbranches : Summable (fun p : ℕ × ℕ =>
      g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)))
    (hsmall : |∑' n : ℕ, g ^ (n + 1) * κ (n + 1)| < 1)

include hN hbinary hbaseline hg hstable hcovariance hcumulants hchain hbranches hsmall

/-- The weighted motif counts of a stable network tend to zero (first conjunct). -/
example : Filter.Tendsto (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2)
    Filter.cofinite (nhds 0) :=
  (meanCoherence_eq_motifCumulantResummation N hN W₀ Sᵧ a w Sₓ g κ κ₂ hbinary hbaseline hg
    hstable hcovariance hcumulants hchain hbranches hsmall).1.tendsto_cofinite_zero

/-- The full motif-moment series equals the cumulant resummation (second and third conjuncts). -/
example : ∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2 =
    ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 *
      (1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)) := by
  obtain ⟨-, h2, h3⟩ := meanCoherence_eq_motifCumulantResummation N hN W₀ Sᵧ a w Sₓ g κ κ₂
    hbinary hbaseline hg hstable hcovariance hcumulants hchain hbranches hsmall
  have hN' : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  exact mul_left_cancel₀ hN' (by rw [← h2, h3, mul_assoc])

/-- The total covariance is `N⁻¹ ∑ g^(n+m) μ(n, m)` times the baseline (second conjunct). -/
example : meanEntries Sᵧ =
    Sₓ * ((1 / (N : ℝ)) * ∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) := by
  rw [← (meanCoherence_eq_motifCumulantResummation N hN W₀ Sᵧ a w Sₓ g κ κ₂ hbinary
    hbaseline hg hstable hcovariance hcumulants hchain hbranches hsmall).2.1]
  field_simp

/-- Without two-branch cumulants the coherence is `N⁻¹ (1 - ∑ gⁿ κ(n))⁻²` (third conjunct). -/
example (hκ₂ : κ₂ = fun _ _ => 0) :
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) * ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 := by
  rw [(meanCoherence_eq_motifCumulantResummation N hN W₀ Sᵧ a w Sₓ g κ κ₂ hbinary hbaseline hg
    hstable hcovariance hcumulants hchain hbranches hsmall).2.2, hκ₂]
  simp

end General

section SelfLoop

/-- The chain cumulants of a single self-loop: `κ(1) = 1` and `κ(n) = 0` otherwise. -/
def selfLoopκ (k : ℕ) : ℝ := if k = 1 then 1 else 0

lemma prod_map_selfLoopκ (l : List ℕ) :
    (l.map selfLoopκ).prod = if ∀ i ∈ l, i = 1 then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : a = 1 <;> simp [selfLoopκ, ha, ih]

lemma sum_prod_selfLoopκ (n : ℕ) :
    ∑ c : Composition n, (c.blocks.map selfLoopκ).prod = 1 := by
  simp only [prod_map_selfLoopκ, ← Composition.eq_ones_iff]
  simp

lemma prod_selfLoopκ_eq_head_mul_tail {n : ℕ} (c : Composition (n + 1)) :
    (c.blocks.map selfLoopκ).prod =
      selfLoopκ (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩) *
        (c.blocks.tail.map selfLoopκ).prod := by
  have key : ∀ (l : List ℕ) (h : 0 < l.length),
      (l.map selfLoopκ).prod = selfLoopκ (l.get ⟨0, h⟩) * (l.tail.map selfLoopκ).prod := by
    intro l h
    cases l with
    | nil => simp at h
    | cons a l => simp
  exact key c.blocks _

lemma motifMoment_selfLoop (n m : ℕ) :
    motifMoment (1 : Matrix (Fin 1) (Fin 1) ℝ) n m = 1 := by
  simp [motifMoment]

lemma isMotifCumulant_selfLoop :
    IsMotifCumulant (1 : Matrix (Fin 1) (Fin 1) ℝ) selfLoopκ (fun _ _ => 0) := by
  refine ⟨fun n => by rw [motifMoment_selfLoop, sum_prod_selfLoopκ], fun n m => ?_⟩
  calc motifMoment (1 : Matrix (Fin 1) (Fin 1) ℝ) (n + 1) (m + 1)
      = (∑ c : Composition (n + 1), (c.blocks.map selfLoopκ).prod) *
          ∑ d : Composition (m + 1), (d.blocks.map selfLoopκ).prod := by
        rw [motifMoment_selfLoop, sum_prod_selfLoopκ, sum_prod_selfLoopκ, one_mul]
    _ = _ := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [prod_selfLoopκ_eq_head_mul_tail c, prod_selfLoopκ_eq_head_mul_tail d]
        simp only [zero_add]
        ring

lemma tsum_chain_selfLoop :
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * selfLoopκ (n + 1) = 1 / 2 := by
  rw [tsum_eq_single 0 fun n hn => by simp [selfLoopκ, hn]]
  simp [selfLoopκ]

lemma stable_selfLoop :
    spectralRadius ℂ ((((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal)
      < 1 := by
  have h : (((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (1 / 2) := by
    ext i j
    rw [Subsingleton.elim i j]
    simp [Matrix.algebraMap_matrix_apply]
  rw [h, spectralRadius_eq_of_unital, spectrum.scalar_eq]
  norm_num [eNorm_eq_nnNorm, Complex.nnNorm_natCast]

/-- The three conclusions for the self-loop network: the moment series converges, it sums
to `4`, and the coherence `4` matches the resummation `(1 - 1/2)⁻²`. -/
example :
    let Sᵧ := (1 - ((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * ((1 : ℝ) • 1) *
      (1 - ((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)⁻¹
    Summable (fun p : ℕ × ℕ => (1 / 2 : ℝ) ^ (p.1 + p.2) *
        motifMoment (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 p.2) ∧
      ∑' p : ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + p.2) *
        motifMoment (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 p.2 = 4 ∧
      meanEntries Sᵧ / 1 = 4 := by
  intro Sᵧ
  have hchain : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * selfLoopκ (n + 1)) :=
    (hasSum_single 0 fun n hn => by simp [selfLoopκ, hn]).summable
  have hbranches : Summable (fun p : ℕ × ℕ =>
      (1 / 2 : ℝ) ^ (p.1 + 1 + (p.2 + 1)) * (fun _ _ => (0 : ℝ)) (p.1 + 1) (p.2 + 1)) := by
    simp
  obtain ⟨h1, h2, h3⟩ := meanCoherence_eq_motifCumulantResummation 1 one_pos 1 Sᵧ (1 / 2) 1 1
    (1 / 2) selfLoopκ (fun _ _ => 0)
    (fun i j => Or.inr (by rw [Subsingleton.elim i j]; exact Matrix.one_apply_eq j))
    one_pos (by norm_num) stable_selfLoop rfl isMotifCumulant_selfLoop hchain hbranches
    (by rw [tsum_chain_selfLoop]; norm_num)
  have hcoh : meanEntries Sᵧ / 1 = 4 := by
    rw [h3, tsum_chain_selfLoop]
    norm_num
  refine ⟨h1, ?_, hcoh⟩
  rw [hcoh] at h2
  norm_num at h2
  exact h2.symm

end SelfLoop

end DomainsTest.Biology.Neuroscience.MotifCumulantResumming
