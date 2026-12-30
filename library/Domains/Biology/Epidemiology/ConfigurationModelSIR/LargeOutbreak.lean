/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR
import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.LargeSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Large outbreaks of the SIR epidemic on a configuration-model graph

Above threshold (`R₀ > 1`) and with few initial infectives, the SIR epidemic on the random
multigraph or simple graph with given degrees infects a positive proportion of the vertices with a
probability bounded below (`eventually_epidemicProb_large_of_one_lt_R0`).

The proof uses no limit in time and no law of large numbers for the path. It bounds the event from
below by the hitting probability of the jump chain on the graph of each fixed matching, and averages
over the matchings with the pairs revealed as the epidemic runs. A superharmonic function of that
process (`survivalPot`) bounds the probability that the epidemic ends early. It is the sum of two
parts. The first, a multiple of `lawPot`, counts throughout the epidemic: it consists of quadratic
potentials for the numbers of susceptible vertices of each degree up to a cut-off `M`, and for the
total weight of the free half-edges minus a constant (`inertPot`). The second, `growthPot`, counts
only while few half-edges are used, and is modelled on a branching process. A bounded number of
transmissions first brings the epidemic, with a probability bounded below, to a state where this
function is small. For the simple graph, a lopsided local lemma shows that, for all large `n`, the
matchings that contain these first pairs are simple with a probability bounded below.

The docstring of the theorem names the source of the statement. The proof is derived here.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal
open LargeOutbreak

variable {d : (n : ℕ) → Fin n → ℕ} {x₀ : (n : ℕ) → Fin n → Fin 3} {p : ℕ → ℝ}
  {αS αR lam μ μS μR β ρ : ℝ}

-- Under (G1) there is `κ₀ > 0` such that, for each fixed `K` and `D`, for all sufficiently large
-- `n` and all states that satisfy `Stage` with the bound `D` and `s ≤ K + 1`, a proportion at least
-- `2 κ₀` of the matchings that contain the revealed pairs is simple.
private theorem exists_eventually_simple (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)
    (hG1 : SquareSumBound d) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ K D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x F σ₀ s,
      Stage (Sigma.fst : HalfEdge (d n) → Fin n) (x₀ n) D x F σ₀ s → s ≤ K + 1 →
        ∀ G : Finset (Pairing (HalfEdge (d n))), (∀ σ : Matching (d n), IsSimple σ → σ ∈ G) →
          2 * κ₀ * #(Pairing.agree σ₀ F) ≤ #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G) := by
  obtain ⟨C, hC⟩ := hG1
  set C₀ := max C 1 with hC₀
  have hC₀0 : 0 < C₀ := lt_max_of_lt_right one_pos
  have hC₀' : ∀ n : ℕ, (∑ i, (d n i : ℝ) ^ 2) ≤ C₀ * n := fun n =>
    (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hμ0 := hcond.μ_pos
  set ν := μ / 2 with hν
  have hν0 : 0 < ν := by positivity
  set Q := C₀ / ν + C₀ ^ 2 / (ν * ν) + 1 with hQ
  refine ⟨Real.exp (-4 * Q) / 2, by positivity, fun K D => ?_⟩
  set B : ℝ := 2 * ((K + 1 : ℕ) : ℝ) * D ^ 2 with hB
  -- the limits, after division by `n`
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hsqrt : Tendsto (fun n : ℕ => √(C₀ * (1 / (n : ℝ)))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto (C₀ * 0)).comp (hinv.const_mul C₀)
    rw [mul_zero, Real.sqrt_zero] at h1
    exact h1
  have hX1 : Tendsto (fun n : ℕ => ν - 1 / (n : ℝ)) atTop (𝓝 (ν - 0)) :=
    tendsto_const_nhds.sub hinv
  have hX3 : Tendsto (fun n : ℕ => ν - 3 * (1 / (n : ℝ))) atTop (𝓝 (ν - 3 * 0)) :=
    tendsto_const_nhds.sub (hinv.const_mul 3)
  have hsmall : Tendsto (fun n : ℕ => 2 * (√(C₀ * (1 / (n : ℝ))) + B * (1 / n)) / (ν - 1 / n) +
      4 * (√(C₀ * (1 / (n : ℝ))) * C₀) / ((ν - 1 / n) * (ν - 3 * (1 / n)))) atTop
      (𝓝 (2 * (0 + B * 0) / (ν - 0) + 4 * (0 * C₀) / ((ν - 0) * (ν - 3 * 0)))) :=
    (((hsqrt.add (hinv.const_mul B)).const_mul 2).div hX1 (by linarith)).add
      (((hsqrt.mul_const C₀).const_mul 4).div (hX1.mul hX3)
        (mul_ne_zero (by linarith) (by linarith)))
  have hlarge : Tendsto (fun n : ℕ => (C₀ + B * (1 / (n : ℝ))) / (ν - 1 / n) +
      C₀ ^ 2 / ((ν - 1 / n) * (ν - 3 * (1 / n)))) atTop
      (𝓝 ((C₀ + B * 0) / (ν - 0) + C₀ ^ 2 / ((ν - 0) * (ν - 3 * 0)))) :=
    ((tendsto_const_nhds.add (hinv.const_mul B)).div hX1 (by linarith)).add
      (tendsto_const_nhds.div (hX1.mul hX3) (mul_ne_zero (by linarith) (by linarith)))
  have hcard := hcond.tendsto_card.eventually_const_lt (show 3 / 2 * ν < μ by rw [hν]; linarith)
  filter_upwards [hsmall.eventually_le_const (show _ < (1 / 16 : ℝ) by norm_num),
    hlarge.eventually_le_const (show _ < Q by rw [hQ]; norm_num),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * ((K : ℝ) + 1) / ν),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4 / ν), hcard,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 hn0 x F σ₀ s hst hs G hG
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hX4 : 4 < ν * n := by rw [div_lt_iff₀ hν0] at h4; linarith
  have hsq : √(C₀ * n) = n * √(C₀ * (1 / (n : ℝ))) := by
    rw [show C₀ * (n : ℝ) = (n : ℝ) ^ 2 * (C₀ * (1 / n)) by field_simp, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn0'.le]
  have e1 : ν * n - 1 = n * (ν - 1 / n) := by field_simp
  have e3 : ν * n - 3 = n * (ν - 3 * (1 / n)) := by field_simp
  have hXn1 : 0 < ν - 1 / (n : ℝ) := by
    have : 0 < (n : ℝ) * (ν - 1 / n) := by rw [← e1]; linarith
    exact (mul_pos_iff_of_pos_left hn0').1 this
  have hXn3 : 0 < ν - 3 * (1 / (n : ℝ)) := by
    have : 0 < (n : ℝ) * (ν - 3 * (1 / n)) := by rw [← e3]; linarith
    exact (mul_pos_iff_of_pos_left hn0').1 this
  have h6 := exp_mul_card_le_of_stage hst hs (Δ := √(C₀ * n)) (S := C₀ * n) (X := ν * n)
    (fun i => by
      rw [freeDeg_fst_univ]
      refine Real.le_sqrt_of_sq_le ((single_le_sum (f := fun i => (d n i : ℝ) ^ 2)
        (fun i _ => sq_nonneg _) (mem_univ i)).trans (hC₀' n)))
    (by simp only [freeDeg_fst_univ]; exact hC₀' n) hX4
    (by
      rw [lt_div_iff₀ hn0'] at h5
      rw [div_le_iff₀ hν0] at h3
      push_cast
      linarith)
    (by
      refine le_trans (le_of_eq ?_) h1
      rw [← hB, hsq, e1, e3]
      field_simp)
    G (fun σ hσ => hG σ (isSimple_of_simplePairing hσ))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h6
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by norm_num))
  refine le_trans (le_of_eq ?_) h2
  rw [← hB, e1, e3]
  field_simp

/-- **Large outbreaks above threshold** (Janson, Luczak and Windridge 2014, Theorems 2.9(ii)(a),
(ii)(c) and 2.10). Assume the degree conditions (D1)–(D6) (`Conditions`), `β > 0`, `ρ ≥ 0`,
`α_I = μ_I = 0`, that for every `n ≥ 1` some initially infective vertex has nonzero degree, and
for the simple graph (`simple = true`) also (G1) (`SquareSumBound`). If `R₀ > 1` in `[0, ∞]`
(including `R₀ = ∞`, when `(p_k)` has no second moment), then there is
a unique `θ_∞ ∈ (0, 1)` with `h_I(θ_∞) = 0`, `h_I > 0` on `(θ_∞, 1)` and `h_I < 0` on
`(0, θ_∞)`; and for every `s₀ ∈ (v_S(θ_∞), v_S(1))` there are `c > 0` and, for all large `n`,
probability at least `c` that the number of susceptibles falls to at most `n s₀` at some time
`t > 0` (a large outbreak), on the configuration multigraph (`simple = false`) or on the uniform
simple graph (`simple = true`). (`hQ` records that each epidemic rate matrix is a rate matrix.)

Source: Janson, Luczak and Windridge (2014), Theorems 2.9 and 2.10. -/
theorem eventually_epidemicProb_large_of_one_lt_R0 (d : (n : ℕ) → Fin n → ℕ)
    (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ) (αS αR lam μ μS μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hinf : ∀ n, 0 < n → ∃ i, x₀ n i = 1 ∧ 0 < d n i)
    (simple : Bool) (hG1 : simple = true → SquareSumBound d)
    (hQ : ∀ n (σ : Matching (d n)), IsRateMatrix (sirRateMatrix (mult σ) β ρ))
    (hR0 : 1 < R0 αS μ β ρ p) :
    ∃ θinf : ℝ, θinf ∈ Set.Ioo 0 1 ∧ hI αS μ μR β ρ p θinf = 0 ∧
      (∀ θ ∈ Set.Ioo θinf 1, 0 < hI αS μ μR β ρ p θ) ∧
      (∀ θ ∈ Set.Ioo 0 θinf, hI αS μ μR β ρ p θ < 0) ∧
      (∀ θ' ∈ Set.Ioo (0 : ℝ) 1, hI αS μ μR β ρ p θ' = 0 → θ' = θinf) ∧
      ∀ s₀ ∈ Set.Ioo (vS αS p θinf) (vS αS p 1), ∃ c > 0, ∀ᶠ n : ℕ in atTop,
        c ≤ epidemicProb (d n) simple β ρ (hQ n) (x₀ n) fun path =>
          ∃ t : ℝ≥0, 0 < t ∧ (count 0 (path t) : ℝ) ≤ n * s₀ := by
  classical
  obtain ⟨θinf, hθ, h0, hpos, hneg, huniq⟩ := exists_unique_zero_hI hcond.p_nonneg hcond.αS_pos
    hcond.μ_pos hcond.μR_nonneg hβ hρ hcond.hasSum_mean hcond.μ_eq hcond.d6 hR0
  refine ⟨θinf, hθ, h0, hpos, hneg, huniq, fun s₀ hs₀ => ?_⟩
  -- the good matchings
  set G : (n : ℕ) → Finset (Matching (d n)) := fun n =>
    univ.filter fun σ => simple → IsSimple σ with hGdef
  obtain ⟨κ₀, hκ₀, hG⟩ : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ K D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x F σ₀ s,
      Stage (Sigma.fst : HalfEdge (d n) → Fin n) (x₀ n) D x F σ₀ s → s ≤ K + 1 →
        2 * κ₀ * #(Pairing.agree σ₀ F) ≤ #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G n) := by
    cases simple with
    | false =>
      refine ⟨1 / 2, by norm_num, fun K D => Eventually.of_forall fun n x F σ₀ s _ _ => ?_⟩
      rw [filter_true_of_mem fun σ _ => by simp [hGdef]]
      norm_num
    | true =>
      obtain ⟨κ₀, hκ₀, h⟩ := exists_eventually_simple hcond (hG1 rfl)
      refine ⟨κ₀, hκ₀, fun K D => (h K D).mono fun n hn x F σ₀ s hst hs => ?_⟩
      exact hn x F σ₀ s hst hs (G n) fun σ hσ => by simp [hGdef, hσ]
  obtain ⟨c, hc, hlow⟩ := eventually_lower_bound hcond hβ hρ hinf hR0 hθ hpos hs₀.1
    (fun n σ x => ctmcJumpHitProb (hQ n σ) {x | (count 0 x : ℝ) ≤ n * s₀} x)
    (fun n σ x => ctmcJumpHitProb_nonneg _ _ _) (fun n σ x => ctmcJumpHitProb_le_one _ _ _)
    (fun n σ x hx => ctmcJumpHitProb_of_mem _ hx)
    (fun n σ x hx => by
      rw [← sum_sirRateMatrix_mult_mul]
      exact sum_mul_ctmcJumpHitProb_eq_zero (hQ n σ) hx) G hκ₀ hG
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlow] with n hn
  refine le_trans ?_ (le_epidemicProb (d n) simple β ρ (hQ n) (x₀ n) (n * s₀) (G n)
    fun σ => by simp [hGdef])
  have hM : (0 : ℝ) < Fintype.card (Matching (d n)) := by
    have := nonempty_matching (hcond.even n)
    exact_mod_cast Fintype.card_pos
  have hGle : (#(G n) : ℝ) ≤ Fintype.card (Matching (d n)) := by exact_mod_cast card_le_univ _
  have hGpos : (0 : ℝ) < #(G n) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    have h1 : G n = ∅ := card_eq_zero.1 (by exact_mod_cast h.symm)
    rw [h1, sum_empty] at hn
    exact absurd hn (not_le.2 (mul_pos hc hM))
  rw [le_div_iff₀ hGpos]
  exact (mul_le_mul_of_nonneg_left hGle hc.le).trans hn

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
