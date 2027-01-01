/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIR
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Chain-binomial SEIR steps with Poisson transmission

`WantedExt.Biology.ChainBinomialSEIRWanted.scaledOffspring` scales the offspring count by the
susceptible fraction. `WantedExt.Biology.ChainBinomialSEIRWanted.exposures` rounds and caps that
count. `WantedExt.Biology.ChainBinomialSEIRWanted.nextState` updates all compartments
simultaneously.

## Main results

* `WantedExt.Biology.ChainBinomialSEIRWanted.step_and_mean_correspondence` proves population
  conservation, the binomial and unrounded Poisson means, the Euler coefficients and SEIR
  reproduction number, and the nearest-rounding counterexamples, including the small-rate limit.

## References

S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Exposure, infection, and recovery", https://doi.org/10.1038/s41586-020-2293-x.
-/

@[expose] public section

namespace WantedExt.Biology.ChainBinomialSEIRWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open MathlibExt.Biology.Epidemiology

/-- Unrounded offspring scaled by the susceptible fraction; division is in `ℝ`. -/
noncomputable def scaledOffspring (S N k : ℕ) : ℝ := (S : ℝ) / N * k

/-- The new exposures `min(S, rounding((S/N)·k))`: the offspring count `k` scaled by the susceptible
fraction `S/N`, rounded by the supplied map and capped at `S`. -/
noncomputable def exposures (rounding : ℝ → ℕ) (S N k : ℕ) : ℕ :=
  min S (rounding (scaledOffspring S N k))

/-- The next state `(S - ΔE, E + ΔE - ΔI, I + ΔI - ΔR, R + ΔR)`, computed simultaneously from the
old state. -/
def nextState (S E I R ΔE ΔI ΔR : ℕ) : Fin 4 → ℕ :=
  ![S - ΔE, E + ΔE - ΔI, I + ΔI - ΔR, R + ΔR]

private theorem binomial_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℕ) (n : ℕ) (p : unitInterval)
    (hX : HasLaw X (binomial n p) P) :
    Integrable (fun ω => (X ω : ℝ)) P ∧ (∫ ω, (X ω : ℝ) ∂P) = n * (p : ℝ) := by
  refine ⟨hX.integrable_fun_comp (integrable_binomial _), ?_⟩
  have hcast : HasLaw (fun ω => (X ω : ℝ))
      ((binomial n p).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete.aemeasurable)).fun_comp hX
  simpa [mul_comm] using integral_of_hasLaw_binomial hcast

private theorem poisson_first_moment (a : NNReal) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure a) ∧
      (∫ k : ℕ, (k : ℝ) ∂poissonMeasure a) = a := by
  have hs : HasSum (fun k : ℕ => Real.exp (-a) * (a : ℝ) ^ k / k.factorial * k)
      (a : ℝ) := by
    have hshift := (hasSum_one_poissonMeasure a).mul_left (a : ℝ)
    have heq : (fun k : ℕ => (a : ℝ) *
        (Real.exp (-a) * (a : ℝ) ^ k / k.factorial)) =
        fun k : ℕ => Real.exp (-a) * (a : ℝ) ^ (k + 1) / (k + 1).factorial * (k + 1) := by
      funext k
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [heq] at hshift
    have hshift' : HasSum (fun k : ℕ =>
        Real.exp (-a) * (a : ℝ) ^ (k + 1) / (k + 1).factorial * ((k + 1 : ℕ) : ℝ))
        (a : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one, mul_one] using hshift
    simpa using (hasSum_nat_add_iff
      (f := fun k : ℕ => Real.exp (-a) * (a : ℝ) ^ k / k.factorial * k) 1).mp hshift'
  refine ⟨integrable_poissonMeasure_iff.mpr ?_, ?_⟩
  · convert hs.summable using 1
    funext k
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul] using hs.tsum_eq

private theorem next_state_cast (S E I R dE dI dR N : ℕ)
    (hE : dE ≤ S) (hI : dI ≤ E) (hR : dR ≤ I) (htotal : S + E + I + R = N) :
    (fun j => (nextState S E I R dE dI dR j : ℝ)) =
      ![(S : ℝ) - dE, (E : ℝ) + dE - dI, (I : ℝ) + dI - dR, (R : ℝ) + dR] ∧
      nextState S E I R dE dI dR 0 + nextState S E I R dE dI dR 1 +
        nextState S E I R dE dI dR 2 + nextState S E I R dE dI dR 3 = N := by
  constructor
  · funext j
    fin_cases j <;> simp [nextState, Nat.cast_sub hE,
      Nat.cast_sub (show dI ≤ E + dE by omega),
      Nat.cast_sub (show dR ≤ I + dI by omega)]
  · simp only [nextState, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    omega

private theorem nearest_zero (x : ℝ) (hx : 0 ≤ x) (hhalf : x < 1 / 2) :
    (round x).toNat = 0 := by
  have hr : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith, hhalf⟩
  simp [hr]

private theorem nearest_one_offspring (s n : ℕ) (_hn : 0 < n)
    (hhalf : (s : ℝ) / n < 1 / 2) :
    exposures (fun x => (round x).toNat) s n 1 = 0 := by
  simp [exposures, scaledOffspring, nearest_zero _ (by positivity) hhalf]

private theorem nearest_not_thinning (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hhalf : (p : ℝ) < 1 / 2) :
    (Measure.dirac ((round (p : ℝ)).toNat) : Measure ℕ) ≠ binomial 1 p := by
  rw [nearest_zero _ hp.le hhalf]
  intro h
  have heq := congrArg (fun μ : Measure ℕ => μ.real {1}) h
  have hd : (Measure.dirac (0 : ℕ)).real {1} = 0 := by simp [measureReal_def]
  rw [hd, binomial_real_self, pow_one] at heq
  exact (ne_of_gt hp) heq.symm

private theorem exposure_patch (k : ℕ) :
    (exposures (fun x => (round x).toNat) 1 3 k : ℝ) =
      1 - ({0, 1} : Set ℕ).indicator (fun _ => (1 : ℝ)) k := by
  rcases k with _ | (_ | k)
  · norm_num [exposures, scaledOffspring]
  · have hzero := nearest_one_offspring 1 3 (by norm_num) (by norm_num)
    simp [hzero]
  · rw [Set.indicator_of_notMem (show (k + 1 + 1 : ℕ) ∉ ({0, 1} : Set ℕ) by simp),
      sub_zero]
    simp only [exposures, scaledOffspring, Nat.cast_one, Nat.cast_ofNat]
    have hr := sub_half_lt_round ((1 : ℝ) / 3 * (k + 1 + 1 : ℕ))
    have hpos : (0 : ℤ) < round ((1 : ℝ) / 3 * (k + 1 + 1 : ℕ)) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have : (0 : ℝ) < (round ((1 : ℝ) / 3 * (k + 1 + 1 : ℕ)) : ℝ) := by
        push_cast at hr ⊢
        linarith
      exact_mod_cast this
    have hn : 1 ≤ (round ((1 : ℝ) / 3 * (k + 1 + 1 : ℕ))).toNat := by omega
    rw [min_eq_left hn]
    norm_num

private theorem exposure_patch_mean (a : NNReal) :
    (∫ k : ℕ, (exposures (fun x => (round x).toNat) 1 3 k : ℝ) ∂poissonMeasure a) =
      1 - Real.exp (-a) * (1 + a) := by
  simp_rw [exposure_patch]
  have hi : (∫ k : ℕ, ({0, 1} : Set ℕ).indicator (fun _ => (1 : ℝ)) k
      ∂poissonMeasure a) = (poissonMeasure a).real {0, 1} :=
    integral_indicator_one (by measurability)
  rw [integral_sub (integrable_const 1)
    ((integrable_const (1 : ℝ)).indicator (by measurability)), integral_const, hi]
  have hp : (poissonMeasure a).real {0, 1} =
      (poissonMeasure a).real {0} + (poissonMeasure a).real {1} := by
    rw [show ({0, 1} : Set ℕ) = {0} ∪ {1} by ext k; simp [or_comm]]
    exact measureReal_union (by simp) (by measurability)
  rw [hp, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp
  ring

private theorem binomial_derivative (n : ℕ) :
    HasDerivAt (fun a : ℝ => n * (1 - Real.exp (-a))) (n : ℝ) 0 := by
  convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).neg.exp)).const_mul (n : ℝ) using 1 <;> simp

private theorem exposure_patch_limit :
    Tendsto (fun a : ℝ =>
      (∫ k : ℕ, (exposures (fun x => (round x).toNat) 1 3 k : ℝ)
        ∂poissonMeasure ⟨max a 0, le_max_right a 0⟩) / a)
      (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun a => 1 - Real.exp (-a) * (1 + a)
  have hf : HasDerivAt f 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id (0 : ℝ)).neg.exp).mul
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ)))) using 1
      <;> norm_num [f]
    funext a
    rfl
  have ht := hf.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hm := exposure_patch_mean (⟨max a 0, le_max_right a 0⟩ : NNReal)
  change a⁻¹ * (f (0 + a) - f 0) =
    (∫ k : ℕ, (exposures (fun x => (round x).toNat) 1 3 k : ℝ)
      ∂poissonMeasure (⟨max a 0, le_max_right a 0⟩ : NNReal)) / a
  rw [hm]
  change a⁻¹ * (f (0 + a) - f 0) = (1 - Real.exp (-(max a 0)) * (1 + max a 0)) / a
  simp [f, max_eq_left (le_of_lt ha), div_eq_mul_inv, mul_comm]

private theorem scaled_patch_mean (a : ℝ) (ha : 0 < a) :
    (∫ k : ℕ, scaledOffspring 1 3 k ∂poissonMeasure ⟨a, ha.le⟩) / a = 1 / 3 := by
  simp only [scaledOffspring, Nat.cast_one, Nat.cast_ofNat]
  rw [integral_const_mul, (poisson_first_moment ⟨a, ha.le⟩).2]
  change (1 / 3 * a) / a = 1 / 3
  field_simp

/-- **Chain-binomial SEIR day with Poisson transmission.** Fix a positive closed patch
with natural compartment counts summing to its population. The probability space describes
one day conditional on this fixed old state: removal, progression, and every infectious
individual's Poisson offspring are jointly independent. `HasLaw` includes almost-everywhere
measurability. The binomial parameters are `1 - exp (-r)` and `1 - exp (-ε)`.

Round the susceptible-scaled offspring sum with the supplied map `rounding`, then cap by
`S`. No particular rounding convention is imposed on that map. The simultaneous updates
preserve the population almost surely. Removal and progression have the binomial means,
with derivatives at zero equal to the one-day Euler coefficients `I` and `E`. The unrounded
transmission mean is `c S I / N`. The comparison vector is the existing `SEIR.seirField`;
its reproduction number and contact-rate calibration use `SEIR.R0_eq`.

The exposure rule is not Bernoulli thinning: with one offspring and a susceptible fraction
strictly between zero and one half, nearest rounding gives a point mass at zero, different
from the corresponding binomial thinning law. Its mean need not even agree to first order:
in the valid patch `(S, E, I, R, N) = (1, 0, 1, 1, 3)`, the nearest-rounded, capped exposure
mean divided by the contact rate tends to zero as that rate decreases to zero, whereas the
unrounded mean divided by the rate is `1 / 3`. The exposure correspondence is a modelling
analogy, not an equality of conditional means.

No joint independence assumption across the random draws is needed (linearity of expectation
suffices for the mean identities); `_hN : 0 < N` is retained with a leading underscore so the
denominator `N` in `c * S * I / N` is nonzero.

Source: S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Exposure, infection, and recovery", https://doi.org/10.1038/s41586-020-2293-x. -/
public theorem step_and_mean_correspondence
    (S E I R N : ℕ) (_hN : 0 < N) (htotal : S + E + I + R = N)
    (c ε r : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) (hr : 0 < r)
    (pR pI : unitInterval)
    (hpR : (pR : ℝ) = 1 - Real.exp (-r))
    (hpI : (pI : ℝ) = 1 - Real.exp (-ε))
    (rounding : ℝ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (draw : Fin 2 ⊕ Fin I → Ω → ℕ)
    (hΔR : HasLaw (draw (.inl 0)) (binomial I pR) P)
    (hΔI : HasLaw (draw (.inl 1)) (binomial E pI) P)
    (hZ : ∀ m : Fin I, HasLaw (draw (.inr m)) (poissonMeasure ⟨c, hc⟩) P) :
    let ΔR := draw (.inl 0)
    let ΔI := draw (.inl 1)
    let K : Ω → ℕ := fun ω => ∑ m : Fin I, draw (.inr m) ω
    let U : Ω → ℝ := fun ω => scaledOffspring S N (K ω)
    let ΔE : Ω → ℕ := fun ω => exposures rounding S N (K ω)
    let next : Ω → Fin 4 → ℕ := fun ω => nextState S E I R (ΔE ω) (ΔI ω) (ΔR ω)
    let nearest : ℝ → ℕ := fun x => (round x).toNat
    let R₀ := NextGenerationMatrix.R0 !![0, c; 0, 0] !![ε, 0; -ε, r]
    (∀ᵐ ω ∂P, ΔR ω ≤ I ∧ ΔI ω ≤ E ∧ ΔE ω ≤ S ∧
      (fun j => (next ω j : ℝ)) =
        ![(S : ℝ) - ΔE ω, (E : ℝ) + ΔE ω - ΔI ω,
          (I : ℝ) + ΔI ω - ΔR ω, (R : ℝ) + ΔR ω] ∧
      next ω 0 + next ω 1 + next ω 2 + next ω 3 = N) ∧
    Integrable (fun ω => (ΔR ω : ℝ)) P ∧
    Integrable (fun ω => (ΔI ω : ℝ)) P ∧ Integrable U P ∧
    (∫ ω, (ΔR ω : ℝ) ∂P) = I * (1 - Real.exp (-r)) ∧
    (∫ ω, (ΔI ω : ℝ) ∂P) = E * (1 - Real.exp (-ε)) ∧
    (∫ ω, U ω ∂P) = c * S * I / N ∧
    HasDerivAt (fun a : ℝ => I * (1 - Real.exp (-a))) (I : ℝ) 0 ∧
    HasDerivAt (fun a : ℝ => E * (1 - Real.exp (-a))) (E : ℝ) 0 ∧
    (∀ t : ℝ, SEIR.seirField c ε r N t ![(S : ℝ), E, I, R] =
      ![-(c * S * I / N), c * S * I / N - ε * E, ε * E - r * I, r * I]) ∧
    R₀ = c / r ∧ c = R₀ / (1 / r) ∧
    (∀ s n : ℕ, 0 < n → (s : ℝ) / n < 1 / 2 → exposures nearest s n 1 = 0) ∧
    (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
      (Measure.dirac (nearest p) : Measure ℕ) ≠ binomial 1 p) ∧
    Tendsto (fun a : ℝ =>
      (∫ k : ℕ, (exposures nearest 1 3 k : ℝ)
        ∂poissonMeasure ⟨max a 0, le_max_right a 0⟩) / a)
      (𝓝[>] 0) (𝓝 0) ∧
    (∀ (a : ℝ) (ha : 0 < a),
      (∫ k : ℕ, scaledOffspring 1 3 k
        ∂poissonMeasure ⟨a, ha.le⟩) / a = 1 / 3)
    := by
  have hRmom := binomial_moments P (draw (.inl 0)) I pR hΔR
  have hImom := binomial_moments P (draw (.inl 1)) E pI hΔI
  have hZint : ∀ m : Fin I, Integrable (fun ω => (draw (.inr m) ω : ℝ)) P :=
    fun m => (hZ m).integrable_fun_comp (poisson_first_moment ⟨c, hc⟩).1
  have hZmean : ∀ m : Fin I, (∫ ω, (draw (.inr m) ω : ℝ) ∂P) = c := by
    intro m
    exact ((hZ m).integral_comp (f := fun k : ℕ => (k : ℝ))
      Measurable.of_discrete.aestronglyMeasurable).trans (poisson_first_moment ⟨c, hc⟩).2
  have hsum : Integrable (fun ω => ∑ m : Fin I, (draw (.inr m) ω : ℝ)) P :=
    integrable_finsetSum _ (fun m _ => hZint m)
  have hU : Integrable
      (fun ω => scaledOffspring S N (∑ m : Fin I, draw (.inr m) ω)) P := by
    simpa only [scaledOffspring, Nat.cast_sum] using hsum.const_mul ((S : ℝ) / N)
  have hUmean : (∫ ω, scaledOffspring S N (∑ m : Fin I, draw (.inr m) ω) ∂P) =
      c * S * I / N := by
    simp only [scaledOffspring, Nat.cast_sum]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun m _ => hZint m)]
    simp only [hZmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hR0 := SEIR.R0_eq hc hε hr
  dsimp only
  refine ⟨?_, hRmom.1, hImom.1, hU, ?_, ?_, hUmean,
    binomial_derivative I, binomial_derivative E, ?_, hR0, ?_,
    nearest_one_offspring, nearest_not_thinning, exposure_patch_limit, scaled_patch_mean⟩
  · filter_upwards [ae_le_of_hasLaw_binomial hΔR, ae_le_of_hasLaw_binomial hΔI] with ω hR hI
    have hE : exposures rounding S N (∑ m : Fin I, draw (.inr m) ω) ≤ S := min_le_left _ _
    obtain ⟨hcast, hpop⟩ := next_state_cast S E I R _ _ _ N hE hI hR htotal
    exact ⟨hR, hI, hE, hcast, hpop⟩
  · simpa only [hpR] using hRmom.2
  · simpa only [hpI] using hImom.2
  · intro t
    rfl
  · rw [hR0]
    field_simp

end WantedExt.Biology.ChainBinomialSEIRWanted
