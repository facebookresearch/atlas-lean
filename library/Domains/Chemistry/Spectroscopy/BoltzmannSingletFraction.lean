/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Singlet fraction of an equilibrated singlet–triplet pair

Condition on occupation of the lowest excited singlet and triplet. In thermal equilibrium,
with `k_B > 0` and `T > 0`, one singlet sublevel competes with three triplet sublevels of equal
energy. Dividing all four Boltzmann weights by the singlet weight gives the singlet population
fraction. With the convention `ΔE = E(S₁) − E(T₁)`, a positive gap suppresses the singlet.
The conditioning does not require other levels to be empty. Equilibration is assumed, not
proved by a kinetic model; the fraction is a population, not a radiative rate.

The formula extends to all real arguments by totalized division. Its value at `T = 0` is `1 / 4`.
In contrast, for fixed `ΔE > 0` and `k_B > 0` the limit as `T → 0⁺` is zero. The inverted-gap
results are mathematical consequences of the formula, not observations from a positive-gap screen.

Reference: R. Gómez-Bombarelli et al., *Nature Materials* **15** (2016), 1120–1127,
p. 1122, Eq. (1), population factor in the pre-equilibrium model,
[doi:10.1038/nmat4717](https://doi.org/10.1038/nmat4717).
-/

@[expose] public section

namespace Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction

open Filter Topology

/-- For any real gap, Boltzmann constant and temperature, the expression
`1 / (1 + 3 exp(ΔE / (k_B T)))`. For `k_B > 0` and `T > 0` it is the conditional equilibrium
population of one singlet sublevel among that singlet and three degenerate triplet sublevels,
where `ΔE = E(S₁) − E(T₁)`. At `k_B * T = 0`, division by zero gives the formal value `1 / 4`. -/
noncomputable def singletFraction (ΔE k_B T : ℝ) : ℝ :=
  1 / (1 + 3 * Real.exp (ΔE / (k_B * T)))

/-- When `k_B * T ≠ 0`, normalizing the singlet Boltzmann weight by one singlet weight and
three triplet weights gives the fraction for the gap `E_S − E_T`. The physical application
has `k_B > 0` and `T > 0`; no ordering of the two energies is needed. -/
theorem singletWeight_div_partition (E_S E_T k_B T : ℝ) (h : k_B * T ≠ 0) :
    Real.exp (-E_S / (k_B * T)) /
        (Real.exp (-E_S / (k_B * T)) + 3 * Real.exp (-E_T / (k_B * T))) =
      singletFraction (E_S - E_T) k_B T := by
  have weights : Real.exp (-E_S / (k_B * T)) * Real.exp ((E_S - E_T) / (k_B * T)) =
      Real.exp (-E_T / (k_B * T)) := by
    rw [← Real.exp_add, ← add_div, Real.exp_eq_exp, div_left_inj₀ h]
    ring
  unfold singletFraction
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  linear_combination 3 * weights

/-- For `k_B * T ≠ 0`, the canonical weight of state `0` in a four-state ensemble with energies
`(E_S, E_T, E_T, E_T)` and inverse temperature `1 / (k_B * T)` is `singletFraction` at `E_S − E_T`.
When `k_B > 0` and `T > 0`, this is the conditional equilibrium population of the singlet; the
factor three counts degenerate triplet sublevels rather than distinct energies. -/
theorem boltzmannProb_singlet (E_S E_T k_B T : ℝ) (h : k_B * T ≠ 0) :
    Chemistry.FiniteEnsembles.boltzmannProb (![E_S, E_T, E_T, E_T] : Fin 4 → ℝ)
        (1 / (k_B * T)) 0 = singletFraction (E_S - E_T) k_B T := by
  let w (E : ℝ) := Real.exp (-(1 / (k_B * T)) * E)
  have weight (E : ℝ) : w E = Real.exp (-E / (k_B * T)) := congrArg Real.exp (by ring)
  rw [Chemistry.FiniteEnsembles.boltzmannProb, Chemistry.FiniteEnsembles.partitionFunction,
    Fin.sum_univ_four, ← singletWeight_div_partition E_S E_T k_B T h]
  change w E_S / (w E_S + w E_T + w E_T + w E_T) = _
  rw [weight, weight]
  ring

/-- For all real inputs, including zero temperature in the total extension, the singlet
fraction is strictly between zero and one. -/
theorem singletFraction_mem_Ioo (ΔE k_B T : ℝ) : singletFraction ΔE k_B T ∈ Set.Ioo 0 1 := by
  unfold singletFraction
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    rw [one_mul]
    exact lt_add_of_pos_right _ (by positivity)

/-- At zero gap, the formula gives `1 / 4` for all real `k_B` and `T`. When `k_B > 0` and
`T > 0`, the four equally weighted sublevels have equal conditional equilibrium populations. -/
@[simp] theorem singletFraction_zero_gap (k_B T : ℝ) : singletFraction 0 k_B T = 1 / 4 := by
  norm_num [singletFraction]

private theorem weight_strictAnti : StrictAnti (fun x : ℝ => 1 / (1 + 3 * Real.exp x)) := by
  intro a b hab
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr

/-- At fixed positive `k_B` and `T`, the singlet fraction strictly decreases as the gap
`E(S₁) − E(T₁)` increases through the reals. -/
theorem singletFraction_strictAnti_gap {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    StrictAnti (fun ΔE => singletFraction ΔE k_B T) :=
  fun _ _ hab => weight_strictAnti (div_lt_div_of_pos_right hab (mul_pos hk hT))

/-- For an inverted (negative) gap and positive `k_B` and `T`, the fraction exceeds `1 / 4`.
This is a consequence of the formula outside the positive-gap regime of the screening study. -/
theorem quarter_lt_singletFraction {ΔE k_B T : ℝ} (hΔ : ΔE < 0) (hk : 0 < k_B) (hT : 0 < T) :
    1 / 4 < singletFraction ΔE k_B T := by
  simpa using singletFraction_strictAnti_gap hk hT hΔ

/-- For a positive gap and positive `k_B`, the singlet fraction strictly increases with
absolute temperature on `T > 0`. -/
theorem singletFraction_strictMonoOn_temperature {ΔE k_B : ℝ} (hΔ : 0 < ΔE) (hk : 0 < k_B) :
    StrictMonoOn (singletFraction ΔE k_B) (Set.Ioi 0) := by
  intro T₁ h₁ T₂ _ h₁₂
  exact weight_strictAnti (div_lt_div_of_pos_left hΔ (mul_pos hk h₁) (by gcongr))

private theorem tendsto_weight_of_exp {α : Type*} {l : Filter α} {x : α → ℝ} {a : ℝ}
    (hx : Tendsto (fun t => Real.exp (x t)) l (𝓝 a)) (ha : 1 + 3 * a ≠ 0) :
    Tendsto (fun t => 1 / (1 + 3 * Real.exp (x t))) l (𝓝 (1 / (1 + 3 * a))) :=
  tendsto_const_nhds.div ((hx.const_mul 3).const_add 1) ha

private theorem tendsto_weight_of_atTop {α : Type*} {l : Filter α} {x : α → ℝ}
    (hx : Tendsto x l atTop) : Tendsto (fun t => 1 / (1 + 3 * Real.exp (x t))) l (𝓝 0) := by
  have he := (Real.tendsto_exp_atTop.comp hx).const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  exact (tendsto_atTop_add_const_left l 1 he).const_div_atTop 1

/-- At fixed positive `k_B` and `T`, the singlet fraction tends to zero as the gap tends to `+∞`. -/
theorem tendsto_singletFraction_gap_atTop {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    Tendsto (fun ΔE => singletFraction ΔE k_B T) atTop (𝓝 0) :=
  tendsto_weight_of_atTop (tendsto_id.atTop_div_const (mul_pos hk hT))

/-- At fixed positive `k_B` and `T`, the singlet fraction tends to one as the gap tends to `−∞`.
This inverted-gap limit is an extension of the positive-gap screening model. -/
theorem tendsto_singletFraction_gap_atBot {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    Tendsto (fun ΔE => singletFraction ΔE k_B T) atBot (𝓝 1) := by
  have hx := Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (mul_pos hk hT))
  simpa [singletFraction] using tendsto_weight_of_exp hx (by norm_num)

/-- For positive Boltzmann constant `k_B` and temperature `T`, suppose the populations `n` of
one singlet at energy `E_S` and three triplet sublevels at `E_T` are a common positive multiple
of their Boltzmann weights. Their sum is positive and the singlet's share of that sum is
`1 / (1 + 3 exp(ΔE / (k_B T)))`, where `ΔE = E_S − E_T`. No population outside these four
sublevels enters the conditioning.

For every real gap the denominator exceeds one. The fraction strictly decreases with the gap,
equals `1 / 4` at zero gap and tends to zero and one as the gap tends to `+∞` and `−∞`,
respectively. For each positive gap it strictly increases with temperature on `T > 0`.
These properties, including the inverted-gap extension, are derived here from the formula.

Source: [R. Gómez-Bombarelli et al., *Design of efficient molecular organic light-emitting diodes
by a high-throughput virtual screening and experimental approach* (p. 1122, Eq. 1 and the
pre-equilibrium paragraph)][gomezbombarelli2016design] (not read; unverified).

Source: [LibreTexts, *Physical Chemistry* (§17.2, canonical state probability)][libretextsBoltzmann]
(not read; unverified). -/
theorem equilibrium_singletFraction {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    (∀ (E_S E_T : ℝ) (n : Fin 4 → ℝ),
      (∃ c : ℝ, 0 < c ∧ ∀ i, n i = c * Real.exp (-(1 / (k_B * T)) * ![E_S, E_T, E_T, E_T] i)) →
      0 < ∑ i, n i ∧ n 0 / (∑ i, n i) = singletFraction (E_S - E_T) k_B T) ∧
    (∀ ΔE : ℝ, 1 < 1 + 3 * Real.exp (ΔE / (k_B * T))) ∧
    StrictAnti (fun ΔE => singletFraction ΔE k_B T) ∧
    (∀ ΔE : ℝ, 0 < ΔE → StrictMonoOn (singletFraction ΔE k_B) (Set.Ioi 0)) ∧
    singletFraction 0 k_B T = 1 / 4 ∧
    Tendsto (fun ΔE => singletFraction ΔE k_B T) atTop (𝓝 0) ∧
    Tendsto (fun ΔE => singletFraction ΔE k_B T) atBot (𝓝 1) := by
  refine ⟨?_, fun _ => lt_add_of_pos_right _ (by positivity), singletFraction_strictAnti_gap hk hT,
    fun _ hΔ => singletFraction_strictMonoOn_temperature hΔ hk, singletFraction_zero_gap k_B T,
    tendsto_singletFraction_gap_atTop hk hT, tendsto_singletFraction_gap_atBot hk hT⟩
  rintro E_S E_T n ⟨c, hc, hn⟩
  simp_rw [hn, ← Finset.mul_sum]
  refine ⟨mul_pos hc (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty), ?_⟩
  rw [mul_div_mul_left _ _ hc.ne']
  exact boltzmannProb_singlet E_S E_T k_B T (mul_pos hk hT).ne'

/-- At any fixed real gap and nonzero `k_B`, the fraction tends to `1 / 4` as `T → +∞`.
For positive `k_B`, this is equipartition among one singlet and three triplet sublevels. -/
theorem tendsto_singletFraction_temperature_atTop (ΔE : ℝ) {k_B : ℝ} (hk : k_B ≠ 0) :
    Tendsto (singletFraction ΔE k_B) atTop (𝓝 (1 / 4)) := by
  have hx : Tendsto (fun T : ℝ => ΔE / (k_B * T)) atTop (𝓝 0) := by
    have hq : Tendsto (fun T : ℝ => ΔE / T / k_B) atTop (𝓝 (0 / k_B)) :=
      (tendsto_id.const_div_atTop ΔE).div tendsto_const_nhds hk
    simpa only [div_div, mul_comm _ k_B, zero_div] using hq
  have he := Real.continuous_exp.continuousAt.tendsto.comp hx
  unfold singletFraction
  simpa only [Real.exp_zero, mul_one, show (1 : ℝ) + 3 = 4 by norm_num] using
    tendsto_weight_of_exp he (by norm_num)

/-- At fixed positive gap and positive `k_B`, the singlet fraction tends to zero as `T` approaches
zero through positive temperatures. This is a right-hand limit, not evaluation at zero. -/
theorem tendsto_singletFraction_temperature_zero_right {ΔE k_B : ℝ} (hΔ : 0 < ΔE)
    (hk : 0 < k_B) : Tendsto (singletFraction ΔE k_B) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_weight_of_atTop
  change Tendsto (fun T : ℝ => ΔE / (k_B * T)) (𝓝[>] 0) atTop
  simp_rw [div_mul_eq_div_div]
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hΔ hk)

/-- For positive `k_B` and `T` and any `0 < f < 1`, the fraction equals `f` exactly at the gap
`k_B * T * log ((1 - f) / (3 * f))`. The formula recovers either sign of the gap. -/
theorem singletFraction_eq_iff_gap_eq {ΔE k_B T f : ℝ} (hk : 0 < k_B) (hT : 0 < T)
    (hf : f ∈ Set.Ioo 0 1) : singletFraction ΔE k_B T = f ↔
      ΔE = k_B * T * Real.log ((1 - f) / (3 * f)) := by
  have hden : 0 < 3 * f := mul_pos (by norm_num) hf.1
  have hinv : singletFraction (k_B * T * Real.log ((1 - f) / (3 * f))) k_B T = f := by
    rw [singletFraction, mul_div_cancel_left₀ _ (mul_pos hk hT).ne',
      Real.exp_log (div_pos (sub_pos.mpr hf.2) hden)]
    field_simp [hf.1.ne']
    ring
  constructor
  · intro h
    exact (singletFraction_strictAnti_gap hk hT).injective (h.trans hinv.symm)
  · rintro rfl
    exact hinv

end Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction
