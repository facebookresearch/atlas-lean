/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.RandomEnergyModel

/-!
# Glass transition of the random energy model

For `N ≥ 1`, `γ > 1`, `ΔE > 0`, `kB > 0` and a temperature `T > 0`, the equilibrium free energy
of the random energy model is the least value of `E - T S(E)` on the window
`|E - E₀| ≤ ΔE √(2 N log γ)` on which the leading-order microcanonical entropy `S` is
nonnegative. Above the glass temperature `T_g = ΔE / (kB √(2 N log γ))` the least value is taken
inside the window; at or below it, at the lower edge `E_g` of the window, where the entropy
vanishes. The free energy and its derivative are continuous at `T_g`, while the heat capacity
`-T F''(T)` jumps there from `0` to `2 N kB log γ`; these two values are derived here.

## Main results

* `glass_transition`: the minimizers, the free energy in both phases, the entropy at the
  minimizer, and the behaviour of the free energy and the heat capacity at `T_g`.

## Conventions

* free energy: `freeEnergy`, the infimum of `E - T S(E)` over the window;
* heat capacity: `heatCapacity`, `-T F''(T)` written with `deriv` twice;
* its jump at `T_g`: the two one-sided limits of the heat capacity there.

## Implementation notes

The page's prerequisite is linked to `randomEnergyModel`, the joint energy law of the model; the
statement uses the model's entropy `microcanonicalEntropy` and edge `lowerSupportEdge` from the
same module and does not need the energy law.

## References

* [B. Derrida, *Random-energy model: An exactly solvable model of disordered systems*
  (Sec. II, free energy and freezing transition) (not read; unverified)][derrida1981random]
-/

@[expose] public section

namespace Domains.Biology.Biophysics.RandomEnergyModelGlassTransition

open Domains.Biology.Biophysics.RandomEnergyModel
open Filter Topology Set

-- The glass temperature `ΔE / (kB √(2 N log γ))`.
noncomputable def glassTemperature (N : ℕ) (γ ΔE kB : ℝ) : ℝ :=
  ΔE / (kB * Real.sqrt (2 * (N : ℝ) * Real.log γ))

-- The window `|E - E₀| ≤ ΔE √(2 N log γ)` on which the entropy is nonnegative.
def entropyWindow (N : ℕ) (γ E₀ ΔE : ℝ) : Set ℝ :=
  {E | |E - E₀| ≤ ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ)}

-- The Legendre–Fenchel functional `E - T S(E)` at temperature `T`.
noncomputable def freeEnergyFunctional (N : ℕ) (γ E₀ ΔE kB T E : ℝ) : ℝ :=
  E - T * microcanonicalEntropy N γ E₀ ΔE kB E

-- The equilibrium free energy: the infimum of the functional over the window.
noncomputable def freeEnergy (N : ℕ) (γ E₀ ΔE kB T : ℝ) : ℝ :=
  sInf (freeEnergyFunctional N γ E₀ ΔE kB T '' entropyWindow N γ E₀ ΔE)

-- The heat capacity `-T F''(T)`.
noncomputable def heatCapacity (N : ℕ) (γ E₀ ΔE kB T : ℝ) : ℝ :=
  -T * deriv (deriv (freeEnergy N γ E₀ ΔE kB)) T

attribute [nolint docBlame] glassTemperature entropyWindow freeEnergyFunctional freeEnergy
  heatCapacity

/-- **Glass transition of the random energy model.** Let $N \ge 1$, $\gamma > 1$, $E_0 \in
\mathbb{R}$, $\Delta E > 0$ and $k_B > 0$, let $S(E) = k_B (N \ln\gamma - (E - E_0)^2 / (2
\Delta E^2))$ be the leading-order microcanonical entropy (`microcanonicalEntropy`), and put
$T_g = \Delta E / (k_B \sqrt{2 N \ln\gamma})$ (`glassTemperature`) and
$E_g = E_0 - \Delta E \sqrt{2 N \ln\gamma}$ (`lowerSupportEdge`). At temperature $T$, the
free energy $F(T)$ (`freeEnergy`) is the infimum of $E - T S(E)$ (`freeEnergyFunctional`) over
the window $|E - E_0| \le \Delta E \sqrt{2 N \ln\gamma}$ (`entropyWindow`). Then $T_g > 0$, and:

* for $T > T_g$, the point $E^*(T) = E_0 - \Delta E^2 / (k_B T)$ lies strictly inside the window
  and is the only minimizer of $E - T S(E)$ there, $F(T) = E_0 - N k_B T \ln\gamma - \Delta E^2 /
  (2 k_B T)$, and $S(E^*(T)) = k_B N \ln\gamma \, (1 - (T_g / T)^2) > 0$;
* for $0 < T \le T_g$, the lower edge $E_g$ is the only minimizer, $F(T) = E_g$ and
  $S(E_g) = 0$;
* $F$ is continuous at $T_g$ and differentiable there with $F'(T_g) = 0$, and $F'$ is continuous
  at $T_g$;
* the heat capacity $C(T) = -T F''(T)$ (`heatCapacity`) tends to $0$ as $T$ increases to $T_g$
  and to $2 N k_B \ln\gamma > 0$ as $T$ decreases to $T_g$.

The value $F'(T_g) = 0$ and the values of the two one-sided limits of the heat capacity are derived
here.

Source: [B. Derrida, *Random-energy model: An exactly solvable model of disordered systems*
(Sec. II, free energy and freezing transition) (not read; unverified)][derrida1981random]. -/
theorem glass_transition {N : ℕ} {γ E₀ ΔE kB : ℝ} (hN : 1 ≤ N) (hγ : 1 < γ) (hΔE : 0 < ΔE)
    (hkB : 0 < kB) :
    0 < glassTemperature N γ ΔE kB ∧
    (∀ T, glassTemperature N γ ΔE kB < T →
      |E₀ - ΔE ^ 2 / (kB * T) - E₀| < ΔE * Real.sqrt (2 * (N : ℝ) * Real.log γ) ∧
      IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE)
        (E₀ - ΔE ^ 2 / (kB * T)) ∧
      (∀ E ∈ entropyWindow N γ E₀ ΔE,
        freeEnergyFunctional N γ E₀ ΔE kB T E = freeEnergy N γ E₀ ΔE kB T →
          E = E₀ - ΔE ^ 2 / (kB * T)) ∧
      freeEnergy N γ E₀ ΔE kB T = E₀ - N * kB * T * Real.log γ - ΔE ^ 2 / (2 * kB * T) ∧
      microcanonicalEntropy N γ E₀ ΔE kB (E₀ - ΔE ^ 2 / (kB * T)) =
        kB * N * Real.log γ * (1 - (glassTemperature N γ ΔE kB / T) ^ 2) ∧
      0 < microcanonicalEntropy N γ E₀ ΔE kB (E₀ - ΔE ^ 2 / (kB * T))) ∧
    (∀ T, 0 < T → T ≤ glassTemperature N γ ΔE kB →
      IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE)
        (lowerSupportEdge N γ E₀ ΔE) ∧
      (∀ E ∈ entropyWindow N γ E₀ ΔE,
        freeEnergyFunctional N γ E₀ ΔE kB T E = freeEnergy N γ E₀ ΔE kB T →
          E = lowerSupportEdge N γ E₀ ΔE) ∧
      freeEnergy N γ E₀ ΔE kB T = lowerSupportEdge N γ E₀ ΔE ∧
      microcanonicalEntropy N γ E₀ ΔE kB (lowerSupportEdge N γ E₀ ΔE) = 0) ∧
    ContinuousAt (freeEnergy N γ E₀ ΔE kB) (glassTemperature N γ ΔE kB) ∧
    HasDerivAt (freeEnergy N γ E₀ ΔE kB) 0 (glassTemperature N γ ΔE kB) ∧
    ContinuousAt (deriv (freeEnergy N γ E₀ ΔE kB)) (glassTemperature N γ ΔE kB) ∧
    Tendsto (heatCapacity N γ E₀ ΔE kB) (𝓝[<] glassTemperature N γ ΔE kB) (𝓝 0) ∧
    Tendsto (heatCapacity N γ E₀ ΔE kB) (𝓝[>] glassTemperature N γ ΔE kB)
      (𝓝 (2 * N * kB * Real.log γ)) ∧
    0 < 2 * N * kB * Real.log γ := by
  -- Notation: `s = √(2 N log γ)`, so the window is `|E - E₀| ≤ ΔE s`.
  set s := Real.sqrt (2 * (N : ℝ) * Real.log γ)
  have hL : 0 < Real.log γ := Real.log_pos hγ
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNL : 0 < 2 * (N : ℝ) * Real.log γ := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hNL
  have hs2 : s ^ 2 = 2 * (N : ℝ) * Real.log γ := Real.sq_sqrt hNL.le
  rw [show glassTemperature N γ ΔE kB = ΔE / (kB * s) from rfl,
    show lowerSupportEdge N γ E₀ ΔE = E₀ - ΔE * s from rfl]
  obtain ⟨Tg, hTg_eq⟩ : ∃ x : ℝ, x = ΔE / (kB * s) := ⟨_, rfl⟩
  obtain ⟨Eg, hEg_eq⟩ : ∃ x : ℝ, x = E₀ - ΔE * s := ⟨_, rfl⟩
  rw [← hTg_eq, ← hEg_eq]
  have hTg : 0 < Tg := by rw [hTg_eq]; positivity
  have hf : ∀ T E, freeEnergyFunctional N γ E₀ ΔE kB T E =
      E - T * (kB * ((N : ℝ) * Real.log γ - (E - E₀) ^ 2 / (2 * ΔE ^ 2))) := fun _ _ => rfl
  have hwin : ∀ E, E ∈ entropyWindow N γ E₀ ΔE ↔ |E - E₀| ≤ ΔE * s := fun _ => Iff.rfl
  -- The free energy is the value of the functional at any minimizer in the window.
  have hF_of_min : ∀ T a, a ∈ entropyWindow N γ E₀ ΔE →
      IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE) a →
      freeEnergy N γ E₀ ΔE kB T = freeEnergyFunctional N γ E₀ ΔE kB T a := by
    intro T a ha hmin
    refine IsLeast.csInf_eq ⟨mem_image_of_mem _ ha, ?_⟩
    rintro _ ⟨E, hE, rfl⟩
    exact isMinOn_iff.1 hmin E hE
  -- The entropy vanishes at the lower edge.
  have hS_edge : microcanonicalEntropy N γ E₀ ΔE kB Eg = 0 := by
    have h : (E₀ - ΔE * s - E₀) ^ 2 = ΔE ^ 2 * (2 * (N : ℝ) * Real.log γ) := by
      rw [← hs2]; ring
    rw [hEg_eq]
    simp only [microcanonicalEntropy, h]
    field_simp
    ring
  -- The high-temperature phase.
  have high : ∀ T, Tg < T →
      |E₀ - ΔE ^ 2 / (kB * T) - E₀| < ΔE * s ∧
      IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE)
        (E₀ - ΔE ^ 2 / (kB * T)) ∧
      (∀ E ∈ entropyWindow N γ E₀ ΔE,
        freeEnergyFunctional N γ E₀ ΔE kB T E = freeEnergy N γ E₀ ΔE kB T →
          E = E₀ - ΔE ^ 2 / (kB * T)) ∧
      freeEnergy N γ E₀ ΔE kB T = E₀ - N * kB * T * Real.log γ - ΔE ^ 2 / (2 * kB * T) ∧
      microcanonicalEntropy N γ E₀ ΔE kB (E₀ - ΔE ^ 2 / (kB * T)) =
        kB * N * Real.log γ * (1 - (Tg / T) ^ 2) ∧
      0 < microcanonicalEntropy N γ E₀ ΔE kB (E₀ - ΔE ^ 2 / (kB * T)) := by
    intro T hT
    have hT0 : 0 < T := hTg.trans hT
    have hTs : ΔE < T * kB * s := by
      rw [hTg_eq, div_lt_iff₀ (by positivity)] at hT
      linarith
    -- Completing the square around the minimizer.
    have key : ∀ E, freeEnergyFunctional N γ E₀ ΔE kB T E -
        freeEnergyFunctional N γ E₀ ΔE kB T (E₀ - ΔE ^ 2 / (kB * T)) =
          T * kB * (E - (E₀ - ΔE ^ 2 / (kB * T))) ^ 2 / (2 * ΔE ^ 2) := by
      intro E
      simp only [hf]
      field_simp
      ring
    have hinside : |E₀ - ΔE ^ 2 / (kB * T) - E₀| < ΔE * s := by
      rw [show E₀ - ΔE ^ 2 / (kB * T) - E₀ = -(ΔE ^ 2 / (kB * T)) by ring, abs_neg,
        abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
    have hmem : E₀ - ΔE ^ 2 / (kB * T) ∈ entropyWindow N γ E₀ ΔE := (hwin _).2 hinside.le
    have hmin : IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE)
        (E₀ - ΔE ^ 2 / (kB * T)) := by
      refine isMinOn_iff.2 fun E _ => ?_
      have h1 := key E
      have h2 : 0 ≤ T * kB * (E - (E₀ - ΔE ^ 2 / (kB * T))) ^ 2 / (2 * ΔE ^ 2) := by positivity
      linarith
    have hFT := hF_of_min T _ hmem hmin
    have hSEs : microcanonicalEntropy N γ E₀ ΔE kB (E₀ - ΔE ^ 2 / (kB * T)) =
        kB * N * Real.log γ * (1 - (Tg / T) ^ 2) := by
      have h : (Tg / T) ^ 2 = ΔE ^ 2 / (kB ^ 2 * (2 * (N : ℝ) * Real.log γ) * T ^ 2) := by
        rw [hTg_eq, ← hs2]
        field_simp
      rw [h]
      simp only [microcanonicalEntropy]
      field_simp
      ring
    refine ⟨hinside, hmin, ?_, ?_, hSEs, ?_⟩
    · intro E _ hE
      have h1 := key E
      rw [hE, hFT, sub_self] at h1
      have h3 : (E - (E₀ - ΔE ^ 2 / (kB * T))) ^ 2 = 0 := by
        have h4 : 0 < T * kB / (2 * ΔE ^ 2) := by positivity
        have h5 : T * kB / (2 * ΔE ^ 2) * (E - (E₀ - ΔE ^ 2 / (kB * T))) ^ 2 = 0 := by
          rw [h1]; ring
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact absurd h6 h4.ne'
        · exact h6
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
    · rw [hFT, hf]
      field_simp
      ring
    · rw [hSEs]
      have h1 : Tg / T < 1 := (div_lt_one hT0).2 hT
      have h2 : 0 < Tg / T := div_pos hTg hT0
      have h3 : (Tg / T) ^ 2 < 1 := by nlinarith
      have h4 : 0 < 1 - (Tg / T) ^ 2 := by linarith
      positivity
  -- The low-temperature phase.
  have low : ∀ T, 0 < T → T ≤ Tg →
      IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE) Eg ∧
      (∀ E ∈ entropyWindow N γ E₀ ΔE,
        freeEnergyFunctional N γ E₀ ΔE kB T E = freeEnergy N γ E₀ ΔE kB T → E = Eg) ∧
      freeEnergy N γ E₀ ΔE kB T = Eg := by
    intro T hT0 hT
    have hTs : T * kB * s ≤ ΔE := by
      rw [hTg_eq, le_div_iff₀ (by positivity)] at hT
      linarith
    -- The functional minus its value at the edge factors through `E - Eg`.
    have key : ∀ E, freeEnergyFunctional N γ E₀ ΔE kB T E -
        freeEnergyFunctional N γ E₀ ΔE kB T Eg =
          (E - Eg) * (1 + T * kB * ((E - E₀) - ΔE * s) / (2 * ΔE ^ 2)) := by
      intro E
      simp only [hf, hEg_eq]
      field_simp
      ring
    -- On the window, the edge is the least point, and the second factor is positive above it.
    have hge : ∀ E ∈ entropyWindow N γ E₀ ΔE, Eg ≤ E := by
      intro E hE
      have := (abs_le.1 ((hwin E).1 hE)).1
      rw [hEg_eq]
      linarith
    have hfac : ∀ E, Eg < E → 0 < 1 + T * kB * ((E - E₀) - ΔE * s) / (2 * ΔE ^ 2) := by
      intro E hlt
      have hlt' : -(ΔE * s) < E - E₀ := by rw [hEg_eq] at hlt; linarith
      have h2 : T * kB * (-(2 * (ΔE * s))) < T * kB * ((E - E₀) - ΔE * s) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h3 : 0 < 2 * ΔE ^ 2 := by positivity
      rw [add_div' _ _ _ h3.ne', div_pos_iff_of_pos_right h3]
      nlinarith
    have hmem : Eg ∈ entropyWindow N γ E₀ ΔE := by
      rw [hwin, hEg_eq, show E₀ - ΔE * s - E₀ = -(ΔE * s) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have hpos : ∀ E ∈ entropyWindow N γ E₀ ΔE, E ≠ Eg →
        freeEnergyFunctional N γ E₀ ΔE kB T Eg < freeEnergyFunctional N γ E₀ ΔE kB T E := by
      intro E hE hne
      have hlt : Eg < E := lt_of_le_of_ne (hge E hE) (Ne.symm hne)
      have h1 := key E
      have h3 := mul_pos (sub_pos.2 hlt) (hfac E hlt)
      linarith
    have hmin : IsMinOn (freeEnergyFunctional N γ E₀ ΔE kB T) (entropyWindow N γ E₀ ΔE) Eg := by
      refine isMinOn_iff.2 fun E hE => ?_
      by_cases hne : E = Eg
      · rw [hne]
      · exact (hpos E hE hne).le
    have hFT := hF_of_min T Eg hmem hmin
    refine ⟨hmin, ?_, ?_⟩
    · intro E hE hEq
      by_contra hne
      have := hpos E hE hne
      rw [hEq, hFT] at this
      exact lt_irrefl _ this
    · rw [hFT]
      simp only [freeEnergyFunctional, hS_edge, mul_zero, sub_zero]
  -- The free energy near `Tg`: the constant `Eg` on the left, the smooth branch `g` on the right.
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ,
      g = fun T => E₀ - N * kB * T * Real.log γ - ΔE ^ 2 / (2 * kB * T) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ → ℝ,
      g' = fun T => -(N * kB * Real.log γ) + ΔE ^ 2 / (2 * kB) * (T ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg_deriv : ∀ T, T ≠ 0 → HasDerivAt g (g' T) T := by
    intro T hT
    have h1 : HasDerivAt (fun T : ℝ => N * kB * T * Real.log γ) (N * kB * Real.log γ) T := by
      simpa using ((hasDerivAt_id T).const_mul ((N : ℝ) * kB)).mul_const (Real.log γ)
    have h2 : HasDerivAt (fun T : ℝ => ΔE ^ 2 / (2 * kB) * T⁻¹)
        (ΔE ^ 2 / (2 * kB) * -(T ^ 2)⁻¹) T := (hasDerivAt_inv hT).const_mul _
    have h3 := ((hasDerivAt_const T E₀).sub h1).sub h2
    have hfun : g = fun T => E₀ - N * kB * T * Real.log γ - ΔE ^ 2 / (2 * kB) * T⁻¹ := by
      rw [hg]; funext x; ring
    rw [hfun, hg']
    convert h3 using 1
    ring
  have hg'_deriv : ∀ T, T ≠ 0 → HasDerivAt g' (-(ΔE ^ 2 / kB) * (T ^ 3)⁻¹) T := by
    intro T hT
    have h1 : HasDerivAt (fun T : ℝ => (T ^ 2)⁻¹) (-(2 * T) / (T ^ 2) ^ 2) T := by
      convert (hasDerivAt_pow 2 T).inv (pow_ne_zero 2 hT) using 1
      norm_num
    have h2 := (hasDerivAt_const T (-(N * kB * Real.log γ))).add (h1.const_mul (ΔE ^ 2 / (2 * kB)))
    rw [hg']
    convert h2 using 1
    field_simp
    ring
  have hF_high : ∀ T, Tg < T → freeEnergy N γ E₀ ΔE kB T = g T := by
    intro T hT
    rw [(high T hT).2.2.2.1, hg]
  have hF_low : ∀ T, 0 < T → T ≤ Tg → freeEnergy N γ E₀ ΔE kB T = Eg :=
    fun T h0 h => (low T h0 h).2.2
  have hgTg : g Tg = Eg := by
    rw [hg, hTg_eq, hEg_eq]
    field_simp
    linear_combination ΔE * hs2
  have hg'Tg : g' Tg = 0 := by
    rw [hg', hTg_eq]
    field_simp
    rw [hs2]
    ring
  have hF_Ici : ∀ T ∈ Ici Tg, freeEnergy N γ E₀ ΔE kB T = g T := by
    intro T hT
    rcases (mem_Ici.1 hT).lt_or_eq with h | h
    · exact hF_high T h
    · rw [← h, hF_low Tg hTg le_rfl, hgTg]
  have hF_Ioc : ∀ T ∈ Ioc 0 Tg, freeEnergy N γ E₀ ΔE kB T = Eg := fun T hT => hF_low T hT.1 hT.2
  have hF_left : freeEnergy N γ E₀ ΔE kB =ᶠ[𝓝[≤] Tg] fun _ => Eg := by
    filter_upwards [Ioc_mem_nhdsLE hTg] with T hT using hF_Ioc T hT
  -- The derivative of the free energy near `Tg`.
  have hderiv0 : HasDerivAt (freeEnergy N γ E₀ ΔE kB) 0 Tg := by
    have h1 : HasDerivWithinAt (freeEnergy N γ E₀ ΔE kB) 0 (Iic Tg) Tg :=
      (hasDerivWithinAt_const Tg (Iic Tg) Eg).congr_of_eventuallyEq hF_left
        (hF_low Tg hTg le_rfl)
    have h2 : HasDerivWithinAt (freeEnergy N γ E₀ ΔE kB) 0 (Ici Tg) Tg := by
      have := (hg_deriv Tg hTg.ne').hasDerivWithinAt (s := Ici Tg)
      rw [hg'Tg] at this
      exact this.congr (fun T hT => hF_Ici T hT) (hF_Ici Tg (mem_Ici.2 le_rfl))
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  have hdF_low : ∀ T ∈ Ioo 0 Tg, deriv (freeEnergy N γ E₀ ΔE kB) T = 0 := by
    intro T hT
    have h : freeEnergy N γ E₀ ΔE kB =ᶠ[𝓝 T] fun _ => Eg := by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with x hx using hF_low x hx.1 hx.2.le
    rw [h.deriv_eq, deriv_const]
  have hdF_high : ∀ T, Tg < T → deriv (freeEnergy N γ E₀ ΔE kB) T = g' T := by
    intro T hT
    have h : freeEnergy N γ E₀ ΔE kB =ᶠ[𝓝 T] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hT] with x hx using hF_high x hx
    exact ((hg_deriv T (hTg.trans hT).ne').congr_of_eventuallyEq h).deriv
  have hdF_Tg : deriv (freeEnergy N γ E₀ ΔE kB) Tg = 0 := hderiv0.deriv
  have hdF_Ioc : ∀ T ∈ Ioc 0 Tg, deriv (freeEnergy N γ E₀ ΔE kB) T = 0 := by
    intro T hT
    rcases hT.2.lt_or_eq with h | h
    · exact hdF_low T ⟨hT.1, h⟩
    · rw [h, hdF_Tg]
  have hdF_Ici : ∀ T ∈ Ici Tg, deriv (freeEnergy N γ E₀ ΔE kB) T = g' T := by
    intro T hT
    rcases (mem_Ici.1 hT).lt_or_eq with h | h
    · exact hdF_high T h
    · rw [← h, hdF_Tg, hg'Tg]
  have hcontF : ContinuousAt (freeEnergy N γ E₀ ΔE kB) Tg := hderiv0.continuousAt
  have hcontdF : ContinuousAt (deriv (freeEnergy N γ E₀ ΔE kB)) Tg := by
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ hdF_Tg
      filter_upwards [Ioc_mem_nhdsLE hTg] with T hT using hdF_Ioc T hT
    · exact (hg'_deriv Tg hTg.ne').continuousAt.continuousWithinAt.congr
        (fun T hT => hdF_Ici T hT) (hdF_Ici Tg (mem_Ici.2 le_rfl))
  -- The heat capacity on either side of `Tg`.
  have hC_left : Tendsto (heatCapacity N γ E₀ ΔE kB) (𝓝[<] Tg) (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT hTg] with T hT
    have h : deriv (freeEnergy N γ E₀ ΔE kB) =ᶠ[𝓝 T] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with x hx using hdF_low x hx
    simp only [heatCapacity]
    rw [h.deriv_eq, deriv_const, mul_zero]
  have hC_right : Tendsto (heatCapacity N γ E₀ ΔE kB) (𝓝[>] Tg)
      (𝓝 (2 * N * kB * Real.log γ)) := by
    have hval : ΔE ^ 2 / kB * (Tg ^ 2)⁻¹ = 2 * N * kB * Real.log γ := by
      rw [hTg_eq]
      field_simp
      rw [hs2]
    have hc : ContinuousAt (fun T : ℝ => ΔE ^ 2 / kB * (T ^ 2)⁻¹) Tg :=
      continuousAt_const.mul ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hTg.ne'))
    rw [← hval]
    refine Tendsto.congr' ?_ (hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with T hT
    have hT0 : 0 < T := hTg.trans hT
    have hT0' : T ≠ 0 := hT0.ne'
    have h : deriv (freeEnergy N γ E₀ ΔE kB) =ᶠ[𝓝 T] g' := by
      filter_upwards [isOpen_Ioi.mem_nhds hT] with x hx using hdF_high x hx
    simp only [heatCapacity]
    rw [h.deriv_eq, (hg'_deriv T hT0').deriv]
    field_simp
  exact ⟨hTg, high, fun T h0 h => ⟨(low T h0 h).1, (low T h0 h).2.1, (low T h0 h).2.2, hS_edge⟩,
    hcontF, hderiv0, hcontdF, hC_left, hC_right, by positivity⟩

end Domains.Biology.Biophysics.RandomEnergyModelGlassTransition
