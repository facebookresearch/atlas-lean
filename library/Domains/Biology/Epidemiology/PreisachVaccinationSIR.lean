/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.Topology.Order.MonotoneConvergence
public import MathlibExt.Analysis.Control.NonIdealRelay
import MathlibExt.Analysis.ODE.ComparisonBounds

/-!
# SIR model with a Preisach vaccination response

Normalized infected and susceptible densities `I` and `S` evolve by

  `I' = β I S - δ I`,   `S' = -β I S - v(t) S - μ S + μ`,   `δ = γ + μ`,

on the domain `D = {I > 0, S > 0, S + I ≤ 1}`, where the vaccination rate `v(t)` is the output
of a continuous Preisach operator driven by `I`:
`v(t) = vNat + ∬_Π q(α) ν_α(t) dα₁ dα₂` over the Preisach plane `Π = {0 ≤ α₁ < α₂ ≤ 1}`. Here
`ν_α(t) ∈ {0, 1}` is the state of a non-ideal relay with thresholds `α = (α₁, α₂)`: it switches
on when `I` reaches `α₂`, off when `I` falls to `α₁`, and otherwise keeps its state. The density
`q` is measurable, positive and bounded on `Π`. With `R₀ = β μ / (δ (μ + vNat))`, the
infection-free equilibrium is `(0, μ / (μ + vNat))` with all relays off, and the endemic
equilibria are the pairs of `I* = μ / δ - (μ + v⁰) / β > 0` and an initial state `ν` compatible
with `I*` (`IsInitialState`), where `v⁰ = vNat + ∬_Π ν q`; all of them have `S = δ / β`.

## Main definitions

* `relay`, `IsCompatible`, `plane`, `preisach`: the non-ideal relay, compatible states, the
  Preisach plane and the Preisach operator.
* `Params`, `Params.δ`, `Params.R0`, `IsInitialState`, `domain`, `IsSolution`: the model.
* `stateRate`, `IsEndemicEquilibrium`: equilibria.
* `lyapunov`: the Lyapunov function of a branch of the vaccination response.

## Main results

* `relay_eq_one_of_le`, `relay_eq_zero_of_le`, `relay_zero`, `relay_const`: the relay
  constraints, the initial value and constant inputs; `relay_of_monotoneOn` and
  `relay_of_antitoneOn`: relays on monotone inputs (the branches of the operator);
  `aemeasurable_relay`: relay states are almost everywhere measurable in `α`.
* `le_preisach`, `preisach_le`: `vNat ≤ v(t) ≤ vNat + qMax I(t)`.
* `IsSolution.mem_domain_of_nonneg`: invariance of `D`.
* `infectionFree_isEquilibrium`, `eq_zero_of_isInitialState_zero`, `isSolution_const`,
  `IsSolution.isEndemicEquilibrium_of_const`, `exists_isEndemicEquilibrium`: the equilibria, and
  existence of an endemic equilibrium when `R₀ > 1`.
* `hasDerivAt_lyapunov`: the derivative `-μ (S - S*)² / (S* S)` of the Lyapunov function along a
  branch system.
* `IsSolution.tendsto_of_R0_le_one`: if `R₀ ≤ 1` every solution converges to the infection-free
  equilibrium (Proposition 1, first part).
* `IsSolution.tendsto_endemic_of_eventually_ne`: if `R₀ > 1`, a solution that meets the line
  `S = δ / β` only before some time converges to an endemic equilibrium (Proposition 1, second
  part).

## Scope

Existence and uniqueness of solutions are not proved. The Poincaré–Bendixson-type alternative
(Theorem 1) is proved in `Domains.Biology.Epidemiology.PreisachVaccinationSIRComplete`
(`tendsto_endemic_or_periodicOrbit`), and the absence of periodic orbits for convex, narrow
hysteresis loops (Theorem 2) is proved in
`Domains.Biology.Epidemiology.PreisachVaccinationSIRTendstoEndemicOfHasConvexLoops`
(`tendsto_endemic_of_hasConvexLoops`).

## References

* J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
  vaccination and heterogeneous behavioral response of individuals modeled by the Preisach
  operator*, Journal of Mathematical Biology 83 (2021), article 11,
  doi:10.1007/s00285-021-01629-8, PMCID PMC8255057; model (3), (13), (24), equilibria
  (25)–(28), Proposition 1 with the Lyapunov function (32)–(33).
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.PreisachVaccinationSIR

open Classical in
/-- **Non-ideal relay.** For thresholds `α = (α₁, α₂)`, an input `I` and an initial state `ν₀`, the
state at time `t` is `0` if there is `s ∈ [0, t]` with `I s ≤ α₁` and `I τ < α₂` for all
`τ ∈ (s, t]`; it is `1` if there is `s ∈ [0, t]` with `α₂ ≤ I s` and `α₁ < I τ` for all
`τ ∈ (s, t]`; and it is `ν₀` otherwise. In the source the input is continuous and `ν₀ ∈ {0, 1}` is
compatible with `I 0` (`IsCompatible`).

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (5)–(8). -/
noncomputable def relay (I : ℝ → ℝ) (α : ℝ × ℝ) (ν₀ t : ℝ) : ℝ :=
  if ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 then 0
  else if ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ then 1
  else ν₀

/-- **Compatible relay state.** A state `ν` of the relay with thresholds `α` is compatible with the
input value `x` if `ν ∈ {0, 1}`, `ν = 0` when `x ≤ α₁` and `ν = 1` when `α₂ ≤ x`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (5)–(6). -/
def IsCompatible (x : ℝ) (α : ℝ × ℝ) (ν : ℝ) : Prop :=
  (ν = 0 ∨ ν = 1) ∧ (x ≤ α.1 → ν = 0) ∧ (α.2 ≤ x → ν = 1)

/-- **Preisach plane.** The set `Π = {α = (α₁, α₂) : 0 ≤ α₁ < α₂ ≤ 1}` of threshold pairs of the
relays.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (24). -/
def plane : Set (ℝ × ℝ) := {α | 0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1}

/-- **Continuous Preisach operator.** The output at time `t` of the Preisach operator with density
`q`, base value `vNat` and initial state `ν` (a function of the threshold pair) on the input `I`:
`vNat + ∬_Π q(α) ν_α(t) dα₁ dα₂`, where `ν_α(t)` is the state of the relay with thresholds `α` and
initial state `ν α`, and the integral is against Lebesgue measure.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (13)–(14). -/
noncomputable def preisach (q : ℝ × ℝ → ℝ) (vNat : ℝ) (ν : ℝ × ℝ → ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  vNat + ∫ α in plane, q α * relay I α (ν α) t

private lemma not_off_and_on {I : ℝ → ℝ} {α : ℝ × ℝ} {t : ℝ} (hα : α.1 < α.2) :
    ¬ ((∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2) ∧
      ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ) := by
  rintro ⟨⟨s₁, hs₁, h₁, h₁'⟩, s₂, hs₂, h₂, h₂'⟩
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · linarith [h₁' s₂ ⟨h, hs₂.2⟩]
  · linarith
  · linarith [h₂' s₁ ⟨h, hs₁.2⟩]

/-- **Relay is on above the upper threshold.** If `α₁ < α₂`, `t ≥ 0` and `α₂ ≤ I t`, the relay state
at `t` is `1`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (9). -/
theorem relay_eq_one_of_le {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (hα : α.1 < α.2) (ht : 0 ≤ t)
    (h : α.2 ≤ I t) : relay I α ν₀ t = 1 := by
  have hon : ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ :=
    ⟨t, ⟨ht, le_rfl⟩, h, fun τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩
  have hoff : ¬ ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := fun hoff =>
    not_off_and_on (I := I) (t := t) hα ⟨hoff, hon⟩
  simp only [relay, hoff, hon, ↓reduceIte]

/-- **Relay is off below the lower threshold.** If `t ≥ 0` and `I t ≤ α₁`, the relay state at `t` is
`0`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (9). -/
theorem relay_eq_zero_of_le {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (ht : 0 ≤ t)
    (h : I t ≤ α.1) : relay I α ν₀ t = 0 := by
  have hoff : ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 :=
    ⟨t, ⟨ht, le_rfl⟩, h, fun τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩
  simp only [relay, hoff, ↓reduceIte]

/-- **Relay states are binary.** If `ν₀ ∈ {0, 1}`, the relay state is `0` or `1` at every time.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (7). -/
theorem relay_eq_zero_or_eq_one {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (hν : ν₀ = 0 ∨ ν₀ = 1) :
    relay I α ν₀ t = 0 ∨ relay I α ν₀ t = 1 := by
  unfold relay; split_ifs <;> simp_all

/-- **Relay initial value.** If `α₁ < α₂` and `ν₀` is compatible with `I 0`, the relay state at
`t = 0` is `ν₀`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (5)–(7). -/
theorem relay_zero {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ : ℝ} (hα : α.1 < α.2)
    (hc : IsCompatible (I 0) α ν₀) : relay I α ν₀ 0 = ν₀ := by
  rcases le_or_gt (I 0) α.1 with h | h
  · rw [relay_eq_zero_of_le le_rfl h, hc.2.1 h]
  rcases le_or_gt α.2 (I 0) with h' | h'
  · rw [relay_eq_one_of_le hα le_rfl h', hc.2.2 h']
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) 0, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s 0, I τ < α.2 := by
    rintro ⟨s, hs, h1, -⟩
    rw [le_antisymm hs.2 hs.1] at h1; linarith
  have hon : ¬ ∃ s ∈ Icc (0 : ℝ) 0, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s 0, α.1 < I τ := by
    rintro ⟨s, hs, h1, -⟩
    rw [le_antisymm hs.2 hs.1] at h1; linarith
  simp only [relay, hoff, hon, ↓reduceIte]

/-- **Relay under a constant input.** If `α₁ < α₂` and `ν₀` is compatible with the constant input
value `c`, the relay state is `ν₀` at every `t ≥ 0`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (5)–(7). -/
theorem relay_const {α : ℝ × ℝ} {ν₀ c t : ℝ} (hα : α.1 < α.2) (ht : 0 ≤ t)
    (hc : IsCompatible c α ν₀) : relay (fun _ => c) α ν₀ t = ν₀ := by
  rcases le_or_gt c α.1 with h | h
  · rw [relay_eq_zero_of_le ht h, hc.2.1 h]
  rcases le_or_gt α.2 c with h' | h'
  · rw [relay_eq_one_of_le hα ht h', hc.2.2 h']
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) t, c ≤ α.1 ∧ ∀ τ ∈ Ioc s t, c < α.2 := by
    rintro ⟨s, -, h1, -⟩; linarith
  have hon : ¬ ∃ s ∈ Icc (0 : ℝ) t, α.2 ≤ c ∧ ∀ τ ∈ Ioc s t, α.1 < c := by
    rintro ⟨s, -, h1, -⟩; linarith
  simp only [relay, hoff, hon, ↓reduceIte]

/-- **Relay on a rising input.** If `α₁ < α₂`, `0 ≤ T ≤ t` and `I` is non-decreasing on `[T, t]`,
the relay state at `t` is `1` if `α₂ ≤ I t` and equals its state at `T` otherwise.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (7) and the discussion of ascending branches after eq.
(23). -/
theorem relay_of_monotoneOn {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ T t : ℝ} (hα : α.1 < α.2) (hT : 0 ≤ T)
    (hTt : T ≤ t) (hI : MonotoneOn I (Icc T t)) :
    relay I α ν₀ t = if α.2 ≤ I t then 1 else relay I α ν₀ T := by
  by_cases h : α.2 ≤ I t
  · simp only [h, ↓reduceIte, relay_eq_one_of_le hα (hT.trans hTt) h]
  simp only [h, ↓reduceIte]; push Not at h
  have hle : ∀ τ ∈ Icc T t, I τ ≤ I t := fun τ hτ => hI hτ ⟨hTt, le_rfl⟩ hτ.2
  by_cases hoff : ∃ s ∈ Icc 0 T, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s T, I τ < α.2
  · obtain ⟨s, hs, h1, h1'⟩ := hoff
    have hoff' : ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := by
      refine ⟨s, ⟨hs.1, hs.2.trans hTt⟩, h1, fun τ hτ => ?_⟩
      rcases le_or_gt τ T with hτT | hτT
      · exact h1' τ ⟨hτ.1, hτT⟩
      · exact (hle τ ⟨hτT.le, hτ.2⟩).trans_lt h
    have hoff : ∃ s ∈ Icc 0 T, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s T, I τ < α.2 := ⟨s, hs, h1, h1'⟩
    simp only [relay, hoff', hoff, ↓reduceIte]
  by_cases hon : ∃ s ∈ Icc 0 T, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s T, α.1 < I τ
  · obtain ⟨s, hs, h1, h1'⟩ := hon
    have hT1 : α.1 < I T := by
      rcases hs.2.lt_or_eq with hsT | hsT
      · exact h1' T ⟨hsT, le_rfl⟩
      · rw [← hsT]; linarith
    have hon' : ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ := by
      refine ⟨s, ⟨hs.1, hs.2.trans hTt⟩, h1, fun τ hτ => ?_⟩
      rcases le_or_gt τ T with hτT | hτT
      · exact h1' τ ⟨hτ.1, hτT⟩
      · exact hT1.trans_le (hI ⟨le_rfl, hTt⟩ ⟨hτT.le, hτ.2⟩ hτT.le)
    have hoff' : ¬ ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := fun hoff' =>
      not_off_and_on (I := I) (t := t) hα ⟨hoff', hon'⟩
    have hon : ∃ s ∈ Icc 0 T, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s T, α.1 < I τ := ⟨s, hs, h1, h1'⟩
    simp only [relay, hoff', hon', hoff, hon, ↓reduceIte]
  have hoff' : ¬ ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := by
    rintro ⟨s, hs, h1, h1'⟩
    rcases le_or_gt s T with hsT | hsT
    · exact hoff ⟨s, ⟨hs.1, hsT⟩, h1, fun τ hτ => h1' τ ⟨hτ.1, hτ.2.trans hTt⟩⟩
    · refine hoff ⟨T, ⟨hT, le_rfl⟩, (hI ⟨le_rfl, hTt⟩ ⟨hsT.le, hs.2⟩ hsT.le).trans h1,
        fun τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩
  have hon' : ¬ ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ := by
    rintro ⟨s, hs, h1, h1'⟩
    rcases le_or_gt s T with hsT | hsT
    · exact hon ⟨s, ⟨hs.1, hsT⟩, h1, fun τ hτ => h1' τ ⟨hτ.1, hτ.2.trans hTt⟩⟩
    · linarith [hle s ⟨hsT.le, hs.2⟩]
  simp only [relay, hoff', hon', hoff, hon, ↓reduceIte]

/-- **Relay on a falling input.** If `α₁ < α₂`, `0 ≤ T ≤ t` and `I` is non-increasing on `[T, t]`,
the relay state at `t` is `0` if `I t ≤ α₁` and equals its state at `T` otherwise.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (7) and the discussion of descending branches after eq.
(23). -/
theorem relay_of_antitoneOn {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ T t : ℝ} (hα : α.1 < α.2) (hT : 0 ≤ T)
    (hTt : T ≤ t) (hI : AntitoneOn I (Icc T t)) :
    relay I α ν₀ t = if I t ≤ α.1 then 0 else relay I α ν₀ T := by
  by_cases h : I t ≤ α.1
  · simp only [h, ↓reduceIte, relay_eq_zero_of_le (hT.trans hTt) h]
  simp only [h, ↓reduceIte]; push Not at h
  have hle : ∀ τ ∈ Icc T t, I t ≤ I τ := fun τ hτ => hI hτ ⟨hTt, le_rfl⟩ hτ.2
  by_cases hoff : ∃ s ∈ Icc 0 T, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s T, I τ < α.2
  · obtain ⟨s, hs, h1, h1'⟩ := hoff
    have hT1 : I T < α.2 := by
      rcases hs.2.lt_or_eq with hsT | hsT
      · exact h1' T ⟨hsT, le_rfl⟩
      · rw [← hsT]; linarith
    have hoff' : ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := by
      refine ⟨s, ⟨hs.1, hs.2.trans hTt⟩, h1, fun τ hτ => ?_⟩
      rcases le_or_gt τ T with hτT | hτT
      · exact h1' τ ⟨hτ.1, hτT⟩
      · exact (hI ⟨le_rfl, hTt⟩ ⟨hτT.le, hτ.2⟩ hτT.le).trans_lt hT1
    have hoff : ∃ s ∈ Icc 0 T, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s T, I τ < α.2 := ⟨s, hs, h1, h1'⟩
    simp only [relay, hoff', hoff, ↓reduceIte]
  by_cases hon : ∃ s ∈ Icc 0 T, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s T, α.1 < I τ
  · obtain ⟨s, hs, h1, h1'⟩ := hon
    have hon' : ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ := by
      refine ⟨s, ⟨hs.1, hs.2.trans hTt⟩, h1, fun τ hτ => ?_⟩
      rcases le_or_gt τ T with hτT | hτT
      · exact h1' τ ⟨hτ.1, hτT⟩
      · exact h.trans_le (hle τ ⟨hτT.le, hτ.2⟩)
    have hoff' : ¬ ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := fun hoff' =>
      not_off_and_on (I := I) (t := t) hα ⟨hoff', hon'⟩
    have hon : ∃ s ∈ Icc 0 T, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s T, α.1 < I τ := ⟨s, hs, h1, h1'⟩
    simp only [relay, hoff', hon', hoff, hon, ↓reduceIte]
  have hoff' : ¬ ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := by
    rintro ⟨s, hs, h1, h1'⟩
    rcases le_or_gt s T with hsT | hsT
    · exact hoff ⟨s, ⟨hs.1, hsT⟩, h1, fun τ hτ => h1' τ ⟨hτ.1, hτ.2.trans hTt⟩⟩
    · linarith [hle s ⟨hsT.le, hs.2⟩]
  have hon' : ¬ ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ := by
    rintro ⟨s, hs, h1, h1'⟩
    rcases le_or_gt s T with hsT | hsT
    · exact hon ⟨s, ⟨hs.1, hsT⟩, h1, fun τ hτ => h1' τ ⟨hτ.1, hτ.2.trans hTt⟩⟩
    · refine hon ⟨T, ⟨hT, le_rfl⟩, h1.trans (hI ⟨le_rfl, hTt⟩ ⟨hsT.le, hs.2⟩ hsT.le),
        fun τ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩
  simp only [relay, hoff', hon', hoff, hon, ↓reduceIte]

open Classical in
/-- **The relay as a non-ideal relay.** If `α₁ < α₂`, `ν₀ ∈ {0, 1}` and the input is continuous on
`[0, t]`, the relay state at `t` is `1` when the non-ideal relay
`MathlibExt.Analysis.Control.NonIdealRelay.IsOn` with thresholds `α₁ < α₂` and initial state on
exactly when `ν₀ = 1` is on at `t`, and `0` otherwise.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (7). -/
theorem relay_eq_ite_isOn {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (hα : α.1 < α.2)
    (hν : ν₀ = 0 ∨ ν₀ = 1) (hI : ContinuousOn I (Icc 0 t)) :
    relay I α ν₀ t =
      if MathlibExt.Analysis.Control.NonIdealRelay.IsOn α.1 α.2 (decide (ν₀ = 1)) I t then 1
      else 0 := by
  open MathlibExt.Analysis.Control.NonIdealRelay in
  have hiff := not_isOn_iff (r₀ := decide (ν₀ = 1)) hα hI
  by_cases hoff : ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2
  · have hn : ¬ IsOn α.1 α.2 (decide (ν₀ = 1)) I t := hiff.2 (Or.inl hoff)
    simp only [relay, hoff, hn, ↓reduceIte]
  by_cases hon : ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ
  · have hy : IsOn α.1 α.2 (decide (ν₀ = 1)) I t := Or.inl hon
    simp only [relay, hoff, hon, hy, ↓reduceIte]
  rcases hν with rfl | rfl
  · have hn : ¬ IsOn α.1 α.2 (decide ((0 : ℝ) = 1)) I t := by
      rintro (h | ⟨h, -⟩)
      · exact hon h
      · norm_num at h
    simp only [relay, hoff, hon, hn, ↓reduceIte]
  · have hy : IsOn α.1 α.2 true I t := by
      by_contra hn
      rcases hiff.1 (by simpa using hn) with h | ⟨h, -⟩
      · exact hoff h
      · norm_num at h
    simp only [relay, hoff, hon, ↓reduceIte, decide_true, hy]

/-- **Measurability of the Preisach plane.** The plane `Π` is a measurable set.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (24). -/
theorem measurableSet_plane : MeasurableSet plane :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

private lemma nullMeasurableSet_of_isUpperSet {s : Set (ℝ × ℝ)} (hs : IsUpperSet s) :
    NullMeasurableSet s volume := by
  have hmono : Monotone (MeasurableEquiv.finTwoArrow (α := ℝ)) := fun f g hfg =>
    Prod.mk_le_mk.2 ⟨hfg 0, hfg 1⟩
  have h := ((hs.preimage hmono).ordConnected).nullMeasurableSet
  have := h.preimage (volume_preserving_finTwoArrow ℝ).symm.quasiMeasurePreserving
  simpa [Set.preimage_preimage] using this

private lemma nullMeasurableSet_of_isLowerSet {s : Set (ℝ × ℝ)} (hs : IsLowerSet s) :
    NullMeasurableSet s volume := by
  have hmono : Monotone (MeasurableEquiv.finTwoArrow (α := ℝ)) := fun f g hfg =>
    Prod.mk_le_mk.2 ⟨hfg 0, hfg 1⟩
  have h := ((hs.preimage hmono).ordConnected).nullMeasurableSet
  have := h.preimage (volume_preserving_finTwoArrow ℝ).symm.quasiMeasurePreserving
  simpa [Set.preimage_preimage] using this

/-- **Measurability of relay states.** If the initial state `ν` is almost everywhere measurable on
`Π`, then so is `α ↦ ν_α(t)` at each time `t`: the set of switched-off relays is an upper set and
the set of switched-on relays a lower set of the plane, and such sets are null-measurable.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, the paragraph after eq. (13). -/
theorem aemeasurable_relay {I : ℝ → ℝ} {ν : ℝ × ℝ → ℝ} (hν : AEMeasurable ν (volume.restrict plane))
    (t : ℝ) : AEMeasurable (fun α => relay I α (ν α) t) (volume.restrict plane) := by
  set A := {α : ℝ × ℝ | ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2} with hAdef
  set B := {α : ℝ × ℝ | ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ} with hBdef
  have hAu : IsUpperSet A := by
    intro a b hab ha
    obtain ⟨s, hs, h1, h1'⟩ := ha
    exact ⟨s, hs, h1.trans hab.1, fun τ hτ => (h1' τ hτ).trans_le hab.2⟩
  have hBl : IsLowerSet B := by
    intro a b hab ha
    obtain ⟨s, hs, h1, h1'⟩ := ha
    exact ⟨s, hs, hab.2.trans h1, fun τ hτ => hab.1.trans_lt (h1' τ hτ)⟩
  have hA : NullMeasurableSet A (volume.restrict plane) :=
    (nullMeasurableSet_of_isUpperSet hAu).mono Measure.restrict_le_self
  have hB : NullMeasurableSet B (volume.restrict plane) :=
    (nullMeasurableSet_of_isLowerSet hBl).mono Measure.restrict_le_self
  have h1 : AEMeasurable (B.indicator fun _ => (1 : ℝ)) (volume.restrict plane) :=
    (aemeasurable_indicator_iff₀ hB).2 aemeasurable_const
  have h2 : AEMeasurable ((A ∪ B)ᶜ.indicator ν) (volume.restrict plane) :=
    (aemeasurable_indicator_iff₀ (hA.union hB).compl).2 hν.restrict
  refine (h1.add h2).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
  have hex := not_off_and_on (I := I) (t := t) hα.2.1
  simp only [Pi.add_apply]
  by_cases ha : α ∈ A
  · have hb : α ∉ B := fun hb => hex ⟨ha, hb⟩
    have ha' : ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := ha
    rw [Set.indicator_of_notMem hb,
      Set.indicator_of_notMem (show α ∉ (A ∪ B)ᶜ from fun h => h (Or.inl ha))]
    simp only [relay, ha', ↓reduceIte, add_zero]
  · have ha' : ¬ ∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2 := ha
    by_cases hb : α ∈ B
    · have hb' : ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ := hb
      rw [Set.indicator_of_mem hb,
        Set.indicator_of_notMem (show α ∉ (A ∪ B)ᶜ from fun h => h (Or.inr hb))]
      simp only [relay, ha', hb', ↓reduceIte, add_zero]
    · have hb' : ¬ ∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ := hb
      rw [Set.indicator_of_notMem hb,
        Set.indicator_of_mem (show α ∈ (A ∪ B)ᶜ from fun h => h.elim ha hb)]
      simp only [relay, ha', hb', ↓reduceIte, zero_add]


/-- **Parameters of the SIR model with Preisach vaccination.** The transmission rate `β`, the
recovery rate `γ`, the birth and death rate `μ`, the base vaccination rate `vNat` and the Preisach
density `q`, which is measurable, positive on `Π` and bounded above on `Π` by `qMax`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (3) and (13). -/
structure Params where
  /-- Transmission rate `β`. -/
  β : ℝ
  /-- Recovery rate `γ`. -/
  γ : ℝ
  /-- Birth and death rate `μ`. -/
  μ : ℝ
  /-- Base vaccination rate `vNat`. -/
  vNat : ℝ
  /-- Density `q` of the relay weights on the Preisach plane. -/
  q : ℝ × ℝ → ℝ
  /-- An upper bound for `q` on the Preisach plane. -/
  qMax : ℝ
  /-- The transmission rate is positive. -/
  β_pos : 0 < β
  /-- The recovery rate is positive. -/
  γ_pos : 0 < γ
  /-- The birth and death rate is positive. -/
  μ_pos : 0 < μ
  /-- The base vaccination rate is nonnegative. -/
  vNat_nonneg : 0 ≤ vNat
  /-- The density is measurable. -/
  measurable_q : Measurable q
  /-- The density is positive on the Preisach plane. -/
  q_pos : ∀ α ∈ plane, 0 < q α
  /-- The density is bounded by `qMax` on the Preisach plane. -/
  q_le : ∀ α ∈ plane, q α ≤ qMax

namespace Params

variable (P : Params)

/-- **Removal rate.** The rate `δ = γ + μ` at which infected individuals leave the infected class.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (3). -/
def δ : ℝ := P.γ + P.μ

/-- **Basic reproduction number.** The number `R₀ = β μ / (δ (μ + vNat))`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (26) and (29). -/
noncomputable def R0 : ℝ := P.β * P.μ / (P.δ * (P.μ + P.vNat))

private theorem δ_pos : 0 < P.δ := add_pos P.γ_pos P.μ_pos

private theorem μ_lt_δ : P.μ < P.δ := by unfold δ; linarith [P.γ_pos]

private theorem half_mem_plane : ((0 : ℝ), (1 / 2 : ℝ)) ∈ plane := by
  refine ⟨le_rfl, by norm_num, by norm_num⟩

private theorem qMax_nonneg : 0 ≤ P.qMax :=
  (P.q_pos _ half_mem_plane).le.trans (P.q_le _ half_mem_plane)

end Params

/-- **Initial state of the Preisach operator.** A function `ν` on threshold pairs is an initial
state compatible with the input value `x` if it is almost everywhere measurable on `Π` and, for
every `α ∈ Π`, the value `ν α` is compatible with `x` (`IsCompatible`). The source asks for a
measurable state; the integral in `preisach` only sees its almost-everywhere class.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (5), (6) and (13). -/
def IsInitialState (ν : ℝ × ℝ → ℝ) (x : ℝ) : Prop :=
  AEMeasurable ν (volume.restrict plane) ∧ ∀ α ∈ plane, IsCompatible x α (ν α)

/-- **Phase domain.** The set `D = {(I, S) : I > 0, S > 0, S + I ≤ 1}`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (4). -/
def domain : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 ≤ 1}

/-- **Solution of the SIR model with Preisach vaccination.** The densities `I` and `S` solve
`I' = β I S - δ I` and `S' = -β I S - v(t) S - μ S + μ` at every `t ≥ 0` (derivatives within
`[0, ∞)`, so one-sided at `t = 0`), where `v(t)` is the output of the Preisach operator (`preisach`)
on the input `I` with initial state `ν`; the initial point `(I 0, S 0)` lies in `D` and `ν` is an
initial state compatible with `I 0`. Existence and uniqueness of solutions are not proved here.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (3), (4) and (13). -/
structure IsSolution (P : Params) (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ) : Prop where
  /-- The initial state of the Preisach operator is compatible with `I 0`. -/
  initialState : IsInitialState ν (I 0)
  /-- The initial point lies in the phase domain. -/
  mem_domain : (I 0, S 0) ∈ domain
  /-- The equation for the infected density. -/
  hasDerivWithinAt_I : ∀ t, 0 ≤ t →
    HasDerivWithinAt I (P.β * I t * S t - P.δ * I t) (Ici 0) t
  /-- The equation for the susceptible density. -/
  hasDerivWithinAt_S : ∀ t, 0 ≤ t →
    HasDerivWithinAt S (-(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ)
      (Ici 0) t

private theorem relay_nonneg {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (hν : ν₀ = 0 ∨ ν₀ = 1) :
    0 ≤ relay I α ν₀ t := by
  rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := t) hν with h | h <;> simp [h]

private theorem relay_le_one {I : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (hν : ν₀ = 0 ∨ ν₀ = 1) :
    relay I α ν₀ t ≤ 1 := by
  rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := t) hν with h | h <;> simp [h]

/-- **Lower bound of the Preisach output.** If `q ≥ 0` on `Π` and `ν` takes values in `{0, 1}` on
`Π`, the output is at least `vNat`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (13). -/
theorem le_preisach {q : ℝ × ℝ → ℝ} {vNat : ℝ} {ν : ℝ × ℝ → ℝ} {I : ℝ → ℝ} {t : ℝ}
    (hq : ∀ α ∈ plane, 0 ≤ q α) (hν : ∀ α ∈ plane, ν α = 0 ∨ ν α = 1) :
    vNat ≤ preisach q vNat ν I t := by
  unfold preisach
  have := setIntegral_nonneg (f := fun α => q α * relay I α (ν α) t) (μ := volume)
    measurableSet_plane fun α hα =>
    mul_nonneg (hq α hα) (relay_nonneg (I := I) (t := t) (hν α hα))
  linarith

private theorem volume_real_box (x : ℝ) (hx : 0 ≤ x) :
    volume.real (Ico 0 x ×ˢ Icc (0 : ℝ) 1) = x := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  simp [hx]

/-- **Upper bound of the Preisach output.** If `0 ≤ q ≤ M` on `Π`, `ν` takes values in `{0, 1}` on
`Π`, `t ≥ 0` and `I t ≥ 0`, then the output at `t` is at most `vNat + M I(t)`: only relays with
`α₁ < I(t)` can be on. The source's bound (68) has the constant `K` of (16) in place of `M`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (16) and (68). -/
theorem preisach_le {q : ℝ × ℝ → ℝ} {vNat M : ℝ} {ν : ℝ × ℝ → ℝ} {I : ℝ → ℝ} {t : ℝ}
    (hq : ∀ α ∈ plane, 0 ≤ q α ∧ q α ≤ M) (hν : ∀ α ∈ plane, ν α = 0 ∨ ν α = 1) (ht : 0 ≤ t)
    (hI : 0 ≤ I t) : preisach q vNat ν I t ≤ vNat + M * I t := by
  unfold preisach
  have hM : 0 ≤ M := (hq _ Params.half_mem_plane).1.trans (hq _ Params.half_mem_plane).2
  set Bx := Ico 0 (I t) ×ˢ Icc (0 : ℝ) 1 with hBx
  have hBm : MeasurableSet Bx := measurableSet_Ico.prod measurableSet_Icc
  have hfin : volume Bx ≠ ⊤ := by
    rw [hBx, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hg : Integrable (Bx.indicator fun _ => M) (volume.restrict plane) :=
    ((integrable_indicator_iff hBm).2 (integrableOn_const hfin)).restrict
  have hle : ∫ α in plane, q α * relay I α (ν α) t ≤ ∫ α in plane, Bx.indicator (fun _ => M) α := by
    refine integral_mono_of_nonneg ?_ hg ?_
    · filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
      exact mul_nonneg (hq α hα).1 (relay_nonneg (hν α hα))
    · filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
      rcases lt_or_ge α.1 (I t) with hlt | hge
      · have hmem : α ∈ Bx := ⟨⟨hα.1, hlt⟩, ⟨by linarith [hα.1, hα.2.1], hα.2.2⟩⟩
        rw [Set.indicator_of_mem hmem]
        calc q α * relay I α (ν α) t ≤ q α * 1 :=
              mul_le_mul_of_nonneg_left (relay_le_one (hν α hα)) (hq α hα).1
          _ ≤ M := by rw [mul_one]; exact (hq α hα).2
      · rw [relay_eq_zero_of_le ht hge, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => hM) _
  have heq : ∫ α in plane, Bx.indicator (fun _ => M) α = volume.real (plane ∩ Bx) * M := by
    rw [setIntegral_indicator hBm, setIntegral_const, smul_eq_mul]
  have hmono : volume.real (plane ∩ Bx) ≤ volume.real Bx :=
    measureReal_mono Set.inter_subset_right hfin
  have hbox := volume_real_box _ hI
  have : ∫ α in plane, q α * relay I α (ν α) t ≤ I t * M := by
    rw [← hbox]
    calc ∫ α in plane, q α * relay I α (ν α) t ≤ ∫ α in plane, Bx.indicator (fun _ => M) α := hle
      _ = volume.real (plane ∩ Bx) * M := heq
      _ ≤ volume.real Bx * M := mul_le_mul_of_nonneg_right hmono hM
  linarith

private lemma fence {f f' B B' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici a) t)
    (hB : ∀ t, a ≤ t → HasDerivWithinAt B (B' t) (Ici a) t) (h0 : f a ≤ B a)
    (hbd : ∀ t ∈ Ico a b, f t = B t → f' t < B' t) : ∀ t ∈ Icc a b, f t ≤ B t := by
  have hcont : ∀ (g g' : ℝ → ℝ), (∀ t, a ≤ t → HasDerivWithinAt g (g' t) (Ici a) t) →
      ContinuousOn g (Icc a b) := fun g g' hg x hx =>
    (hg x hx.1).continuousWithinAt.mono fun y hy => hy.1
  exact image_le_of_deriv_right_lt_deriv_boundary' (hcont f f' hf)
    (fun x hx => (hf x hx.1).mono (Ici_subset_Ici.2 hx.1)) h0 (hcont B B' hB)
    (fun x hx => (hB x hx.1).mono (Ici_subset_Ici.2 hx.1)) hbd

namespace IsSolution

variable {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}

private theorem continuousOn_I (h : IsSolution P ν I S) : ContinuousOn I (Ici 0) := fun t ht =>
  (h.hasDerivWithinAt_I t ht).continuousWithinAt

private theorem continuousOn_S (h : IsSolution P ν I S) : ContinuousOn S (Ici 0) := fun t ht =>
  (h.hasDerivWithinAt_S t ht).continuousWithinAt

private theorem initial_zero_or_one (h : IsSolution P ν I S) : ∀ α ∈ plane, ν α = 0 ∨ ν α = 1 :=
  fun α hα => (h.initialState.2 α hα).1

private theorem vNat_le_rate (h : IsSolution P ν I S) (t : ℝ) :
    P.vNat ≤ preisach P.q P.vNat ν I t :=
  le_preisach (fun α hα => (P.q_pos α hα).le) h.initial_zero_or_one

private theorem S_nonneg (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S t := by
  have := fence (f := fun t => -S t) (B := fun _ => 0) (B' := fun _ => 0)
    (fun t ht => (h.hasDerivWithinAt_S t ht).neg) (fun _ _ => hasDerivWithinAt_const _ _ _)
    (by simp only [Left.neg_nonpos_iff]; exact h.mem_domain.2.1.le)
    (b := t) (fun s _ heq => by
      have : S s = 0 := by linarith
      simp only [this, mul_zero, sub_zero, neg_zero, neg_add_rev]
      linarith [P.μ_pos]) t ⟨ht, le_rfl⟩
  linarith

private theorem S_pos (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) : 0 < S t := by
  rcases ht.lt_or_eq with ht | rfl
  · refine (h.S_nonneg ht.le).lt_of_ne fun h0 => ?_
    have hd := (h.hasDerivWithinAt_S t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hmin : IsLocalMin S t := by
      filter_upwards [Ici_mem_nhds ht] with y hy
      rw [← h0]; exact h.S_nonneg hy
    have := hmin.hasDerivAt_eq_zero hd
    rw [← h0] at this
    simp only [mul_zero, sub_zero, neg_zero, zero_add] at this
    linarith [P.μ_pos]
  · exact h.mem_domain.2.1

private theorem I_pos (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) : 0 < I t := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuousOn_S.mono (fun x hx => hx.1 : Icc 0 t ⊆ Ici 0))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl, ht⟩)
  set K := P.β * A + P.δ + 1
  have hK : 0 < K := by have := P.δ_pos; have := P.β_pos; nlinarith
  have key : ∀ r, 0 ≤ r → r ≤ t → I 0 * exp (-K * r) ≤ I r := by
    intro r hr hrt
    -- compare `-I` with `-I 0 e^{-K r}` on `[0, r]`
    have := fence (f := fun s => -I s) (B := fun s => -(I 0 * exp (-K * s)))
      (f' := fun s => -(P.β * I s * S s - P.δ * I s))
      (B' := fun s => -(I 0 * (exp (-K * s) * (-K * 1))))
      (fun s hs => (h.hasDerivWithinAt_I s hs).neg)
      (fun s _ => ((((hasDerivAt_id s).const_mul (-K)).exp.const_mul (I 0)).neg).hasDerivWithinAt)
      (by simp) (b := t) ?_ r ⟨hr, hrt⟩
    · linarith
    · intro s hs heq
      have hIs : I s = I 0 * exp (-K * s) := by linarith
      have hIpos : 0 < I s := hIs ▸ mul_pos h.mem_domain.1 (exp_pos _)
      have hS := hA s (Ico_subset_Icc_self hs)
      rw [Real.norm_eq_abs, abs_le] at hS
      have hB' : -(I 0 * (exp (-K * s) * (-K * 1))) = K * I s := by rw [hIs]; ring
      rw [hB']
      have : 0 ≤ I s * (P.β * (A + S s)) :=
        mul_nonneg hIpos.le (mul_nonneg P.β_pos.le (by linarith))
      nlinarith
  have := key t ht le_rfl
  have : 0 < I 0 * exp (-K * t) := mul_pos h.mem_domain.1 (exp_pos _)
  linarith

end IsSolution

namespace IsSolution

variable {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}

private theorem add_le_one (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) : I t + S t ≤ 1 := by
  have := fence (f := fun s => I s + S s) (B := fun _ => 1) (B' := fun _ => 0)
    (fun s hs => (h.hasDerivWithinAt_I s hs).add (h.hasDerivWithinAt_S s hs))
    (fun _ _ => hasDerivWithinAt_const _ _ _) h.mem_domain.2.2 (b := t)
    (fun s hs heq => by
      have hI := h.I_pos hs.1
      have hS := h.S_nonneg hs.1
      have hv := (P.vNat_nonneg).trans (h.vNat_le_rate s)
      have hS' : S s = 1 - I s := by linarith
      have : 0 ≤ preisach P.q P.vNat ν I s * S s := mul_nonneg hv hS
      have hγ := P.γ_pos
      unfold Params.δ
      rw [hS'] at this ⊢
      nlinarith) t ⟨ht, le_rfl⟩
  exact this

/-- **Invariance of the phase domain.** Along a solution, `(I t, S t)` stays in `D` for every
`t ≥ 0`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (4) and the remark after it. -/
theorem mem_domain_of_nonneg (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) :
    (I t, S t) ∈ domain :=
  ⟨h.I_pos ht, h.S_pos ht, h.add_le_one ht⟩

private theorem I_le_one (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) : I t ≤ 1 := by
  linarith [h.add_le_one ht, h.S_pos ht]

private theorem S_lt_one (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) : S t < 1 := by
  linarith [h.add_le_one ht, h.I_pos ht]

private theorem rate_le (h : IsSolution P ν I S) {t : ℝ} (ht : 0 ≤ t) :
    preisach P.q P.vNat ν I t ≤ P.vNat + P.qMax * I t :=
  preisach_le (fun α hα => ⟨(P.q_pos α hα).le, P.q_le α hα⟩) h.initial_zero_or_one ht
    (h.I_pos ht).le

private theorem hasDerivAt_I (h : IsSolution P ν I S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt I (P.β * I t * S t - P.δ * I t) t :=
  (h.hasDerivWithinAt_I t ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem hasDerivAt_S (h : IsSolution P ν I S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt S (-(P.β * I t * S t) - preisach P.q P.vNat ν I t * S t - P.μ * S t + P.μ) t :=
  (h.hasDerivWithinAt_S t ht.le).hasDerivAt (Ici_mem_nhds ht)

end IsSolution

/-- **Vaccination rate of a relay state.** For a state `ν` of the Preisach operator, the rate
`vNat + ∬_Π ν_α q(α) dα₁ dα₂`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (28). -/
noncomputable def stateRate (P : Params) (ν : ℝ × ℝ → ℝ) : ℝ :=
  P.vNat + ∫ α in plane, P.q α * ν α

/-- **Endemic equilibrium.** A pair `(x, ν)` of an infected density `x > 0` and an initial state `ν`
of the Preisach operator compatible with `x` (`IsInitialState`) such that
`x = μ / δ - (μ + v⁰) / β`, where `v⁰ = stateRate P ν`; the susceptible density at the
equilibrium is `δ / β`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (27)–(28). -/
def IsEndemicEquilibrium (P : Params) (x : ℝ) (ν : ℝ × ℝ → ℝ) : Prop :=
  IsInitialState ν x ∧ 0 < x ∧ x = P.μ / P.δ - (P.μ + stateRate P ν) / P.β

/-- **Preisach output under a constant input.** If every `ν α` with `α ∈ Π` is compatible with the
constant input value `c`, the output at each `t ≥ 0` is `vNat + ∬_Π q(α) ν(α) dα`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (13) and (28). -/
theorem preisach_const {q : ℝ × ℝ → ℝ} {vNat c t : ℝ} {ν : ℝ × ℝ → ℝ} (ht : 0 ≤ t)
    (hν : ∀ α ∈ plane, IsCompatible c α (ν α)) :
    preisach q vNat ν (fun _ => c) t = vNat + ∫ α in plane, q α * ν α := by
  unfold preisach
  congr 1
  refine setIntegral_congr_fun measurableSet_plane fun α hα => ?_
  simp only [relay_const hα.2.1 ht (hν α hα)]

private theorem vNat_le_stateRate (P : Params) {ν : ℝ × ℝ → ℝ}
    (hν : ∀ α ∈ plane, ν α = 0 ∨ ν α = 1) :
    P.vNat ≤ stateRate P ν := by
  unfold stateRate
  have := setIntegral_nonneg (f := fun α => P.q α * ν α) (μ := volume) measurableSet_plane
    fun α hα => mul_nonneg (P.q_pos α hα).le (by rcases hν α hα with h | h <;> simp [h])
  linarith

/-- **Endemic equilibria are stationary solutions.** If `(x, ν)` is an endemic equilibrium, the
constant densities `I ≡ x` and `S ≡ δ / β` with initial state `ν` form a solution.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (27)–(28). -/
theorem isSolution_const {P : Params} {x : ℝ} {ν : ℝ × ℝ → ℝ} (hE : IsEndemicEquilibrium P x ν) :
    IsSolution P ν (fun _ => x) (fun _ => P.δ / P.β) := by
  obtain ⟨hν, hx, hxe⟩ := hE
  have hβ := P.β_pos
  have hδ := P.δ_pos
  have hμ := P.μ_pos
  have hγ := P.γ_pos
  have hv := vNat_le_stateRate P fun α hα => (hν.2 α hα).1
  have hv0 := P.vNat_nonneg
  have hrate : ∀ t, 0 ≤ t → preisach P.q P.vNat ν (fun _ => x) t = stateRate P ν :=
    fun t ht => preisach_const ht hν.2
  have hxβ : x * P.β = P.β * P.μ / P.δ - (P.μ + stateRate P ν) := by
    rw [hxe]; field_simp
  have hβδ : P.δ < P.β := by
    by_contra hle
    push Not at hle
    have : P.β * P.μ / P.δ ≤ P.μ := by
      rw [div_le_iff₀ hδ]; nlinarith
    nlinarith
  refine ⟨hν, ⟨hx, div_pos hδ hβ, ?_⟩, fun t _ => ?_, fun t ht => ?_⟩
  · have : x + P.δ / P.β = (x * P.β + P.δ) / P.β := by field_simp
    rw [this, div_le_one hβ, hxβ]
    have hγδ : P.δ = P.γ + P.μ := rfl
    have : P.β * P.μ / P.δ ≤ P.β + P.μ - P.δ := by
      rw [div_le_iff₀ hδ]; rw [hγδ]; nlinarith
    linarith
  · refine (hasDerivWithinAt_const t _ x).congr_deriv ?_
    field_simp; ring
  · refine (hasDerivWithinAt_const t _ (P.δ / P.β)).congr_deriv ?_
    rw [hrate t ht]
    have : stateRate P ν = P.β * P.μ / P.δ - P.μ - x * P.β := by linarith
    rw [this]
    field_simp
    ring

/-- **Stationary solutions are endemic equilibria.** If the constant densities `I ≡ x` and `S ≡ s`
with initial state `ν` form a solution, then `s = δ / β` and `(x, ν)` is an endemic equilibrium.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (27)–(28). -/
theorem IsSolution.isEndemicEquilibrium_of_const {P : Params} {x s : ℝ} {ν : ℝ × ℝ → ℝ}
    (h : IsSolution P ν (fun _ => x) (fun _ => s)) :
    s = P.δ / P.β ∧ IsEndemicEquilibrium P x ν := by
  have hx : 0 < x := h.mem_domain.1
  have hβ := P.β_pos
  have hδ := P.δ_pos
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 (Set.mem_Ici.2 le_rfl)
  have h1 := hu.eq_deriv _ (h.hasDerivWithinAt_I 0 le_rfl) (hasDerivWithinAt_const 0 _ x)
  have h2 := hu.eq_deriv _ (h.hasDerivWithinAt_S 0 le_rfl) (hasDerivWithinAt_const 0 _ s)
  rw [preisach_const le_rfl h.initialState.2] at h2
  have hs : s = P.δ / P.β := by
    field_simp
    have : x * (P.β * s - P.δ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  refine ⟨hs, h.initialState, hx, ?_⟩
  rw [hs] at h2
  unfold stateRate
  field_simp at h2 ⊢
  linarith

private theorem volume_plane_ne_top : volume plane ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (show plane ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
    fun α hα => ⟨⟨hα.1, by linarith [hα.2.1, hα.2.2]⟩, ⟨by linarith [hα.1, hα.2.1], hα.2.2⟩⟩))
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **Relay states at zero infection.** An initial state compatible with the input value `0`
vanishes on `Π`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, the paragraph after eq. (24). -/
theorem eq_zero_of_isInitialState_zero {ν : ℝ × ℝ → ℝ} (h : IsInitialState ν 0) :
    ∀ α ∈ plane, ν α = 0 := fun α hα => (h.2 α hα).2.1 hα.1

/-- **Infection-free equilibrium.** The constant densities `I ≡ 0` and `S ≡ μ / (μ + vNat)` with all
relays in state `0` satisfy both equations of the model at every `t ≥ 0`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (25). -/
theorem infectionFree_isEquilibrium (P : Params) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun _ => (0 : ℝ))
        (P.β * 0 * (P.μ / (P.μ + P.vNat)) - P.δ * 0) (Ici 0) t ∧
      HasDerivWithinAt (fun _ => P.μ / (P.μ + P.vNat))
        (-(P.β * 0 * (P.μ / (P.μ + P.vNat))) -
          preisach P.q P.vNat (fun _ => 0) (fun _ => 0) t * (P.μ / (P.μ + P.vNat)) -
          P.μ * (P.μ / (P.μ + P.vNat)) + P.μ) (Ici 0) t := by
  have hc : ∀ α ∈ plane, IsCompatible 0 α ((fun _ => (0 : ℝ)) α) := fun α hα =>
    ⟨Or.inl rfl, fun _ => rfl, fun h => absurd h (by linarith [hα.1, hα.2.1])⟩
  rw [preisach_const ht hc]
  have hpos : 0 < P.μ + P.vNat := by linarith [P.μ_pos, P.vNat_nonneg]
  refine ⟨(hasDerivWithinAt_const t _ 0).congr_deriv (by ring),
    (hasDerivWithinAt_const t _ _).congr_deriv ?_⟩
  simp only [mul_zero, integral_zero, add_zero]
  field_simp
  ring

/-- **Existence of an endemic equilibrium.** If `R₀ > 1`, there is an endemic equilibrium. The proof
takes the state with `ν_α = 1` exactly when `α₂ ≤ x` and applies the intermediate value theorem in
`x`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (26)–(28). -/
theorem exists_isEndemicEquilibrium (P : Params) (hR : 1 < P.R0) :
    ∃ x ν, IsEndemicEquilibrium P x ν := by
  have hβ := P.β_pos
  have hδ := P.δ_pos
  have hμ := P.μ_pos
  have hv0 := P.vNat_nonneg
  have : IsFiniteMeasure (volume.restrict plane) :=
    isFiniteMeasure_restrict.2 volume_plane_ne_top
  set F : ℝ → ℝ × ℝ → ℝ := fun c α => P.q α * (if α.2 ≤ c then 1 else 0) with hF
  set w : ℝ → ℝ := fun c => ∫ α in plane, F c α with hw
  have hmeasF : ∀ c, Measurable (F c) := fun c =>
    P.measurable_q.mul (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)
  have hcont : Continuous w := by
    refine continuous_iff_continuousAt.2 fun c₀ => ?_
    refine continuousAt_of_dominated (bound := fun _ => P.qMax)
      (Eventually.of_forall fun c => (hmeasF c).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun c => ?_
      filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
      have h0 := (P.q_pos α hα).le
      have h1 := P.q_le α hα
      simp only [hF, Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_nonneg h0, h1, P.qMax_nonneg]
    · have hnull : volume {α : ℝ × ℝ | α.2 = c₀} = 0 := by
        have : {α : ℝ × ℝ | α.2 = c₀} = univ ×ˢ {c₀} := by ext α; simp
        rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      have hae : ∀ᵐ α ∂(volume.restrict plane), α.2 ≠ c₀ := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]; simpa using hnull
      filter_upwards [hae] with α hα
      rcases lt_or_gt_of_ne hα with hlt | hgt
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => P.q α * 1) c₀).congr ?_
        filter_upwards [lt_mem_nhds hlt] with c hc
        simp [hF, hc.le]
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => P.q α * 0) c₀).congr ?_
        filter_upwards [gt_mem_nhds hgt] with c hc
        simp [hF, not_le.2 hc]
  set g : ℝ → ℝ := fun c => c - (P.μ / P.δ - (P.μ + (P.vNat + w c)) / P.β) with hg
  have hw0 : w 0 = 0 := by
    simp only [hw, hF]
    rw [setIntegral_congr_fun measurableSet_plane (g := fun _ => (0 : ℝ)) fun α hα => by
      simp [not_le.2 (show (0 : ℝ) < α.2 by linarith [hα.1, hα.2.1])]]
    simp
  have hw1 : 0 ≤ w 1 := setIntegral_nonneg measurableSet_plane fun α hα =>
    mul_nonneg (P.q_pos α hα).le (by split_ifs <;> norm_num)
  have hR' : P.δ * (P.μ + P.vNat) < P.β * P.μ := by
    have hpos : 0 < P.δ * (P.μ + P.vNat) := by positivity
    have := hR; unfold Params.R0 at this
    rwa [one_lt_div hpos] at this
  have hg0 : g 0 < 0 := by
    simp only [hg, hw0, add_zero, zero_sub, neg_sub]
    rw [sub_neg, div_lt_div_iff₀ hβ hδ]; nlinarith
  have hg1 : 0 < g 1 := by
    simp only [hg]
    have : P.μ / P.δ < 1 := (div_lt_one hδ).2 P.μ_lt_δ
    have : 0 ≤ (P.μ + (P.vNat + w 1)) / P.β := by positivity
    linarith
  have hgcont : ContinuousOn g (Icc 0 1) :=
    (continuous_id.sub (continuous_const.sub
      ((continuous_const.add (continuous_const.add hcont)).div_const _))).continuousOn
  obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc (f := g) zero_le_one hgcont ⟨hg0.le, hg1.le⟩
  have hc0 : 0 < c := by
    rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hgc; linarith
  refine ⟨c, fun α => if α.2 ≤ c then 1 else 0, ⟨?_, fun α hα => ?_⟩, hc0, ?_⟩
  · exact (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
      measurable_const).aemeasurable
  · refine ⟨?_, fun h => ?_, fun h => by simp [h]⟩
    · change (if α.2 ≤ c then (1 : ℝ) else 0) = 0 ∨ (if α.2 ≤ c then (1 : ℝ) else 0) = 1
      split_ifs <;> simp
    simp [not_le.2 (show c < α.2 by linarith [hα.2.1])]
  · simp only [hg] at hgc
    unfold stateRate
    simp only [hw, hF] at hgc
    linarith

/-- **Korobeinikov-type Lyapunov function.** For a branch `v` of the vaccination response and an
equilibrium `(I*, S*)`, the function
`V(I, S) = S - S* log (S / S*) + I - I* log (I / I*) + (1 / β) ∫_{I*}^{I} (v(i) - v(I*)) / i di`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eq. (32). -/
noncomputable def lyapunov (β Is Ss : ℝ) (v : ℝ → ℝ) (x s : ℝ) : ℝ :=
  s - Ss * log (s / Ss) + x - Is * log (x / Is) + 1 / β * ∫ i in Is..x, (v i - v Is) / i

/-- **Derivative of the Lyapunov function.** Let `β, δ, I* > 0`, `S* = δ / β`, let `v` be continuous
on `(0, ∞)` with `μ (1 - S*) - β S* I* = S* v(I*)`, and let `I` and `S` be positive at `t` and solve
`I' = β I S - δ I`, `S' = -β I S - v(I) S - μ S + μ` there. Then the Lyapunov function `V` has
derivative `-μ (S - S*)² / (S* S)` along `(I, S)` at `t`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (30)–(33). -/
theorem hasDerivAt_lyapunov {β δ μ Is t : ℝ} {v I S : ℝ → ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hIs : 0 < Is) (hv : ContinuousOn v (Ioi 0))
    (heq : μ * (1 - δ / β) - β * (δ / β) * Is = δ / β * v Is) (hIt : 0 < I t) (hSt : 0 < S t)
    (hI : HasDerivAt I (β * I t * S t - δ * I t) t)
    (hS : HasDerivAt S (-(β * I t * S t) - v (I t) * S t - μ * S t + μ) t) :
    HasDerivAt (fun τ => lyapunov β Is (δ / β) v (I τ) (S τ))
      (-(μ * (S t - δ / β) ^ 2 / (δ / β * S t))) t := by
  set Ss := δ / β with hSs
  have hSs0 : 0 < Ss := div_pos hδ hβ
  have hg : ContinuousOn (fun i => (v i - v Is) / i) (Ioi 0) :=
    (hv.sub continuousOn_const).div continuousOn_id fun i hi => ne_of_gt hi
  have hsub : uIcc Is (I t) ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le (lt_min hIs hIt) hy.1
  have hint : HasDerivAt (fun x => ∫ i in Is..x, (v i - v Is) / i) ((v (I t) - v Is) / I t)
      (I t) :=
    intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter isOpen_Ioi _ hIt) (hg.continuousAt (Ioi_mem_nhds hIt))
  have d := ((((hS.fun_sub (((hS.div_const Ss).log (div_pos hSt hSs0).ne').const_mul Ss)).fun_add
    hI).fun_sub (((hI.div_const Is).log (div_pos hIt hIs).ne').const_mul Is)).fun_add
    ((hint.comp t hI).const_mul (1 / β)))
  refine d.congr_deriv ?_
  have hδ' : δ = β * Ss := by rw [hSs]; field_simp
  have hvIs : v Is = μ / Ss - μ - β * Is := by
    field_simp
    linarith
  rw [hvIs, hδ']
  field_simp
  ring

open MathlibExt.Analysis.ODE.ComparisonBounds in
private lemma tendsto_of_relax {f c : ℝ → ℝ} {μ c₁ T : ℝ} (hc₁ : 0 < c₁)
    (hf : ∀ t, T ≤ t → HasDerivAt f (μ - c t * f t) t) (hc : Tendsto c atTop (𝓝 c₁)) :
    Tendsto f atTop (𝓝 (μ / c₁)) := by
  set L := μ / c₁ with hL
  rw [Metric.tendsto_nhds]
  intro ε hε
  set lam := c₁ / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set η := min (c₁ / 2) (ε * c₁ / (8 * (|L| + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.1 hc η hη0
  set t0 := max T T1 with ht0
  set w : ℝ → ℝ := fun r => f (t0 + r) - L with hw
  set G := |L| * η with hG
  have hwd : ∀ r, 0 ≤ r → HasDerivAt w (-c (t0 + r) * w r + (μ - c (t0 + r) * L)) r := by
    intro r hr
    have := (hf (t0 + r) (by linarith [le_max_left T T1])).comp_const_add t0 r
    refine (this.sub_const L).congr_deriv ?_
    simp only [hw]; ring
  have ha : ∀ r, 0 ≤ r → lam ≤ c (t0 + r) := by
    intro r hr
    have h1 := hT1 (t0 + r) (by linarith [le_max_right T T1])
    rw [Real.dist_eq, abs_lt] at h1
    have : η ≤ c₁ / 2 := min_le_left _ _
    linarith
  have hgG : ∀ r, 0 ≤ r → |μ - c (t0 + r) * L| ≤ G := by
    intro r hr
    have h1 := hT1 (t0 + r) (by linarith [le_max_right T T1])
    rw [Real.dist_eq] at h1
    have : μ - c (t0 + r) * L = L * (c₁ - c (t0 + r)) := by rw [hL]; field_simp
    rw [this, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
  have hGl : G / lam < ε / 2 := by
    have h2 : η ≤ ε * c₁ / (8 * (|L| + 1)) := min_le_right _ _
    have hL0 := abs_nonneg L
    have h3 : G ≤ |L| * (ε * c₁ / (8 * (|L| + 1))) := mul_le_mul_of_nonneg_left h2 hL0
    have h4 : |L| * (ε * c₁ / (8 * (|L| + 1))) < ε / 2 * lam := by
      rw [hlam, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε hc₁]
    rw [div_lt_iff₀ hlam0]; linarith
  have hexp : Tendsto (fun r => |w 0| * exp (-lam * r)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hlam0)).const_mul |w 0|
    simpa [neg_mul, Function.comp_def] using this
  have hev2 : ∀ᶠ r in atTop, |w r| < ε := by
    filter_upwards [hexp.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 0]
      with r hr hr0
    linarith [abs_le_of_decay hlam0 hwd ha hgG hr0]
  have := (tendsto_atTop_add_const_right atTop (-t0) tendsto_id).eventually hev2
  filter_upwards [this] with t ht
  have e : t0 + (id t + -t0) = t := by simp only [id]; ring
  simp only [hw, e] at ht
  rwa [Real.dist_eq]

private lemma eq_zero_of_tendsto_deriv {f f' : ℝ → ℝ} {T L D : ℝ}
    (hf : ∀ t, T ≤ t → HasDerivAt f (f' t) t) (hL : Tendsto f atTop (𝓝 L))
    (hD : Tendsto f' atTop (𝓝 D)) : D = 0 := by
  by_contra hD0
  have hpos : 0 < |D| := abs_pos.2 hD0
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.1 hD (|D| / 2) (half_pos hpos)
  have hdiff : Tendsto (fun t => f (t + 1) - f t) atTop (𝓝 (L - L)) :=
    (hL.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hL
  rw [sub_self] at hdiff
  obtain ⟨t, ht1, ht2⟩ := ((hdiff.eventually (Metric.ball_mem_nhds 0 (half_pos hpos))).and
    (eventually_ge_atTop (max T T1))).exists
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one t)
    (fun x hx => (hf x (by linarith [hx.1, le_max_left T T1])).continuousAt.continuousWithinAt)
    (fun x hx => hf x (by linarith [hx.1, le_max_left T T1]))
  have h1 := hT1 ξ (by linarith [hξ.1, le_max_right T T1])
  rw [Real.dist_eq] at h1
  rw [Real.dist_eq, sub_zero] at ht1
  rw [add_sub_cancel_left, div_one] at hξeq
  rw [← hξeq] at ht1
  have := abs_sub_abs_le_abs_sub D (f' ξ)
  rw [abs_sub_comm] at this
  linarith

private lemma monotoneOn_Ici {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ici a))
    (hf : ∀ t, a < t → HasDerivAt f (f' t) t) (h : ∀ t, a < t → 0 ≤ f' t) :
    MonotoneOn f (Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hc
    (fun x hx => (hf x (by rwa [interior_Ici] at hx)).hasDerivWithinAt)
    (fun x hx => h x (by rwa [interior_Ici] at hx))

private lemma antitoneOn_Ici {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ici a))
    (hf : ∀ t, a < t → HasDerivAt f (f' t) t) (h : ∀ t, a < t → f' t ≤ 0) :
    AntitoneOn f (Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) hc
    (fun x hx => (hf x (by rwa [interior_Ici] at hx)).hasDerivWithinAt)
    (fun x hx => h x (by rwa [interior_Ici] at hx))

namespace IsSolution

variable {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}

private lemma hasDerivAt_S_relax (h : IsSolution P ν I S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt S (P.μ - (P.β * I t + preisach P.q P.vNat ν I t + P.μ) * S t) t :=
  (h.hasDerivAt_S ht).congr_deriv (by ring)

private lemma tendsto_rate_of_tendsto_zero (h : IsSolution P ν I S) (hI : Tendsto I atTop (𝓝 0)) :
    Tendsto (preisach P.q P.vNat ν I) atTop (𝓝 P.vNat) := by
  have hup : Tendsto (fun t => P.vNat + P.qMax * I t) atTop (𝓝 P.vNat) := by
    simpa using (hI.const_mul P.qMax).const_add P.vNat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun t => h.vNat_le_rate t)
    (by filter_upwards [eventually_ge_atTop 0] with t ht; exact h.rate_le ht)

private lemma tendsto_S_of_tendsto (h : IsSolution P ν I S) {x v : ℝ}
    (hI : Tendsto I atTop (𝓝 x)) (hv : Tendsto (preisach P.q P.vNat ν I) atTop (𝓝 v))
    (hpos : 0 < P.β * x + v + P.μ) :
    Tendsto S atTop (𝓝 (P.μ / (P.β * x + v + P.μ))) :=
  tendsto_of_relax hpos (T := 1) (fun t ht => h.hasDerivAt_S_relax (by linarith))
    (((hI.const_mul P.β).add hv).add_const P.μ)

/-- **Global attraction of the infection-free equilibrium.** If `R₀ ≤ 1`, every solution satisfies
`I(t) → 0`, `S(t) → μ / (μ + vNat)` and `v(t) → vNat`, and each relay with lower threshold `α₁ > 0`
is eventually in state `0`: the trajectory converges to the infection-free equilibrium
`(0, μ / (μ + vNat), 0)`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Proposition 1. -/
theorem tendsto_of_R0_le_one (h : IsSolution P ν I S) (hR : P.R0 ≤ 1) :
    Tendsto I atTop (𝓝 0) ∧ Tendsto S atTop (𝓝 (P.μ / (P.μ + P.vNat))) ∧
      Tendsto (preisach P.q P.vNat ν I) atTop (𝓝 P.vNat) ∧
      ∀ α ∈ plane, 0 < α.1 → ∀ᶠ t in atTop, relay I α (ν α) t = 0 := by
  have hβ := P.β_pos
  have hδ := P.δ_pos
  have hμ := P.μ_pos
  have hv0 := P.vNat_nonneg
  have hRle : P.β * P.μ ≤ P.δ * (P.μ + P.vNat) := by
    have hpos : 0 < P.δ * (P.μ + P.vNat) := by positivity
    have := hR; unfold Params.R0 at this
    rwa [div_le_one hpos] at this
  have hSs : 0 < P.δ / P.β := div_pos hδ hβ
  have hSsv : P.μ ≤ P.δ / P.β * (P.vNat + P.μ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
  -- Step A: the trajectory enters `S < S*`.
  have hA : ∃ t₁, 1 ≤ t₁ ∧ S t₁ < P.δ / P.β := by
    by_contra hcon
    push Not at hcon
    have hmono : MonotoneOn I (Ici 1) := monotoneOn_Ici
      (h.continuousOn_I.mono (Ici_subset_Ici.2 zero_le_one))
      (fun t ht => h.hasDerivAt_I (by linarith)) (fun t ht => by
        have h1 := hcon t ht.le
        have hI := h.I_pos (t := t) (by linarith)
        rw [div_le_iff₀ hβ] at h1
        nlinarith)
    have hi0 : 0 < I 1 := h.I_pos zero_le_one
    set k := P.β * I 1 * (P.δ / P.β) with hk
    have hk0 : 0 < k := by positivity
    have hanti : AntitoneOn (fun t => S t + k * t) (Ici 1) := antitoneOn_Ici
      ((h.continuousOn_S.mono (Ici_subset_Ici.2 zero_le_one)).add
        (continuous_const.mul continuous_id).continuousOn)
      (fun t ht => (h.hasDerivAt_S (by linarith)).add ((hasDerivAt_id t).const_mul k))
      (fun t ht => by
        have h1 := hcon t ht.le
        have hIt : I 1 ≤ I t := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht.le
        have hv := h.vNat_le_rate t
        have hS0 := h.S_pos (t := t) (by linarith)
        have hIt0 := h.I_pos (t := t) (by linarith)
        have e1 : 0 ≤ (S t - P.δ / P.β) * (P.β * I t + P.vNat + P.μ) :=
          mul_nonneg (by linarith) (by nlinarith)
        have e2 : 0 ≤ S t * (preisach P.q P.vNat ν I t - P.vNat) :=
          mul_nonneg hS0.le (by linarith)
        have e3 : 0 ≤ P.δ / P.β * P.β * (I t - I 1) :=
          mul_nonneg (by positivity) (by linarith)
        rw [hk]
        nlinarith)
    set t₂ := 1 + (S 1 + 1) / k with ht₂
    have ht₂1 : 1 ≤ t₂ := by
      have : 0 ≤ (S 1 + 1) / k := div_nonneg (by linarith [h.S_pos zero_le_one]) hk0.le
      linarith
    have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht₂1) ht₂1
    simp only at this
    have e : k * t₂ = k + (S 1 + 1) := by rw [ht₂]; field_simp
    have := h.S_pos (t := t₂) (by linarith)
    linarith
  obtain ⟨t₁, ht₁, hS₁⟩ := hA
  -- Step B: it stays there.
  have hBle : ∀ t, t₁ ≤ t → S t ≤ P.δ / P.β := fun t ht =>
    fence (a := t₁) (f := S) (B := fun _ => P.δ / P.β) (B' := fun _ => 0)
      (fun s hs => (h.hasDerivWithinAt_S s (by linarith)).mono (Ici_subset_Ici.2 (by linarith)))
      (fun _ _ => hasDerivWithinAt_const _ _ _) hS₁.le (b := t)
      (fun s hs heq => by
        have hI := h.I_pos (t := s) (by linarith [hs.1])
        have hv := h.vNat_le_rate s
        rw [heq]
        nlinarith [mul_pos hI hSs, mul_nonneg hSs.le (sub_nonneg.2 hv)]) t ⟨ht, le_rfl⟩
  have hB : ∀ t, t₁ ≤ t → S t < P.δ / P.β := by
    intro t ht
    rcases (hBle t ht).lt_or_eq with h' | h'
    · exact h'
    exfalso
    rcases ht.lt_or_eq with ht' | ht'
    · have hd := h.hasDerivAt_S (t := t) (by linarith)
      have hmax : IsLocalMax S t := by
        filter_upwards [Ioi_mem_nhds ht'] with y hy
        rw [h']; exact hBle y hy.le
      have h0 := hmax.hasDerivAt_eq_zero hd
      have hI := h.I_pos (t := t) (by linarith)
      have hv := h.vNat_le_rate t
      rw [h'] at h0
      nlinarith [mul_pos hI hSs, mul_nonneg hSs.le (sub_nonneg.2 hv)]
    · rw [← ht'] at h'; linarith
  -- Step C: `I` is non-increasing after `t₁`.
  have hanti : AntitoneOn I (Ici t₁) := antitoneOn_Ici
    (h.continuousOn_I.mono (Ici_subset_Ici.2 (by linarith)))
    (fun t ht => h.hasDerivAt_I (by linarith)) (fun t ht => by
      have h1 := hB t ht.le
      have hI := h.I_pos (t := t) (by linarith)
      rw [lt_div_iff₀ hβ] at h1
      nlinarith)
  -- Step D: `I` converges.
  set g : ℝ → ℝ := fun t => I (max t t₁) with hg
  have hganti : Antitone g := fun a b hab =>
    hanti (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max hab le_rfl)
  have hgbdd : BddBelow (range g) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (h.I_pos (by linarith [le_max_right t t₁])).le⟩
  set Iinf := ⨅ t, g t with hIinf
  have hgI : g =ᶠ[atTop] I := by
    filter_upwards [eventually_ge_atTop t₁] with t ht
    simp [hg, max_eq_left ht]
  have hlim : Tendsto I atTop (𝓝 Iinf) := (tendsto_atTop_ciInf hganti hgbdd).congr' hgI
  have hle : ∀ t, t₁ ≤ t → Iinf ≤ I t := fun t ht => by
    have := ciInf_le hgbdd t
    simpa [hg, max_eq_left ht] using this
  -- Step E: the limit is zero.
  have hI0 : Iinf = 0 := by
    have hnn : 0 ≤ Iinf := le_ciInf fun t => (h.I_pos (by linarith [le_max_right t t₁])).le
    by_contra hne
    have hpos : 0 < Iinf := lt_of_le_of_ne hnn (Ne.symm hne)
    set c₁ := P.β * Iinf + P.vNat + P.μ with hc₁
    have hc₁0 : 0 < c₁ := by positivity
    set S₁ := P.μ / c₁ with hS₁def
    have hβS₁ : P.β * S₁ < P.δ := by
      rw [hS₁def, mul_div_assoc', div_lt_iff₀ hc₁0]
      nlinarith [mul_pos hδ (mul_pos hβ hpos)]
    -- `S ≤ S₁ + |S t₁ - S₁| e^{-c₁ (t - t₁)}`
    set w : ℝ → ℝ := fun r => S (t₁ + r) - S₁ with hw
    have hwd : ∀ r, 0 ≤ r → HasDerivAt w
        (-(P.β * I (t₁ + r) + preisach P.q P.vNat ν I (t₁ + r) + P.μ) * w r +
          (P.μ - (P.β * I (t₁ + r) + preisach P.q P.vNat ν I (t₁ + r) + P.μ) * S₁)) r := by
      intro r hr
      refine (((h.hasDerivAt_S_relax (t := t₁ + r) (by linarith)).comp_const_add t₁ r).sub_const
        S₁).congr_deriv ?_
      simp only [hw]; ring
    have hdec := fun r (hr : 0 ≤ r) =>
      MathlibExt.Analysis.ODE.ComparisonBounds.le_of_decay hc₁0 le_rfl hwd
        (fun r hr => by
          have := hle (t₁ + r) (by linarith)
          have := h.vNat_le_rate (t₁ + r)
          nlinarith)
        (fun r hr => by
          have h1 := hle (t₁ + r) (by linarith)
          have h2 := h.vNat_le_rate (t₁ + r)
          have h3 : 0 ≤ S₁ := by positivity
          have e : P.μ - c₁ * S₁ = 0 := by rw [hS₁def]; field_simp; ring
          have h4 : c₁ * S₁ ≤ (P.β * I (t₁ + r) + preisach P.q P.vNat ν I (t₁ + r) + P.μ) * S₁ :=
            mul_le_mul_of_nonneg_right (by rw [hc₁]; nlinarith) h3
          linarith) hr
    set ε := (P.δ - P.β * S₁) / 2 with hε
    have hε0 : 0 < ε := by linarith
    have hexp : Tendsto (fun r => |w 0| * exp (-c₁ * r)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hc₁0)).const_mul |w 0|
      simpa [neg_mul, Function.comp_def] using this
    obtain ⟨R, hR'⟩ := (hexp.eventually (gt_mem_nhds (div_pos hε0 hβ))).exists_forall_of_atTop
    set t₂ := t₁ + max R 0 with ht₂
    have hderiv : ∀ t, t₂ ≤ t → P.β * S t - P.δ ≤ -ε := by
      intro t ht
      have hr : max R 0 ≤ t - t₁ := by linarith
      have h1 := hdec (t - t₁) (by linarith [le_max_right R 0])
      have h2 := hR' (t - t₁) (by linarith [le_max_left R 0])
      have ew : w (t - t₁) = S t - S₁ := by simp only [hw, add_sub_cancel]
      rw [ew, zero_div, add_zero] at h1
      rw [lt_div_iff₀ hβ] at h2
      have := mul_le_mul_of_nonneg_left h1 hβ.le
      nlinarith
    have hanti2 : AntitoneOn (fun t => I t + ε * Iinf * t) (Ici t₂) := antitoneOn_Ici
      ((h.continuousOn_I.mono (Ici_subset_Ici.2 (by linarith [le_max_right R 0]))).add
        (continuous_const.mul continuous_id).continuousOn)
      (fun t ht => (h.hasDerivAt_I (by linarith [le_max_right R 0])).add
        ((hasDerivAt_id t).const_mul (ε * Iinf)))
      (fun t ht => by
        have h1 := hderiv t ht.le
        have h2 := hle t (by linarith [le_max_right R 0])
        have hI := h.I_pos (t := t) (by linarith [le_max_right R 0])
        nlinarith [mul_le_mul_of_nonneg_left h2 hε0.le])
    set t₃ := t₂ + (I t₂ + 1) / (ε * Iinf) with ht₃
    have hk0 : 0 < ε * Iinf := mul_pos hε0 hpos
    have ht₃2 : t₂ ≤ t₃ := by
      have : 0 ≤ (I t₂ + 1) / (ε * Iinf) :=
        div_nonneg (by linarith [h.I_pos (t := t₂) (by linarith [le_max_right R 0])]) hk0.le
      linarith
    have := hanti2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht₃2) ht₃2
    simp only at this
    have e : ε * Iinf * t₃ = ε * Iinf * t₂ + (I t₂ + 1) := by rw [ht₃]; field_simp
    have := h.I_pos (t := t₃) (by linarith [le_max_right R 0])
    linarith
  rw [hI0] at hlim
  have hv := h.tendsto_rate_of_tendsto_zero hlim
  refine ⟨hlim, ?_, hv, fun α hα hα1 => ?_⟩
  · have := h.tendsto_S_of_tendsto hlim hv (by simp only [mul_zero, zero_add]; positivity)
    simpa [add_comm] using this
  · filter_upwards [hlim.eventually (gt_mem_nhds hα1), eventually_ge_atTop 0] with t ht ht0
    exact relay_eq_zero_of_le ht0 ht.le

end IsSolution

namespace IsSolution

variable {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}

/-- **Convergence after the last nullcline crossing.** If `R₀ > 1` and `S(t) ≠ δ / β` for all
`t ≥ T`, so that the trajectory meets the nullcline `S = δ / β` of `I` only before `T`, then there
is an endemic equilibrium `(x, νₑ)` with `I(t) → x`, `S(t) → δ / β`, `v(t) → stateRate P νₑ` and
relay states converging to `νₑ` almost everywhere on `Π`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Proposition 1. -/
theorem tendsto_endemic_of_eventually_ne (h : IsSolution P ν I S) (hR : 1 < P.R0) {T : ℝ}
    (hT : ∀ t, T ≤ t → S t ≠ P.δ / P.β) :
    ∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
      Tendsto S atTop (𝓝 (P.δ / P.β)) ∧
      Tendsto (preisach P.q P.vNat ν I) atTop (𝓝 (stateRate P νe)) ∧
      ∀ᵐ α ∂(volume.restrict plane), Tendsto (fun t => relay I α (ν α) t) atTop (𝓝 (νe α)) := by
  have hβ := P.β_pos
  have hδ := P.δ_pos
  have hμ := P.μ_pos
  have hv0 := P.vNat_nonneg
  have hR' : P.δ * (P.μ + P.vNat) < P.β * P.μ := by
    have hpos : 0 < P.δ * (P.μ + P.vNat) := by positivity
    have := hR; unfold Params.R0 at this
    rwa [one_lt_div hpos] at this
  have hSs : 0 < P.δ / P.β := div_pos hδ hβ
  set T' := max T 1 with hT'
  have hT'1 : 1 ≤ T' := le_max_right _ _
  have hT'T : T ≤ T' := le_max_left _ _
  have hcS : ∀ t, ContinuousOn S (Icc T' t) := fun t =>
    h.continuousOn_S.mono fun x hx => show (0 : ℝ) ≤ x by linarith [hx.1]
  have hsign : (∀ t, T' ≤ t → P.δ / P.β < S t) ∨ (∀ t, T' ≤ t → S t < P.δ / P.β) := by
    rcases lt_or_gt_of_ne (hT T' hT'T) with hlt | hgt
    · right
      intro t ht
      by_contra hge
      push Not at hge
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht (hcS t) ⟨hlt.le, hge⟩
      exact hT s (by linarith [hs.1]) hseq
    · left
      intro t ht
      by_contra hge
      push Not at hge
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' ht (hcS t) ⟨hge, hgt.le⟩
      exact hT s (by linarith [hs.1]) hseq
  obtain ⟨Ie, hIe, hlimI, hrel⟩ : ∃ Ie, 0 < Ie ∧ Tendsto I atTop (𝓝 Ie) ∧
      ∀ α ∈ plane, α.1 ≠ Ie → α.2 ≠ Ie → Tendsto (fun t => relay I α (ν α) t) atTop
        (𝓝 (if α.2 ≤ Ie then 1 else if Ie ≤ α.1 then 0 else relay I α (ν α) T')) := by
    rcases hsign with hup | hdown
    · have hmono : MonotoneOn I (Ici T') := monotoneOn_Ici
        (h.continuousOn_I.mono (Ici_subset_Ici.2 (by linarith)))
        (fun t ht => h.hasDerivAt_I (by linarith)) (fun t ht => by
          have h1 := hup t ht.le
          have hI := h.I_pos (t := t) (by linarith)
          rw [div_lt_iff₀ hβ] at h1
          nlinarith)
      set g : ℝ → ℝ := fun t => I (max t T') with hg
      have hgm : Monotone g := fun a b hab =>
        hmono (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
          (max_le_max hab le_rfl)
      have hgbdd : BddAbove (range g) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact h.I_le_one (by linarith [le_max_right t T'])⟩
      have hgI : g =ᶠ[atTop] I := by
        filter_upwards [eventually_ge_atTop T'] with t ht
        simp [hg, max_eq_left ht]
      have hlim : Tendsto I atTop (𝓝 (⨆ t, g t)) := (tendsto_atTop_ciSup hgm hgbdd).congr' hgI
      have hle : ∀ t, T' ≤ t → I t ≤ ⨆ t, g t := fun t ht => by
        have := le_ciSup hgbdd t
        simpa [hg, max_eq_left ht] using this
      have hIe : 0 < ⨆ t, g t := lt_of_lt_of_le (h.I_pos (t := T') (by linarith)) (hle T' le_rfl)
      refine ⟨⨆ t, g t, hIe, hlim, fun α hα _ h2 => ?_⟩
      have hbr : ∀ t, T' ≤ t →
          relay I α (ν α) t = if α.2 ≤ I t then 1 else relay I α (ν α) T' := fun t ht =>
        relay_of_monotoneOn hα.2.1 (by linarith) ht (hmono.mono fun x hx => hx.1)
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · simp only [hlt.le, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim.eventually (lt_mem_nhds hlt), eventually_ge_atTop T'] with t ht ht'
        rw [hbr t ht']
        simp only [ht.le, ↓reduceIte]
      · have hconst : ∀ t, T' ≤ t → relay I α (ν α) t = relay I α (ν α) T' := fun t ht => by
          rw [hbr t ht]
          simp only [not_le.2 (lt_of_le_of_lt (hle t ht) hgt), ↓reduceIte]
        have hval : (if α.2 ≤ ⨆ t, g t then (1 : ℝ) else if (⨆ t, g t) ≤ α.1 then 0
            else relay I α (ν α) T') = relay I α (ν α) T' := by
          simp only [not_le.2 hgt, ↓reduceIte]
          split_ifs with h3
          · exact (relay_eq_zero_of_le (by linarith) ((hle T' le_rfl).trans h3)).symm
          · rfl
        rw [hval]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop T'] with t ht
          exact (hconst t ht).symm)
    · have hanti : AntitoneOn I (Ici T') := antitoneOn_Ici
        (h.continuousOn_I.mono (Ici_subset_Ici.2 (by linarith)))
        (fun t ht => h.hasDerivAt_I (by linarith)) (fun t ht => by
          have h1 := hdown t ht.le
          have hI := h.I_pos (t := t) (by linarith)
          rw [lt_div_iff₀ hβ] at h1
          nlinarith)
      set g : ℝ → ℝ := fun t => I (max t T') with hg
      have hga : Antitone g := fun a b hab =>
        hanti (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
          (max_le_max hab le_rfl)
      have hgbdd : BddBelow (range g) :=
        ⟨0, by rintro _ ⟨t, rfl⟩; exact (h.I_pos (by linarith [le_max_right t T'])).le⟩
      have hgI : g =ᶠ[atTop] I := by
        filter_upwards [eventually_ge_atTop T'] with t ht
        simp [hg, max_eq_left ht]
      have hlim : Tendsto I atTop (𝓝 (⨅ t, g t)) := (tendsto_atTop_ciInf hga hgbdd).congr' hgI
      have hge : ∀ t, T' ≤ t → (⨅ t, g t) ≤ I t := fun t ht => by
        have := ciInf_le hgbdd t
        simpa [hg, max_eq_left ht] using this
      have hIe : 0 < ⨅ t, g t := by
        have hnn : 0 ≤ ⨅ t, g t := le_ciInf fun t => (h.I_pos (by linarith [le_max_right t T'])).le
        refine lt_of_le_of_ne hnn fun h0 => ?_
        rw [← h0] at hlim
        have hv := h.tendsto_rate_of_tendsto_zero hlim
        have hS := h.tendsto_S_of_tendsto hlim hv (by simp only [mul_zero, zero_add]; positivity)
        have hle := le_of_tendsto hS (by
          filter_upwards [eventually_ge_atTop T'] with t ht
          exact (hdown t ht).le)
        simp only [mul_zero, zero_add] at hle
        rw [div_le_div_iff₀ (by positivity) hβ] at hle
        nlinarith
      refine ⟨⨅ t, g t, hIe, hlim, fun α hα h1 _ => ?_⟩
      have hbr : ∀ t, T' ≤ t →
          relay I α (ν α) t = if I t ≤ α.1 then 0 else relay I α (ν α) T' := fun t ht =>
        relay_of_antitoneOn hα.2.1 (by linarith) ht (hanti.mono fun x hx => hx.1)
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hconst : ∀ t, T' ≤ t → relay I α (ν α) t = relay I α (ν α) T' := fun t ht => by
          rw [hbr t ht]
          simp only [not_le.2 (lt_of_lt_of_le hlt (hge t ht)), ↓reduceIte]
        have hval : (if α.2 ≤ ⨅ t, g t then (1 : ℝ) else if (⨅ t, g t) ≤ α.1 then 0
            else relay I α (ν α) T') = relay I α (ν α) T' := by
          split_ifs with h3 h4
          · exact (relay_eq_one_of_le hα.2.1 (by linarith) (h3.trans (hge T' le_rfl))).symm
          · exact absurd h4 (not_le.2 hlt)
          · rfl
        rw [hval]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop T'] with t ht
          exact (hconst t ht).symm)
      · have hval : (if α.2 ≤ ⨅ t, g t then (1 : ℝ) else if (⨅ t, g t) ≤ α.1 then 0
            else relay I α (ν α) T') = 0 := by
          simp only [not_le.2 (show (⨅ t, g t) < α.2 by linarith [hα.2.1]), hgt.le,
            ↓reduceIte]
        rw [hval]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim.eventually (gt_mem_nhds hgt), eventually_ge_atTop T'] with t ht ht'
        exact (relay_eq_zero_of_le (by linarith) ht.le).symm
  set νe : ℝ × ℝ → ℝ :=
    fun α => if α.2 ≤ Ie then 1 else if Ie ≤ α.1 then 0 else relay I α (ν α) T' with hνe
  have hae : ∀ᵐ α ∂(volume.restrict plane),
      Tendsto (fun t => relay I α (ν α) t) atTop (𝓝 (νe α)) := by
    have hN1 : ∀ᵐ α ∂(volume : Measure (ℝ × ℝ)), α.1 ≠ Ie := by
      rw [ae_iff]
      have : {α : ℝ × ℝ | ¬α.1 ≠ Ie} = {Ie} ×ˢ univ := by ext α; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hN2 : ∀ᵐ α ∂(volume : Measure (ℝ × ℝ)), α.2 ≠ Ie := by
      rw [ae_iff]
      have : {α : ℝ × ℝ | ¬α.2 ≠ Ie} = univ ×ˢ {Ie} := by ext α; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [ae_restrict_mem measurableSet_plane, ae_restrict_of_ae hN1,
      ae_restrict_of_ae hN2] with α hα ha1 ha2
    exact hrel α hα ha1 ha2
  have : IsFiniteMeasure (volume.restrict plane) :=
    isFiniteMeasure_restrict.2 volume_plane_ne_top
  have hint : Tendsto (fun t => ∫ α in plane, P.q α * relay I α (ν α) t) atTop
      (𝓝 (∫ α in plane, P.q α * νe α)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => P.qMax)
      (Eventually.of_forall fun t =>
        (P.measurable_q.aemeasurable.mul
          (aemeasurable_relay h.initialState.1 t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_) (integrable_const _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.q_pos α hα).le]
      rcases relay_eq_zero_or_eq_one (I := I) (α := α) (t := t) (h.initial_zero_or_one α hα)
        with h0 | h0 <;>
        simp [h0, P.q_le α hα, P.qMax_nonneg]
    · filter_upwards [hae] with α hα
      exact hα.const_mul _
  have hv : Tendsto (preisach P.q P.vNat ν I) atTop (𝓝 (stateRate P νe)) :=
    hint.const_add P.vNat
  have hνe01 : ∀ α ∈ plane, νe α = 0 ∨ νe α = 1 := fun α hα => by
    simp only [hνe]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact relay_eq_zero_or_eq_one (h.initial_zero_or_one α hα)
  have hrate := vNat_le_stateRate P hνe01
  have hc : 0 < P.β * Ie + stateRate P νe + P.μ := by nlinarith
  have hS := h.tendsto_S_of_tendsto hlimI hv hc
  have hD := eq_zero_of_tendsto_deriv (f := I) (f' := fun t => P.β * I t * S t - P.δ * I t)
    (T := 1) (fun t ht => h.hasDerivAt_I (by linarith)) hlimI
    (((hlimI.const_mul P.β).mul hS).sub (hlimI.const_mul P.δ))
  have hSe : P.μ / (P.β * Ie + stateRate P νe + P.μ) = P.δ / P.β := by
    rw [eq_div_iff hβ.ne']
    have : Ie * (P.β * (P.μ / (P.β * Ie + stateRate P νe + P.μ)) - P.δ) = 0 := by
      rw [← hD]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have heqIe : Ie = P.μ / P.δ - (P.μ + stateRate P νe) / P.β := by
    rw [div_eq_div_iff hc.ne' hβ.ne'] at hSe
    field_simp
    nlinarith
  have hmeas : AEMeasurable νe (volume.restrict plane) := by
    have hr := aemeasurable_relay (I := I) h.initialState.1 T'
    have hm : Measurable fun α : ℝ × ℝ =>
        if α.2 ≤ Ie then (1 : ℝ) else if Ie ≤ α.1 then 0 else hr.mk _ α :=
      Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
        (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
          hr.measurable_mk)
    refine hm.aemeasurable.congr ?_
    filter_upwards [hr.ae_eq_mk] with α hα
    simp only [hνe, hα]
  refine ⟨Ie, νe, ⟨⟨hmeas, fun α hα => ⟨hνe01 α hα, fun h1 => ?_, fun h2 => ?_⟩⟩, hIe, heqIe⟩,
    hlimI, hSe ▸ hS, hv, hae⟩
  · simp only [hνe, not_le.2 (show Ie < α.2 by linarith [hα.2.1]), h1, ↓reduceIte]
  · simp only [hνe, h2, ↓reduceIte]

end IsSolution

end Domains.Biology.Epidemiology.PreisachVaccinationSIR
