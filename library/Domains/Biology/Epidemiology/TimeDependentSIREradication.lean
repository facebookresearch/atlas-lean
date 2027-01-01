/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Eradication times of the controlled SIR model with time-dependent rates

Jang and Kim study the SIR model with a vaccination control and time-dependent rates:
susceptible and infected populations `S`, `I` evolve by

  `S' = -β(s + t) S I - α(s + t) S`,   `I' = β(s + t) S I - γ(s + t) I`,
  `S(0) = x`,   `I(0) = y`,

where the transmission and recovery rates `β, γ` are continuous on `[0, ∞)` with values in
`[β_lo, β_hi]` and `[γ_lo, γ_hi]`, `0 < β_lo ≤ β_hi`, `0 < γ_lo ≤ γ_hi`, the vaccination control
`α` takes values in `[0, 1]`, and `t ≥ 0` is the starting time. Because the rates vary, `I` may
oscillate around a threshold `μ > 0`. For `x ≥ 0`, `y ≥ μ`, `t ≥ 0` and an admissible control there
are two eradication times: the last time `I` is at least `μ`, and the first time after which `I`
stays at most `μ`. Their infima over the admissible controls are the upper and lower value functions
`ū`, `u̲`, functions of `(x, y, t)`. They are related to the time-dependent Hamilton–Jacobi equation

  `-∂ₜu + β(t) x y ∂ₓu + x (∂ₓu)₊ + (γ(t) - β(t) x) y ∂ᵧu = 1`.

This file sets up the model. The source's theorems about it are stated in
`WantedExt.Biology.Epidemiology.TimeDependentSIREradicationWanted`.

## Main definitions

* `IsAdmissibleControl α`: `α` is measurable with values in `[0, 1]`.
* `IsFlow β γ α x y t S I`: `(S, I)` solves the controlled system from `(x, y)` at starting time
  `t` (in integrated form); `IsFlowMap β γ Φ`: `Φ x y t α` is such a solution for all `x, y, t ≥ 0`
  and every admissible control `α`.
* `upperTime`, `lowerTime`: the two eradication times of one control; `upperValue`,
  `lowerValue`: their infima over the admissible controls, as functions on `StateTime`, the
  points `(x, y, t)` of `ℝ³`.
* `closedRegion m`, `openRegion m`: `[0, ∞) × [m, ∞) × [0, ∞)` and its interior.
* `hamiltonian β γ`: the left side of the Hamilton–Jacobi equation minus `1`, as a function of
  the point and the gradient.

## Main results

* `isAdmissibleControl_const`: constant controls with values in `[0, 1]` are admissible.
* `upperTime_nonneg`, `lowerTime_nonneg`, `upperValue_nonneg`, `lowerValue_nonneg`: the
  eradication times and value functions are nonnegative.
* `lowerTime_le_upperTime`: if `I` is continuous and the times when `I ≥ μ` form a nonempty
  bounded set, the lower eradication time is at most the upper one.
* `isOpen_openRegion`, `openRegion_subset_closedRegion`.

## References

* J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with time-dependent
  coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980,
  <https://doi.org/10.1090/proc/17156>; numbering as in arXiv:2311.14657v1, Section 1.2 and
  Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TimeDependentSIREradication

open Set Filter Topology

/-- **Admissible vaccination control.** A Borel-measurable function `α : ℝ → ℝ` with
`0 ≤ α(s) ≤ 1` at every time `s`: a representative, bounded everywhere, of an element of
`𝒜 = {α ∈ L^∞([0, ∞)) : 0 ≤ α ≤ 1 a.e.}`. For starting times `t ≥ 0` only the values on `[0, ∞)`
enter the dynamics, and changing `α` on a null set does not change the solutions of the integrated
system (`IsFlow`).

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2 (the set `𝒜`). -/
def IsAdmissibleControl (α : ℝ → ℝ) : Prop :=
  Measurable α ∧ ∀ s, α s ∈ Icc (0 : ℝ) 1

/-- **Solution of the controlled SIR system with time-dependent rates** (equation (1.1) of the
source). For rates `β, γ`, a control `α`, an initial state `(x, y)` and a starting time `t`,
`(S, I)` is continuous on `[0, ∞)` and, for every `s ≥ 0`,
`S(s) = x + ∫₀ˢ (-β(r + t) S(r) I(r) - α(r + t) S(r)) dr` and
`I(s) = y + ∫₀ˢ (β(r + t) S(r) I(r) - γ(r + t) I(r)) dr`. For `t ≥ 0`, rates continuous on
`[0, ∞)` and an admissible control, these identities express the system `S' = -βᵗ S I - αᵗ S`,
`I' = βᵗ S I - γᵗ I`, `S(0) = x`, `I(0) = y` in the Carathéodory sense, with the shifted functions
`βᵗ = β(· + t)`, `γᵗ = γ(· + t)`, `αᵗ = α(· + t)`; the bare structure does not require the
integrands to be integrable.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2, equation (1.1). -/
structure IsFlow (β γ α : ℝ → ℝ) (x y t : ℝ) (S I : ℝ → ℝ) : Prop where
  /-- The susceptible population is continuous on `[0, ∞)`. -/
  continuousOn_S : ContinuousOn S (Ici 0)
  /-- The infected population is continuous on `[0, ∞)`. -/
  continuousOn_I : ContinuousOn I (Ici 0)
  /-- Integrated susceptible equation. -/
  S_eq : ∀ s, 0 ≤ s →
    S s = x + ∫ r in (0 : ℝ)..s, (-(β (r + t) * S r * I r) - α (r + t) * S r)
  /-- Integrated infected equation. -/
  I_eq : ∀ s, 0 ≤ s →
    I s = y + ∫ r in (0 : ℝ)..s, (β (r + t) * S r * I r - γ (r + t) * I r)

/-- **Flow map of the controlled SIR system.** `Φ x y t α s = (S(s), I(s))`, where for every
initial state `x, y ≥ 0`, starting time `t ≥ 0` and admissible control `α`
(`IsAdmissibleControl`), `s ↦ Φ x y t α s` solves the controlled system (`IsFlow`). The source
writes `(Sᵈ, Iᵈ)` for this solution, `d = (x, y, t, α)`.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2, equation (1.1). -/
def IsFlowMap (β γ : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) : Prop :=
  ∀ x y t α, 0 ≤ x → 0 ≤ y → 0 ≤ t → IsAdmissibleControl α →
    IsFlow β γ α x y t (fun s => (Φ x y t α s).1) (fun s => (Φ x y t α s).2)

/-- **Upper eradication time of a control.** `ūᵅ(x, y, t) = sup {s ≥ 0 : I(s) ≥ μ}`, the
supremum of the times at which the infected population `I(s) = (Φ x y t α s).2` is at least the
threshold `μ`; a real supremum (`sSup`, which is `0` for an empty or unbounded set). It is the last
such time when `I` is continuous on `[0, ∞)` and the set is nonempty and bounded above.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2. -/
noncomputable def upperTime (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ x y t : ℝ)
    (α : ℝ → ℝ) : ℝ :=
  sSup {s | 0 ≤ s ∧ μ ≤ (Φ x y t α s).2}

/-- **Lower eradication time of a control.**
`u̲ᵅ(x, y, t) = inf {s ≥ 0 : I(s + a) ≤ μ for all a ≥ 0}`, the infimum of the times after which
the infected population `I(s) = (Φ x y t α s).2` stays at most the threshold `μ`; a real infimum
(`sInf`, which is `0` for an empty set). It is the first such time when `I` is continuous on
`[0, ∞)` and the set is nonempty.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2. -/
noncomputable def lowerTime (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ x y t : ℝ)
    (α : ℝ → ℝ) : ℝ :=
  sInf {s | 0 ≤ s ∧ ∀ a, 0 ≤ a → (Φ x y t α (s + a)).2 ≤ μ}

/-- **Points `(x, y, t)`.** The value functions are functions of the susceptible and infected
populations `x = z 0`, `y = z 1` and the starting time `t = z 2`, points of Euclidean `ℝ³`. -/
abbrev StateTime : Type := EuclideanSpace ℝ (Fin 3)

/-- **Upper value function.** `ū(x, y, t) = inf_{α ∈ 𝒜} ūᵅ(x, y, t)` at `z = (x, y, t)`, the
infimum (`iInf`) of `upperTime` over the admissible controls (`IsAdmissibleControl`).

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2. -/
noncomputable def upperValue (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ : ℝ)
    (z : StateTime) : ℝ :=
  ⨅ α : {α : ℝ → ℝ // IsAdmissibleControl α}, upperTime Φ μ (z 0) (z 1) (z 2) α

/-- **Lower value function.** `u̲(x, y, t) = inf_{α ∈ 𝒜} u̲ᵅ(x, y, t)` at `z = (x, y, t)`, the
infimum (`iInf`) of `lowerTime` over the admissible controls (`IsAdmissibleControl`).

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2. -/
noncomputable def lowerValue (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ : ℝ)
    (z : StateTime) : ℝ :=
  ⨅ α : {α : ℝ → ℝ // IsAdmissibleControl α}, lowerTime Φ μ (z 0) (z 1) (z 2) α

/-- **Closed region.** `[0, ∞) × [m, ∞) × [0, ∞)`: the points `(x, y, t)` with `x ≥ 0`,
`y ≥ m` and `t ≥ 0`.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2 and Theorems 1 and 2. -/
def closedRegion (m : ℝ) : Set StateTime :=
  {z | 0 ≤ z 0 ∧ m ≤ z 1 ∧ 0 ≤ z 2}

/-- **Open region.** `(0, ∞) × (m, ∞) × (0, ∞)`: the points `(x, y, t)` with `x > 0`, `y > m`
and `t > 0`.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Theorems 1, 2 and 3. -/
def openRegion (m : ℝ) : Set StateTime :=
  {z | 0 < z 0 ∧ m < z 1 ∧ 0 < z 2}

/-- **Hamiltonian of the eradication-time equation** (equation (1.2) of the source minus `1`).
At the point `z = (x, y, t)` with gradient `p` (a linear functional, whose values at the
coordinate vectors are `p_x`, `p_y`, `p_t`),
`-p_t + β(t) x y p_x + x max(p_x, 0) + (γ(t) - β(t) x) y p_y - 1`; the value argument does not
enter. A function `u` solves equation (1.2),
`-∂ₜu + β(t) x y ∂ₓu + x (∂ₓu)₊ + (γ(t) - β(t) x) y ∂ᵧu = 1`, exactly when this vanishes at the
gradient of `u`.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Theorem 1, equation (1.2). -/
noncomputable def hamiltonian (β γ : ℝ → ℝ) :
    StateTime → ℝ → (StateTime →L[ℝ] ℝ) → ℝ :=
  fun z _ p =>
    -p (EuclideanSpace.single 2 1) + β (z 2) * z 0 * z 1 * p (EuclideanSpace.single 0 1) +
      z 0 * max (p (EuclideanSpace.single 0 1)) 0 +
      (γ (z 2) - β (z 2) * z 0) * z 1 * p (EuclideanSpace.single 1 1) - 1

/-- **Constant controls are admissible.** For `c ∈ [0, 1]`, the constant control `c` is
admissible.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 2.3 (the constant controls `α ≡ a`). -/
theorem isAdmissibleControl_const {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleControl fun _ => c :=
  ⟨measurable_const, fun _ => hc⟩

/-- **Upper eradication times are nonnegative.** `0 ≤ ūᵅ(x, y, t)`. -/
theorem upperTime_nonneg (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ x y t : ℝ)
    (α : ℝ → ℝ) : 0 ≤ upperTime Φ μ x y t α :=
  Real.sSup_nonneg fun _ hs => hs.1

/-- **Lower eradication times are nonnegative.** `0 ≤ u̲ᵅ(x, y, t)`. -/
theorem lowerTime_nonneg (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ x y t : ℝ)
    (α : ℝ → ℝ) : 0 ≤ lowerTime Φ μ x y t α :=
  Real.sInf_nonneg fun _ hs => hs.1

instance : Nonempty {α : ℝ → ℝ // IsAdmissibleControl α} :=
  ⟨⟨fun _ => 0, isAdmissibleControl_const ⟨le_rfl, zero_le_one⟩⟩⟩

/-- **The upper value function is nonnegative.** `0 ≤ ū(x, y, t)`. -/
theorem upperValue_nonneg (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ : ℝ) (z : StateTime) :
    0 ≤ upperValue Φ μ z :=
  le_ciInf fun α => upperTime_nonneg Φ μ _ _ _ α

/-- **The lower value function is nonnegative.** `0 ≤ u̲(x, y, t)`. -/
theorem lowerValue_nonneg (Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ) (μ : ℝ) (z : StateTime) :
    0 ≤ lowerValue Φ μ z :=
  le_ciInf fun α => lowerTime_nonneg Φ μ _ _ _ α

/-- **The lower eradication time is at most the upper one** (derived here). If
`s ↦ (Φ x y t α s).2` is continuous on `[0, ∞)` and the set of times `s ≥ 0` with
`(Φ x y t α s).2 ≥ μ` is nonempty and bounded above, then `u̲ᵅ(x, y, t) ≤ ūᵅ(x, y, t)`: after the
last time `I ≥ μ`, `I` stays at most `μ`.

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Section 1.2 (definitions); the inequality is derived here. -/
theorem lowerTime_le_upperTime {Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ} {μ x y t : ℝ}
    {α : ℝ → ℝ} (hI : ContinuousOn (fun s => (Φ x y t α s).2) (Ici 0))
    (hne : {s | 0 ≤ s ∧ μ ≤ (Φ x y t α s).2}.Nonempty)
    (hbdd : BddAbove {s | 0 ≤ s ∧ μ ≤ (Φ x y t α s).2}) :
    lowerTime Φ μ x y t α ≤ upperTime Φ μ x y t α := by
  set A := {s | 0 ≤ s ∧ μ ≤ (Φ x y t α s).2} with hA
  set T := sSup A with hT
  obtain ⟨s₀, hs₀⟩ := hne
  have hT0 : 0 ≤ T := hs₀.1.trans (le_csSup hbdd hs₀)
  -- after `T`, the infected population is below `μ`
  have hlt : ∀ s, T < s → (Φ x y t α s).2 < μ := fun s hs => by
    by_contra h
    exact absurd (le_csSup hbdd ⟨hT0.trans hs.le, not_lt.1 h⟩) (not_le.2 hs)
  refine csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨hT0, fun a ha => ?_⟩
  rcases ha.lt_or_eq with ha | rfl
  · exact (hlt _ (lt_add_of_pos_right T ha)).le
  · rw [add_zero]
    have hcont : ContinuousWithinAt (fun s => (Φ x y t α s).2) (Ioi T) T :=
      (hI T hT0).mono fun s hs => hT0.trans (le_of_lt hs)
    exact le_of_tendsto hcont.tendsto
      (eventually_nhdsWithin_of_forall fun s hs => (hlt s hs).le)

/-- **The open region is open.** `(0, ∞) × (m, ∞) × (0, ∞)` is an open subset of `ℝ³`. -/
theorem isOpen_openRegion (m : ℝ) : IsOpen (openRegion m) := by
  have h : ∀ i : Fin 3, Continuous fun z : StateTime => z i := fun i =>
    (EuclideanSpace.proj i : StateTime →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const (h 0)).inter
    ((isOpen_lt continuous_const (h 1)).inter (isOpen_lt continuous_const (h 2)))

/-- **The open region lies in the closed region.**
`(0, ∞) × (m, ∞) × (0, ∞) ⊆ [0, ∞) × [m, ∞) × [0, ∞)`. -/
theorem openRegion_subset_closedRegion (m : ℝ) : openRegion m ⊆ closedRegion m :=
  fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

end Domains.Biology.Epidemiology.TimeDependentSIREradication
