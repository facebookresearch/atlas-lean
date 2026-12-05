/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Slow-roll scalar field cosmology -/

open MeasureTheory Set

namespace WantedExt.Physics

open Real

/-- Let `G > 0`, let `V : ℝ → ℝ` be `C²`, and let `I ⊆ ℝ` be a nonempty open interval. For
`a φ : ℝ → ℝ` write `H a t = a' t / a t` (the Hubble rate), `εH a t = -(H a)' t / H a t ^ 2` (the
Hubble slow-roll parameter), `ρ φ t = (1 / 2) * φ' t ^ 2 + V (φ t)` (energy density),
`p φ t = (1 / 2) * φ' t ^ 2 - V (φ t)` (pressure), and, where `V > 0`, the potential slow-roll
parameter `εV x = (1 / (16 * π * G)) * (V' x / V x) ^ 2`.

A *flat scalar-field cosmology* on `I` is a pair `a φ`, both `C²` on `I`, with `a > 0` and
`H a > 0` on `I`, satisfying `φ'' + 3 * H * φ' + V' (φ) = 0` and
`H ^ 2 = (8 * π * G / 3) * ((1 / 2) * φ' ^ 2 + V (φ))` on `I`. For such a pair, at every `t ∈ I`:

1. `ρ' = -3 * H * (ρ + p) = -3 * H * φ' ^ 2` and `H' = -4 * π * G * φ' ^ 2 ≤ 0`;
2. `ρ = 3 * H ^ 2 / (8 * π * G) > 0` and `εH = (3 / 2) * φ' ^ 2 / ((1 / 2) * φ' ^ 2 + V (φ))`;
   hence `εH ≥ 0`, and `εH < 3` if and only if `V (φ) > 0`; moreover
   `a'' / a = H ^ 2 * (1 - εH)`, and `a'' > 0 ↔ εH < 1 ↔ φ' ^ 2 < V (φ) ↔ p < -ρ / 3`.

3. The *slow-roll system* replaces the two equations by `H ^ 2 = (8 * π * G / 3) * V (φ)` and
`3 * H * φ' = -V' (φ)` (same regularity and positivity of `a` and `H`). Along any solution of it
on `I` with `V (φ) > 0`, `εH = εV (φ)` on `I`; and for `t₁ < t₂` in `I` such that `φ` is strictly
monotone on `[t₁, t₂]` and `V' (φ t) ≠ 0` for `t ∈ [t₁, t₂]`, the number of e-folds is
`N = ∫ t in t₁..t₂, H t = 8 * π * G * ∫ x in φ t₂..φ t₁, V x / V' x`.

The second potential slow-roll parameter `ηV = (1 / (8 * π * G)) * V'' / V` enters only the
remarks: the slow-roll system approximates the full one when `εV` and `|ηV|` are small and the
solution is near the attractor `φ' ≃ -V' / (3 * H)`; small potential parameters alone do not
guarantee tracking. Here the slow-roll system is a definition; no error bound against the
full system is
claimed.

Sources: A. H. Guth, "Inflationary universe: A possible solution to the horizon and flatness
problems", Phys. Rev. D 23 (1981), 347–356; A. D. Linde, "Chaotic inflation", Phys. Lett. B 129
(1983), 177–181; L. Susskind, *The Theoretical Minimum, Cosmology* (Winter 2013), lecture 9,
"Inflation"; A. R. Liddle, P. Parsons and J. D. Barrow, "Formalizing the slow-roll approximation
in inflation", Phys. Rev. D 50 (1994), 7222–7232, arXiv:astro-ph/9408015, §2.1,
Eqs. (2.6)–(2.8). -/
public theorem_wanted slowRoll_scalar_field_cosmology {G : ℝ} (hG : 0 < G) (V : ℝ → ℝ)
    (hV : ContDiff ℝ 2 V) (I : Set ℝ) (hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty) :
    let H : (ℝ → ℝ) → ℝ → ℝ := fun a t => deriv a t / a t
    let εH : (ℝ → ℝ) → ℝ → ℝ := fun a t => -deriv (H a) t / H a t ^ 2
    let ρ : (ℝ → ℝ) → ℝ → ℝ := fun φ t => 1 / 2 * deriv φ t ^ 2 + V (φ t)
    let p : (ℝ → ℝ) → ℝ → ℝ := fun φ t => 1 / 2 * deriv φ t ^ 2 - V (φ t)
    let εV : ℝ → ℝ := fun x => 1 / (16 * π * G) * (deriv V x / V x) ^ 2
    -- the full system: parts 1 and 2
    (∀ a φ : ℝ → ℝ, ContDiffOn ℝ 2 a I → ContDiffOn ℝ 2 φ I → (∀ t ∈ I, 0 < a t) →
      (∀ t ∈ I, 0 < H a t) →
      (∀ t ∈ I, deriv (deriv φ) t + 3 * H a t * deriv φ t + deriv V (φ t) = 0) →
      (∀ t ∈ I, H a t ^ 2 = 8 * π * G / 3 * (1 / 2 * deriv φ t ^ 2 + V (φ t))) →
      ∀ t ∈ I,
        -- part 1
        (HasDerivAt (ρ φ) (-3 * H a t * (ρ φ t + p φ t)) t ∧
          HasDerivAt (ρ φ) (-3 * H a t * deriv φ t ^ 2) t ∧
          HasDerivAt (H a) (-4 * π * G * deriv φ t ^ 2) t ∧
          -4 * π * G * deriv φ t ^ 2 ≤ 0) ∧
        -- part 2
        (ρ φ t = 3 * H a t ^ 2 / (8 * π * G) ∧ 0 < ρ φ t ∧
          εH a t = 3 / 2 * (deriv φ t ^ 2 / (1 / 2 * deriv φ t ^ 2 + V (φ t))) ∧
          0 ≤ εH a t ∧ (εH a t < 3 ↔ 0 < V (φ t)) ∧
          deriv (deriv a) t / a t = H a t ^ 2 * (1 - εH a t) ∧
          (0 < deriv (deriv a) t ↔ εH a t < 1) ∧
          (εH a t < 1 ↔ deriv φ t ^ 2 < V (φ t)) ∧
          (deriv φ t ^ 2 < V (φ t) ↔ p φ t < -ρ φ t / 3))) ∧
    -- the slow-roll system: part 3
    (∀ a φ : ℝ → ℝ, ContDiffOn ℝ 2 a I → ContDiffOn ℝ 2 φ I → (∀ t ∈ I, 0 < a t) →
      (∀ t ∈ I, 0 < H a t) →
      (∀ t ∈ I, H a t ^ 2 = 8 * π * G / 3 * V (φ t)) →
      (∀ t ∈ I, 3 * H a t * deriv φ t = -deriv V (φ t)) →
      (∀ t ∈ I, 0 < V (φ t)) →
      (∀ t ∈ I, εH a t = εV (φ t)) ∧
      ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ →
        (StrictMonoOn φ (Icc t₁ t₂) ∨ StrictAntiOn φ (Icc t₁ t₂)) →
        (∀ t ∈ Icc t₁ t₂, deriv V (φ t) ≠ 0) →
        ∫ t in t₁..t₂, H a t = 8 * π * G * ∫ x in φ t₂..φ t₁, V x / deriv V x)

end WantedExt.Physics
