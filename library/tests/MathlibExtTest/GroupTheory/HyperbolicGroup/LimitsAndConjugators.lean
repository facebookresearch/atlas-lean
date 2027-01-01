/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
import MathlibExt.GroupTheory.HyperbolicGroup.LimitTree

/-! Regression tests for constant sequences, empty tuples and fixed points. -/

open Filter Group

variable {G H ι : Type*} [Group G] [Group H]

example (ω : Ultrafilter ℕ) (f : G →* H) : stableKernel ω (fun _ => f) = f.ker := by
  ext g
  change (∀ᶠ _ in (ω : Filter ℕ), f g = 1) ↔ f g = 1
  exact eventually_const

example (ω : Ultrafilter ℕ) (φ : ℕ → G →* H) : (stableKernel ω φ).Normal := inferInstance

example (P : Generators H ι) (f : G →* H) : P.minDisp (Empty.elim : Empty → G) f = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (s := {m | ∃ x : H, ∀ i : Empty,
    P.wordLength (x⁻¹ * f (Empty.elim i) * x) ≤ m}) ⟨1, fun i => i.elim⟩

-- Equal families have a common conjugator, even for an infinite index type.
example [Finite ι] {P : Generators G ι} {δ : ℝ}
    (hP : @Metric.IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ)
    {ω : Ultrafilter ℕ} (a : ℕ → Germ (ω : Filter ℕ) G) :
    ∃ D : Finset ℕ, ∀ g : Germ (ω : Filter ℕ) G,
      (∀ i ∈ D, g * a i * g⁻¹ = a i) → ∀ i, g * a i * g⁻¹ = a i :=
  Generators.finite_conjugator_test hP a a (c := 1) (by simp)

example {X : Type*} [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
    (hX : Metric.IsDeltaHyperbolic X 0) (hgeo : Metric.IsGeodesicSpace X)
    (g : G) (x : X) (hx : g • x = x) (y : X) :
    dist y ((g ^ 2) • y) ≤ dist y (g • y) :=
  hX.dist_sq_le_of_exists_fixed hgeo ⟨x, hx⟩ y
