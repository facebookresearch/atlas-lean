/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DelayedSEIRCapacity

/-!
# Tests for delayed SEIR with limited care
-/

open Domains.Biology.Epidemiology.DelayedSEIRCapacity Set

namespace DomainsTest.Biology.Epidemiology.DelayedSEIRCapacity

-- At zero delay the survival factor is one. Full capacity removes the excess mortality.
example (p : Params) (h : p.τ = 0) :
    p.R₀ 1 = p.b * (p.γ * p.β) / (p.d * (p.μ₁ + p.α₁ + p.α₂ + p.d)) := by
  simp [Params.R₀, Params.k, Params.K, h]

-- Equal changes to the two rates do not give a strict improvement.
example (p : Params) (h : p.α₂ = p.μ₂) : ¬ StrictAntiOn p.R₀ (Icc 0 1) := by
  rw [p.strictAntiOn_R₀_iff, h]
  exact lt_irrefl _

-- At the critical value even a zero-delay system has no positive equilibrium.
example (p : Params) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (h : p.R₀ c = 1) :
    ¬ ∃ S I, 0 < S ∧ 0 < I ∧ p.field c (S, I) (S, I) = 0 := by
  rintro ⟨S, I, he⟩
  exact (lt_irrefl 1) (h ▸ ((p.endemic_iff hc S I).mp he).1)

-- Above threshold the formula gives existence and uniqueness as a pair.
example (p : Params) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (h : 1 < p.R₀ c) :
    ∃! x : ℝ × ℝ, 0 < x.1 ∧ 0 < x.2 ∧ p.field c x x = 0 := by
  refine ⟨(p.b / (p.d * p.R₀ c), p.d / p.β * (p.R₀ c - 1)),
    (p.endemic_iff hc _ _).mpr ⟨h, rfl, rfl⟩, fun x hx => ?_⟩
  obtain ⟨_, hs, hi⟩ := (p.endemic_iff hc x.1 x.2).mp hx
  exact Prod.ext hs hi

end DomainsTest.Biology.Epidemiology.DelayedSEIRCapacity
