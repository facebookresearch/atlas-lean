/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticGaussianQuadSchatunowskySetEq
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

open NumberField MetaMathlibExt

variable {K : Type*} [Field K] [NumberField K] (hK : discr K = -4)

-- Norm five lies just beyond the unrestricted first layer of Q₁ but inside that of Q₂.
example (x : 𝓞 K) (hx : Ideal.absNorm (Ideal.span {x}) = 5) :
    x ∉ quadSchatunowskySet K 1 ∧ x ∈ quadSchatunowskySet K 2 := by
  obtain ⟨h₁, h₂, -⟩ := gaussian_quadSchatunowskySet_eq hK
  rw [h₁, h₂]
  constructor
  · rintro (h | ⟨γ, π, hπ, -, -, rfl⟩ | ⟨π, hπ, hassoc⟩)
    · omega
    · rw [← Ideal.span_singleton_mul_span_singleton, map_mul, hπ] at hx
      omega
    · rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc,
        ← Ideal.span_singleton_mul_span_singleton, map_mul, hπ] at hx
      omega
  · exact Or.inl ⟨by omega, by omega⟩

-- The middle set in ℚ(i) actually attains norm 1800.
example : ∃ x ∈ quadSchatunowskySet (CyclotomicField 4 ℚ) 2,
    Ideal.absNorm (Ideal.span {x}) = 1800 := by
  let F := CyclotomicField 4 ℚ
  have cycloFour : IsCyclotomicExtension {(2 : ℕ) ^ (1 + 1)} ℚ F :=
    CyclotomicField.isCyclotomicExtension (n := 4) (K := ℚ)
  have hd : discr F = -4 := by simpa using IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 F
  obtain ⟨π, hπ, hm, -⟩ := (gaussian_quadSchatunowskySet_eq hd).2.2.2.2.1
  refine ⟨30 * π, hm, ?_⟩
  have deg : Module.finrank ℚ F = 2 := (IsCyclotomicExtension.Rat.finrank 4 F).trans (by decide)
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul, hπ]
  change Ideal.absNorm (Ideal.span {((30 : ℕ) : 𝓞 F)}) * 2 = 1800
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, deg]
  decide

-- The extremizer belongs to Q₃, and outside its associate class the norm bound is strict.
example : ∃ π : 𝓞 K, Ideal.absNorm (Ideal.span {π}) = 2 ∧
    195 * π ∈ quadSchatunowskySet K 3 ∧ ∀ x ∈ quadSchatunowskySet K 3,
      ¬ Associated x (195 * π) →
        Ideal.absNorm (Ideal.span {x}) < Ideal.absNorm (Ideal.span {195 * π}) := by
  obtain ⟨-, -, -, -, -, π, hπ, hm, hmax⟩ := gaussian_quadSchatunowskySet_eq hK
  refine ⟨π, hπ, hm, fun x hx h => ?_⟩
  obtain ⟨hle, heq⟩ := hmax x hx
  exact lt_of_le_of_ne hle (fun hn => h (heq hn))
