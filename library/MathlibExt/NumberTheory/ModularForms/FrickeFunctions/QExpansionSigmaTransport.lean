/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_WLight_qExpansion_sigmaTransport_package.lean`
and
`P2M/Sol/S_WLight_qExpansion_sigmaTransport_package.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
import MathlibExt.NumberTheory.ModularForms.FrickeFunctions.QExpansionHelpers

/-!
# Transport of q-expansion coefficients along a field embedding

This file transports q-expansion coefficients along a field embedding through polynomial
expressions in holomorphic functions with moderate growth at the cusp.

## Main statement

* `ModularForm.qExpansion_sigmaTransport_package`
-/
namespace FrickeFunctions.QExpansionSigmaTransport

noncomputable section

open Complex
open Real
open UpperHalfPlane
open Function
open Filter
open Polynomial
open Real.Polynomial
open scoped Topology Manifold MatrixGroups ModularForm
open FrickeFunctions.QExpansionHelpers

namespace Aux

section KPoleAlgebra

open ModularForm

variable {N : ℕ}

/-- For holomorphic `g₁`, `g₂` such that `g₁ * Δ ^ m` and `g₂ * Δ ^ m` are bounded at `i∞` and
`N`-periodic (after composing with `ofComplex`), with `N ≠ 0`, the width-`N` q-expansion of
`(g₁ + g₂) * Δ ^ m` is the sum of those of `g₁ * Δ ^ m` and `g₂ * Δ ^ m`. -/
private lemma qExpansion_add_mul_discPow [NeZero N] {m : ℕ} {g₁ g₂ : ℍ → ℂ}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂)
    (h₁per : Function.Periodic ((g₁ * ⇑CuspForm.discriminant ^ m) ∘ ofComplex) N)
    (h₁bd : IsBoundedAtImInfty (g₁ * ⇑CuspForm.discriminant ^ m))
    (h₂per : Function.Periodic ((g₂ * ⇑CuspForm.discriminant ^ m) ∘ ofComplex) N)
    (h₂bd : IsBoundedAtImInfty (g₂ * ⇑CuspForm.discriminant ^ m)) :
    qExpansion N ((g₁ + g₂) * ⇑CuspForm.discriminant ^ m) =
      qExpansion N (g₁ * ⇑CuspForm.discriminant ^ m) +
        qExpansion N (g₂ * ⇑CuspForm.discriminant ^ m) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [add_mul, qExpansion_add
    (analyticAt_cuspFunction_zero hN h₁per (mdiff_mul_discPow hg₁ m) h₁bd)
    (analyticAt_cuspFunction_zero hN h₂per (mdiff_mul_discPow hg₂ m) h₂bd)]

/-- For holomorphic `g₁`, `g₂` and `N ≠ 0`, if `KPoleAt K N m g₁` and `KPoleAt K N m g₂` hold,
then so does `KPoleAt K N m (g₁ + g₂)`. -/
private lemma KPoleAt.addAt {K : IntermediateField ℚ ℂ} [NeZero N] {m : ℕ} {g₁ g₂ : ℍ → ℂ}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂)
    (h₁ : KPoleAt K N m g₁) (h₂ : KPoleAt K N m g₂) : KPoleAt K N m (g₁ + g₂) := by
  obtain ⟨h₁per, h₁bd, h₁mem⟩ := h₁
  obtain ⟨h₂per, h₂bd, h₂mem⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul]
    exact h₁per.add h₂per
  · rw [add_mul]
    exact h₁bd.add h₂bd
  · intro n
    rw [qExpansion_add_mul_discPow hg₁ hg₂ h₁per h₁bd h₂per h₂bd, map_add]
    exact add_mem (h₁mem n) (h₂mem n)

end KPoleAlgebra

section Transport

open ModularForm

variable {N : ℕ} {K : IntermediateField ℚ ℂ} {φ : ↥K →+* ℂ}

private def TransAt (K : IntermediateField ℚ ℂ) (φ : ↥K →+* ℂ) (N m : ℕ)
    (g g' : ℍ → ℂ) : Prop :=
  KPoleAt K N m g ∧ KPoleAt K N m g' ∧
  ∀ (n : ℕ) (z : ↥K), (z : ℂ) = (qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n →
    (qExpansion N (g' * ⇑CuspForm.discriminant ^ m)).coeff n = φ z

private def Trans (K : IntermediateField ℚ ℂ) (φ : ↥K →+* ℂ) (N : ℕ)
    (g g' : ℍ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g' ∧ ∃ m, TransAt K φ N m g g'

private lemma TransAt.of_eq {m m₂ : ℕ} {g₁ g₁' g₂ g₂' : ℍ → ℂ}
    (h : TransAt K φ N m g₁ g₁')
    (e : g₁ * ⇑CuspForm.discriminant ^ m = g₂ * ⇑CuspForm.discriminant ^ m₂)
    (e' : g₁' * ⇑CuspForm.discriminant ^ m = g₂' * ⇑CuspForm.discriminant ^ m₂) :
    TransAt K φ N m₂ g₂ g₂' := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩, hrel⟩ := h
  rw [e] at h1 h2 h3
  rw [e'] at h1' h2' h3'
  refine ⟨⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩, ?_⟩
  intro n z hz
  rw [← e']
  rw [← e] at hz
  exact hrel n z hz

private lemma qExpansion_mul_pad [NeZero N] {m₁ m₂ : ℕ} {g₁ g₂ : ℍ → ℂ}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂)
    (h₁per : Function.Periodic ((g₁ * ⇑CuspForm.discriminant ^ m₁) ∘ ofComplex) N)
    (h₁bd : IsBoundedAtImInfty (g₁ * ⇑CuspForm.discriminant ^ m₁))
    (h₂per : Function.Periodic ((g₂ * ⇑CuspForm.discriminant ^ m₂) ∘ ofComplex) N)
    (h₂bd : IsBoundedAtImInfty (g₂ * ⇑CuspForm.discriminant ^ m₂)) :
    qExpansion N ((g₁ * g₂) * ⇑CuspForm.discriminant ^ (m₁ + m₂)) =
      qExpansion N (g₁ * ⇑CuspForm.discriminant ^ m₁) *
        qExpansion N (g₂ * ⇑CuspForm.discriminant ^ m₂) := by
  have hshape : ((g₁ * g₂) * ⇑CuspForm.discriminant ^ (m₁ + m₂) : ℍ → ℂ) =
      (g₁ * ⇑CuspForm.discriminant ^ m₁) * (g₂ * ⇑CuspForm.discriminant ^ m₂) := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply, pow_add]
    ring
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [hshape, qExpansion_mul
    (analyticAt_cuspFunction_zero hN h₁per (mdiff_mul_discPow hg₁ m₁) h₁bd)
    (analyticAt_cuspFunction_zero hN h₂per (mdiff_mul_discPow hg₂ m₂) h₂bd)]

private lemma KPoleAt.mulAt [NeZero N] {m₁ m₂ : ℕ} {g₁ g₂ : ℍ → ℂ}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂)
    (h₁ : KPoleAt K N m₁ g₁) (h₂ : KPoleAt K N m₂ g₂) :
    KPoleAt K N (m₁ + m₂) (g₁ * g₂) := by
  obtain ⟨h₁per, h₁bd, h₁mem⟩ := h₁
  obtain ⟨h₂per, h₂bd, h₂mem⟩ := h₂
  have hshape : ((g₁ * g₂) * ⇑CuspForm.discriminant ^ (m₁ + m₂) : ℍ → ℂ) =
      (g₁ * ⇑CuspForm.discriminant ^ m₁) * (g₂ * ⇑CuspForm.discriminant ^ m₂) := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply, pow_add]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hshape]
    exact h₁per.mul h₂per
  · rw [hshape]
    exact h₁bd.mul h₂bd
  · intro n
    rw [qExpansion_mul_pad hg₁ hg₂ h₁per h₁bd h₂per h₂bd, PowerSeries.coeff_mul]
    exact sum_mem fun ij _ => mul_mem (h₁mem ij.1) (h₂mem ij.2)

private lemma TransAt.mulT [NeZero N] {m₁ m₂ : ℕ} {g₁ g₁' g₂ g₂' : ℍ → ℂ}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₁' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁')
    (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂) (hg₂' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂')
    (h₁ : TransAt K φ N m₁ g₁ g₁') (h₂ : TransAt K φ N m₂ g₂ g₂') :
    TransAt K φ N (m₁ + m₂) (g₁ * g₂) (g₁' * g₂') := by
  obtain ⟨hK₁, hK₁', hrel₁⟩ := h₁
  obtain ⟨hK₂, hK₂', hrel₂⟩ := h₂
  refine ⟨KPoleAt.mulAt hg₁ hg₂ hK₁ hK₂, KPoleAt.mulAt hg₁' hg₂' hK₁' hK₂', ?_⟩
  intro n z hz
  rw [qExpansion_mul_pad hg₁ hg₂ hK₁.1 hK₁.2.1 hK₂.1 hK₂.2.1, PowerSeries.coeff_mul] at hz
  rw [qExpansion_mul_pad hg₁' hg₂' hK₁'.1 hK₁'.2.1 hK₂'.1 hK₂'.2.1, PowerSeries.coeff_mul]
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (qExpansion N (g₁' * ⇑CuspForm.discriminant ^ m₁)).coeff ij.1 *
        (qExpansion N (g₂' * ⇑CuspForm.discriminant ^ m₂)).coeff ij.2 =
      φ (⟨(qExpansion N (g₁ * ⇑CuspForm.discriminant ^ m₁)).coeff ij.1, hK₁.2.2 ij.1⟩ *
        ⟨(qExpansion N (g₂ * ⇑CuspForm.discriminant ^ m₂)).coeff ij.2, hK₂.2.2 ij.2⟩) := by
    intro ij _
    rw [map_mul, hrel₁ ij.1 ⟨_, hK₁.2.2 ij.1⟩ rfl, hrel₂ ij.2 ⟨_, hK₂.2.2 ij.2⟩ rfl]
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  congr 1
  apply Subtype.ext
  rw [hz, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun ij _ => rfl

private lemma transAt_self_of_rat {m : ℕ} {g : ℍ → ℂ}
    (hper : Function.Periodic ((g * ⇑CuspForm.discriminant ^ m) ∘ ofComplex) N)
    (hbd : IsBoundedAtImInfty (g * ⇑CuspForm.discriminant ^ m))
    (hrat : ∀ n : ℕ, ∃ q : ℚ, (qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n = (q : ℂ)) :
    TransAt K φ N m g g := by
  have hmem : ∀ n : ℕ, (qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n ∈ K := by
    intro n
    obtain ⟨q, hq⟩ := hrat n
    rw [hq]
    exact SubfieldClass.ratCast_mem K q
  refine ⟨⟨hper, hbd, hmem⟩, ⟨hper, hbd, hmem⟩, ?_⟩
  intro n z hz
  obtain ⟨q, hq⟩ := hrat n
  have hzq : z = (q : ↥K) := by
    apply Subtype.ext
    rw [hz, hq]
    push_cast
    rfl
  rw [hzq, map_ratCast, ← hq]

private lemma TransAt.padT [NeZero N] {m m' : ℕ} {g g' : ℍ → ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g')
    (hm : m ≤ m') (h : TransAt K φ N m g g') : TransAt K φ N m' g g' := by
  have hone : ∀ k : ℕ, ((⇑CuspForm.discriminant ^ k : ℍ → ℂ) *
      ⇑CuspForm.discriminant ^ 0 : ℍ → ℂ) = ⇑CuspForm.discriminant ^ k := by
    intro k; funext τ; simp
  have hΔ : TransAt K φ N 0 ((⇑CuspForm.discriminant : ℍ → ℂ) ^ (m' - m))
      ((⇑CuspForm.discriminant : ℍ → ℂ) ^ (m' - m)) := by
    refine transAt_self_of_rat ?_ ?_ ?_
    · rw [hone]
      exact periodic_discPow_comp_ofComplex (m' - m) N
    · rw [hone]
      exact isBoundedAtImInfty_discPow (m' - m)
    · intro n
      rw [hone]
      -- the coefficients of `Δ ^ (m' - m)` lie in every `K`, in particular in `⊥ = ℚ`
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp
        (qExpansion_discPow_coeff_mem (N := N) (⊥ : IntermediateField ℚ ℂ) (m' - m) n)
      exact ⟨q, by rw [← hq, eq_ratCast]⟩
  have hhol : MDiff (⇑CuspForm.discriminant ^ (m' - m) : ℍ → ℂ) :=
    CuspForm.discriminant.holo'.pow (m' - m)
  have hmul := TransAt.mulT hg hg' hhol hhol h hΔ
  refine hmul.of_eq ?_ ?_
  · funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [mul_assoc, ← pow_add, show m' - m + (m + 0) = m' by omega]
  · funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [mul_assoc, ← pow_add, show m' - m + (m + 0) = m' by omega]

private lemma TransAt.addT [NeZero N] {m : ℕ} {g₁ g₁' g₂ g₂' : ℍ → ℂ}
    (hg₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁) (hg₁' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₁')
    (hg₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂) (hg₂' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₂')
    (h₁ : TransAt K φ N m g₁ g₁') (h₂ : TransAt K φ N m g₂ g₂') :
    TransAt K φ N m (g₁ + g₂) (g₁' + g₂') := by
  obtain ⟨hK₁, hK₁', hrel₁⟩ := h₁
  obtain ⟨hK₂, hK₂', hrel₂⟩ := h₂
  refine ⟨KPoleAt.addAt hg₁ hg₂ hK₁ hK₂, KPoleAt.addAt hg₁' hg₂' hK₁' hK₂', ?_⟩
  intro n z hz
  rw [qExpansion_add_mul_discPow hg₁ hg₂ hK₁.1 hK₁.2.1 hK₂.1 hK₂.2.1, map_add] at hz
  rw [qExpansion_add_mul_discPow hg₁' hg₂' hK₁'.1 hK₁'.2.1 hK₂'.1 hK₂'.2.1, map_add,
    hrel₁ n ⟨_, hK₁.2.2 n⟩ rfl, hrel₂ n ⟨_, hK₂.2.2 n⟩ rfl, ← map_add]
  congr 1
  apply Subtype.ext
  rw [hz]
  rfl

private lemma Trans.addF [NeZero N] {g₁ g₁' g₂ g₂' : ℍ → ℂ}
    (h₁ : Trans K φ N g₁ g₁') (h₂ : Trans K φ N g₂ g₂') :
    Trans K φ N (g₁ + g₂) (g₁' + g₂') := by
  obtain ⟨hm₁, hm₁', m₁, hT₁⟩ := h₁
  obtain ⟨hm₂, hm₂', m₂, hT₂⟩ := h₂
  exact ⟨hm₁.add hm₂, hm₁'.add hm₂', max m₁ m₂,
    TransAt.addT hm₁ hm₁' hm₂ hm₂'
      (hT₁.padT hm₁ hm₁' (le_max_left m₁ m₂))
      (hT₂.padT hm₂ hm₂' (le_max_right m₁ m₂))⟩

private lemma Trans.mulF [NeZero N] {g₁ g₁' g₂ g₂' : ℍ → ℂ}
    (h₁ : Trans K φ N g₁ g₁') (h₂ : Trans K φ N g₂ g₂') :
    Trans K φ N (g₁ * g₂) (g₁' * g₂') := by
  obtain ⟨hm₁, hm₁', m₁, hT₁⟩ := h₁
  obtain ⟨hm₂, hm₂', m₂, hT₂⟩ := h₂
  exact ⟨hm₁.mul hm₂, hm₁'.mul hm₂', m₁ + m₂, TransAt.mulT hm₁ hm₁' hm₂ hm₂' hT₁ hT₂⟩

private lemma qExpansion_const_coeff [NeZero N] (x : ℂ) (n : ℕ) :
    (qExpansion N ((fun _ : ℍ => x) * ⇑CuspForm.discriminant ^ 0)).coeff n =
      if n = 0 then x else 0 := by
  have hshape : ((fun _ : ℍ => x) * ⇑CuspForm.discriminant ^ 0 : ℍ → ℂ) =
      x • (1 : ℍ → ℂ) := by
    funext τ; simp
  have hone_bd : IsBoundedAtImInfty (1 : ℍ → ℂ) := by
    have h1 : (1 : ℍ → ℂ) = fun _ : ℍ => (1 : ℂ) := rfl
    rw [h1]
    exact Filter.const_boundedAtFilter _ _
  have han : AnalyticAt ℂ (cuspFunction N (1 : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (NeZero.pos N)) (fun _ ↦ rfl)
      mdifferentiable_const hone_bd
  rw [hshape, qExpansion_smul han, qExpansion_one, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_one]
  split <;> simp

private lemma transAt_const [NeZero N] (hφK : ∀ z : ↥K, φ z ∈ K) (c : ↥K) :
    TransAt K φ N 0 (fun _ : ℍ => (c : ℂ)) (fun _ : ℍ => φ c) := by
  have hdata : ∀ x : ℂ, Function.Periodic
      (((fun _ : ℍ => x) * ⇑CuspForm.discriminant ^ 0 : ℍ → ℂ) ∘ ofComplex) N ∧
      IsBoundedAtImInfty ((fun _ : ℍ => x) * ⇑CuspForm.discriminant ^ 0) := by
    intro x
    have hshape : ((fun _ : ℍ => x) * ⇑CuspForm.discriminant ^ 0 : ℍ → ℂ) =
        fun _ : ℍ => x := by
      funext τ; simp
    rw [hshape]
    exact ⟨fun t => rfl, Filter.const_boundedAtFilter _ _⟩
  refine ⟨⟨(hdata _).1, (hdata _).2, ?_⟩, ⟨(hdata _).1, (hdata _).2, ?_⟩, ?_⟩
  · intro n
    rw [qExpansion_const_coeff]
    split
    · exact c.2
    · exact zero_mem _
  · intro n
    rw [qExpansion_const_coeff]
    split
    · exact hφK c
    · exact zero_mem _
  · intro n z hz
    rw [qExpansion_const_coeff] at hz
    rw [qExpansion_const_coeff]
    split at hz
    · rename_i hn
      rw [ite_eq_left hn]
      have hzc : z = c := Subtype.ext hz
      rw [hzc]
    · rename_i hn
      rw [ite_eq_right hn]
      have hz0 : z = 0 := Subtype.ext (by rw [hz]; rfl)
      rw [hz0, map_zero]

private lemma trans_jf [NeZero N] {jf : ℍ → ℂ}
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    Trans K φ N jf jf := by
  have hshape : (jf * ⇑CuspForm.discriminant ^ 1 : ℍ → ℂ) = ⇑(ModularForm.E₄.pow 3) := by
    funext τ
    rw [congrFun (ModularForm.coe_pow ModularForm.E₄ 3) τ, Pi.pow_apply]
    simp only [Pi.mul_apply, pow_one, hjf τ]
    rw [congrFun CuspForm.coe_discriminant τ]
    exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero τ)
  have hhol3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) :=
    (ModularForm.E₄.pow 3).holo'
  have hbd3 : IsBoundedAtImInfty (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) :=
    ModularFormClass.bdd_at_infty (ModularForm.E₄.pow 3)
  have hper3 : Function.Periodic ((⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E₄.pow 3)
      one_mem_strictPeriods_SL
  have hjmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
    have h1 : jf = fun τ => ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := funext hjf
    rw [h1]
    exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  refine ⟨hjmd, hjmd, 1, transAt_self_of_rat ?_ ?_ ?_⟩
  · rw [hshape]
    simpa using hper3.nat_mul N
  · rw [hshape]
    exact hbd3
  · intro n
    rw [hshape, qExpansion_coeff_width (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) (NeZero.ne N)
      hper3 hhol3 hbd3]
    split
    · have he : qExpansion 1 (⇑(ModularForm.E₄.pow 3) : ℍ → ℂ) =
          (qExpansion 1 ModularForm.E₄) ^ 3 :=
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ 3
      rw [he]
      exact ratCoeff_pow (ratCoeff_E (by norm_num) (by decide)) 3 _
    · exact ⟨0, by push_cast; ring⟩

private lemma trans_aeval [NeZero N] (hφK : ∀ z : ↥K, φ z ∈ K) {Idx : Type*}
    {gen gen' : Idx → ℍ → ℂ}
    (hgen : ∀ i, Trans K φ N (gen i) (gen' i)) (R : MvPolynomial Idx ↥K) :
    Trans K φ N (MvPolynomial.aeval gen (MvPolynomial.map (algebraMap ↥K ℂ) R))
      (MvPolynomial.aeval gen' (MvPolynomial.map (φ : ↥K →+* ℂ) R)) := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    have e1 : (algebraMap ℂ (ℍ → ℂ)) ((algebraMap ↥K ℂ) c) = fun _ : ℍ => (c : ℂ) := rfl
    have e2 : (algebraMap ℂ (ℍ → ℂ)) (φ c) = fun _ : ℍ => φ c := rfl
    rw [e1, e2]
    exact ⟨mdifferentiable_const, mdifferentiable_const, 0, transAt_const hφK c⟩
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, map_add]
    exact Trans.addF ihp ihq
  | mul_X p i ih =>
    have e1 : MvPolynomial.map (algebraMap ↥K ℂ) (p * MvPolynomial.X i) =
        MvPolynomial.map (algebraMap ↥K ℂ) p * MvPolynomial.X i := by
      rw [map_mul, MvPolynomial.map_X]
    have e2 : MvPolynomial.map (φ : ↥K →+* ℂ) (p * MvPolynomial.X i) =
        MvPolynomial.map (φ : ↥K →+* ℂ) p * MvPolynomial.X i := by
      rw [map_mul, MvPolynomial.map_X]
    rw [e1, e2, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact Trans.mulF ih (hgen i)

end Transport

section IdentityTransport

open ModularForm

variable {N : ℕ} {K : IntermediateField ℚ ℂ} {φ : ↥K →+* ℂ}

private lemma analyticAt_zero_fn [NeZero N] :
    AnalyticAt ℂ (cuspFunction N (0 : ℍ → ℂ)) 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine analyticAt_cuspFunction_zero hN' (fun x => rfl) mdifferentiable_const ?_
  have h0 : (0 : ℍ → ℂ) = fun _ : ℍ => (0 : ℂ) := rfl
  rw [h0]
  exact Filter.const_boundedAtFilter _ _

private lemma qExpansion_zero_fn [NeZero N] : qExpansion N (0 : ℍ → ℂ) = 0 := by
  have h0 : (0 : ℍ → ℂ) = (0 : ℂ) • (0 : ℍ → ℂ) := by rw [zero_smul]
  rw [h0, qExpansion_smul analyticAt_zero_fn, zero_smul]

private lemma discPow_ne_zero (m : ℕ) (τ : ℍ) :
    ((⇑CuspForm.discriminant : ℍ → ℂ) ^ m) τ ≠ 0 := by
  simp only [Pi.pow_apply]
  refine pow_ne_zero m ?_
  rw [congrFun CuspForm.coe_discriminant τ]
  exact ModularForm.discriminant_ne_zero τ

private lemma Trans.eq_zero_fwd [NeZero N] {g g' : ℍ → ℂ}
    (h : Trans K φ N g g') (hg0 : g = 0) : g' = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨hm, hm', m, ⟨hK1, hK1', hrel⟩⟩ := h
  have hq0 : qExpansion N (g * ⇑CuspForm.discriminant ^ m) = 0 := by
    have h1 : (g * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) = 0 := by
      rw [hg0]; funext τ; simp
    rw [h1, qExpansion_zero_fn]
  have hq0' : qExpansion N (g' * ⇑CuspForm.discriminant ^ m) = 0 := by
    ext n
    have hcoeff : (qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n = 0 := by
      rw [hq0, map_zero]
    have h2 := hrel n ⟨_, hK1.2.2 n⟩ rfl
    rw [h2]
    have hz0 : (⟨(qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n, hK1.2.2 n⟩ : ↥K)
        = 0 := Subtype.ext hcoeff
    rw [hz0, map_zero, map_zero]
  have hfn0 : (g' * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) = 0 := by
    rw [qExpansion_eq_zero_iff hN' hK1'.1 (mdiff_mul_discPow hm' m) hK1'.2.1] at hq0'
    exact hq0'
  funext τ
  have h3 := congrFun hfn0 τ
  simp only [Pi.mul_apply, Pi.zero_apply] at h3 ⊢
  exact (mul_eq_zero.mp h3).resolve_right (discPow_ne_zero m τ)

private lemma Trans.eq_zero_rev [NeZero N] {g g' : ℍ → ℂ}
    (h : Trans K φ N g g') (hg0' : g' = 0) : g = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨hm, hm', m, ⟨hK1, hK1', hrel⟩⟩ := h
  have hq0' : qExpansion N (g' * ⇑CuspForm.discriminant ^ m) = 0 := by
    have h1 : (g' * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) = 0 := by
      rw [hg0']; funext τ; simp
    rw [h1, qExpansion_zero_fn]
  have hq0 : qExpansion N (g * ⇑CuspForm.discriminant ^ m) = 0 := by
    ext n
    have h2 := hrel n ⟨_, hK1.2.2 n⟩ rfl
    have h3 : φ (⟨(qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n, hK1.2.2 n⟩ : ↥K)
        = 0 := by
      rw [← h2, hq0', map_zero]
    have h4 := φ.injective (by rw [h3, map_zero] :
      φ (⟨(qExpansion N (g * ⇑CuspForm.discriminant ^ m)).coeff n, hK1.2.2 n⟩ : ↥K) = φ 0)
    have h5 := congrArg (fun z : ↥K => (z : ℂ)) h4
    simpa using h5
  have hfn0 : (g * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) = 0 := by
    rw [qExpansion_eq_zero_iff hN' hK1.1 (mdiff_mul_discPow hm m) hK1.2.1] at hq0
    exact hq0
  funext τ
  have h3 := congrFun hfn0 τ
  simp only [Pi.mul_apply, Pi.zero_apply] at h3 ⊢
  exact (mul_eq_zero.mp h3).resolve_right (discPow_ne_zero m τ)

end IdentityTransport

end Aux

open Aux in
/-- Let `K` be a subfield of `ℂ` and `φ : K →+* ℂ` with values in `K`, and let `T g g'` say that
`g`, `g'` are holomorphic and for some `m` both `g Δ ^ m` and `g' Δ ^ m` are `N`-periodic,
bounded at `i∞`, with q-coefficients in `K`, and `φ` maps the coefficients of `g Δ ^ m` to
those of `g' Δ ^ m`. Then `T` is preserved by evaluating a polynomial over `K` (with `φ`
applied to its coefficients on the right), `T g g'` implies `g = 0 ↔ g' = 0`, and `T j j`
holds. -/
public theorem _root_.ModularForm.qExpansion_sigmaTransport_package (N : ℕ) [NeZero N]
    (K : IntermediateField ℚ ℂ) (φ : ↥K →+* ℂ) (hφK : ∀ z : ↥K, φ z ∈ K)
    (T : (ℍ → ℂ) → (ℍ → ℂ) → Prop)
    (hT : ∀ g g' : ℍ → ℂ, T g g' ↔
        (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g' ∧
          ∃ m : ℕ,
            (Function.Periodic ((g * ModularForm.discriminant ^ m) ∘ UpperHalfPlane.ofComplex) N ∧
              IsBoundedAtImInfty (g * ModularForm.discriminant ^ m) ∧
              ∀ n : ℕ,
                (UpperHalfPlane.qExpansion N (g * ModularForm.discriminant ^ m)).coeff n ∈ K) ∧
            (Function.Periodic ((g' * ModularForm.discriminant ^ m) ∘ UpperHalfPlane.ofComplex) N ∧
              IsBoundedAtImInfty (g' * ModularForm.discriminant ^ m) ∧
              ∀ n : ℕ,
                (UpperHalfPlane.qExpansion N (g' * ModularForm.discriminant ^ m)).coeff n ∈ K) ∧
            ∀ (n : ℕ) (z : ↥K),
              (z : ℂ) = (UpperHalfPlane.qExpansion N (g * ModularForm.discriminant ^ m)).coeff n →
              (UpperHalfPlane.qExpansion N (g' * ModularForm.discriminant ^ m)).coeff n = φ z)) :
    (∀ {ι : Type*} (g g' : ι → ℍ → ℂ), (∀ i : ι, T (g i) (g' i)) → ∀ R : MvPolynomial ι ↥K,
        T (MvPolynomial.aeval g (MvPolynomial.map (algebraMap ↥K ℂ) R))
          (MvPolynomial.aeval g' (MvPolynomial.map φ R))) ∧
    (∀ g g' : ℍ → ℂ, T g g' → (g = 0 ↔ g' = 0)) ∧
    ∀ jf : ℍ → ℂ, (∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) → T jf jf :=
        by
  have hT' : ∀ g g' : ℍ → ℂ, T g g' ↔ Trans K φ N g g' := fun g g' => hT g g'
  refine ⟨fun g g' hg R => ?_, fun g g' h => ?_, fun jf hjf => (hT' jf jf).mpr (trans_jf hjf)⟩
  · exact (hT' _ _).mpr (trans_aeval hφK (fun i => (hT' _ _).mp (hg i)) R)
  · have h' := (hT' g g').mp h
    exact ⟨fun h0 => h'.eq_zero_fwd h0, fun h0 => h'.eq_zero_rev h0⟩

end

end QExpansionSigmaTransport

end FrickeFunctions
