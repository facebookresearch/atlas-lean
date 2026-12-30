/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Pólya peaks

For a function `f` on a half-line with `limsup f(s) / s = ρ`, there are arbitrarily large `s` such
that `f (s + u) ≤ f s + ρ * u + ε` for all `|u| ≤ a`, whatever `a` and `ε > 0`. For
`f s = log (T (exp s))` with `T` of order `ρ` these are the logarithms of Pólya peaks of order `ρ`
of `T`.
-/

public section

open Filter Set

namespace ValueDistribution

/-- **Pólya peaks**, in logarithmic form. Let `f` be bounded above on every interval `[s₀, b]`, let
`f s ≤ (ρ + η) * s` for all large `s` and `(ρ - η) * s ≤ f s` for arbitrarily large `s`, whatever
`η > 0`. Then for all `a > 0` and `ε > 0` there are arbitrarily large `s` such that
`f (s + u) ≤ f s + ρ * u + ε` for all `u` with `|u| ≤ a`. -/
theorem frequently_forall_abs_le_add_le {f : ℝ → ℝ} {ρ s₀ : ℝ}
    (hbdd : ∀ b, BddAbove (f '' Icc s₀ b))
    (hup : ∀ η > 0, ∀ᶠ s in atTop, f s ≤ (ρ + η) * s)
    (hlow : ∀ η > 0, ∃ᶠ s in atTop, (ρ - η) * s ≤ f s) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ᶠ s in atTop, ∀ u, |u| ≤ a → f (s + u) ≤ f s + ρ * u + ε := by
  -- `s` is an approximate maximum point of `f s - ρ * s - κ * |s - s₁|` for a large `s₁`
  rw [frequently_atTop]
  intro R₀
  set κ : ℝ := ε / (2 * a) with hκ
  have hκ0 : 0 < κ := by positivity
  set R := max R₀ (max (s₀ + a) 0) with hR
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ∈ Icc s₀ R, f s - ρ * s ≤ M := by
    obtain ⟨M, hM⟩ := hbdd R
    refine ⟨M + |ρ| * (|s₀| + |R|), fun s hs ↦ ?_⟩
    have h1 : f s ≤ M := hM (mem_image_of_mem f hs)
    have h2 : |s| ≤ |s₀| + |R| := by
      rcases abs_cases s with h | h <;> rcases abs_cases s₀ with h' | h' <;>
        rcases abs_cases R with h'' | h'' <;> linarith [hs.1, hs.2]
    have h3 : -(ρ * s) ≤ |ρ| * (|s₀| + |R|) := by
      have h4 := neg_abs_le (ρ * s)
      have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)
      rw [abs_mul] at h4
      linarith
    linarith
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hup (κ / 2) (by positivity))
  obtain ⟨s₁, hs₁, hs₁'⟩ := frequently_atTop.1 (hlow (κ / 2) (by positivity))
    (max R (2 * (M + κ * R + ε) / κ + 1))
  have hs₁R : R ≤ s₁ := (le_max_left _ _).trans hs₁
  have hs₁M : 2 * (M + κ * R + ε) / κ < s₁ :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hs₁)
  have hR0 : 0 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRa : s₀ + a ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  set φ : ℝ → ℝ := fun s ↦ f s - ρ * s - κ * |s - s₁| with hφ
  have hφbdd : BddAbove (φ '' Ici s₀) := by
    obtain ⟨M', hM'⟩ := hbdd (max S s₁)
    refine ⟨max (M' + |ρ| * (|s₀| + |max S s₁|)) (κ * s₁), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s (max S s₁) with h | h
    · refine le_max_of_le_left ?_
      have h1 : f s ≤ M' := hM' (mem_image_of_mem f ⟨hs, h⟩)
      have h2 : |s| ≤ |s₀| + |max S s₁| := by
        have hs' : s₀ ≤ s := hs
        rcases abs_cases s with h | h <;> rcases abs_cases s₀ with h' | h' <;>
          rcases abs_cases (max S s₁) with h'' | h'' <;> linarith
      have h3 : -(ρ * s) ≤ |ρ| * (|s₀| + |max S s₁|) := by
        have h4 := neg_abs_le (ρ * s)
        have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)
        rw [abs_mul] at h4
        linarith
      have h4 : 0 ≤ κ * |s - s₁| := by positivity
      simp only [hφ]
      linarith
    · refine le_max_of_le_right ?_
      have h1 := hS s ((le_max_left _ _).trans h.le)
      have h2 : s₁ < s := (le_max_right _ _).trans_lt h
      have h3 : 0 ≤ s := hR0.trans (hs₁R.trans h2.le)
      simp only [hφ, abs_of_pos (sub_pos.2 h2)]
      nlinarith
  have hs₁mem : s₁ ∈ Ici s₀ := by
    have : s₀ ≤ R := by linarith
    exact this.trans hs₁R
  have hne : (φ '' Ici s₀).Nonempty := ⟨_, mem_image_of_mem φ hs₁mem⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsup⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup (φ '' Ici s₀)) (half_pos hε))
  have hs₁φ : f s₁ - ρ * s₁ ≤ φ s + ε / 2 := by
    have := le_csSup hφbdd (mem_image_of_mem φ hs₁mem)
    have h2 : φ s₁ = f s₁ - ρ * s₁ := by simp [hφ]
    linarith
  have hsR : R ≤ s := by
    by_contra! hlt
    have h1 := hM s ⟨hs, hlt.le⟩
    have h2 : |s - s₁| = s₁ - s := by
      rw [abs_of_neg (by linarith)]
      ring
    have h3 : φ s ≤ M - κ * (s₁ - R) := by
      simp only [hφ, h2]
      nlinarith
    have h4 : 2 * (M + κ * R + ε) < κ * s₁ := by
      rw [div_lt_iff₀ hκ0] at hs₁M
      linarith
    nlinarith
  refine ⟨s, (le_max_left _ _).trans hsR, fun u hu ↦ ?_⟩
  have hsu : s + u ∈ Ici s₀ := by
    have := (abs_le.1 hu).1
    simp only [mem_Ici]
    linarith
  have h1 := le_csSup hφbdd (mem_image_of_mem φ hsu)
  have h2 : |s + u - s₁| ≤ |s - s₁| + a := by
    calc |s + u - s₁| = |(s - s₁) + u| := by ring_nf
      _ ≤ |s - s₁| + |u| := abs_add_le _ _
      _ ≤ |s - s₁| + a := by linarith
  have h3 : κ * a = ε / 2 := by
    rw [hκ]
    field_simp
  have h4 : κ * |s + u - s₁| ≤ κ * |s - s₁| + ε / 2 := by
    rw [← h3, ← mul_add]
    exact mul_le_mul_of_nonneg_left h2 hκ0.le
  simp only [hφ] at h1 hsup
  linarith

end ValueDistribution
