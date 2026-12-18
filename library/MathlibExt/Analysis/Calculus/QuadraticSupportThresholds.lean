/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp coefficients for tangent quadratic bounds -/

public section

open Filter Set
open scoped Topology

namespace Real

-- Subtracting the tangent polynomial with quadratic coefficient k leaves a critical
-- point. Its second derivative is d - 2k, even without continuity of f'' nearby.
private lemma quadratic_error_jets {f : ℝ → ℝ} {a d : ℝ}
    (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) (hd : HasDerivAt (deriv f) d a) (k : ℝ) :
    let E := fun x => f x - (f a + deriv f a * (x - a) + k * (x - a) ^ 2)
    ContinuousAt E a ∧ deriv E a = 0 ∧ deriv (deriv E) a = d - 2 * k := by
  intro E
  have hE (x : ℝ) (hx : DifferentiableAt ℝ f x) :
      HasDerivAt E (deriv f x - (deriv f a + 2 * k * (x - a))) x := by
    have h := (hasDerivAt_id x).sub_const a
    apply (hx.hasDerivAt.sub (((hasDerivAt_const x (f a)).add (h.const_mul (deriv f a))).add
      ((h.pow 2).const_mul k))).congr_deriv
    simp; ring
  have h' : deriv E =ᶠ[𝓝 a] fun x => deriv f x - (deriv f a + 2 * k * (x - a)) :=
    hf.mono fun x hx => (hE x hx).deriv
  have h₀ := hE a hf.self_of_nhds
  refine ⟨h₀.continuousAt, by simpa using h₀.deriv, ?_⟩
  rw [h'.deriv_eq]
  have dh := hd.sub ((hasDerivAt_const a (deriv f a)).add
    (((hasDerivAt_id a).sub_const a).const_mul (2 * k)))
  change HasDerivAt (fun x => deriv f x - (deriv f a + 2 * k * (x - a)))
    (d - (0 + 2 * k * 1)) a at dh
  simpa using dh.deriv

/-- **Sharp coefficients for local tangent quadratic bounds.** Let $f$ be a real function
which is differentiable in a neighborhood of $a$, and suppose $f'$ has derivative $d$ at $a$.
Put $Q_k(x)=f(a)+f'(a)(x-a)+k(x-a)^2$. The supremum of the real $k$ for which $Q_k\le f$
near $a$ and the infimum of the real $k$ for which $f\le Q_k$ near $a$ are both $d/2$.
Neither assertion says the bound is attained at $k=d/2$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §4.3,
Exercise 4.3.11, p. 175, considers a function differentiable on an open interval. At an interior
point with zero first derivative and positive second derivative it asks for a strict relative
minimum. The hint points to the limit defining the second derivative. The sharp quadratic
coefficients, including at noncritical points, are derived here. -/
theorem isLUB_isGLB_tangent_quadratic_coefficients {f : ℝ → ℝ} {a d : ℝ}
    (hf : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) (hd : HasDerivAt (deriv f) d a) :
    let Q := fun k x : ℝ => f a + deriv f a * (x - a) + k * (x - a) ^ 2
    IsLUB {k : ℝ | ∀ᶠ x in 𝓝 a, Q k x ≤ f x} (d / 2) ∧
      IsGLB {k : ℝ | ∀ᶠ x in 𝓝 a, f x ≤ Q k x} (d / 2) := by
  intro Q
  let E := fun k x : ℝ => f x - Q k x
  have hzero (k : ℝ) : E k a = 0 := by simp [E, Q]
  have hmin {k : ℝ} (hk : k < d / 2) : IsStrictLocalMin (E k) a := by
    obtain ⟨hc, h₁, h₂⟩ := quadratic_error_jets hf hd k
    exact isStrictLocalMin_of_deriv_deriv_pos (h₂ ▸ (by linarith : 0 < d - 2 * k)) h₁ hc
  have hmax {k : ℝ} (hk : d / 2 < k) : IsStrictLocalMax (E k) a := by
    obtain ⟨hc, h₁, h₂⟩ := quadratic_error_jets hf hd k
    exact isStrictLocalMax_of_deriv_deriv_neg (h₂ ▸ (by linarith : d - 2 * k < 0)) h₁ hc
  constructor
  · constructor
    · intro k hk
      by_contra! h
      have hex := ((hmax h : ∀ᶠ x in 𝓝[≠] a, E k x < E k a).and
        (hk.filter_mono nhdsWithin_le_nhds)).exists
      obtain ⟨x, hx, hx'⟩ := hex
      rw [hzero] at hx
      exact (not_lt_of_ge hx') (sub_neg.mp hx)
    · intro b hb
      by_contra! h
      obtain ⟨k, hbk, hkd⟩ := exists_between h
      apply (not_le_of_gt hbk) (hb ?_)
      have h : ∀ᶠ x in 𝓝 a, E k a ≤ E k x := (hmin hkd).isLocalMin
      exact h.mono fun x hx => sub_nonneg.mp (hzero k ▸ hx)
  · constructor
    · intro k hk
      by_contra! h
      have hex := ((hmin h : ∀ᶠ x in 𝓝[≠] a, E k a < E k x).and
        (hk.filter_mono nhdsWithin_le_nhds)).exists
      obtain ⟨x, hx, hx'⟩ := hex
      rw [hzero] at hx
      exact (not_lt_of_ge hx') (sub_pos.mp hx)
    · intro b hb
      by_contra! h
      obtain ⟨k, hdk, hkb⟩ := exists_between h
      apply (not_le_of_gt hkb) (hb ?_)
      have h : ∀ᶠ x in 𝓝 a, E k x ≤ E k a := (hmax hdk).isLocalMax
      exact h.mono fun x hx => sub_nonpos.mp (hzero k ▸ hx)

end Real
