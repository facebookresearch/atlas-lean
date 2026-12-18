/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.Linarith
public import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# Tests for injective holomorphic maps
-/

@[expose] public section

open Set Function Topology
open scoped Manifold

namespace MathlibExtTest.Analysis.Complex.InjectiveHolomorphic

/-- Squaring is injective on the open right half-plane `{z | 0 < z.re}`. -/
private lemma injOn_sq : InjOn (fun z : ℂ ↦ z ^ 2) {z | 0 < z.re} := by
  intro a ha b hb hab
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab with h | h
  · exact h
  · have hre : a.re = -b.re := by rw [h, Complex.neg_re]
    have ha' : 0 < a.re := ha
    have hb' : 0 < b.re := hb
    exfalso
    linarith

/-- The open right half-plane is open. -/
private lemma isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

-- On the right half-plane the derivative of `z ↦ z ^ 2` does not vanish,
example {z : ℂ} (hz : 0 < z.re) : deriv (fun w : ℂ ↦ w ^ 2) z ≠ 0 :=
  Complex.deriv_ne_zero_of_injOn isOpen_re_pos (by fun_prop) injOn_sq hz

-- the image of the right half-plane is open,
example : IsOpen ((fun z : ℂ ↦ z ^ 2) '' {z | 0 < z.re}) :=
  Complex.isOpen_image_of_injOn isOpen_re_pos (by fun_prop) injOn_sq

-- and squaring is a biholomorphic map of the right half-plane onto its image.
example : MetaMathlibExt.IsBiholomorphicOn (fun z : ℂ ↦ z ^ 2) {z | 0 < z.re}
    ((fun z : ℂ ↦ z ^ 2) '' {z | 0 < z.re}) :=
  Complex.isBiholomorphicOn_image_of_injOn isOpen_re_pos (by fun_prop) injOn_sq

-- The inverse of `w ↦ 2 * w + 1` on `ℂ` has derivative `2⁻¹` at every point.
example (z : ℂ) : HasDerivAt (invFunOn (fun w : ℂ ↦ 2 * w + 1) univ) 2⁻¹ (2 * z + 1) := by
  have h := Complex.hasDerivAt_invFunOn (f := fun w : ℂ ↦ 2 * w + 1) isOpen_univ
    (by fun_prop) (fun a _ b _ hab ↦ by simpa using hab) (mem_univ z)
  have hd : HasDerivAt (fun w : ℂ ↦ 2 * w + 1) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).add_const 1
  rwa [hd.deriv] at h

-- No open neighbourhood of `0` carries an injective restriction of `z ↦ z ^ 2`: its derivative
-- vanishes at `0`.
example {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) : ¬InjOn (fun z : ℂ ↦ z ^ 2) U := by
  intro hinj
  have h := Complex.deriv_ne_zero_of_injOn hU (by fun_prop) hinj h0
  simp at h

-- The analogue over `ℝ` fails: `x ↦ x ^ 3` is injective on `ℝ` with derivative `0` at `0`.
example : InjOn (fun x : ℝ ↦ x ^ 3) univ ∧ deriv (fun x : ℝ ↦ x ^ 3) 0 = 0 :=
  ⟨fun _ _ _ _ h ↦ (Odd.strictMono_pow (by decide)).injective h, by simp⟩

-- `ℂ` is a complex manifold of dimension one. The bijection `z ↦ 2 * z + 1` is a homeomorphism
-- with holomorphic inverse,
example :
    ∃ e : ℂ ≃ₜ ℂ, ⇑e = (fun z : ℂ ↦ 2 * z + 1) ∧ MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm :=
  MDifferentiable.exists_homeomorph_of_bijective (Module.finrank_self ℂ)
    (mdifferentiable_iff_differentiable.2 (by fun_prop))
    ⟨fun a b hab ↦ by simpa using hab, fun w ↦ ⟨(w - 1) / 2, by beta_reduce; ring⟩⟩

-- its range is open,
example : IsOpen (range fun z : ℂ ↦ 2 * z + 1) :=
  MDifferentiable.isOpen_range_of_injective (Module.finrank_self ℂ)
    (mdifferentiable_iff_differentiable.2 (by fun_prop)) fun a b hab ↦ by simpa using hab

-- and its left inverse `w ↦ (w - 1) / 2` is holomorphic on the range.
example (x₀ : ℂ) : range (fun z : ℂ ↦ 2 * z + 1) ∈ 𝓝 (2 * x₀ + 1) ∧
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ ↦ (w - 1) / 2) (2 * x₀ + 1) :=
  MDifferentiable.range_mem_nhds_and_mdifferentiableAt_of_leftInverse (Module.finrank_self ℂ)
    (F := fun z : ℂ ↦ 2 * z + 1) (mdifferentiable_iff_differentiable.2 (by fun_prop))
    (fun a b hab ↦ by simpa using hab) (fun x ↦ by ring) x₀

end MathlibExtTest.Analysis.Complex.InjectiveHolomorphic
