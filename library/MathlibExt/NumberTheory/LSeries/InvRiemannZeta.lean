/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth

/-!
# The reciprocal of the Riemann zeta function near the half-plane `Re s ≥ 1`

The function `1/ζ(s)`, extended by `0` at the pole `s = 1` of `ζ`
(`MetaMathlibExt.invRiemannZeta`), is holomorphic on an open set containing the closed half-plane
`Re s ≥ 1`, has derivative `1` at `s = 1`, and grows at most polynomially in `|Im s|` in the
vertical strips of that half-plane.

## Main results

* `MetaMathlibExt.differentiableOn_invRiemannZeta`.
* `MetaMathlibExt.hasDerivAt_invRiemannZeta_one`.
* `MetaMathlibExt.exists_norm_invRiemannZeta_le_rpow`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Filter Topology Asymptotics

/-- The reciprocal of the Riemann zeta function, extended by `0` at the pole of `ζ`:
`invRiemannZeta s = 1/ζ(s)` for `s ≠ 1`, and `invRiemannZeta 1 = 0`. -/
noncomputable def invRiemannZeta (w : ℂ) : ℂ := if w = 1 then 0 else (riemannZeta w)⁻¹

/-- **The derivative of `1/ζ` at `s = 1`.** The function `1/ζ(s)`, extended by `0` at the pole
of `ζ`, `s = 1` (`invRiemannZeta`), has derivative `1` at `s = 1`.

Source: Mathlib's `inv_riemannZeta_sub_sub_isBigO`, `1/ζ(s) - (s - 1) = O((s - 1)²)` near `1`. -/
theorem hasDerivAt_invRiemannZeta_one : HasDerivAt invRiemannZeta 1 1 := by
  rw [hasDerivAt_iff_isLittleO]
  have hsq : (fun s : ℂ => (s - 1) ^ 2) =o[𝓝[≠] 1] fun s => s - 1 := by
    have ht : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub_const 1
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (isLittleO_pow_id (𝕜 := ℂ) one_lt_two).comp_tendsto ht
  have hW := inv_riemannZeta_sub_sub_isBigO.trans_isLittleO hsq
  rw [isLittleO_iff] at hW ⊢
  intro c hc
  filter_upwards [eventually_nhdsWithin_iff.1 (hW hc)] with s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [invRiemannZeta]
  · simpa [invRiemannZeta, hs1] using hs hs1

/-- **Holomorphy of `1/ζ` near `Re s ≥ 1`.** The function `1/ζ(s)`, extended by `0` at the pole
of `ζ`, `s = 1` (`invRiemannZeta`), is holomorphic on an open set containing the closed
half-plane `Re s ≥ 1`.

Source: `ζ` is holomorphic away from its simple pole at `s = 1` with residue `1`, and does not
vanish on `Re s ≥ 1` (Hadamard and de la Vallée Poussin); in Mathlib as
`differentiableAt_riemannZeta`, `riemannZeta_residue_one` and
`riemannZeta_ne_zero_of_one_le_re`. -/
theorem differentiableOn_invRiemannZeta :
    ∃ V : Set ℂ, IsOpen V ∧ {w : ℂ | 1 ≤ w.re} ⊆ V ∧ DifferentiableOn ℂ invRiemannZeta V := by
  -- near `1`, `ζ` does not vanish off `1`
  have hnear : ∀ᶠ s in 𝓝 (1 : ℂ), s = 1 ∨ (s ≠ 1 ∧ riemannZeta s ≠ 0) := by
    have h := riemannZeta_residue_one.eventually_ne one_ne_zero
    filter_upwards [eventually_nhdsWithin_iff.1 h] with s hs
    rcases eq_or_ne s 1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, fun h0 => hs h1 (by rw [h0, mul_zero])⟩
  set V : Set ℂ := {s | s = 1 ∨ (s ≠ 1 ∧ riemannZeta s ≠ 0)}
  -- at a point `w ≠ 1` of `V`, `invRiemannZeta` agrees with `ζ⁻¹` nearby
  have hloc : ∀ w : ℂ, w ≠ 1 → invRiemannZeta =ᶠ[𝓝 w] fun s => (riemannZeta s)⁻¹ := fun w hw => by
    filter_upwards [isOpen_ne.mem_nhds hw] with s hs
    simp [invRiemannZeta, hs]
  refine ⟨V, isOpen_iff_mem_nhds.2 fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rcases hw with rfl | ⟨hw1, hw0⟩
    · exact hnear
    · filter_upwards [isOpen_ne.mem_nhds hw1,
        (differentiableAt_riemannZeta hw1).continuousAt.eventually_ne hw0] with s hs1 hs0
      exact Or.inr ⟨hs1, hs0⟩
  · rcases eq_or_ne w 1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, riemannZeta_ne_zero_of_one_le_re hw⟩
  · rcases hw with rfl | ⟨hw1, hw0⟩
    · exact hasDerivAt_invRiemannZeta_one.differentiableAt.differentiableWithinAt
    · exact (((differentiableAt_riemannZeta hw1).inv hw0).congr_of_eventuallyEq
        (hloc w hw1)).differentiableWithinAt

/-- The derivative of `invRiemannZeta` at `s = 1` is `1`, by `hasDerivAt_invRiemannZeta_one`. -/
theorem deriv_invRiemannZeta_one : deriv invRiemannZeta 1 = 1 :=
  hasDerivAt_invRiemannZeta_one.deriv

/-- **Polynomial growth of `1/ζ` near `Re s ≥ 1`.** For every `σ₁` there are `C, A ≥ 0` with
`‖invRiemannZeta s‖ ≤ C |Im s|^A` whenever `1 ≤ Re s ≤ σ₁` and `|Im s| ≥ 2`.

Source: `exists_norm_inv_riemannZeta_le_rpow`, since `invRiemannZeta s = 1/ζ(s)` for `s ≠ 1`. -/
theorem exists_norm_invRiemannZeta_le_rpow (σ₁ : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w : ℂ, 1 ≤ w.re → w.re ≤ σ₁ → 2 ≤ |w.im| →
      ‖invRiemannZeta w‖ ≤ C * |w.im| ^ A := by
  obtain ⟨C, A, hC, hA, h⟩ := exists_norm_inv_riemannZeta_le_rpow σ₁
  refine ⟨C, A, hC, hA, fun w h1 h2 him => ?_⟩
  have hw : w ≠ 1 := fun hw1 => by rw [hw1] at him; norm_num at him
  simp only [invRiemannZeta, hw, ↓reduceIte]
  exact h w h1 h2 him

end MetaMathlibExt
