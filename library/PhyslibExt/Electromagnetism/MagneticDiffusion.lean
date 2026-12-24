/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibExt.Circuits.UniformOhmicBar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Diffusion of magnetic induction

## i. Overview

Use the conducting approximation to Ampère's law, without a displacement current.

## ii. Key results

- `magneticDiffusion`: the reduced system gives a heat equation for the magnetic field.

## iii. Table of contents

- A. Magnetic diffusion on an open region

## iv. References

- [V. Ivrii, *Partial Differential Equations* (§14.2, pp. 397–398)][ivrii2026pde]
-/

open Filter Metric Set
open scoped ContDiff Topology
open PhyslibExt.Circuits.UniformOhmicBar

namespace PhyslibExt.Electromagnetism

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! ## A. Magnetic diffusion on an open region -/

/-- In a homogeneous isotropic conductor with constant `μ > 0` and `σ > 0`, let the electric
field `E` and magnetic induction `B` be smooth on an open spatial region `Ω` times a time
interval `I`. In the charge-free reduced model, `J = σ E` componentwise, `curl B = μ J`,
`∂ₜB = -curl E` and `div B = 0` there. Then `∂ₜB = (μ σ)⁻¹ Δ B` throughout that region,
with `Δ` the sum of the three second spatial partials on each component and time derivatives
taken within `I`. The interval condition retains the physical setting; the calculation only
needs a fixed time in the set. No displacement current is included.

Source: [V. Ivrii, *Partial Differential Equations* (§14.2.1, (14.2.2)–(14.2.4), p. 397;
§14.2.3, (14.2.7), p. 398)][ivrii2026pde]. The result for an arbitrary positive constant
permeability on an open region is derived here. -/
public theorem magneticDiffusion {Ω : Set (Space 3)} {I : Set ℝ} {μ σ : ℝ}
    (hΩ : IsOpen Ω) (_hI : I.OrdConnected) (hμ : 0 < μ) (hσ : 0 < σ)
    (E B J : Space 3 × ℝ → V) (hE : ContDiffOn ℝ ∞ E (Ω ×ˢ I))
    (hB : ContDiffOn ℝ ∞ B (Ω ×ˢ I))
    (hOhm : ∀ x ∈ Ω, ∀ t ∈ I, ∀ i, J (x, t) i = ohmCurrentDensity σ (E (x, t) i))
    (hAmp : ∀ x ∈ Ω, ∀ t ∈ I, Space.curl (fun y ↦ B (y, t)) x = μ • J (x, t))
    (hFar : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ B (x, s))
      (-Space.curl (fun y ↦ E (y, t)) x) I t)
    (hDiv : ∀ x ∈ Ω, ∀ t ∈ I, Space.div (fun y ↦ B (y, t)) x = 0) :
    ∀ x ∈ Ω, ∀ t ∈ I, HasDerivWithinAt (fun s ↦ B (x, s))
      ((μ * σ)⁻¹ • Space.laplacianVec (fun y ↦ B (y, t)) x) I t := by
  intro x hx t ht
  -- Extend each spatial slice smoothly without changing its germ at x.
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have extend (F : Space 3 × ℝ → V) (hF : ContDiffOn ℝ ∞ F (Ω ×ˢ I)) :
      ∃ G : Space 3 → V, ContDiff ℝ 2 G ∧ G =ᶠ[𝓝 x] (fun y ↦ F (y, t)) := by
    have hs : ContDiffOn ℝ ∞ (fun y ↦ F (y, t)) Ω :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy ↦ ⟨hy, ht⟩)
    refine ⟨fun y ↦ χ y • F (y, t), contDiff_iff_contDiffAt.mpr ?_, ?_⟩
    · intro y
      by_cases hy : y ∈ Ω
      · exact (χ.contDiffAt (n := 2)).smul ((hs.contDiffAt (hΩ.mem_nhds hy)).of_le (by simp))
      · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (mt (@hsub y) hy)] with z hz
        rw [χ.zero_of_le_dist (le_of_not_ge hz), zero_smul]
    · filter_upwards [χ.eventuallyEq_one] with y hy
      rw [hy, Pi.one_apply, one_smul]
  obtain ⟨b, hb, eb⟩ := extend B hB
  obtain ⟨e, he, ee⟩ := extend E hE
  -- First and second spatial derivatives depend only on the germ.
  have coord {f g : Space 3 → V} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
      (fun y ↦ f y i) =ᶠ[𝓝 x] (fun y ↦ g y i) := h.fun_comp (fun v ↦ v i)
  have partialEq {f g : Space 3 → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
      Space.deriv i f =ᶠ[𝓝 x] Space.deriv i g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [Space.deriv_eq, Space.deriv_eq, hy]
  have curlEq {f g : Space 3 → V} (h : f =ᶠ[𝓝 x] g) :
      Space.curl f =ᶠ[𝓝 x] Space.curl g := by
    have hd := eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ partialEq (coord h i) j
    filter_upwards [hd] with y hy
    ext i
    simp only [Space.curl, PiLp.toLp_apply, hy]
  have hd : Space.div b =ᶠ[𝓝 x] 0 := by
    filter_upwards [hΩ.mem_nhds hx, eventually_all.mpr fun i ↦ partialEq (coord eb i) i]
      with y hy h
    rw [Pi.zero_apply, ← hDiv y hy t ht]
    exact Finset.sum_congr rfl fun i _ ↦ h i
  have hg : Space.grad (Space.div b) x = 0 := by
    rw [← Pi.zero_apply (M := fun _ : Space 3 ↦ V) x, ← Space.grad_zero]
    ext i
    exact (partialEq hd i).eq_of_nhds
  have hl : Space.laplacianVec b x = Space.laplacianVec (fun y ↦ B (y, t)) x := by
    ext i
    simp only [Space.laplacianVec, PiLp.toLp_apply, Space.laplacian_eq_sum_snd_deriv]
    exact Finset.sum_congr rfl fun j _ ↦ (partialEq (partialEq (coord eb i) j) j).eq_of_nhds
  have ha : Space.curl b =ᶠ[𝓝 x] (μ * σ) • e := by
    filter_upwards [hΩ.mem_nhds hx, curlEq eb, ee] with y hy hb' he'
    have hj : J (y, t) = σ • E (y, t) := by
      ext i
      exact hOhm y hy t ht i
    rw [hb', hAmp y hy t ht, hj, Pi.smul_apply, he', smul_smul]
  have h := (curlEq ha).eq_of_nhds
  rw [Space.curl_of_curl b hb, Pi.sub_apply, hg, zero_sub, hl,
    Space.curl_smul _ _ (he.differentiable (by decide)), Pi.smul_apply,
    (curlEq ee).eq_of_nhds] at h
  have h' := congrArg (fun z : V ↦ (μ * σ)⁻¹ • z) h
  rw [inv_smul_smul₀ (mul_pos hμ hσ).ne', smul_neg] at h'
  simpa only [← h', neg_neg] using hFar x hx t ht

end PhyslibExt.Electromagnetism
