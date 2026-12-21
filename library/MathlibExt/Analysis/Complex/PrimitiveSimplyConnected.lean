/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Comp
import MathlibExt.Analysis.Complex.HarmonicConjugateSimplyConnected
import MathlibExt.Analysis.Complex.RiemannMapping

/-!
# Primitives of holomorphic functions on simply connected domains

A function holomorphic on an open simply connected set `U ⊆ ℂ` has a primitive on `U`
(`DifferentiableOn.isExactOn_of_isSimplyConnected`). Mathlib proves this on discs
(`DifferentiableOn.isExactOn_ball`) and on the whole plane (`Differentiable.isExactOn_univ`).

The proof carries the disc case along a Riemann map. For `U ≠ ℂ`, let `φ` map `U` holomorphically
and bijectively onto the unit disc (`riemannMapping_normalized`), and let `ψ` be its inverse,
holomorphic on the disc (`Complex.analyticAt_invFunOn`). The function `ζ ↦ ψ' ζ • f (ψ ζ)` is
holomorphic on the disc, so it has a primitive `H` there, and `H ∘ φ` is a primitive of `f` on `U`:
by the chain rule its derivative at `z` is `φ' z • ψ' (φ z) • f z`, and `ψ' (φ z) * φ' z = 1`
because `ψ ∘ φ` is the identity near `z`. Simple connectivity is Mathlib's topological
`IsSimplyConnected`.
-/

open Function Metric Set

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}
  {U : Set ℂ}

/-- **Holomorphic functions on simply connected domains have primitives.** If `U ⊆ ℂ` is open and
simply connected (Mathlib's topological `IsSimplyConnected`) and `f : ℂ → E`, with values in a
complex Banach space, is complex differentiable on `U`, then `f` is exact on `U`: some
`g : ℂ → E` has complex derivative `f z` at every `z ∈ U`.

Derived here from Mathlib's disc case `DifferentiableOn.isExactOn_ball`, carried along the Riemann
map of `MathlibExt.Analysis.Complex.RiemannMapping` (and Mathlib's `Differentiable.isExactOn_univ`
when `U` is the whole plane). -/
public theorem _root_.DifferentiableOn.isExactOn_of_isSimplyConnected (hU : IsOpen U)
    (hUc : IsSimplyConnected U) (hf : DifferentiableOn ℂ f U) : IsExactOn f U := by
  by_cases hUu : U = univ
  · subst hUu
    exact (differentiableOn_univ.1 hf).isExactOn_univ
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  obtain ⟨φ, hφ, hbij, -⟩ :=
    MathlibExt.Analysis.Complex.RiemannMappingWanted.riemannMapping_normalized hU hUc hUu hz₀
  set ψ := invFunOn φ U
  have hleft : ∀ z ∈ U, ψ (φ z) = z := fun z hz => hbij.injOn.leftInvOn_invFunOn hz
  -- The inverse `ψ` maps the disc into `U` and is holomorphic there.
  have hψ : ∀ ζ ∈ ball (0 : ℂ) 1, ψ ζ ∈ U ∧ AnalyticAt ℂ ψ ζ := by
    intro ζ hζ
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hζ
    exact ⟨by rw [hleft z hz]; exact hz, analyticAt_invFunOn hU hφ hbij.injOn hz⟩
  -- The pullback `ζ ↦ ψ' ζ • f (ψ ζ)` of `f` to the disc has a primitive `H` there.
  obtain ⟨H, hH⟩ : IsExactOn (fun ζ => deriv ψ ζ • f (ψ ζ)) (ball 0 1) := by
    refine DifferentiableOn.isExactOn_ball fun ζ hζ => ?_
    obtain ⟨hζU, hψa⟩ := hψ ζ hζ
    exact (hψa.deriv.differentiableAt.smul ((hf.differentiableAt (hU.mem_nhds hζU)).comp ζ
      hψa.differentiableAt)).differentiableWithinAt
  refine ⟨H ∘ φ, fun z hz => ?_⟩
  have hφz : HasDerivAt φ (deriv φ z) z := (hφ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  -- `ψ' (φ z) * φ' z = 1`, since `ψ ∘ φ` is the identity near `z`.
  have hone : deriv ψ (φ z) * deriv φ z = 1 := by
    refine (((hψ _ (hbij.mapsTo hz)).2.differentiableAt.hasDerivAt).comp z hφz).unique ?_
    exact (hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => hleft y hy)
  have h := (hH _ (hbij.mapsTo hz)).scomp z hφz
  dsimp only at h
  rwa [hleft z hz, smul_smul, mul_comm, hone, one_smul] at h

end Complex
