/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Smoothness detected by smooth real functions

Let `N` be a Hausdorff smooth manifold modelled on a finite-dimensional real normed space,
possibly with boundary or corners, and let `M` be any charted space modelled on a real normed
space (no smoothness of its atlas is needed). A map `F : M → N` is
`Cⁿ` if and only if `f ∘ F` is `Cⁿ` for every smooth function `f : N → ℝ`
(`contMDiff_iff_forall_contMDiff_comp`). Consequently a bijection between two such
manifolds is a `Cⁿ` diffeomorphism if and only if composition with it and with its inverse
preserves `Cⁿ`-ness of smooth real functions (`Equiv.contMDiff_and_contMDiff_symm_iff`), and
`Equiv.toDiffeomorphOfContMDiffComp` builds the diffeomorphism.

The proof of the nontrivial direction tests `F` against the functions `ψ`, and `ψ • φ` composed
with coordinate functionals, where `φ` is the extended chart at `F p` and `ψ` a smooth bump
function at `F p` supported in its source: near `p`, the coordinate representation `φ ∘ F` is
the quotient of `(ψ • φ) ∘ F` by `ψ ∘ F`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Problem 2-10.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Function
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {n : ℕ∞}

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] [T2Space N] in
/-- If `f ∘ F` is `Cⁿ` for every smooth real function `f`, then so is `g ∘ F` for every smooth
`g` with values in a finite-dimensional real normed space. -/
private theorem contMDiff_comp_of_forall_real {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {F : M → N}
    (h : ∀ f : N → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) n (f ∘ F)) {g : N → G}
    (hg : ContMDiff I' 𝓘(ℝ, G) ∞ g) : ContMDiff I 𝓘(ℝ, G) n (g ∘ F) := by
  let e : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) := (Module.finBasis ℝ G).equivFunL
  have he : ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ G) → ℝ) n (e ∘ g ∘ F) :=
    contMDiff_pi_module_iff.mpr fun i ↦
      h _ ((ContinuousLinearMap.proj i ∘L e.toContinuousLinearMap).contMDiff.comp hg)
  have := e.symm.toContinuousLinearMap.contMDiff.comp he
  simpa [Function.comp_def] using this

/-- **Smoothness detected by real functions.** Let `N` be a Hausdorff smooth manifold modelled on
a finite-dimensional real normed space, possibly with boundary or corners, and let `M` be a
charted space modelled on a real normed space. A map `F : M → N` is `Cⁿ`, for `n ∈ ℕ∞`, if and
only if `f ∘ F` is `Cⁿ` for every smooth function `f : N → ℝ`. -/
theorem contMDiff_iff_forall_contMDiff_comp {F : M → N} :
    ContMDiff I I' n F ↔ ∀ f : N → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) n (f ∘ F) := by
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  refine ⟨fun hF f hf ↦ (hf.of_le hn).comp hF, fun h p ↦ ?_⟩
  have : IsManifold I' n N := IsManifold.of_le hn
  -- a bump function at `F p` supported in the chart source, and the chart times the bump
  let ψ : SmoothBumpFunction I' (F p) := Classical.arbitrary _
  set φ := extChartAt I' (F p)
  have hψp : ψ (F p) = 1 := ψ.eventuallyEq_one.eq_of_nhds
  set g : N → E' := fun y ↦ ψ y • φ y
  have hg : ContMDiff I' 𝓘(ℝ, E') ∞ g := ψ.contMDiff_smul contMDiffOn_extChartAt
  have hgF : ContMDiff I 𝓘(ℝ, E') n (g ∘ F) := contMDiff_comp_of_forall_real h hg
  have hψF : ContMDiff I 𝓘(ℝ) n (ψ ∘ F) := h ψ ψ.contMDiff
  -- near `p`, the chart representation of `F` is a quotient of smooth maps
  set V : Set M := {x | ψ (F x) ≠ 0}
  have hVo : IsOpen V := isOpen_compl_singleton.preimage hψF.continuous
  have hpV : p ∈ V := by simp [V]
  have hsrc : ∀ x ∈ V, F x ∈ φ.source := fun x (hx : ψ (F x) ≠ 0) ↦
    ψ.tsupport_subset_extChartAt_source (subset_tsupport _ hx)
  set Φ : M → E' := fun x ↦ (ψ (F x))⁻¹ • g (F x)
  have hΦ : ∀ x ∈ V, Φ x = φ (F x) := fun x hx ↦ by
    simp only [Φ, g, smul_smul, inv_mul_cancel₀ (show ψ (F x) ≠ 0 from hx), one_smul]
  have hinv : ContMDiffAt I 𝓘(ℝ) n (fun x ↦ (ψ (F x))⁻¹) p :=
    ContMDiffAt.inv₀ (f := ψ ∘ F) (hψF p) (by simp)
  have hΦp : ContMDiffAt I 𝓘(ℝ, E') n Φ p := ContMDiffAt.smul hinv (hgF p)
  have hmaps : MapsTo Φ V φ.target := fun x hx ↦ by
    rw [hΦ x hx]
    exact φ.map_source (hsrc x hx)
  have hcomp : ContMDiffAt I I' n (φ.symm ∘ Φ) p :=
    (((contMDiffOn_extChartAt_symm (F p)) (Φ p) (hmaps hpV)).comp p hΦp.contMDiffWithinAt
      hmaps).contMDiffAt (hVo.mem_nhds hpV)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hpV] with x hx
  simp only [comp_apply, hΦ x hx]
  exact (φ.left_inv (hsrc x hx)).symm

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H'' M'] [IsManifold I'' ∞ M'] [T2Space M']

/-- **Diffeomorphisms detected by real functions.** Let `M'` and `N` be Hausdorff smooth
manifolds modelled on finite-dimensional real normed spaces, possibly with boundary or corners,
and let `e : M' ≃ N` be a bijection. Then `e` and its inverse are both `Cⁿ`, for `n ∈ ℕ∞`, if and
only if `f ∘ e` is `Cⁿ` for every smooth `f : N → ℝ` and `g ∘ e.symm` is `Cⁿ` for every smooth
`g : M' → ℝ`. -/
theorem Equiv.contMDiff_and_contMDiff_symm_iff (e : M' ≃ N) :
    (ContMDiff I'' I' n e ∧ ContMDiff I' I'' n e.symm) ↔
      (∀ f : N → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f → ContMDiff I'' 𝓘(ℝ) n (f ∘ e)) ∧
        ∀ g : M' → ℝ, ContMDiff I'' 𝓘(ℝ) ∞ g → ContMDiff I' 𝓘(ℝ) n (g ∘ e.symm) := by
  rw [contMDiff_iff_forall_contMDiff_comp, contMDiff_iff_forall_contMDiff_comp]

/-- **A diffeomorphism from real functions.** Let `M'` and `N` be Hausdorff smooth manifolds
modelled on finite-dimensional real normed spaces, possibly with boundary or corners, and let
`e : M' ≃ N` be a bijection such that `f ∘ e` is `Cⁿ` for every smooth `f : N → ℝ` and
`g ∘ e.symm` is `Cⁿ` for every smooth `g : M' → ℝ`, for some `n ∈ ℕ∞`. Then `e` is a `Cⁿ`
diffeomorphism: this is the diffeomorphism `M' ≃ₘ^n⟮I'', I'⟯ N` with underlying bijection `e`. -/
def Equiv.toDiffeomorphOfContMDiffComp (e : M' ≃ N)
    (he : ∀ f : N → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f → ContMDiff I'' 𝓘(ℝ) n (f ∘ e))
    (he' : ∀ g : M' → ℝ, ContMDiff I'' 𝓘(ℝ) ∞ g → ContMDiff I' 𝓘(ℝ) n (g ∘ e.symm)) :
    M' ≃ₘ^n⟮I'', I'⟯ N where
  toEquiv := e
  contMDiff_toFun := (e.contMDiff_and_contMDiff_symm_iff.mpr ⟨he, he'⟩).1
  contMDiff_invFun := (e.contMDiff_and_contMDiff_symm_iff.mpr ⟨he, he'⟩).2

/-- The diffeomorphism `Equiv.toDiffeomorphOfContMDiffComp e he he'` is `e` as a map. -/
@[simp]
theorem Equiv.coe_toDiffeomorphOfContMDiffComp (e : M' ≃ N)
    (he : ∀ f : N → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f → ContMDiff I'' 𝓘(ℝ) n (f ∘ e))
    (he' : ∀ g : M' → ℝ, ContMDiff I'' 𝓘(ℝ) ∞ g → ContMDiff I' 𝓘(ℝ) n (g ∘ e.symm)) :
    ⇑(e.toDiffeomorphOfContMDiffComp he he') = e :=
  rfl
