/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.Frames
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.DiscFrames
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.LocalFrames
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.RationalConnection
import MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal.SplittingOnAnnulus

/-!
# Rational frames of local systems

A rank-`r` local system on `ℂ \ S` has coordinates in which its sections solve `u' = A u` for one
rational matrix `A`, regular singular everywhere (`exists_rational_frame`). A logarithmic frame over
a large disc is glued across an annulus with the model `u' = z⁻¹ B u` outside a smaller disc, up to
a rational gauge change there; the connection matrix of the result is rational.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology Matrix
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

variable {S : Finset ℂ} {r : ℕ} {L : TopCat.Sheaf (ModuleCat.{0} ℂ) (puncturedLine S)}

/-- The connection matrix of a global logarithmic frame. -/
private theorem exists_connectionMatrix (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r)
    {ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ)}
    (hψ : LogFrame Set.univ ψ) :
    ∃ Ω : ℂ → Matrix (Fin r) (Fin r) ℂ,
      (∀ (x : puncturedLine S) (M : Matrix (Fin r) (Fin r) ℂ), SolvesAt ψ M x ↔ M = Ω x.1) ∧
      (∀ i j z, z ∉ S → DifferentiableAt ℂ (fun w => Ω w i j) z) ∧
      ∀ a ∈ S, ∃ Θ : ℂ → Matrix (Fin r) (Fin r) ℂ, EntriesAnalyticAt Θ a ∧
        ∀ᶠ z in 𝓝[≠] a, z ∉ S ∧ Ω z = (z - a)⁻¹ • Θ z := by
  classical
  have hsurj : ∀ x : puncturedLine S, Function.Surjective (ψ x) := fun x =>
    (bijective_of_injective hL hrank (hψ.injective x trivial)).2
  have hex : ∀ x : puncturedLine S, ∃ M, SolvesAt ψ M x := fun x => by
    obtain ⟨Ω, -, hΩ⟩ := hψ.holomorphic x trivial
    exact ⟨_, hΩ.self_of_nhds⟩
  choose Ω₀ hΩ₀ using hex
  let Ω : ℂ → Matrix (Fin r) (Fin r) ℂ := fun z =>
    if h : z ∉ S then Ω₀ (⟨z, h⟩ : {z : ℂ | z ∉ S}) else 0
  have hΩ : ∀ x : puncturedLine S, SolvesAt ψ (Ω x.1) x := fun x => by
    have e : Ω x.1 = Ω₀ x := dite_eq_left x.2
    rw [e]
    exact hΩ₀ x
  have huniq : ∀ (x : puncturedLine S) (M : Matrix (Fin r) (Fin r) ℂ),
      SolvesAt ψ M x ↔ M = Ω x.1 := fun x M =>
    ⟨fun h => h.unique (hΩ x) (hsurj x), fun h => h ▸ hΩ x⟩
  refine ⟨Ω, huniq, fun i j z hz => ?_, fun a ha => ?_⟩
  · let x : puncturedLine S := (⟨z, hz⟩ : {z : ℂ | z ∉ S})
    obtain ⟨Ω', hΩ'a, hΩ'⟩ := hψ.holomorphic x trivial
    have hev : ∀ᶠ w in 𝓝 z, Ω' w = Ω w :=
      eventually_nhds_val (x := x) (hΩ'.mono fun y hy => (huniq y _).1 hy)
    exact (hΩ'a i j).differentiableAt.congr_of_eventuallyEq
      (hev.mono fun w hw => by
        change Ω w i j = Ω' w i j
        rw [hw])
  · obtain ⟨Θ, hΘa, hΘ⟩ := hψ.simplePole a ha trivial
    refine ⟨Θ, hΘa, ?_⟩
    have hS : ∀ᶠ z in 𝓝[≠] a, z ∉ S := by
      have hopen : IsOpen ((↑(S.erase a) : Set ℂ)ᶜ) :=
        (S.erase a).finite_toSet.isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
        with z hz hza hzS
      exact hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hza, hzS⟩))
    filter_upwards [hΘ, hS] with z hz hzS
    exact ⟨hzS, ((huniq (⟨z, hzS⟩ : {z : ℂ | z ∉ S}) _).1 (hz _ rfl)).symm⟩

/-- Coordinates in which the sections solve `u' = A u`, with `A` rational and regular singular. -/
theorem exists_rational_frame (δ : RationalDerivative)
    (hL : IsFiniteRankLocalSystem ℂ (puncturedLine S) L)
    (hrank : ∀ z : puncturedLine S, Module.finrank ℂ (L.presheaf.stalk z) = r) :
    ∃ A : Matrix (Fin r) (Fin r) RationalFunctions, PolesWithin S A ∧
      (∀ a, RegularSingularAt δ A a) ∧ RegularSingularAtInfinity δ A ∧
        ∃ ψ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ),
          (∀ x, Function.Bijective (ψ x)) ∧ ∀ x, SolvesAt ψ (evaluated A x.1) x := by
  obtain ⟨R, hR, hSR, B, ψ₂, hinj₂, hsol₂⟩ := exists_model_at_infinity hL hrank
  obtain ⟨ψ₁, h₁⟩ := exists_logFrame_ball hL hrank (R + 5)
  have hgt : ∀ a : ℝ, IsOpen {z : ℂ | a < ‖z‖} := fun a =>
    isOpen_lt continuous_const continuous_norm
  have h₂ : LogFrame {z : ℂ | R < ‖z‖} ψ₂ := by
    refine ⟨fun x hx => hinj₂ x hx, fun x hx => ⟨fun z => z⁻¹ • B, ?_, ?_⟩, fun a ha haU => ?_⟩
    · exact EntriesAnalyticAt.smul (analyticAt_id.inv (norm_pos_iff.1 (hR.trans hx)))
        (entriesAnalyticAt_const B x.1)
    · exact ((continuous_subtype_val.tendsto x).eventually ((hgt R).mem_nhds hx)).mono hsol₂
    · exact absurd haU (not_lt.2 (hSR a ha))
  -- the two frames differ by a holomorphic matrix on an annulus, which is split there
  let U : Set ℂ := {z | R < ‖z‖} ∩ {z | ‖z‖ < R + 5}
  have hUS : ∀ z ∈ U, z ∉ S := fun z hz h => absurd hz.1 (not_lt.2 (hSR z h))
  obtain ⟨G, hGrel, hGdet, hGd⟩ := LogFrame.exists_transition hL hrank
    (h₁.mono (U := U) fun z hz => mem_ball_zero_iff.2 hz.2) (h₂.mono (U := U) fun z hz => hz.1)
    ((hgt R).inter (isOpen_lt continuous_norm continuous_const))
  obtain ⟨Φ, F, H, C, hH, hΦ, hΦdet, hF, hFdet, hC, hHd, hHdet, hrel⟩ :=
    exists_annulus_gluing hR (G := G)
      (fun z h1 h2 => hGd (⟨z, hUS z ⟨h1, h2⟩⟩ : {z : ℂ | z ∉ S}) ⟨h1, h2⟩)
      (fun z h1 h2 => hGdet (⟨z, hUS z ⟨h1, h2⟩⟩ : {z : ℂ | z ∉ S}) ⟨h1, h2⟩)
  let φ : ∀ x : puncturedLine S, L.presheaf.stalk x →ₗ[ℂ] (Fin r → ℂ) := fun x =>
    (F x.1).mulVecLin.comp (ψ₂ x)
  have k₁ := (h₁.mono (Metric.ball_subset_ball (by linarith : R + 3 ≤ R + 5))).gauge
    (ψ' := fun x => (Φ x.1).mulVecLin.comp (ψ₁ x)) Metric.isOpen_ball hΦ hΦdet fun _ _ => rfl
  have hE : {z : ℂ | R + 2 < ‖z‖} ⊆ {z | R < ‖z‖} := fun z (hz : R + 2 < ‖z‖) =>
    show R < ‖z‖ by linarith
  have k₂ := ((h₂.mono hE).gauge (ψ' := φ) (hgt _) hF hFdet fun _ _ => rfl).gauge
    (ψ' := fun x => (evaluated H x.1).mulVecLin.comp (φ x)) (hgt _) hHd hHdet fun _ _ => rfl
  obtain ⟨ψ, hψ, hψφ⟩ := LogFrame.glue Metric.isOpen_ball (hgt _) k₁ k₂ fun x hx => by
    have hxR : R + 2 < ‖x.1‖ := hx.2
    have hxR' : ‖x.1‖ < R + 3 := mem_ball_zero_iff.1 hx.1
    have hxU : x.1 ∈ U := ⟨hE hxR, show ‖x.1‖ < R + 5 by linarith⟩
    refine LinearMap.ext fun g => ?_
    change Φ x.1 *ᵥ ψ₁ x g = evaluated H x.1 *ᵥ (F x.1 *ᵥ ψ₂ x g)
    rw [hrel x.1 hxR hxR', hGrel x hxU]
    change _ = evaluated H x.1 *ᵥ (F x.1 *ᵥ (G x.1 *ᵥ ψ₁ x g))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
  have hψ' : LogFrame Set.univ ψ := hψ.mono fun z _ => by
    by_cases h : ‖z‖ < R + 3
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact Or.inr (show R + 2 < ‖z‖ by linarith [not_lt.1 h])
  -- its connection matrix is rational
  obtain ⟨Ω, hΩ, hΩd, hΩS⟩ := exists_connectionMatrix hL hrank hψ'
  obtain ⟨A, hA, hreg, hinf, hAΩ⟩ := exists_regularSingular_matrix δ (B := B)
    (by linarith : (0 : ℝ) < R + 2) hΩd hΩS hH hF hC fun z hz => by
      have hzS : z ∉ S := fun h => absurd (hE hz) (not_lt.2 (hSR z h))
      let x : puncturedLine S := (⟨z, hzS⟩ : {z : ℂ | z ∉ S})
      have hn := (hgt (R + 2)).mem_nhds hz
      have hφ := (hsol₂ x (hE hz)).gauge (ψ' := φ) (fun i j => (hF i j).differentiableAt hn)
        (hFdet z hz) (Eventually.of_forall fun _ => rfl)
      exact ((hΩ x _).1 (hφ.gauge (fun i j => (hHd i j).differentiableAt hn) (hHdet z hz)
        (((continuous_subtype_val.tendsto x).eventually hn).mono hψφ))).symm
  refine ⟨A, hA, hreg, hinf, ψ,
    fun x => bijective_of_injective hL hrank (hψ'.injective x trivial), fun x => ?_⟩
  rw [hAΩ x.1 x.2]
  exact (hΩ x _).2 rfl

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
