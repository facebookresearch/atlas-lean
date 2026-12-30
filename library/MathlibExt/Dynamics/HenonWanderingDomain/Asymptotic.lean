/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SeveralComplexVariablesShared
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Complex.NormalFamilies
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Asymptotic orbits in a Fatou component

For a holomorphic self-map of `ℂ²`, two points of one component of the bounded-iterate Fatou set
have asymptotic orbits as soon as this holds near one point of the component. For an injective
map, a component containing an open set of mutually asymptotic orbits which are not asymptotic to
any of their own shifts is wandering.
-/

public section

open Filter Topology Set Metric
open MathlibExt.Analysis.SeveralComplexVariablesShared
open MathlibExt.Analysis.Complex.NormalFamilies

namespace MathlibExt.Dynamics.HenonWanderingDomain

-- Asymptotic convergence propagates along a ball on which the iterates are bounded.
private theorem tendsto_of_near {F : (Fin 2 → ℂ) → Fin 2 → ℂ} (hF : Differentiable ℂ F)
    {x₀ a c : Fin 2 → ℂ} {ρ M : ℝ} (hM : ∀ k, ∀ w ∈ ball a ρ, ‖F^[k] w‖ ≤ M)
    (hM₀ : ∀ k, ‖F^[k] x₀‖ ≤ M) (hc : c ∈ ball a ρ)
    (hc' : ∀ᶠ y in 𝓝 c, Tendsto (fun k => F^[k] y - F^[k] x₀) atTop (𝓝 0)) :
    ∀ y ∈ ball a ρ, Tendsto (fun k => F^[k] y - F^[k] x₀) atTop (𝓝 0) := by
  intro y hy
  rw [tendsto_pi_nhds]
  intro i
  -- restrict to the complex line through `c` and `y`
  let ℓ : ℂ → Fin 2 → ℂ := fun ζ => c + ζ • (y - c)
  have hℓd : Differentiable ℂ ℓ := by fun_prop
  let U : Set ℂ := ℓ ⁻¹' ball a ρ
  have hUo : IsOpen U := isOpen_ball.preimage hℓd.continuous
  have h0 : (0 : ℂ) ∈ U := by simpa [U, ℓ] using hc
  have h1 : (1 : ℂ) ∈ U := by simpa [U, ℓ] using hy
  have hUc : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      have : U = (fun ζ : ℂ => ζ • (y - c)) ⁻¹' ((fun v => c + v) ⁻¹' ball a ρ) := rfl
      rw [this]
      exact ((convex_ball a ρ).translate_preimage_right c).is_linear_preimage
        { map_add := fun x y => add_smul _ _ _, map_smul := fun r x => smul_assoc r x (y - c) }
    exact hconv.isPreconnected
  let Φ : ℕ → ℂ → ℂ := fun k ζ => F^[k] (ℓ ζ) i - F^[k] x₀ i
  have hΦd : ∀ k, DifferentiableOn ℂ (Φ k) U := by
    intro k
    have h2 : Differentiable ℂ fun ζ => F^[k] (ℓ ζ) := (hF.iterate k).comp hℓd
    exact (((differentiable_pi.mp h2) i).sub_const _).differentiableOn
  have hΦb : IsLocallyUniformlyBoundedOn U Φ := by
    refine isLocallyUniformlyBoundedOn_of_forall_norm_le hUo
      (C := M + M) ?_ ?_
    · have := (norm_nonneg _).trans (hM₀ 0)
      linarith
    · intro k ζ hζ
      exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ i).trans (hM k _ hζ))
        ((norm_le_pi_norm _ i).trans (hM₀ k)))
  -- the set of parameters where convergence is known
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℂ), Tendsto (fun k => F^[k] (ℓ ζ) - F^[k] x₀) atTop (𝓝 0) := by
    have hcont : Tendsto ℓ (𝓝 0) (𝓝 c) := by
      simpa [ℓ] using hℓd.continuous.tendsto 0
    exact hcont.eventually hc'
  let S : Set ℂ := {ζ | ζ ∈ U ∧ Tendsto (fun k => F^[k] (ℓ ζ) - F^[k] x₀) atTop (𝓝 0)}
  have hSn : S ∈ 𝓝 (0 : ℂ) := (hUo.mem_nhds h0 |> fun h => (h : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ U)).and hev
  have hacc : AccPt (0 : ℂ) (𝓟 S) := by
    rw [accPt_iff_frequently_nhdsNE]
    have hSn' : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ∈ S := mem_nhdsWithin_of_mem_nhds hSn
    exact hSn'.frequently
  obtain ⟨f, hfd, hfS, hfl⟩ := vitali hUo hUc Φ hΦd hΦb
    (S := S) (fun ζ hζ => hζ.1) ⟨0, h0, hacc⟩ (fun _ => 0) (by
      intro ζ hζ
      have := (tendsto_pi_nhds.mp hζ.2) i
      simpa [Φ] using this)
  have hf0 : EqOn f 0 U := by
    refine (hfd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 ?_
    filter_upwards [hSn] with ζ hζ
    exact hfS ζ hζ
  have := hfl.tendsto_at h1
  rw [hf0 h1] at this
  simpa [Φ, ℓ] using this

/-- **Asymptotic orbits in a Fatou component.** Let `F` be a holomorphic self-map of `ℂ²` and let
`x₀` be a point of its bounded-iterate Fatou set, the set of points with a neighbourhood on which
the forward iterates of `F` are uniformly bounded. If `F^[k] y - F^[k] x₀` tends to `0` as `k`
tends to infinity for all `y` near `x₀`, then it does so for all `y` in the connected component of
this set containing `x₀`. -/
theorem tendsto_of_mem_connectedComponentIn {F : (Fin 2 → ℂ) → Fin 2 → ℂ}
    (hF : Differentiable ℂ F) {x₀ : Fin 2 → ℂ} (hx₀ : x₀ ∈ fatouSet F)
    (hnear : ∀ᶠ y in 𝓝 x₀, Tendsto (fun k => F^[k] y - F^[k] x₀) atTop (𝓝 0))
    {y : Fin 2 → ℂ} (hy : y ∈ connectedComponentIn (fatouSet F) x₀) :
    Tendsto (fun k => F^[k] y - F^[k] x₀) atTop (𝓝 0) := by
  let A : Set (Fin 2 → ℂ) :=
    {a | ∀ᶠ y in 𝓝 a, Tendsto (fun k => F^[k] y - F^[k] x₀) atTop (𝓝 0)}
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  obtain ⟨U₀, hU₀, M₀, hM₀⟩ := hx₀
  have hsub : connectedComponentIn (fatouSet F) x₀ ⊆ A := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hAo
      ⟨x₀, mem_connectedComponentIn ⟨U₀, hU₀, M₀, hM₀⟩, hnear⟩ ?_
    rintro a ⟨haA, haΩ⟩
    obtain ⟨U, hU, M, hM⟩ := connectedComponentIn_subset _ _ haΩ
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨c, hcA, hac⟩ := Metric.mem_closure_iff.mp haA ρ hρ
    have key := tendsto_of_near hF (x₀ := x₀) (a := a) (c := c) (ρ := ρ) (M := max M M₀)
      (fun k w hw => (hM k w (hball hw)).trans (le_max_left _ _))
      (fun k => (hM₀ k x₀ (mem_of_mem_nhds hU₀)).trans (le_max_right _ _))
      (by rwa [mem_ball, dist_comm]) hcA
    filter_upwards [ball_mem_nhds a hρ] with w hw using key w hw
  exact (hsub hy).self_of_nhds

/-- **A criterion for wandering Fatou components.** Let `F` be an injective holomorphic self-map of
`ℂ²`, let `D` be an open set on which the forward iterates of `F` are uniformly bounded, and let
`x₀` be a point of `D` such that `F^[k] w - F^[k] x₀` tends to `0` as `k` tends to infinity for all
`w` in `D`. Suppose that `F^[k + q] x₀ - F^[k] x₀` does not tend to `0` for any `q ≥ 1`. Then `x₀`
lies in the bounded-iterate Fatou set of `F`, the set of points with a neighbourhood on which the
forward iterates are uniformly bounded, and the images under `F^[n]`, `n ≥ 0`, of the connected
component of this set containing `x₀` are pairwise disjoint. -/
theorem disjoint_image_of_asymptotic {F : (Fin 2 → ℂ) → Fin 2 → ℂ}
    (hF : Differentiable ℂ F) (hinj : Function.Injective F) {D : Set (Fin 2 → ℂ)} (hD : IsOpen D)
    {x₀ : Fin 2 → ℂ} (hx₀ : x₀ ∈ D) {M : ℝ} (hM : ∀ k, ∀ w ∈ D, ‖F^[k] w‖ ≤ M)
    (hD' : ∀ w ∈ D, Tendsto (fun k => F^[k] w - F^[k] x₀) atTop (𝓝 0))
    (hper : ∀ q ≥ 1, ¬ Tendsto (fun k => F^[k + q] x₀ - F^[k] x₀) atTop (𝓝 0)) :
    x₀ ∈ fatouSet F ∧ ∀ n m : ℕ, n ≠ m →
      Disjoint (F^[n] '' connectedComponentIn (fatouSet F) x₀)
        (F^[m] '' connectedComponentIn (fatouSet F) x₀) := by
  have hx₀F : x₀ ∈ fatouSet F := ⟨D, hD.mem_nhds hx₀, M, hM⟩
  have hnear : ∀ᶠ y in 𝓝 x₀, Tendsto (fun k => F^[k] y - F^[k] x₀) atTop (𝓝 0) := by
    filter_upwards [hD.mem_nhds hx₀] with w hw using hD' w hw
  refine ⟨hx₀F, ?_⟩
  have key : ∀ n m : ℕ, n < m → Disjoint (F^[n] '' connectedComponentIn (fatouSet F) x₀)
      (F^[m] '' connectedComponentIn (fatouSet F) x₀) := by
    intro n m hnm
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have hab' : F^[q + 1] b = a := by
      apply hinj.iterate n
      rw [← hab, ← Function.iterate_add_apply]
      rfl
    have h1 := tendsto_of_mem_connectedComponentIn hF hx₀F hnear ha
    have h2 := (tendsto_add_atTop_iff_nat (q + 1)).mpr
      (tendsto_of_mem_connectedComponentIn hF hx₀F hnear hb)
    refine hper (q + 1) (by omega) ?_
    have h3 := h1.sub h2
    simp only [sub_zero] at h3
    refine h3.congr fun k => ?_
    rw [← hab', ← Function.iterate_add_apply]
    abel
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact key n m h
  · exact (key m n h).symm

end MathlibExt.Dynamics.HenonWanderingDomain
