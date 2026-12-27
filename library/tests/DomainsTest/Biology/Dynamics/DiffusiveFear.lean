/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear

/-! Tests of the initial trace for discontinuous data, the empty frontier in dimension
zero, and uniqueness for a spatially homogeneous equilibrium. -/

@[expose] public section

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
open Domains.Biology.Dynamics.DiffusiveFear
open WantedExt.Biology.Dynamics.AllelopathicPhytoplanktonFearWanted
open MathlibExt.Analysis.PDE.NeumannCylinder
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace DomainsTest.Biology.Dynamics.DiffusiveFear

-- The reflection must cancel the normal derivative even for a nonconstant profile.
example {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : Collar Ω ρ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    fderiv ℝ (fun z => ρ z + c.χ z * ρ (c.R z)) x (gradient ρ x) = 0 :=
  c.cancel c.smooth hx

-- Both singular endpoints occur in the correction integral.
example : IntegrableOn (fun s : ℝ => (√s)⁻¹ * (√(1 - s))⁻¹) (Ioo 0 1) ∧
    (∫ s in Ioo (0 : ℝ) 1, weight 1 s) ≤ 4 := weight_integral zero_lt_one

-- The reaction vanishes on each zero coordinate even if clipping changes the other one.
example (p : Model) : p.reaction ![-1, p.L + 1] 0 = 0 ∧ p.reaction ![p.L + 1, -1] 1 = 0 := by
  simp [Model.reaction, field, Model.clip]

-- An indicator need not have a continuous trace on a diameter of the disk.
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : MeasurableSet A) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      Tendsto (fun t => ∫ x in ball 0 1, |u t x - A.indicator (fun _ => (1 : ℝ)) x|)
        (𝓝[>] 0) (𝓝 0) ∧ (∀ t > 0, ContinuousOn (u t) (closure (ball 0 1))) := by
  have hΩ := isSmoothBoundedDomain_ball (V := EuclideanSpace ℝ (Fin 2))
  obtain ⟨ρ,hr,he,hn⟩ := hΩ.exists_definingFunction
  have hf : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
  obtain ⟨u,v,⟨hs,_,ht,_⟩,_⟩ := diffusive_global_classical hΩ hr he hn
    (d₁ := 2) (d₂ := 1) (a := 1) (b := 1) (c := 1) (k := 1) (m := 1) (M := 1)
    (by norm_num) zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hf (measurable_const (a := (0 : ℝ))) (by
      intro x _
      by_cases hx : x ∈ A <;> simp [hx])
  exact ⟨u,ht,fun t ht => (hs.2.2.1 t ht).2.2.1.continuousOn⟩

-- A constant negative defining function on the zero-dimensional space needs no collar points.
example : Nonempty (Collar (univ : Set (EuclideanSpace ℝ (Fin 0))) (fun _ => -1)) := by
  have hΩ : IsSmoothBoundedDomain (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    ⟨isConnected_univ, isCompact_univ.isBounded, fun _ => -1, contDiff_const,
      by ext; simp, by intro x hx; norm_num at hx⟩
  exact exists_collar hΩ contDiff_const (by ext; simp) (by intro x hx; norm_num at hx)

-- Two competitors from the zero datum must agree everywhere in the interior, at any positive time.
example {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (ho : IsSmoothBoundedDomain Ω) (hr : ContDiff ℝ ∞ ρ) (he : Ω = {x | ρ x < 0})
    (hn : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (hs : IsClassicalSolution Ω ρ 1 1 1 1 1 1 1 u v)
    (hb : ∀ T, ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω,
      0 ≤ u t x ∧ u t x ≤ B ∧ 0 ≤ v t x ∧ v t x ≤ B)
    (hu : Tendsto (fun t => ∫ x in Ω, |u t x|) (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => ∫ x in Ω, |v t x|) (𝓝[>] 0) (𝓝 0)) :
    ∀ t > 0, ∀ x ∈ Ω, u t x = 0 ∧ v t x = 0 := by
  obtain ⟨U,V,_,h⟩ := diffusive_global_classical ho hr he hn (M := 0)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (measurable_const (a := (0 : ℝ))) (measurable_const (a := (0 : ℝ))) (by simp)
  have hz : IsClassicalSolution Ω ρ 1 1 1 1 1 1 1 (fun _ _ => 0) (fun _ _ => 0) := by
    refine ⟨contDiffOn_const,contDiffOn_const,fun _ _ => ⟨contDiffOn_const,contDiffOn_const,
      contDiffOn_const,contDiffOn_const⟩,fun t _ x _ => ?_,fun _ _ _ _ => by simp⟩
    constructor <;> simpa using hasDerivAt_const t (0 : ℝ)
  intro t ht x hx
  obtain ⟨h₁,h₂⟩ := h u v hs hb (by simpa using hu) (by simpa using hv) t ht x hx
  obtain ⟨h₃,h₄⟩ := h _ _ hz (fun T => ⟨0, by simp⟩) (by simp) (by simp) t ht x hx
  exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩

end DomainsTest.Biology.Dynamics.DiffusiveFear
