/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Resolvent

/-! # Strong convergence of the scaled resolvents and uniqueness of the generator value -/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates

noncomputable section
local notation "E" => symmetricSpace

variable {G : DaughterDensity} {m σ α : ℝ} {x y : E}

/-- First components of graph pairs, viewed as vectors in the symmetric subspace,
approximate every vector of that subspace. -/
public theorem dense_pairs (h : Rates G m σ α) (x : E) {ε : ℝ} (he : 0 < ε) :
    ∃ u v : E, (u.val, v.val) ∈ coreGraph G m ∧ dist x u < ε := by
  obtain ⟨p, hp, hx⟩ := coreGraph_dense G h.death x.property he
  obtain ⟨h₁, h₂, -⟩ := closure_properties h.death (coreGraph_subset h.death hp)
  refine ⟨⟨p.1, h₁⟩, ⟨p.2, h₂⟩, hp, ?_⟩
  rw [dist_eq_norm]
  exact hx

private theorem on_pair (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m) :
    Tendsto (fun n => h.J n x) atTop (𝓝 x) := by
  have hr : Tendsto (rate α) atTop atTop := tendsto_atTop_mono
    (fun n => show (n : ℝ) ≤ rate α n from le_add_of_nonneg_left h.exponent.le)
    tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := ‖y‖)).div_atTop hr) (fun _ => norm_nonneg _) ?_
  intro n
  have hb := h.J_contracts n y
  rw [← h.Y_on_pair n hp, h.Y_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (h.rate_pos n)] at hb
  exact (le_div_iff₀' (h.rate_pos n)).mpr hb

private theorem compare (h : Rates G m σ α) (n : ℕ) (x y : E) :
    dist (h.J n x) x ≤ dist x y + dist (h.J n y) y + dist x y := by
  have hb : dist (h.J n x) (h.J n y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h.J_contracts n _
  have ht := dist_triangle4 (h.J n x) (h.J n y) y x
  rw [dist_comm y x] at ht
  linarith

/-- The scaled resolvents converge strongly to the identity on the symmetric subspace. -/
public theorem J_tendsto (h : Rates G m σ α) (x : E) : Tendsto (fun n => h.J n x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨u, v, hp, hu⟩ := h.dense_pairs x he'
  filter_upwards [Metric.tendsto_nhds.mp (h.on_pair hp) _ he'] with n hn
  exact (h.compare n x u).trans_lt (by linarith)

/-- The resolvent error is eventually smaller than any positive tolerance simultaneously
on a compact subset of symmetric states. -/
public theorem J_compact (h : Rates G m σ α) {K : Set E} (hk : IsCompact K)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ K, ‖h.J n z - z‖ < ε := by
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨s, _, hs, hcov⟩ := hk.finite_cover_balls he'
  have ht : ∀ᶠ n in atTop, ∀ u ∈ s, dist (h.J n u) u < ε / 3 :=
    hs.eventually_all.mpr fun u _ => Metric.tendsto_nhds.mp (h.J_tendsto u) _ he'
  filter_upwards [ht] with n hn z hz
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (hcov hz)
  rw [Metric.mem_ball] at hzu
  rw [← dist_eq_norm]
  exact (h.compare n z u).trans_lt (by linarith [hn u hu])

/-- For a pair in the closed core graph, the bounded generators applied to the first
component converge to the second. -/
public theorem Y_tendsto (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m) :
    Tendsto (fun n => h.Y n x) atTop (𝓝 y) := by
  simp only [h.Y_on_pair _ hp]
  exact h.J_tendsto y

/-- Under `Rates`, the closure of the original generator graph has at most one second
component for each first component. -/
public theorem single_valued (h : Rates G m σ α) (f g g' : StateSpace)
    (hp : (f, g) ∈ closure (generatorGraph G m))
    (hq : (f, g') ∈ closure (generatorGraph G m)) : g = g' := by
  let u : E := ⟨f, (closure_properties h.death hp).1⟩
  let v : E := ⟨g, (closure_properties h.death hp).2.1⟩
  let w : E := ⟨g', (closure_properties h.death hq).2.1⟩
  rw [h.graph_eq] at hp hq
  have hv := h.Y_tendsto (x := u) (y := v) hp
  have hw := h.Y_tendsto (x := u) (y := w) hq
  exact congrArg Subtype.val (tendsto_nhds_unique hv hw)

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates
