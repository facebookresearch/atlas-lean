/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Limit

/-! # Uniqueness, conservation of probability, and the weighted estimate -/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates

noncomputable section
local notation "E" => symmetricSpace

variable {G : DaughterDensity} {m σ α t : ℝ} {x : E} {f₀ : StateSpace} {g : ℝ → StateSpace}

private theorem lift_solution (h : Rates G m σ α) (hg : IsClassicalSolution G m g) :
    ∃ u v : ℝ → E, ContinuousOn v (Ici 0) ∧ ∀ s : ℝ, 0 ≤ s →
      (u s).val = g s ∧ HasDerivWithinAt u (v s) (Ici 0) s ∧
      ((u s).val, (v s).val) ∈ coreGraph G m := by
  obtain ⟨g', hc, hd⟩ := hg
  have hs (s : ℝ) (hs : 0 ≤ s) := closure_properties h.death (hd s hs).2
  let u (s : ℝ) : E := if h' : 0 ≤ s then ⟨g s, (hs s h').1⟩ else 0
  let v (s : ℝ) : E := if h' : 0 ≤ s then ⟨g' s, (hs s h').2.1⟩ else 0
  have hu (s) (h' : 0 ≤ s) : (u s).val = g s := by simp [u, h']
  have hv (s) (h' : 0 ≤ s) : (v s).val = g' s := by simp [v, h']
  refine ⟨u, v, ?_, fun s h' => ⟨hu s h', ?_, ?_⟩⟩
  · intro s h'
    apply tendsto_subtype_rng.mpr
    exact (hc s h').congr (fun a ha => hv a ha) (hv s h')
  · have hu' : HasDerivWithinAt (fun a => (u a).val) (v s).val (Ici 0) s := by
      rw [hv s h']
      exact (hd s h').1.congr (fun a ha => hu a ha) (hu s h')
    rw [hasDerivWithinAt_iff_tendsto_slope] at hu' ⊢
    apply tendsto_subtype_rng.mpr
    refine hu'.congr' (Eventually.of_forall fun a => ?_)
    simp only [slope_def_module, Submodule.coe_smul, Submodule.coe_sub]
  · rw [hu s h', hv s h']
    have hp := (hd s h').2
    rw [h.graph_eq] at hp
    exact hp

private theorem compare_solution (h : Rates G m σ α) {u v : ℝ → E} (hc : ContinuousOn v (Ici 0))
    (hd : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt u (v s) (Ici 0) s)
    (hp : ∀ s : ℝ, 0 ≤ s → ((u s).val, (v s).val) ∈ coreGraph G m) (ht : 0 ≤ t) :
    u t = h.orbit (u 0) t := by
  have hk := (isCompact_Icc (a := 0) (b := t)).image_of_continuousOn (hc.mono Icc_subset_Ici_self)
  have hu : Tendsto (fun n => h.U n t (u 0)) atTop (𝓝 (u t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ht' : 0 < t + 1 := by positivity
    filter_upwards [h.J_compact hk (div_pos he ht')] with n hn
    have hb (s) (hs : s ∈ Icc 0 t) : ‖v s - h.Y n (u s)‖ ≤ ε / (t + 1) := by
      rw [h.Y_on_pair n (hp s hs.1), norm_sub_rev]
      exact (hn _ (mem_image_of_mem v hs)).le
    have he' := h.compare_path n ht (g := u) (g' := v)
      (fun s hs => (hd s hs.1).mono Icc_subset_Ici_self) hb
    rw [dist_comm, dist_eq_norm]
    refine he'.trans_lt ?_
    exact (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos he ht')).trans_eq
      (div_mul_cancel₀ _ ht'.ne')
  exact tendsto_nhds_unique hu (h.U_tendsto _ ht)

/-- Under `Rates`, every classical solution starting from a given symmetric state agrees with
the limiting orbit at nonnegative times. No sign hypothesis on the solution is needed. -/
public theorem unique (h : Rates G m σ α) (h₀ : g 0 = x.val) (hg : IsClassicalSolution G m g)
    (ht : 0 ≤ t) : g t = (h.orbit x t).val := by
  obtain ⟨u, v, hc, hp⟩ := h.lift_solution hg
  have hu : u 0 = x := Subtype.ext ((hp 0 le_rfl).1.trans h₀)
  have he := h.compare_solution hc (fun s hs => (hp s hs).2.1) (fun s hs => (hp s hs).2.2) ht
  rw [← (hp t ht).1, he, hu]

private theorem preserves_probability (h : Rates G m σ α) (hx : IsPositive x.val)
    (hn : ‖x.val‖ = 1) (ht : 0 ≤ t) : IsPositive (h.orbit x t).val ∧ ‖(h.orbit x t).val‖ = 1 := by
  have hu := tendsto_subtype_rng.mp (h.U_tendsto x ht)
  have hp := positive_limit hu fun n => h.U_positive n ht hx
  have hm := (mass.continuous.tendsto _).comp hu
  simp only [Function.comp_def, h.U_mass] at hm
  refine ⟨hp, ?_⟩
  rw [hp.norm_eq_mass, tendsto_nhds_unique hm tendsto_const_nhds, ← hx.norm_eq_mass, hn]

/-- Under `Rates`, every initial probability density in the domain starts a classical solution
preserving nonnegativity and norm one at all nonnegative times. All classical solutions from
the same state agree at those times. -/
public theorem honest (h : Rates G m σ α) (hf : IsInitialDensity m f₀) :
    ∃ f : ℝ → StateSpace, f 0 = f₀ ∧ IsClassicalSolution G m f ∧
      (∀ t : ℝ, 0 ≤ t → IsPositive (f t) ∧ ‖f t‖ = 1) ∧
      ∀ g : ℝ → StateSpace, g 0 = f₀ → IsClassicalSolution G m g → ∀ t : ℝ, 0 ≤ t → g t = f t := by
  obtain ⟨z, hz⟩ := hf.1.exists_graph G h.death
  have hp := subset_closure hz
  have hs := closure_properties h.death hp
  let u : E := ⟨f₀, hs.1⟩
  let v : E := ⟨z, hs.2.1⟩
  rw [h.graph_eq] at hp
  refine ⟨fun s => (h.orbit u s).val, ?_, h.orbit_classical (x := u) (y := v) hp,
    fun s ht => h.preserves_probability (x := u) hf.2.1 hf.2.2 ht,
    fun _ h₀ hg _ ht => h.unique (x := u) h₀ hg ht⟩
  exact congrArg Subtype.val (h.orbit_zero u)

private theorem orbit_weighted (h : Rates G m σ α) (he : α = m) (hx : PositiveData σ α x.val)
    (ht : 0 ≤ t) : weightedNorm σ α (h.orbit x t).val ≤ weightedNorm σ α x.val := by
  have hu := tendsto_subtype_rng.mp (h.U_tendsto x ht)
  obtain ⟨hp, hb⟩ := positiveData_limit h.size.le hu (fun n => (h.U_weighted n ht he hx).1)
    (tendsto_const_nhds (x := weightedMass σ α x.val)) (fun n => (h.U_weighted n ht he hx).2)
  rw [hp.weightedNorm_eq h.size.le, hx.weightedNorm_eq h.size.le]
  exact ENNReal.ofReal_le_ofReal hb

/-- Under `Rates` with `α = m`, every classical solution from an initial probability density
in the domain has weighted norm at most the initial weighted norm at nonnegative times. -/
public theorem stable (h : Rates G m σ α) (he : α = m) (hf : IsInitialDensity m f₀)
    (h₀ : g 0 = f₀) (hg : IsClassicalSolution G m g) (ht : 0 ≤ t) :
    weightedNorm σ α (g t) ≤ weightedNorm σ α f₀ := by
  obtain ⟨y, hy⟩ := hf.1.exists_graph G h.death
  let z : E := ⟨f₀, (closure_properties h.death (subset_closure hy)).1⟩
  have hi := L1.integrable_coeFn f₀
  have hx : PositiveData σ α z.val := ⟨hi,
    integrable_weight h.death h.size.le h.exponent.le hi hf.1.2, hf.2.1, z.property⟩
  rw [h.unique (x := z) h₀ hg ht]
  exact h.orbit_weighted he hx ht

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates
