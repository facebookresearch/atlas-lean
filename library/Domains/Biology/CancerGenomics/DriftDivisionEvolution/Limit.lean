/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Comparison
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The limiting trajectory

The approximants converge uniformly on bounded nonnegative time intervals. For initial
states in the graph domain, so do their derivatives. Differentiate the limit at positive
times and extend the derivative to zero from the right. Closedness of the graph then gives
the generator equation, including at zero.
-/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates

noncomputable section
local notation "E" => symmetricSpace
attribute [local instance] symmetricSpace_closed

variable {G : DaughterDensity} {m σ α t T : ℝ} {x y : E}

/-- The pointwise limit of the approximants on nonnegative times. Only those times are
used below. -/
public def orbit (h : Rates G m σ α) (x : E) (t : ℝ) : E :=
  limUnder atTop (fun n => h.U n t x)

/-- At nonnegative times the approximants converge in norm to the orbit. -/
public theorem U_tendsto (h : Rates G m σ α) (x : E) (ht : 0 ≤ t) :
    Tendsto (fun n => h.U n t x) atTop (𝓝 (h.orbit x t)) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    ((h.U_cauchy x ht).cauchySeq (right_mem_Icc.mpr ht))
  unfold orbit
  rw [hz.limUnder_eq]
  exact hz

/-- The limiting orbit starts at its initial state. -/
public theorem orbit_zero (h : Rates G m σ α) (x : E) : h.orbit x 0 = x := by
  have ht := h.U_tendsto x (le_refl 0)
  simp only [h.U_zero, one_apply_eq_self] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem uniform (h : Rates G m σ α) (x : E) (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun n s => h.U n s x) (h.orbit x) atTop (Icc 0 T) := by
  exact (h.U_cauchy x hT).tendstoUniformlyOn_of_tendsto fun _ hs => h.U_tendsto x hs.1

/-- Each limiting orbit is continuous on the nonnegative half-line. -/
public theorem orbit_continuous (h : Rates G m σ α) (x : E) : ContinuousOn (h.orbit x) (Ici 0) := by
  intro s hs
  have ht : s < s + 1 := lt_add_one _
  have hc := (h.uniform x ((mem_Ici.mp hs).trans ht.le)).continuousOn
    ((Eventually.of_forall fun n t _ =>
      (h.U_apply_derivative n x t).continuousAt.continuousWithinAt).frequently)
  apply (hc s ⟨hs, ht.le⟩).mono_of_mem_nhdsWithin
  rw [← Ici_inter_Iic]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))

private theorem uniform_derivative (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m)
    (hT : 0 ≤ T) : TendstoUniformlyOn (fun n s => h.U n s (h.Y n x)) (h.orbit y) atTop
      (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform y hT) _ (half_pos he),
    Metric.tendsto_nhds.mp (h.Y_tendsto hp) _ (half_pos he)] with n hn hn' s hs
  have hdist : dist (h.U n s y) (h.U n s (h.Y n x)) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    rw [dist_eq_norm] at hn'
    exact (h.U_contracts n hs.1 _).trans_lt hn'
  exact (dist_triangle _ (h.U n s y) _).trans_lt ((add_lt_add (hn s hs) hdist).trans_eq
    (add_halves ε))

private theorem interior (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m) (ht : 0 < t) :
    HasDerivAt (h.orbit x) (h.orbit y t) t := by
  have hT : 0 ≤ t + 1 := by positivity
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun n s => h.U n s x) isOpen_Ioo
    ((h.uniform_derivative hp hT).mono Ioo_subset_Icc_self)
    (Eventually.of_forall fun n s _ => h.U_apply_derivative n x s)
    (fun _ hs => h.U_tendsto x hs.1.le) ⟨ht, lt_add_one _⟩

private theorem orbit_derivative (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m)
    (ht : 0 ≤ t) : HasDerivWithinAt (h.orbit x) (h.orbit y t) (Ici 0) t := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    have hd : DifferentiableOn ℝ (h.orbit x) (Ioi 0) :=
      fun s hs => (h.interior hp hs).differentiableAt.differentiableWithinAt
    refine hasDerivWithinAt_Ici_of_tendsto_deriv hd
      ((h.orbit_continuous x 0 le_rfl).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    refine ((h.orbit_continuous y 0 le_rfl).mono Ioi_subset_Ici_self).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h.interior hp hs).deriv.symm
  · exact (h.interior hp ht).hasDerivWithinAt

private theorem J_orbit_limit (h : Rates G m σ α) (x : E) (ht : 0 ≤ t) :
    Tendsto (fun n => h.J n (h.U n t x)) atTop (𝓝 (h.orbit x t)) := by
  apply (h.J_tendsto (h.orbit x t)).congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp (h.U_tendsto x ht)) (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [dist_comm, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact h.J_contracts n _

private theorem orbit_pair (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m)
    (ht : 0 ≤ t) : ((h.orbit x t).val, (h.orbit y t).val) ∈ coreGraph G m := by
  have h₁ := tendsto_subtype_rng.mp (h.J_orbit_limit x ht)
  have h₂ := tendsto_subtype_rng.mp
    ((h.uniform_derivative hp ht).tendsto_at (right_mem_Icc.mpr ht))
  refine (coreGraph_closed G m).mem_of_tendsto (h₁.prodMk_nhds h₂) (Eventually.of_forall ?_)
  intro n
  have ha := h.J_pair n (h.U n t x)
  have he : h.Y n (h.U n t x) = h.U n t (h.Y n x) :=
    congrArg (fun L : E →L[ℝ] E => L x) (h.Y_commute_U n n t).eq
  rw [he] at ha
  exact ha

/-- Under `Rates`, the orbit of the first component of a symmetric closed core graph pair
is a classical solution for the closure of the original generator. -/
public theorem orbit_classical (h : Rates G m σ α) (hp : (x.val, y.val) ∈ coreGraph G m) :
    IsClassicalSolution G m (fun t => (h.orbit x t).val) := by
  refine ⟨fun t => (h.orbit y t).val, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · exact continuous_subtype_val.comp_continuousOn (h.orbit_continuous y)
  · exact symmetricSpace.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (h.orbit_derivative hp ht)
  · exact coreGraph_subset h.death (h.orbit_pair hp ht)

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates
