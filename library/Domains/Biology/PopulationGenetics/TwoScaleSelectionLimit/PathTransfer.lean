/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Transfer
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The generated path topology and finite-dimensional laws

Uniform closeness suffices to preserve any given open neighborhood: in a generating ball,
keep the time change witnessing the strict inequality. Together with the transfer theorem
this gives the two forms of weak convergence needed for the limit argument.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {T : ℝ≥0}

private lemma ball_stable {p z : DPath T} {ε : ℝ≥0∞} (hp : j1EDist T z p < ε) :
    ∃ r > 0, ∀ q : DPath T, (∀ t, dist (q.val t) (p.val t) < r) → j1EDist T z q < ε := by
  unfold j1EDist at hp ⊢
  obtain ⟨φ, hφ⟩ := iInf_lt_iff.mp hp
  obtain ⟨a, ha, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hφ
  obtain ⟨b, _, h₃, h₄⟩ := ENNReal.lt_iff_exists_real_btwn.mp h₂
  have hab : a < b := by_contra fun h => h₃.not_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt h))
  refine ⟨b - a, sub_pos.mpr hab, fun q hq => iInf_lt_iff.mpr ⟨φ, ?_⟩⟩
  obtain ⟨ht, hd⟩ := max_lt_iff.mp h₁
  refine max_lt_iff.mpr ⟨ht.trans h₂, lt_of_le_of_lt (iSup_le fun t => ?_) h₄⟩
  have hdist := (le_iSup (fun u => edist (z.val u) (p.val (φ u))) t).trans hd.le
  rw [edist_dist, ← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal ha] at hdist
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hq' := hq (φ t)
  exact (dist_triangle_right _ _ (p.val (φ t))).trans (by linarith)

private lemma open_stable {G : Set (DPath T)} (hg : IsOpen G) (p : DPath T) (hp : p ∈ G) :
    ∃ r > 0, ∀ q : DPath T, (∀ t, dist (q.val t) (p.val t) < r) → q ∈ G := by
  change TopologicalSpace.GenerateOpen {B | ∃ z : DPath T, ∃ ε : ℝ≥0∞,
    0 < ε ∧ B = {q | j1EDist T z q < ε}} G at hg
  induction hg with
  | basic _ h =>
    obtain ⟨z, ε, _, rfl⟩ := h
    exact ball_stable hp
  | univ => exact ⟨1, one_pos, fun _ _ => mem_univ _⟩
  | inter _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, h₁⟩ := ih₁ hp.1
    obtain ⟨b, hb, h₂⟩ := ih₂ hp.2
    exact ⟨min a b, lt_min ha hb, fun q hq =>
      ⟨h₁ q fun t => (lt_min_iff.mp (hq t)).1, h₂ q fun t => (lt_min_iff.mp (hq t)).2⟩⟩
  | sUnion _ _ ih =>
    obtain ⟨U, hU, hu⟩ := hp
    obtain ⟨r, hr, hh⟩ := ih U hU hu
    exact ⟨r, hr, fun q hq => ⟨U, hU, hh q hq⟩⟩

/-- Restriction from continuous paths on nonnegative times to the generated finite-horizon
path topology is continuous, also when the horizon is zero. -/
public lemma continuous_restrictPath (T : ℝ≥0) : Continuous (restrictPath T) := by
  refine continuous_def.mpr fun G hg => isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨r, hr, hu⟩ := open_stable hg _ hp
  have hlim : Tendsto (fun q : CPath => q) (𝓝 p) (𝓝 p) := tendsto_id
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
    (Icc 0 T) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h r hr] with q hq
  exact hu (restrictPath T q) fun t => (dist_comm _ _).trans_lt (hq t.val t.property)

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → ProbabilityMeasure (Ω k)}
    {X : (k : ℕ) → ℝ → Ω k → State} {Q : ProbabilityMeasure Samples}
    {R : Samples → CPath} (h : GridLimit P X Q) (hR : Measurable R)
    (hr : ∀ᵐ x ∂(Q : Measure Samples), ∀ i, R x (sampleTime i).toNNReal = x i)

include h hR hr

/-- A grid limit with a measurable continuous realization agreeing at all sample times
almost surely gives convergence in law of all finite vectors of nonnegative time evaluations. -/
public theorem GridLimit.finite_laws {ι : Type*} [Finite ι] (τ : ι → ℝ≥0) :
    Tendsto (fun k => (P k).map (fun ω i => X k (τ i) ω)) atTop
      (𝓝 ((Q.map R).map (fun p i => p (τ i)))) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨L, hL⟩ := exists_nat_gt ((Finset.univ.sup τ : ℝ≥0) : ℝ)
  refine h.transfer hR hr (fun k => (Measurable.of_eval fun i => h.measurable k (τ i)).aemeasurable)
    (Measurable.of_eval fun i => ContinuousMap.measurable_eval _) L ?_
  intro G hg p hp
  obtain ⟨r, hr', hball⟩ := Metric.isOpen_iff.mp hg _ hp
  refine ⟨r, hr', fun k ω hω => hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hr').mpr ?_))⟩
  intro i
  have hi := NNReal.coe_le_coe.mpr (Finset.le_sup (f := τ) (Finset.mem_univ i))
  simpa only [Real.toNNReal_coe] using hω (τ i) ⟨(τ i).property, hi.trans hL.le⟩

/-- For a grid limit realized measurably on continuous paths, with simultaneous almost sure
agreement at sampled times, the laws of almost everywhere measurable path versions on
`[0,T]` converge weakly to the restricted realization law. -/
public theorem GridLimit.paths {Y : (k : ℕ) → Ω k → DPath T}
    (hy : ∀ k, AEMeasurable (Y k) (P k : Measure (Ω k)))
    (he : ∀ k ω t, (Y k ω).val t = X k (t.val : ℝ) ω) :
    Tendsto (fun k => (P k).map (Y k)) atTop (𝓝 ((Q.map R).map (restrictPath T))) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (T : ℝ)
  refine h.transfer hR hr hy (continuous_restrictPath T).measurable L ?_
  intro G hg p hp
  obtain ⟨r, hr', hu⟩ := open_stable hg _ hp
  refine ⟨r, hr', fun k ω hω => hu _ fun t => ?_⟩
  have ht : (t.val : ℝ) ≤ T := NNReal.coe_le_coe.mpr t.property.2
  have hclose := hω t.val ⟨t.val.property, ht.trans hL.le⟩
  rw [he]
  simpa only [Real.toNNReal_coe, restrictPath] using hclose

end Domains.Biology.PopulationGenetics.TwoScaleSelection
