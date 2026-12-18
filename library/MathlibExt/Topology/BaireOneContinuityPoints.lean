/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Baire.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Points of continuity of a Baire-one map

The continuity points of a pointwise limit of continuous maps from a Baire space to a metric
space form a dense `Gδ` set. Continuity at each such point is tested on the whole domain.
We apply the result to derivatives on open subsets of the real line.

## References

* Frédéric Paulin, *Topologie, analyse et calcul différentiel*, §5.7, Proposition 5.47
  and Porisme 5.48.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X]

/-- A map is of Baire class one if it is the pointwise limit of a sequence of continuous maps. -/
@[expose] def IsBaireOne [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∃ u : ℕ → X → Y, (∀ n, Continuous (u n)) ∧ ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))

variable [MetricSpace Y]

private def smallOscillation (f : X → Y) (ε : ℝ) : Set X :=
  {x | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ z ∈ V, dist (f y) (f z) < ε}

private theorem isOpen_smallOscillation (f : X → Y) (ε : ℝ) :
    IsOpen (smallOscillation f ε) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨V, hV, hx, hdiam⟩
  exact mem_of_superset (hV.mem_nhds hx) fun y hy ↦ ⟨V, hV, hy, hdiam⟩

private theorem IsBaireOne.dense_smallOscillation [BaireSpace X] {f : X → Y}
    (hf : IsBaireOne f) {ε : ℝ} (hε : 0 < ε) : Dense (smallOscillation f ε) := by
  obtain ⟨u, hu, huLim⟩ := hf
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  let K (p : ℕ) : Set X := ⋂ q : ℕ, ⋂ (_ : p ≤ q), {x | dist (u p x) (u q x) ≤ η}
  have hKclosed (p : ℕ) : IsClosed (K p) :=
    isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
      isClosed_le ((hu p).dist (hu q)) continuous_const
  have hKcover : (⋃ p, K p) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨p, hp⟩ := Metric.cauchySeq_iff.mp (huLim x).cauchySeq η hη
    exact mem_iUnion.mpr ⟨p, mem_iInter.mpr fun q ↦ mem_iInter.mpr fun hq ↦
      (hp p le_rfl q hq).le⟩
  have hdist (p : ℕ) (x : X) (hx : x ∈ K p) : dist (u p x) (f x) ≤ η := by
    refine le_of_tendsto (tendsto_const_nhds.dist (huLim x)) ?_
    filter_upwards [eventually_ge_atTop p] with q hq
    exact mem_iInter.mp (mem_iInter.mp hx q) hq
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  obtain ⟨x, hxU, hxK⟩ := (dense_iUnion_interior_of_closed hKclosed hKcover).inter_open_nonempty
    U hU hUne
  obtain ⟨p, hp⟩ := mem_iUnion.mp hxK
  let V := interior (K p) ∩ u p ⁻¹' Metric.ball (u p x) (η / 2)
  have hV : IsOpen V := isOpen_interior.inter (Metric.isOpen_ball.preimage (hu p))
  have hxV : x ∈ V := ⟨hp, Metric.mem_ball_self (half_pos hη)⟩
  refine ⟨x, hxU, V, hV, hxV, ?_⟩
  intro y hy z hz
  have hy₁ := hdist p y (interior_subset hy.1)
  have hz₁ := hdist p z (interior_subset hz.1)
  have hy₂ : dist (u p y) (u p x) < η / 2 := hy.2
  have hz₂ : dist (u p z) (u p x) < η / 2 := hz.2
  have hmid : dist (u p y) (u p z) ≤ dist (u p y) (u p x) + dist (u p z) (u p x) := by
    simpa only [dist_comm (u p x) (u p z)] using dist_triangle (u p y) (u p x) (u p z)
  have ht := dist_triangle4 (f y) (u p y) (u p z) (f z)
  rw [dist_comm (f y) (u p y)] at ht
  linarith [show η = ε / 4 from rfl]

/-- For a Baire-one map from a Baire space to a metric space, the set of ambient continuity
points is dense and `Gδ`. -/
theorem IsBaireOne.dense_isGdelta_setOf_continuousAt [BaireSpace X] {f : X → Y}
    (hf : IsBaireOne f) : Dense {x | ContinuousAt f x} ∧ IsGδ {x | ContinuousAt f x} := by
  refine ⟨?_, IsGδ.setOfPred_continuousAt f⟩
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hDense := dense_iInter_of_isOpen_nat (fun n ↦ isOpen_smallOscillation f (r n))
    (fun n ↦ hf.dense_smallOscillation (show 0 < r n by dsimp [r]; positivity))
  refine hDense.mono fun x hx ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨V, hV, hxV, hdiam⟩ := mem_iInter.mp hx n
  exact mem_of_superset (hV.mem_nhds hxV) fun y hy ↦ (hdiam y hy x hxV).trans hn

/-- For a Baire-one map from a Baire space to a metric space, the discontinuity points form a
meagre set. -/
theorem IsBaireOne.isMeagre_setOf_not_continuousAt [BaireSpace X] {f : X → Y}
    (hf : IsBaireOne f) : IsMeagre {x | ¬ ContinuousAt f x} := by
  obtain ⟨hd, hg⟩ := hf.dense_isGdelta_setOf_continuousAt
  change ({x | ContinuousAt f x}ᶜ)ᶜ ∈ residual X
  simpa only [compl_compl] using residual_of_dense_Gδ hg hd

-- The bound is allowed to vary with the starting point so that short rightward steps stay in `s`.
private theorem exists_continuous_rightStepBound {s : Set ℝ} (hs : IsOpen s) :
    ∃ r : s → ℝ, Continuous r ∧ (∀ x, 0 < r x) ∧
      ∀ (x : s) (t : ℝ), 0 ≤ t → t ≤ r x → (x : ℝ) + t ∈ s := by
  by_cases h : sᶜ.Nonempty
  · have hpos (x : s) : 0 < Metric.infDist (x : ℝ) sᶜ :=
      (hs.isClosed_compl.notMem_iff_infDist_pos h).mp (fun hx ↦ hx x.property)
    refine ⟨fun x ↦ Metric.infDist (x : ℝ) sᶜ / 2,
      ((Metric.continuous_infDist_pt sᶜ).comp continuous_subtype_val).div_const _,
      fun x ↦ half_pos (hpos x), ?_⟩
    intro x t ht htr
    by_contra hxt
    have hdist := Metric.infDist_le_dist_of_mem (x := (x : ℝ)) (show (x : ℝ) + t ∈ sᶜ from hxt)
    have hdist_eq : dist (x : ℝ) ((x : ℝ) + t) = t := by
      rw [Real.dist_eq, show (x : ℝ) - ((x : ℝ) + t) = -t by ring, abs_neg, abs_of_nonneg ht]
    rw [hdist_eq] at hdist
    exact (not_le_of_gt (div_lt_self (hpos x) (by norm_num))) (hdist.trans htr)
  · refine ⟨fun _ ↦ 1, continuous_const, fun _ ↦ one_pos, ?_⟩
    intro x t _ _
    by_contra hxt
    exact h ⟨(x : ℝ) + t, hxt⟩

private theorem isBaireOne_of_hasDerivAt_on_open {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set ℝ} (hs : IsOpen s) {g d : ℝ → F}
    (hd : ∀ x ∈ s, HasDerivAt g (d x) x) : IsBaireOne (fun x : s ↦ d x) := by
  obtain ⟨r, hr, hrpos, hrbound⟩ := exists_continuous_rightStepBound hs
  let step (n : ℕ) (x : s) : ℝ := r x / ((n : ℝ) + 1)
  have hstep (n : ℕ) : Continuous (step n) := hr.div_const _
  have hstepPos (n : ℕ) (x : s) : 0 < step n x := div_pos (hrpos x) (by positivity)
  let shift (n : ℕ) (x : s) : s :=
    ⟨(x : ℝ) + step n x, hrbound x _ (hstepPos n x).le
      (div_le_self (hrpos x).le (le_add_of_nonneg_left (Nat.cast_nonneg n)))⟩
  have hshift (n : ℕ) : Continuous (shift n) :=
    (continuous_subtype_val.add (hstep n)).subtype_mk _
  have hg : Continuous (fun x : s ↦ g x) :=
    (show ContinuousOn g s from fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt).domRestrict
  refine ⟨fun n x ↦ (step n x)⁻¹ • (g (shift n x) - g x), fun n ↦ ?_, fun x ↦ ?_⟩
  · exact ((hstep n).inv₀ fun x ↦ (hstepPos n x).ne').smul ((hg.comp (hshift n)).sub hg)
  · have hzero : Tendsto (fun n ↦ step n x) atTop (𝓝 0) := by
      simpa only [step, mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r x)
    have hright : Tendsto (fun n ↦ step n x) atTop (𝓝[>] 0) :=
      tendsto_inf.mpr ⟨hzero, tendsto_principal.mpr (Eventually.of_forall fun n ↦ hstepPos n x)⟩
    exact (hd x x.property).tendsto_slope_zero_right.comp hright

/-- On any open subset of the real line, a derivative into a real normed space is continuous at
exactly a dense `Gδ` set in the topology of the open subtype. Neither the subtype nor the target
is required to be complete. -/
theorem dense_isGdelta_setOf_continuousAt_of_hasDerivAt_on_open {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} (hs : IsOpen s) {g d : ℝ → F}
    (hd : ∀ x ∈ s, HasDerivAt g (d x) x) :
    Dense {x : s | ContinuousAt (fun y : s ↦ d y) x} ∧
      IsGδ {x : s | ContinuousAt (fun y : s ↦ d y) x} := by
  let _ : BaireSpace s := hs.baireSpace
  exact (isBaireOne_of_hasDerivAt_on_open hs hd).dense_isGdelta_setOf_continuousAt
