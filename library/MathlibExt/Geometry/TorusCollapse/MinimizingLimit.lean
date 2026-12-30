/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Phase
import Mathlib.Tactic.Linarith

/-!
# A limiting solution with prescribed endpoints

In finite dimensions with uniform metric bounds choose minimizing
chains with step counts tending to infinity and upper bounds on the
scaled actions tending to the squared distance. Take an ultrafilter
limit for positions, momenta, and the time of a slow edge. Estimate
the last omitted edge to recover the final position.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

local notation "I" => Set.Icc (0 : ℝ) 1

variable [FiniteDimensional ℝ V] {G} {B : ℝ}

private theorem approximations (h : G.Bounds B) (x y : V) :
    ∃ (N : ℕ → ℕ) (X : ℕ → ℕ → V) (a : ℕ → ℝ),
      Filter.Tendsto N Filter.atTop Filter.atTop ∧
      Filter.Tendsto a Filter.atTop (nhds (G.distance x y ^ 2)) ∧
      ∀ m, 0 < N m ∧ G.Minimizes (X m) (N m) x y ∧
        N m * G.action (X m) (N m) ≤ a m ∧ a m ≤ (G.distance x y + 1) ^ 2 := by
  let r (m : ℕ) := G.distance x y + ((m : ℝ) + 1)⁻¹
  have he (m : ℕ) : ∃ (n : ℕ) (Y : ℕ → V), m < n ∧ G.Minimizes Y n x y ∧
      n * G.action Y n ≤ r m ^ 2 := by
    have hr := admits_of_lt (show G.distance x y < r m from lt_add_of_pos_right _
      (by positivity : 0 < ((m : ℝ) + 1)⁻¹))
    obtain ⟨n, ⟨X, hx, hy, ha⟩, hn⟩ := (hr.2.and (Filter.eventually_gt_atTop m)).exists
    obtain ⟨Y, hm⟩ := exists_minimum h X hx hy
    exact ⟨n, Y, hn, hm, (mul_le_mul_of_nonneg_left (hm.least X hx hy)
      (Nat.cast_nonneg _)).trans ha⟩
  choose N X hX using he
  refine ⟨N, X, fun m => r m ^ 2, Filter.tendsto_atTop_mono (fun m => (hX m).1.le)
    Filter.tendsto_id, ?_, fun m => ⟨by have := (hX m).1; omega, (hX m).2.1, (hX m).2.2, ?_⟩⟩
  · have ht : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono
        (fun m : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    simpa [r] using ((tendsto_const_nhds (x := G.distance x y)).add ht).pow 2
  · have hd := G.distance_nonneg x y
    apply pow_le_pow_left₀ (by unfold r; positivity)
    exact add_le_add le_rfl (inv_le_one_of_one_le₀ (by simp))

omit [FiniteDimensional ℝ V] in
private theorem last_edge {n : ℕ} {X : ℕ → V} (hn : 0 < n) {K : ℝ}
    (h : ∀ i < n, ‖velocity X n i‖ ≤ K) :
    dist (X (slot n 1)) (X n) ≤ K * (n : ℝ)⁻¹ := by
  have he := h (n-1) (by omega)
  rw [velocity, Nat.sub_add_cancel hn, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  have hs : slot n 1 = n - 1 := by simp [slot]
  rw [hs, dist_comm, dist_eq_norm, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
  exact he

/-- In finite dimensions, uniform metric bounds give a solution in
position and momentum on the closed unit interval with prescribed
positions at both ends. At some time its squared speed is at most
the squared distance defined by discrete action. -/
public theorem minimizing_limit (h : G.Bounds B) (x y : V) :
    ∃ z : ℝ → V × (V →L[ℝ] ℝ), (z 0).1 = x ∧ (z 1).1 = y ∧
      (∀ t ∈ I, HasDerivWithinAt z (G.evolution (z t) (z t)) I t) ∧
      ∃ t ∈ I, G.sq (z t).1 (G.rate (z t)) ≤ G.distance x y ^ 2 := by
  obtain ⟨N, X, a, hn, ha, hx⟩ := approximations h x y
  obtain ⟨K, hk, hs⟩ := state_bounds h x (sq_nonneg (G.distance x y + 1))
  let W := fun m => G.state (X m) (N m)
  have hw (m) := hs (hx m).1 (hx m).2.1 ((hx m).2.2.1.trans (hx m).2.2.2)
  let U := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  have hN := hn.mono_left hu
  let := FiniteDimensional.proper ℝ (V × (V →L[ℝ] ℝ))
  have hex (t : ℝ) : ∃ p, Filter.Tendsto (fun m => W m (slot (N m) t)) U (nhds p) := by
    have hb : ∀ᶠ m in (U : Filter ℕ), W m (slot (N m) t) ∈ Metric.closedBall 0 K :=
      Filter.Eventually.of_forall fun m => Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact ((hw m).2 _ (slot_lt (hx m).1 t)).1)
    obtain ⟨p, _, hp⟩ := (isCompact_closedBall 0 K).ultrafilter_le_nhds'
      (U.map fun m => W m (slot (N m) t)) hb
    exact ⟨p, hp⟩
  choose z hz using hex
  have hsch : ∀ m, Scheme G.evolution K (W m) (N m) := fun m => (hw m).1
  refine ⟨z, ?_, ?_, fun t ht => mesh_derivative hk G.smooth_evolution.continuous
    hsch hN (fun t _ => hz t) ht, ?_⟩
  · refine tendsto_nhds_unique ((continuous_fst.tendsto _).comp (hz 0))
      (tendsto_const_nhds.congr' ?_)
    exact Filter.Eventually.of_forall fun m => by
      change x = X m (slot (N m) 0)
      simpa [slot] using (hx m).2.1.start.symm
  · have he : Filter.Tendsto (fun m : ℕ => (N m : ℝ)⁻¹) U (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    refine tendsto_nhds_unique ((continuous_fst.tendsto _).comp (hz 1))
       (tendsto_iff_dist_tendsto_zero.mpr ?_)
    have hl := he.const_mul K
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => dist_nonneg) fun m => ?_
    change dist (X m (slot (N m) 1)) y ≤ _
    rw [← (hx m).2.1.finish]
    exact last_edge (hx m).1 fun i hi => ((hw m).2 i hi).2
  · choose j hj hj' using fun m => slow_edge (hx m).1 (hx m).2.2.1
    have hb : ∀ᶠ m in (U : Filter ℕ), stamp (N m) (j m) ∈ I := by
      refine Filter.Eventually.of_forall fun m => ?_
      have := (hx m).1
      exact ⟨by unfold stamp; positivity, (div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr (hj m).le)⟩
    obtain ⟨t, ht, ht'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds'
      (U.map fun m => stamp (N m) (j m)) hb
    have htend := mesh_limit_at hsch hN ht (hz t) hj ht'
    have hc : Continuous (fun w : V × (V →L[ℝ] ℝ) => G.sq w.1 (G.rate w)) := by
      have := G.smooth_rate.continuous
      have := G.smooth.continuous
      unfold sq
      fun_prop
    refine ⟨t, ht, le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp htend)
      (ha.mono_left hu) (Filter.Eventually.of_forall fun m => ?_)⟩
    change G.sq (X m (j m)) (G.rate (G.state (X m) (N m) (j m))) ≤ a m
    rw [rate_state]
    exact hj' m

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
