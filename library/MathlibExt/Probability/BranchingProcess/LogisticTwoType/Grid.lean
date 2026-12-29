/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Oscillation

/-!
# Finite grids for the frequency paths

On a positive time horizon, reconstruct a right-continuous step path from observations
at the left endpoints of equally spaced cells. The last cell includes the terminal
time. The reconstruction is Lipschitz for the supremum distance on the data and J1
distance on paths. The crossing bound controls the probability of a large error in any
cell for the localized process.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

variable {T : ℝ}

private lemma cadlag_index (T h : ℝ) (n : ℕ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) T => Nat.findGreatest (fun j => j * h ≤ t.1) n) := by
  induction n with
  | zero => exact IsCadlag.const
  | succ n ih =>
    let b := ((n + 1 : ℕ) : ℝ) * h
    have ht (x : Set.Icc (0 : ℝ) T) : Tendsto Subtype.val (𝓝 x) (𝓝 x.1) :=
      continuous_subtype_val.continuousAt
    constructor
    · intro x
      rw [ContinuousWithinAt, Nat.findGreatest_succ]
      rcases le_or_gt b x.1 with h | h
      · rw [ite_eq_left h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Nat.findGreatest_succ, ite_eq_left (h.trans (show x.1 ≤ y.1 from le_of_lt hy))]
      · rw [ite_eq_right h.not_ge]
        refine (ih.isRightContinuous x).congr' ?_
        filter_upwards [((ht x).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds]
          with y hy
        rw [Nat.findGreatest_succ, ite_eq_right (not_le.mpr hy)]
    · intro x
      rcases lt_or_ge b x.1 with h | h
      · refine ⟨n + 1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [((ht x).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds]
          with y hy
        rw [Nat.findGreatest_succ, ite_eq_left (le_of_lt hy)]
      · obtain ⟨l, hl⟩ := ih.tendsto_nhdsLT x
        refine ⟨l, hl.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Nat.findGreatest_succ, ite_eq_right (not_le.mpr (lt_of_lt_of_le
          (show y.1 < x.1 from hy) h))]

/-- The quotient `T / (n + 1)`, the cell length for a nonnegative horizon. -/
def mesh (T : ℝ) (n : ℕ) := T / ((n : ℝ) + 1)

private lemma mesh_pos (hT : 0 < T) (n : ℕ) : 0 < mesh T n := by unfold mesh; positivity

/-- For any real `T`, the mesh `T / (n + 1)` tends to zero as `n` tends to infinity. -/
lemma mesh_limit (T : ℝ) : Tendsto (mesh T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- Grid time `i * mesh T n`, the corresponding left endpoint for nonnegative `T`. -/
def gridTime (T : ℝ) (n : ℕ) (i : Fin (n + 1)) := (i : ℝ) * mesh T n

/-- Index of the last grid point at or before the given time, among the left endpoints. -/
def cell (n : ℕ) (t : Set.Icc (0 : ℝ) T) : Fin (n + 1) :=
  ⟨Nat.findGreatest (fun j => j * mesh T n ≤ t.1) n, Nat.lt_succ_of_le
    (Nat.findGreatest_le _)⟩

/-- For `T > 0`, every grid time with index `i : Fin (n + 1)` is nonnegative. -/
lemma gridTime_nonneg (hT : 0 < T) (n : ℕ) (i : Fin (n + 1)) : 0 ≤ gridTime T n i :=
  mul_nonneg (Nat.cast_nonneg _) (mesh_pos hT _).le

/-- For `t ∈ [0, T]`, the time `t` lies in the closed interval from the grid time of `cell n t`
to that grid time plus `mesh T n`. -/
lemma cell_mem (n : ℕ) (t : Set.Icc (0 : ℝ) T) :
    t.1 ∈ Set.Icc (gridTime T n (cell n t)) (gridTime T n (cell n t) + mesh T n) := by
  let i := cell n t
  have h : (i.val : ℝ) * mesh T n ≤ t.1 :=
    Nat.findGreatest_spec (P := fun j => j * mesh T n ≤ t.1) (Nat.zero_le n)
      (by simpa using t.2.1)
  refine ⟨h, ?_⟩
  change t.1 ≤ (i.val : ℝ) * mesh T n + mesh T n
  rw [← add_one_mul]
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with hi | hi
  · rw [hi, mesh, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
    exact t.2.2
  · by_contra! hl
    rw [← Nat.cast_succ] at hl
    have h' : i.val + 1 ≤ i.val :=
      Nat.le_findGreatest (P := fun j => j * mesh T n ≤ t.1) hi hl.le
    exact (Nat.lt_succ_self _).not_ge h'

/-- Right-continuous step reconstruction from `n + 1` left endpoint values, using the
last value also at the terminal time when the horizon is nonnegative. -/
def gridPath (T : ℝ) (n : ℕ) (z : Fin (n + 1) → ℝ) :
    MathlibExt.Probability.Martingale.SkorokhodSpace T :=
  toSkorokhod fun t => z (cell n t)

/-- At each `t ∈ [0, T]`, the grid path of a vector `z` indexed by `Fin (n + 1)` has value
`z (cell n t)`. -/
lemma gridPath_apply (n : ℕ) (z : Fin (n + 1) → ℝ) (t : Set.Icc (0 : ℝ) T) :
    gridPath T n z t = z (cell n t) := by
  let f (j : ℕ) := z ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have h := (cadlag_index T (mesh T n) n).continuous_comp (continuous_of_discreteTopology (f := f))
  refine toSkorokhod_of_isCadlag ?_ t
  have hm (x : ℝ) := min_eq_left (Nat.findGreatest_le (P := fun j => j * mesh T n ≤ x) n)
  simpa only [Function.comp_def, f, hm, cell] using h

/-- For every real `T` and natural `n`, the map from real vectors indexed by `Fin (n + 1)` to
their grid paths in the Skorokhod space is 1-Lipschitz. -/
lemma lipschitz_gridPath (T : ℝ) (n : ℕ) : LipschitzWith 1 (gridPath T n) := by
  intro x y
  rw [ENNReal.coe_one, one_mul]
  refine (MathlibExt.Probability.Martingale.SkorokhodSpace.edist_le_iSup_edist _ _).trans
    (iSup_le fun t => ?_)
  rw [gridPath_apply, gridPath_apply, edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_le_pi_dist x y _)

namespace Regime

variable (R : Regime)

/-- Stopping by the terminal time or deviating by more than `2 * d` from the value
at a left endpoint within its closed grid cell. -/
def gridError (T d : ℝ) (n K : ℕ) :=
  R.stoppedBy K T ∪ ⋃ i : Fin (n + 1),
    R.crossing K (gridTime T n i) d (Set.Icc (gridTime T n i) (gridTime T n i + mesh T n))

/-- For any regime, real `T` and `d`, and natural `n` and `K`, the following event is
measurable: the process stops by `T` or there is a closed grid cell in which the localized
fraction differs from its value at the left endpoint by more than `2 * d` in absolute value. -/
lemma measurableSet_gridError (T d : ℝ) (n K : ℕ) : MeasurableSet (R.gridError T d n K) :=
  (R.measurableSet_stoppedBy _ _).union
    (MeasurableSet.iUnion fun _ => R.measurableSet_crossing ..)

/-- At a fixed positive horizon and a fixed positive deviation parameter, the probability
of a grid error is arbitrarily small on sufficiently fine grids for all sufficiently large
capacities, with the capacity threshold allowed to depend on the grid. -/
theorem gridError_le (hT : 0 < T) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop, (R.inputs K).real (R.gridError T d n K) ≤ ε := by
  obtain ⟨C, hc, h⟩ := R.crossing_bound
  have h₁ : Tendsto (fun n => mesh T n * C) atTop (𝓝 0) := by
    simpa using (mesh_limit T).mul_const C
  have h₂ : Tendsto (fun n => T * (C * mesh T n + mesh T n)) atTop (𝓝 0) := by
    simpa using (((mesh_limit T).const_mul C).add (mesh_limit T)).const_mul T
  filter_upwards [h₁.eventually (gt_mem_nhds (by positivity : 0 < d ^ 2 / 2)),
    h₂.eventually (gt_mem_nhds (by positivity : 0 < ε / 2 * (d ^ 4 / 2)))] with n hn hn'
  have hm := mesh_pos hT n
  filter_upwards [(R.tendsto_stoppedBy T).eventually (gt_mem_nhds (half_pos hε)),
    h d _ hd hm] with K hk hK
  refine (measureReal_union_le _ _).trans (le_trans (b := ε / 2 + ε / 2)
    (add_le_add (le_of_lt hk) ((measureReal_iUnion_fintype_le _).trans ?_)) (add_halves _).le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < d ^ 4 / 2)
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ _i : Fin (n + 1), mesh T n * (C * mesh T n + mesh T n))
    (Finset.sum_le_sum fun i _ => ?_) ?_
  · simpa only [add_sub_cancel_left] using hK (gridTime T n i) (gridTime T n i + mesh T n)
      (gridTime_nonneg hT n i) (le_add_of_nonneg_right hm.le)
      (by rw [add_sub_cancel_left]; exact hn.le)
  · have he : ((n : ℝ) + 1) * mesh T n = T := mul_div_cancel₀ _ (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, ← mul_assoc, he]
    exact hn'.le

/-- For `K > 0` and arbitrary real `T` and `d`, almost surely under `R.inputs K` outside the
grid error event, the J1 extended distance from the frequency path to its grid reconstruction
is at most `ENNReal.ofReal (2 * d)`. -/
theorem ae_grid_approximation {d : ℝ} (n : ℕ)
    {K : ℕ} (hK : 0 < K) :
    ∀ᵐ ω ∂R.inputs K, ω ∉ R.gridError T d n K →
      edist (frequencyPath (R.rates K) K T ω)
        (gridPath T n (fun i => R.localized K (gridTime T n i) ω)) ≤ ENNReal.ofReal (2 * d) := by
  filter_upwards [R.ae_diverges hK, ae_positive_clocks (R.rates K) (R.ν K)] with ω ha hω
  intro he
  have hs : ω ∉ R.stoppedBy K T := fun h => he (.inl h)
  have hc := cadlag_of_arrival (Nat.cast_pos.mpr hK) hω ha T fraction
  refine (MathlibExt.Probability.Martingale.SkorokhodSpace.edist_le_iSup_edist _ _).trans
    (iSup_le fun t => ?_)
  change edist (toSkorokhod (T := T) (fun u => fraction (path (R.rates K) ω (K * u.1))) t) _
    ≤ ENNReal.ofReal (2 * d)
  rw [toSkorokhod_of_isCadlag hc, gridPath_apply, edist_dist, Real.dist_eq,
    ← (R.before_stop hK hω hs t.2.1 t.2.2).1]
  exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun h =>
    he (.inr (Set.mem_iUnion.mpr ⟨cell n t, t.1, cell_mem n t, h⟩)))

end Regime

end

end MathlibExt.Probability.LogisticBranching
