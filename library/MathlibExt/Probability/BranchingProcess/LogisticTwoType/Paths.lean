/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Clock
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Measurability of frequency paths

For a nonnegative horizon, round finitely many nonnegative jump times down to a grid, fixing
the terminal time. On the finite set of jump times and endpoints, the rounding error has
Lipschitz constant at most one half for all sufficiently fine grids. Extend the error and add
it to the identity to obtain a time change matching the two step paths. This gives J1
convergence. For a fixed observable on a countable state space with measurable singletons,
only countably many rounded paths occur at each stage. Under an initial probability law,
positive acceleration and almost sure divergence of the jump times give almost everywhere
measurability of the full path. Zero capacity gives a constant frequency path almost surely.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

private def rounding (T : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x = T then T else ⌊x * n⌋₊ / (n : ℝ)

private lemma rounding_tendsto (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => rounding T n x - x) atTop (𝓝 0) := by
  by_cases h : x = T
  · simp [rounding, h]
  rcases hx.eq_or_lt with rfl | hx
  · simp [rounding, h]
  have hlim := (tendsto_nat_floor_div_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hx)).mul_const x
  rw [one_mul] at hlim
  have hlim' := hlim.sub_const x
  rw [sub_self] at hlim'
  exact hlim'.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [rounding, h, ↓reduceIte, Function.comp_apply]
    field_simp)

private lemma time_change {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) {s : Set ℝ}
    (hs : s.Finite) (hs0 : 0 ∈ s) (hsT : T ∈ s) (hpos : ∀ x ∈ s, 0 ≤ x) :
    ∀ᶠ n in atTop, ∃ φ : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T,
      (∀ x, |(φ x).1 - x.1| ≤ ε) ∧
      ∀ x ∈ s, ∀ t : Set.Icc (0 : ℝ) T, rounding T n x ≤ (φ t).1 ↔ x ≤ (t : ℝ) := by
  let d (n : ℕ) (x : ℝ) := rounding T n x - x
  have h₁ : ∀ᶠ n in atTop, ∀ x ∈ s, |d n x| < ε := by
    rw [eventually_all_finite hs]
    exact fun x hx => (rounding_tendsto T (hpos x hx)).abs.eventually
      (gt_mem_nhds (by simpa using hε))
  have h₂ : ∀ᶠ n in atTop, ∀ x ∈ s, ∀ y ∈ s, dist (d n x) (d n y) ≤
      (1 / 2 : ℝ) * dist x y := by
    refine (eventually_all_finite hs).mpr fun x hx =>
      (eventually_all_finite hs).mpr fun y hy => ?_
    by_cases h : x = y
    · simp [h]
    exact ((rounding_tendsto T (hpos x hx)).dist (rounding_tendsto T (hpos y hy))).eventually
      (ge_mem_nhds (by rw [dist_self]; exact mul_pos (by norm_num) (dist_pos.mpr h)))
  filter_upwards [h₁, h₂] with n hn hl
  have hd : LipschitzOnWith (1 / 2) (d n) s :=
    LipschitzOnWith.of_dist_le_mul (by simpa using hl)
  obtain ⟨g, hg, he⟩ := hd.extend_real
  let e (x : ℝ) := min (max (g x) (-ε)) ε
  have he' : LipschitzWith (1 / 2) e := (hg.max_const _).min_const _
  let f (x : ℝ) := x + e x
  have hf : StrictMono f := by
    intro x y h
    have hh := he'.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr h)] at hh
    norm_num at hh
    dsimp only [f]
    linarith [(le_abs_self (e x - e y))]
  have hf' (x : ℝ) (hx : x ∈ s) : f x = rounding T n x := by
    have h := abs_lt.mp (hn x hx)
    dsimp only [f, e]
    rw [← he hx, max_eq_left h.1.le, min_eq_left h.2.le]
    simp [d]
  have h0 : f 0 = 0 := by
    rw [hf' 0 hs0, rounding]
    split
    next h => exact h.symm
    next => simp
  have h1 : f T = T := by rw [hf' T hsT]; simp [rounding]
  let F (x : Set.Icc (0 : ℝ) T) : Set.Icc (0 : ℝ) T :=
    ⟨f x, h0.symm.le.trans (hf.monotone x.2.1), (hf.monotone x.2.2).trans h1.le⟩
  have hF : StrictMono F := fun _ _ h => hf (Subtype.coe_lt_coe.mpr h)
  have hFs : Function.Surjective F := by
    intro y
    have hc : Continuous f := continuous_id.add he'.continuous
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hT hc.continuousOn
      (show y.1 ∈ Set.Icc (f 0) (f T) by rw [h0, h1]; exact y.2)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  refine ⟨hF.orderIsoOfSurjective F hFs, fun x => ?_, fun x hx t => ?_⟩
  · change |x.1 + e x - x.1| ≤ ε
    rw [add_sub_cancel_left, abs_le]
    exact ⟨le_min (le_max_right ..) (by linarith), min_le_right ..⟩
  · change rounding T n x ≤ f t ↔ _
    rw [← hf' x hx, hf.le_iff_le]

private def jumpSum {n : ℕ} (T c : ℝ) (a τ : Fin n → ℝ) (t : Set.Icc (0 : ℝ) T) : ℝ :=
  c + ∑ i, a i * MathlibExt.Probability.Martingale.stepInd T (τ i) t

private lemma cadlag_jumpSum {n : ℕ} (T c : ℝ) (a τ : Fin n → ℝ) :
    IsCadlag (jumpSum T c a τ) := by
  have h (s : Finset (Fin n)) : IsCadlag (fun t =>
      ∑ i ∈ s, a i * MathlibExt.Probability.Martingale.stepInd T (τ i) t) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuous_const (y := (0 : ℝ)) (X := Set.Icc (0 : ℝ) T)).isCadlag
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((MathlibExt.Probability.Martingale.isCadlag_stepInd T _).continuous_comp
        (continuous_const_mul (a i))).add ih
  exact (continuous_const (y := c)).isCadlag.add (h Finset.univ)

private lemma tendsto_rounded {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (a τ : Fin n → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) :
    Tendsto (fun j => toSkorokhod (jumpSum T c a (rounding T j ∘ τ))) atTop
      (𝓝 (toSkorokhod (jumpSum T c a τ))) := by
  rw [EMetric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, _, hε, hεδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hpos : ∀ x ∈ insert 0 (insert T (Set.range τ)), 0 ≤ x := by
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact le_rfl
    · exact hT
    · exact hτ i
  filter_upwards [time_change hT (ENNReal.ofReal_pos.mp hε)
    (((Set.finite_range τ).insert T).insert 0) (by simp) (by simp) hpos] with j hj
  obtain ⟨φ, hφ, he⟩ := hj
  refine lt_of_le_of_lt ?_ hεδ
  rw [edist_comm, MathlibExt.Probability.Martingale.SkorokhodSpace.edist_def,
    MathlibExt.Probability.Martingale.skorokhodEDist]
  refine iInf_le_of_le φ (max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_))
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hφ t)
  · have h (i : Fin n) : rounding T j (τ i) ≤ (φ t).1 ↔ τ i ≤ t.1 :=
      he _ (by simp) t
    change edist (toSkorokhod (jumpSum T c a τ) t)
      (toSkorokhod (jumpSum T c a (rounding T j ∘ τ)) (φ t)) ≤ _
    simp only [toSkorokhod_of_isCadlag (cadlag_jumpSum ..), jumpSum,
      MathlibExt.Probability.Martingale.stepInd, Function.comp_apply, h, edist_self, zero_le]

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  {κ : S → Measure S} {K T : ℝ} {ω : Sample S}

private def jumpApprox (κ : S → Measure S) (K T : ℝ) (f : S → ℝ) (n : ℕ)
    (ω : Sample S) (r : ℝ → ℝ) :=
  jumpSum (n := n) T (f ω.1) (fun i => f (jumpState (i + 1) ω) - f (jumpState i ω))
    (fun i => r (arrival κ K (i + 1) ω))

private lemma measurable_rounded (κ : S → Measure S) (K T : ℝ) (f : S → ℝ) (n j : ℕ) :
    Measurable fun ω => toSkorokhod (jumpApprox κ K T f n ω (rounding T j)) := by
  let w (ω : Sample S) (i : Fin n) := (jumpState (i.val + 1) ω, jumpState i ω)
  let u (ω : Sample S) (i : Fin n) := arrival κ K (i.val + 1) ω
  let r (ω : Sample S) (i : Fin n) := (decide (u ω i = T), ⌊u ω i * j⌋₊)
  let G (p : S × (Fin n → S × S) × (Fin n → Bool × ℕ)) :=
    toSkorokhod (jumpSum T (f p.1) (fun i => f (p.2.1 i).1 - f (p.2.1 i).2)
      (fun i => if (p.2.2 i).1 then T else (p.2.2 i).2 / (j : ℝ)))
  have hw : Measurable w := Measurable.of_eval fun i =>
    (measurable_jumpState (i.val + 1)).prodMk (measurable_jumpState i)
  have hr : Measurable r := by
    refine Measurable.of_eval fun i => ?_
    have hu : Measurable fun ω => u ω i := measurable_arrival κ K _
    have hd : Measurable fun ω => decide (u ω i = T) := by
      have h : (fun ω => decide (u ω i = T)) =
          (fun ω => if u ω i = T then true else false) := by
        funext ω; by_cases h : u ω i = T <;> simp [h]
      rw [h]
      exact Measurable.ite (measurableSet_eq_fun hu measurable_const)
        measurable_const measurable_const
    exact hd.prodMk (hu.mul_const _).nat_floor
  have h := (Measurable.of_discrete (f := G)).comp (measurable_fst.prodMk (hw.prodMk hr))
  simpa only [G, w, u, r, Function.comp_def, decide_eq_true_eq, jumpApprox, rounding] using h

omit [Countable S] [MeasurableSingletonClass S] in
/-- If `t ≥ 0` is strictly before arrival `n`, there exists `k < n` such that arrival `k` is at
most `t` and arrival `k + 1` is strictly after `t`. -/
lemma exists_holding_interval {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hn : t < arrival κ K n ω) :
    ∃ k < n, arrival κ K k ω ≤ t ∧ t < arrival κ K (k + 1) ω := by
  induction n with
  | zero => simp [arrival_zero, ht.not_gt] at hn
  | succ n ih =>
    rcases le_or_gt (arrival κ K n ω) t with h | h
    · exact ⟨n, Nat.lt_succ_self _, h, hn⟩
    obtain ⟨j, hj, h'⟩ := ih h
    exact ⟨j, Nat.lt_succ_of_lt hj, h'⟩

omit [Countable S] [MeasurableSingletonClass S] in
/-- For positive capacity and clocks, the state on a half-open holding interval in
accelerated time is the corresponding embedded state, by `JumpHold.path_eq_ctmcJumpChain`. -/
lemma path_eq_jumpState (hK : 0 < K) (hω : ∀ n, 0 < (ω.2 n).2) {t : ℝ} {k : ℕ}
    (h₁ : arrival κ K k ω ≤ t) (h₂ : t < arrival κ K (k + 1) ω) :
    path κ ω (K * t) = jumpState k ω := by
  rw [mul_comm]
  exact MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.path_eq_ctmcJumpChain
    (holdRate_pos κ) (fun j => (hω j).le) ((div_le_iff₀ hK).mp h₁) ((lt_div_iff₀ hK).mp h₂)

omit [Countable S] [MeasurableSingletonClass S] in
private lemma jumpApprox_eq (hK : 0 < K) (hω : ∀ n, 0 < (ω.2 n).2)
    {n : ℕ} (hn : T < arrival κ K n ω) (f : S → ℝ) :
    jumpApprox κ K T f n ω id = fun t => f (path κ ω (K * (t : Set.Icc (0 : ℝ) T).1)) := by
  funext t
  obtain ⟨k, hk, h₁, h₂⟩ := exists_holding_interval t.2.1 (t.2.2.trans_lt hn)
  rw [path_eq_jumpState hK hω h₁ h₂]
  have hm := (arrival_strictMono κ hK hω).monotone
  have h (i : ℕ) : arrival κ K (i + 1) ω ≤ t.1 ↔ i < k := by
    refine ⟨fun hi => ?_, fun hi => (hm hi).trans h₁⟩
    by_contra! h'
    exact h₂.not_ge ((hm (Nat.succ_le_succ h')).trans hi)
  let F (i : ℕ) := f (jumpState i ω)
  have heq : (Finset.range n).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hi.trans hk, hi⟩⟩
  change F 0 + ∑ i : Fin n, (F (i.val + 1) - F i) *
    MathlibExt.Probability.Martingale.stepInd T (arrival κ K (i.val + 1) ω) t = F k
  rw [Fin.sum_univ_eq_sum_range (fun i => (F (i + 1) - F i) *
    MathlibExt.Probability.Martingale.stepInd T (arrival κ K (i + 1) ω) t)]
  simp only [MathlibExt.Probability.Martingale.stepInd, h, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, heq, Finset.sum_range_sub]
  change F 0 + (F k - F 0) = F k
  ring

omit [Countable S] [MeasurableSingletonClass S] in
/-- If `K > 0`, all holding marks of `ω` are positive, and the scaled arrival times tend to
infinity, then for every real `T` and every real function `f` on states, the path
`t ↦ f (path κ ω (K * t))` is càdlàg on `[0, T]`. -/
lemma cadlag_of_arrival (hK : 0 < K) (hω : ∀ n, 0 < (ω.2 n).2)
    (h : Tendsto (fun n => arrival κ K n ω) atTop atTop) (T : ℝ) (f : S → ℝ) :
    IsCadlag fun t : Set.Icc (0 : ℝ) T => f (path κ ω (K * t.1)) := by
  obtain ⟨n, hn⟩ := (h.eventually (eventually_gt_atTop T)).exists
  rw [← jumpApprox_eq hK hω hn f]
  exact cadlag_jumpSum ..

private lemma aemeasurable_path (hK : 0 < K) (hT : 0 ≤ T) (ν : Measure S)
    [IsProbabilityMeasure ν] (h : ∀ᵐ ω ∂law κ ν, Tendsto (fun n =>
      arrival κ K n ω) atTop atTop) (f : S → ℝ) :
    AEMeasurable (fun ω => toSkorokhod (T := T) fun t => f (path κ ω (K * t.1))) (law κ ν) := by
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun n ω =>
    toSkorokhod (jumpApprox κ K T f n ω id)) atTop (fun n => ?_) ?_
  · refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun j => (measurable_rounded κ K T f n j).aemeasurable) ?_
    filter_upwards [ae_positive_clocks κ ν] with ω hω
    apply tendsto_rounded (n := n) hT (f ω.1)
      (fun i => f (jumpState (i.val + 1) ω) - f (jumpState i ω))
      (fun i => arrival κ K (i.val + 1) ω)
    intro i
    exact (arrival_zero κ K ω).symm.le.trans
      ((arrival_strictMono κ hK hω).monotone (Nat.zero_le _))
  · filter_upwards [h, ae_positive_clocks κ ν] with ω hd hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop T)] with n hn
    rw [jumpApprox_eq hK hω hn]

/-- The Skorokhod frequency path on a nonnegative horizon is almost surely measurable for any
initial probability law if, for positive `K`, the accelerated jump times diverge almost surely.
At `K = 0` the path is almost surely constant in time. -/
theorem aemeasurable_frequencyPath {κ : ℕ × ℕ → Measure (ℕ × ℕ)} {K : ℕ}
    (hT : 0 ≤ T) (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν]
    (h : 0 < K → ∀ᵐ ω ∂law κ ν, Tendsto (fun n => arrival κ K n ω) atTop atTop) :
    AEMeasurable (frequencyPath κ K T) (law κ ν) := by
  let f (x : ℕ × ℕ) := frequency ((x.1 : ℝ), (x.2 : ℝ))
  rcases K.eq_zero_or_pos with rfl | hK
  · let g (x : ℕ × ℕ) := toSkorokhod (T := T) fun _ => f x
    refine ((Measurable.of_discrete (f := g)).comp measurable_fst).aemeasurable.congr ?_
    filter_upwards [ae_positive_clocks κ ν] with ω hω
    simp only [frequencyPath, Nat.cast_zero, zero_mul, path_zero κ (fun i => (hω i).le)
      (hω 0), Function.comp_def, g, f]
  · exact aemeasurable_path (Nat.cast_pos.mpr hK) hT ν (h hK) f

/-- Restriction to a fixed horizon of a real process with continuous sample paths and
measurable time sections is measurable in the Skorokhod space, by
`ContinuousMap.measurable_iff_eval` and continuity of the inclusion. -/
lemma measurable_restrictPath {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hm : ∀ u, Measurable (W u)) (hc : ∀ ω, Continuous fun u => W u ω) (T : ℝ) :
    Measurable (restrictPath T W) := by
  let F (ω : Ω) : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => W (Real.toNNReal t.1) ω, (hc ω).comp (by fun_prop)⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun t => hm _
  have he : restrictPath T W =
      MathlibExt.Probability.Martingale.SkorokhodSpace.ofContinuous ∘ F := by
    funext ω
    apply MathlibExt.Probability.Martingale.SkorokhodSpace.ext
    exact toSkorokhod_of_isCadlag (F ω).continuous.isCadlag
  rw [he]
  exact MathlibExt.Probability.Martingale.SkorokhodSpace.continuous_ofContinuous.measurable.comp hF

end

end MathlibExt.Probability.LogisticBranching
