/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.CompactTests
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Time-dependent tests up to an exit

Fix the test parameter on each mesh interval and stop at both endpoints. Along one path the
two errors are controlled by the moduli of continuity of the time derivative and the generator.
These moduli need not be uniform in the path: a compact localization supplies domination.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace TimeTest

private def step (F A : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  F s t - F s 0 - ∫ r in (0 : ℝ)..t, A s r

private def diagonal (F A D : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  F t t - F 0 0 - ∫ r in (0 : ℝ)..t, D r r + A r r

private def grid (T : ℝ) (n k : ℕ) := (k : ℝ) * (T / n)

private def approx (F A : ℝ → ℝ → ℝ) (T w : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (step F A (grid T n k) (min w (grid T n (k + 1))) -
    step F A (grid T n k) (min w (grid T n k)))

private structure Path (F A D : ℝ → ℝ → ℝ) (w : ℝ) : Prop where
  ca : ContinuousOn (Function.uncurry A) (Icc 0 w ×ˢ Icc 0 w)
  cd : ContinuousOn (Function.uncurry D) (Icc 0 w ×ˢ Icc 0 w)
  d : ∀ r ∈ Icc 0 w, ∀ t ∈ Icc 0 w, HasDerivAt (fun s => F s t) (D r t) r

variable {F A D : ℝ → ℝ → ℝ} {T w : ℝ}

private def Controls (A D : ℝ → ℝ → ℝ) (w δ ε : ℝ) : Prop :=
  ∀ a b r : ℝ, 0 ≤ a → a ≤ r → r ≤ b → b ≤ w → b - a ≤ δ →
    |(D r b - D r r) + (A a r - A r r)| ≤ ε

private theorem Path.error (h : Path F A D w) {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b - a ≤ δ) (hc : Controls A D w δ ε) :
    |(step F A a (min w b) - step F A a (min w a)) -
      (diagonal F A D (min w b) - diagonal F A D (min w a))| ≤
      ε * (min w b - min w a) := by
  by_cases h₀ : w ≤ a
  · simp [min_eq_left h₀, min_eq_left (h₀.trans hab)]
  let u := min w b
  have hu : u ≤ w := min_le_left _ _
  have hau : a ≤ u := le_min (le_of_not_ge h₀) hab
  have hu' := ha.trans hau
  have hv : u - a ≤ δ := by unfold u; linarith [min_le_right w b]
  have hw' := hau.trans hu
  have c₁ : ContinuousOn (A a) (Icc 0 w) := h.ca.comp
    (f := fun t => (a, t)) (by fun_prop) fun _ ht => ⟨⟨ha, hw'⟩, ht⟩
  have c₂ : ContinuousOn (fun r => D r u) (Icc 0 w) := h.cd.comp
    (f := fun t => (t, u)) (by fun_prop) fun _ ht => ⟨ht, ⟨hu', hu⟩⟩
  have c₃ : ContinuousOn (fun r => D r r + A r r) (Icc 0 w) := (h.cd.add h.ca).comp
    (f := fun t => (t, t)) (by fun_prop) fun _ ht => ⟨ht, ht⟩
  have iv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 w)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (ht : t ≤ w) : IntervalIntegrable f volume s t := by
    apply ContinuousOn.intervalIntegrable_of_Icc hst
    exact hf.mono (Icc_subset_Icc hs ht)
  have dh : (∫ r in a..u, D r u) = F u u - F a u := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => F r u)
      (fun r hr => ?_) (iv c₂ ha hau hu)
    rw [uIcc_of_le hau] at hr
    exact h.d _ (Icc_subset_Icc ha hu hr) _ ⟨hu', hu⟩
  rw [min_eq_right (le_of_not_ge h₀)]
  have eq : (step F A a u - step F A a a) - (diagonal F A D u - diagonal F A D a) =
      -(∫ r in a..u, (D r u + A a r) - (D r r + A r r)) := by
    rw [intervalIntegral.integral_sub ((iv c₂ ha hau hu).add (iv c₁ ha hau hu))
      (iv c₃ ha hau hu), intervalIntegral.integral_add (iv c₂ ha hau hu) (iv c₁ ha hau hu), dh,
      ← intervalIntegral.integral_interval_sub_left (iv c₁ le_rfl hu' hu) (iv c₁ le_rfl ha hw'),
      ← intervalIntegral.integral_interval_sub_left (iv c₃ le_rfl hu' hu) (iv c₃ le_rfl ha hw')]
    unfold step diagonal
    ring
  rw [eq, abs_neg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · intro r hr
    rw [uIoc_of_le hau] at hr
    rw [Real.norm_eq_abs, add_sub_add_comm]
    exact hc a u r ha hr.1.le hr.2 hu hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hau)]

private theorem Path.sum_error (h : Path F A D w) (hw : 0 ≤ w) (ht : w ≤ T)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hc : Controls A D w (T / n) ε) :
    |approx F A T w n - diagonal F A D w| ≤ ε * w := by
  let g := grid T n
  let r := fun k => min w (g k)
  let W := fun k => diagonal F A D (r k)
  have hT := hw.trans ht
  have h₀ : r 0 = 0 := by simp [r, g, grid, hw]
  have h₁ : r n = w := by
    have e : g n = T := by unfold g grid; field_simp
    simp only [r, e, min_eq_left ht]
  have e : ∑ k ∈ Finset.range n, (W (k + 1) - W k) = diagonal F A D w := by
    rw [Finset.sum_range_sub]
    simp [W, h₀, h₁, diagonal]
  unfold approx
  rw [← e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n, ε * (r (k + 1) - r k) := by
      apply Finset.sum_le_sum
      intro k _
      apply h.error (by unfold grid; positivity) _ _ hc
      · unfold grid
        gcongr
        exact Nat.le_succ _
      · simp only [grid, Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub, h₁, h₀, sub_zero]

private theorem Path.limit (h : Path F A D w) (hw : 0 ≤ w) (ht : w ≤ T) :
    Tendsto (approx F A T w) atTop (𝓝 (diagonal F A D w)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := ε / (w + 1)
  have hη : 0 < η := by unfold η; positivity
  have hk : IsCompact (Icc (0 : ℝ) w ×ˢ Icc (0 : ℝ) w) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hk.uniformContinuousOn_of_continuous h.ca) _ (half_pos hη)
  obtain ⟨ρ, hr, hρ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hk.uniformContinuousOn_of_continuous h.cd) _ (half_pos hη)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds (lt_min hd hr))]
    with n hn hmesh
  rw [Real.dist_eq]
  refine (h.sum_error hw ht hn (ε := η) ?_).trans_lt ?_
  · intro a b r ha har hrb hb hex
    have hd' := hδ (a, r) ⟨⟨ha, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      (r, r) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr har)]
        exact max_le (by linarith [lt_of_lt_of_le hmesh (min_le_left _ _)]) hd.le)
    have hr' := hρ (r, b) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hb⟩⟩
      (r, r) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrb)]
        exact max_le hr.le (by linarith [lt_of_lt_of_le hmesh (min_le_right _ _)]))
    rw [Real.dist_eq] at hd' hr'
    exact (abs_add_le _ _).trans ((add_le_add hr' hd').trans_eq (add_halves η))
  · unfold η
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith

private theorem Path.bound (h : Path F A D w) (hw : 0 ≤ w) (ht : w ≤ T)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ s ∈ Icc 0 w, ∀ t ∈ Icc 0 w,
      |F s t| ≤ C ∧ |A s t| ≤ C ∧ |D s t| ≤ C) (n : ℕ) :
    |approx F A T w n| ≤ 2 * C + 6 * C * T := by
  have hT := hw.trans ht
  by_cases hn : n = 0
  · simp only [approx, hn, Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  have hh : Controls A D w (T / n) (4 * C) := by
    intro a b r ha har hrb hb' _
    have hr : r ∈ Icc 0 w := ⟨ha.trans har, hrb.trans hb'⟩
    have x := hb r hr b ⟨hr.1.trans hrb, hb'⟩
    have y := hb a ⟨ha, har.trans hr.2⟩ r hr
    have z := hb r hr r hr
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
    linarith [x.2.2, y.2.1, z.2.1, z.2.2]
  have hi : |∫ r in (0 : ℝ)..w, D r r + A r r| ≤ 2 * C * w := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * C) ?_).trans_eq ?_
    · intro r hr
      rw [uIoc_of_le hw] at hr
      have k : r ∈ Icc 0 w := ⟨hr.1.le, hr.2⟩
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans ((add_le_add (hb r k r k).2.2 (hb r k r k).2.1).trans_eq
        (two_mul C).symm)
    · rw [sub_zero, abs_of_nonneg hw]
  have e := h.sum_error hw ht (Nat.pos_of_ne_zero hn) hh
  have d : |diagonal F A D w| ≤ C + C + 2 * C * w := by
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hb w ⟨hw, le_rfl⟩ w ⟨hw, le_rfl⟩).1
        (hb 0 ⟨le_rfl, hw⟩ 0 ⟨le_rfl, hw⟩).1)) hi)
  have j := abs_sub_abs_le_abs_sub (approx F A T w n) (diagonal F A D w)
  linarith [le_abs_self (|approx F A T w n| - |diagonal F A D w|),
    mul_le_mul_of_nonneg_left ht hc]

end TimeTest

open TimeTest

/-- For a Kolmogorov diffusion under the standing assumptions let `τ ≤ T` be a stopping
time through which the path stays almost surely in a compact set `K` with coordinates in an
open domain `U`. Assume a time-dependent spatial test is `C²` on `U` at each time in `[0,T]`,
has time derivative `ψ` there at states in `K`, and the test, derivative and generator are
jointly continuous on `[0,T] × K`. The stopped increment minus the time integral of the time
derivative plus generator is integrable and has expectation zero. -/
public theorem stopped_time_test {d : KolmogorovData} {P : Kernel State Trajectory}
    (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {K : Set State} {U : Set Ambient} (hk : IsCompact K) (hu : IsOpen U)
    (hku : coordinates '' K ⊆ U) {x : State} {τ : Trajectory → ℝ≥0} {T : ℝ≥0}
    (hτ : IsStoppingTime trajectoryFiltration fun ω => (τ ω : WithTop ℝ≥0))
    (ht : ∀ ω, τ ω ≤ T) (hx : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ K)
    {φ ψ : ℝ → Ambient → ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), ContDiffOn ℝ 2 (φ s) U)
    (hdt : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), ∀ y ∈ K,
      HasDerivAt (fun r => φ r (coordinates y)) (ψ s (coordinates y)) s)
    (cf : ContinuousOn (fun p : ℝ × State => φ p.1 (coordinates p.2))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ K))
    (cd : ContinuousOn (fun p : ℝ × State => ψ p.1 (coordinates p.2))
      (Icc (0 : ℝ) (T : ℝ) ×ˢ K))
    (ca : ContinuousOn (fun p : ℝ × State => generator d (φ p.1) p.2)
      (Icc (0 : ℝ) (T : ℝ) ×ˢ K)) :
    let R := fun ω => φ (τ ω) (coordinates (ω (τ ω))) - φ 0 (coordinates (ω 0)) -
      ∫ r in (0 : ℝ)..(τ ω : ℝ),
        ψ r (coordinates (ω r.toNNReal)) + generator d (φ r) (ω r.toNNReal)
    Integrable R (P x) ∧ (∫ ω, R ω ∂P x) = 0 := by
  intro R
  have := hp.probability
  let F := fun (ω : Trajectory) (s t : ℝ) => φ s (coordinates (ω t.toNNReal))
  let A := fun (ω : Trajectory) (s t : ℝ) => generator d (φ s) (ω t.toNNReal)
  let D := fun (ω : Trajectory) (s t : ℝ) => ψ s (coordinates (ω t.toNNReal))
  let J := fun n ω => approx (F ω) (A ω) T (τ ω) n
  have hj (n : ℕ) : Integrable (J n) (P x) ∧ (∫ ω, J n ω ∂P x) = 0 := by
    have hs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) (v : ℝ) (hv : 0 ≤ v) :
        let q := fun ω => step (F ω) (A ω) s (min (τ ω : ℝ) v)
        Integrable q (P x) ∧ (∫ ω, q ω ∂P x) = 0 := by
      intro q
      let σ := fun ω => min (τ ω) v.toNNReal
      have hσ : IsStoppingTime trajectoryFiltration fun ω => (σ ω : WithTop ℝ≥0) := by
        simpa [σ] using hτ.min_const v.toNNReal
      have b (ω) : σ ω ≤ τ ω := min_le_left _ _
      have he := stopped_moments hd hp (hk.image closed_coordinates.continuous) hu hku
        (hf s hs) hσ (fun ω => (b ω).trans (ht ω)) (hx.mono fun ω hω t ht' =>
          mem_image_of_mem _ (hω t (ht'.trans (b ω))))
      have eq : q = fun ω => fluctuation d (φ s) (σ ω) ω := by
        funext ω
        have e : min (τ ω : ℝ) v = ↑(σ ω) := by simp [σ, Real.coe_toNNReal _ hv]
        simp only [q, step, F, A, fluctuation, e, Real.toNNReal_coe, Real.toNNReal_zero]
      rw [eq]
      exact ⟨he.1, he.2.1⟩
    let g := grid T n
    let m := fun (k : ℕ) ω => step (F ω) (A ω) (g k) (min (τ ω : ℝ) (g (k + 1))) -
      step (F ω) (A ω) (g k) (min (τ ω : ℝ) (g k))
    have g₀ (k) : 0 ≤ g k := by unfold g grid; positivity
    have h (k) (hk : k ∈ Finset.range n) : Integrable (m k) (P x) ∧ (∫ ω, m k ω ∂P x) = 0 := by
      have hn := Finset.mem_range.mp hk
      have hn' := Nat.zero_lt_of_lt hn
      have hkg : g k ≤ T := by
        change (k : ℝ) * ((T : ℝ) / (n : ℝ)) ≤ _
        rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
        gcongr
      have h₁ := hs (g k) ⟨g₀ k, hkg⟩ _ (g₀ (k + 1))
      have h₂ := hs (g k) ⟨g₀ k, hkg⟩ _ (g₀ k)
      refine ⟨h₁.1.sub h₂.1, ?_⟩
      unfold m
      rw [integral_sub h₁.1 h₂.1, h₁.2, h₂.2, sub_zero]
    change Integrable (fun ω => ∑ k ∈ Finset.range n, m k ω) (P x) ∧
      (∫ ω, ∑ k ∈ Finset.range n, m k ω ∂P x) = 0
    refine ⟨integrable_finsetSum _ (fun k hk => (h k hk).1), ?_⟩
    rw [integral_finsetSum _ (fun k hk => (h k hk).1)]
    exact Finset.sum_eq_zero (fun k hk => (h k hk).2)
  have lift (ω : Trajectory) (hω : ∀ t ≤ τ ω, ω t ∈ K) (r : ℝ)
      (hr : r ∈ Icc (0 : ℝ) (τ ω : ℝ)) : ω r.toNNReal ∈ K := by
    apply hω
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
    exact hr.2
  have hpw : ∀ᵐ ω ∂P x, Path (F ω) (A ω) (D ω) (τ ω) := by
    filter_upwards [hx] with ω hω
    let f := fun p : ℝ × ℝ => (p.1, ω p.2.toNNReal)
    have hcont : Continuous f := continuous_fst.prodMk
      (ω.continuous.comp (continuous_real_toNNReal.comp continuous_snd))
    have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) (NNReal.coe_le_coe.mpr (ht ω))
    have hm : MapsTo f (Icc 0 (τ ω : ℝ) ×ˢ Icc 0 (τ ω : ℝ)) (Icc 0 (T : ℝ) ×ˢ K) :=
      fun _ h => ⟨hsub h.1, lift ω hω _ h.2⟩
    exact ⟨ca.comp hcont.continuousOn hm, cd.comp hcont.continuousOn hm,
      fun r hr t ht' => hdt r (hsub hr) _ (lift ω hω t ht')⟩
  have hl : ∀ᵐ ω ∂P x, Tendsto (fun n => J n ω) atTop (𝓝 (R ω)) := by
    filter_upwards [hpw] with ω hω
    simpa only [TimeTest.diagonal, F, A, D, Real.toNNReal_coe, Real.toNNReal_zero, R, J] using
      hω.limit (τ ω).coe_nonneg (NNReal.coe_le_coe.mpr (ht ω))
  have hb : ∃ B : ℝ, ∀ᵐ ω ∂P x, ∀ n, ‖J n ω‖ ≤ B := by
    have hk' := (isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).prod hk
    obtain ⟨C, hC⟩ := hk'.exists_bound_of_continuousOn (cf.prodMk (ca.prodMk cd))
    refine ⟨2 * max 0 C + 6 * max 0 C * T, ?_⟩
    filter_upwards [hpw, hx] with ω h hω
    intro n
    refine h.bound (τ ω).coe_nonneg (NNReal.coe_le_coe.mpr (ht ω)) (le_max_left _ _) ?_ n
    intro s hs t ht'
    have e := (hC (s, ω t.toNNReal) ⟨⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr (ht ω))⟩,
      lift ω hω _ ht'⟩).trans (le_max_right 0 C)
    simpa only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, F, A, D] using e
  obtain ⟨B, hB⟩ := hb
  have hm n := (hj n).1.aestronglyMeasurable
  have hi := tendsto_integral_of_dominated_convergence (fun _ => B) hm (integrable_const _)
    (fun n => hB.mono fun _ h => h n) hl
  simp only [(fun n => (hj n).2)] at hi
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hl) B ?_,
    tendsto_nhds_unique hi tendsto_const_nhds⟩
  filter_upwards [hB, hl] with ω hω hlim
  exact le_of_tendsto' hlim.norm hω

end WantedExt.Biology.StochasticRockPaperScissorsWanted
