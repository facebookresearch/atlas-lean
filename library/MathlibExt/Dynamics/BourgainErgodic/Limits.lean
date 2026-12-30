/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Blocks
public import MathlibExt.Dynamics.BourgainErgodic.Periods
import MathlibExt.Dynamics.Ergodic.KingmanSigned.BirkhoffPointwise

/-! # From comparison at geometric scales to pointwise convergence -/

@[expose] public noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace PolynomialAverages

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {p : ℝ≥0∞} {f : X → ℝ}

private theorem fixed_period (a : Poly) (m q : ℕ) (hq : 0 < q)
    (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, Tendsto (fun i => orbit (comparison a q (scale m i)) T f x)
      atTop (𝓝 c) := by
  let g := orbit (residue a q) T f
  have hg := orbit_integrable hT hf (residue a q)
  filter_upwards [StatMech.BirkhoffAE.tendsto_birkhoffAverage_ae (hT.iterate q) hg] with x hx
  let c := StatMech.BirkhoffAE.birkhoffLimit (T^[q]) g x
  let y (j : ℕ) := g ((T^[q])^[j] x)
  change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, y j) atTop (𝓝 c) at hx
  refine ⟨c, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hx (ε/2) (by positivity))
  let C := ∑ j ∈ range N, |y j - c|
  have hC : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  let u (j : ℕ) := ε / 2 + if j = 0 then C else 0
  have hu (n : ℕ) : |∑ j ∈ range n, (y j - c)| ≤ ∑ j ∈ range n, u j := by
    by_cases hn : n = 0
    · simp [hn]
    have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [u, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq',
      mem_range, ite_eq_left (Nat.pos_of_ne_zero hn)]
    by_cases hn' : n < N
    · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
        (range_mono hn'.le) (fun j _ _ => abs_nonneg (y j - c))).trans
          (le_add_of_nonneg_left (by positivity)))
    have hm := hN n (le_of_not_gt hn')
    rw [Real.dist_eq] at hm
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      show ∑ j ∈ range n, y j - (n : ℝ) * c =
        n * ((n : ℝ)⁻¹ * ∑ j ∈ range n, y j - c) by field_simp,
      abs_mul, abs_of_pos hpos]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hm.le hpos.le) hC
  have hscale : Tendsto (scale m) atTop atTop := by
    have hr : 1 < (2 : ℝ) ^ (1 / (m + 1 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by positivity)
    refine (tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hr)).congr'
      (.of_forall fun i => ?_)
    simp only [Function.comp_apply, scale, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    ring
  have ha : Tendsto (fun i => (a.height (scale m i) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _
      (Int.natAbs_pos.mpr a.leading_pos.ne')) ((tendsto_pow_atTop a.deg.ne').comp hscale)
  have hd : 0 < (a.P.natDegree : ℝ)⁻¹ := by have := a.deg; positivity
  have hlim : Tendsto (fun i => ((q : ℝ) / a.height (scale m i)) ^ (a.P.natDegree : ℝ)⁻¹ * C)
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using (((tendsto_const_nhds (x := (q : ℝ))).div_atTop ha
      ).rpow_const (.inr hd.le)).mul_const C
  filter_upwards [hscale.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with i hi hi'
  let n := scale m i
  have hn : 0 < a.height n := height_pos a hi
  let w := weight a n q
  have hsum : (∑ j ∈ range (a.height n), w j) = 1 := weight_total a hi hq
  have hw := weight_anti a n q
  have hsmall : w 0 * C < ε / 2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hC) hi'
    simp [w, n, weight_apply, mass, Real.zero_rpow hd.ne']
  rw [Real.dist_eq, comparison, orbit_combine, orbit_dilation, orbit_weight]
  change |∑ j ∈ range (a.height n), w j * y j - c| < ε
  have hh := weighted_mono w (fun j => y j - c) u hw.2 hw.1 hu (a.height n)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul, u, mul_add, sum_add_distrib,
    mul_ite, mul_zero, sum_ite_eq', mem_range, ite_eq_left hn] at hh
  exact lt_of_le_of_lt hh (by linarith)

private theorem triangular {d : ℕ} (hd : 0 < d) (v : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ j, ∃ c, Tendsto (w j) atTop (𝓝 c))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ i ∈ block d (2 ^ j), |v i - w j i| < ε)
    (hu : ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ j : ℕ in atTop,
      ∀ i ≥ (2 ^ j) ^ d, |w (j + 1) i - w j i| ≤ u j) :
    ∃ c, Tendsto v atTop (𝓝 c) := by
  obtain ⟨u, hu, hu'⟩ := hu
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have he : 0 < ε / 5 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.hasSum.tendsto_sum_nat.cauchySeq (ε / 5) he
  obtain ⟨J, hJ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and ((h _ he).and hu'))
  have hJ := (hJ₀ J le_rfl).1
  have hclose : ∀ᶠ i : ℕ in atTop, |v i - w J i| < 2 * (ε / 5) := by
    let B := 2 ^ d
    have hb : 1 < B := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hd.ne'
    filter_upwards [eventually_ge_atTop (B ^ J), eventually_gt_atTop 0] with i hi hi₀
    let j := Nat.log B i
    have hjJ : J ≤ j := (Nat.le_log_iff_pow_le hb hi₀.ne').mpr hi
    have hi' : i ∈ block d (2 ^ j) := by
      rw [block, mem_Ico, ← pow_succ', ← pow_mul, mul_comm j, pow_mul,
        ← pow_mul 2 (j + 1) d, mul_comm (j + 1), pow_mul]
      exact ⟨Nat.pow_log_le_self B hi₀.ne', Nat.lt_pow_succ_log_self hb i⟩
    have hv := (hJ₀ j hjJ).2.1 i hi'
    have hsum : |w j i - w J i| < ε / 5 := by
      rw [← sum_Ico_sub (fun l => w l i) hjJ]
      refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := u) ?_)) ?_
      · intro l hl
        obtain ⟨hl₁, hl₂⟩ := mem_Ico.mp hl
        have hw' := (hJ₀ l (by omega)).2.2
        exact hw' i ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hl₂.le) _).trans
          (mem_Ico.mp hi').1)
      · rw [sum_Ico_eq_sub u hjJ]
        have hc := hN j (hJ.trans hjJ) J hJ
        rw [Real.dist_eq] at hc
        exact lt_of_le_of_lt (le_abs_self _) hc
    exact lt_of_le_of_lt (abs_sub_le _ (w j i) _) (by linarith)
  obtain ⟨c, hc⟩ := hw J
  obtain ⟨I, hI⟩ := eventually_atTop.mp (hclose.and (Metric.tendsto_nhds.mp hc (ε / 10)
    (by positivity)))
  have hi (i : ℕ) (hi : I ≤ i) : dist (v i) c < ε / 2 := by
    obtain ⟨h₁, h₂⟩ := hI i hi
    rw [← Real.dist_eq] at h₁
    exact lt_of_le_of_lt (dist_triangle _ (w J i) _) (by linarith)
  refine ⟨I, fun i hi' j hj' => ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ c) (by linarith [hi i hi', hi j hj'])

theorem geometric_limit_ae (a : Poly) (m : ℕ) (hT : MeasurePreserving T μ μ)
    (hp : 1 < p) (hpt : p ≠ ∞) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, Tendsto (fun i => orbit (avg a.seq (scale m i)) T f x)
      atTop (𝓝 c) := by
  obtain ⟨e, he, hd⟩ := complete_small a
  obtain ⟨A, heA, hblock⟩ := block_error_ae a m e he hd hT hp hpt hf
  have fixed : ∀ᵐ x ∂μ, ∀ j : ℕ, ∃ c : ℝ,
      Tendsto (fun i => orbit (comparison a (period e A (2 ^ j)) (scale m i)) T f x)
        atTop (𝓝 c) := by
    apply ae_all_iff.mpr
    intro j
    exact fixed_period a m _ (period_pos _ _ _) hT (hf.integrable hp.le)
  filter_upwards [fixed, hblock, period_tail_ae a m e A heA hd hT hp hpt hf] with x hx hx' hu
  exact triangular (d := e + 2) (by omega) _
    (fun j i => orbit (comparison a (period e A (2 ^ j)) (scale m i)) T f x) hx hx' hu

theorem squeeze_averages (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (h : ∀ m, ∃ c : ℝ, Tendsto (fun i => (scale m i : ℝ)⁻¹ *
      ∑ j ∈ range (scale m i), g j) atTop (𝓝 c)) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (n + 1), g j)
      atTop (𝓝 c) := by
  let S (n : ℕ) := ∑ j ∈ range n, g j
  have hS : Monotone S := fun i j hij =>
    sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => hg k)
  have hS₀ (n : ℕ) : 0 ≤ S n := sum_nonneg fun j _ => hg j
  let ρ := ratio
  have hr := ratio_gt
  have hr' : Tendsto ρ atTop (𝓝 1) := by
    change Tendsto (fun m => ratio m) atTop (𝓝 1)
    simpa [ratio] using (tendsto_const_nhds (x := (2 : ℝ))).rpow
      tendsto_one_div_add_atTop_nhds_zero_nat (.inl (by norm_num))
  choose c hc using h
  have hcommon (m : ℕ) : c m = c 0 := by
    have hsub : Tendsto (fun i : ℕ => i * (m + 1)) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i m.succ_pos) tendsto_id
    have hscale (i : ℕ) : scale m (i * (m + 1)) = scale 0 i := by
      unfold scale
      push_cast
      rw [mul_div_cancel_right₀ _ (by positivity : (m + 1 : ℝ) ≠ 0)]
      simp
    refine tendsto_nhds_unique ?_ (hc 0)
    simpa only [Function.comp_def, hscale] using (hc m).comp hsub
  have hscale (m i : ℕ) : scale m i = ⌊ρ m ^ i⌋₊ := scale_eq m i
  have hnorm (m : ℕ) : Tendsto (fun i : ℕ => S (scale m i) / ρ m ^ i) atTop (𝓝 (c 0)) := by
    have hp : 0 < ρ m := one_pos.trans (hr m)
    have hq : Tendsto (fun i : ℕ => (scale m i : ℝ) / ρ m ^ i) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (hr m))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun i : ℕ => 1 - 1 / ρ m ^ i) atTop (𝓝 (1 : ℝ)) by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh)
        tendsto_const_nhds (.of_forall fun i => ?_) (.of_forall fun i => ?_)
      · rw [hscale, sub_div' (by positivity), div_le_div_iff_of_pos_right (by positivity)]
        linarith [Nat.lt_floor_add_one (ρ m ^ i)]
      · rw [hscale, div_le_iff₀ (by positivity), one_mul]
        exact Nat.floor_le (by positivity)
    have hm := hc m
    rw [hcommon m] at hm
    apply (show Tendsto _ atTop (𝓝 (c 0)) by simpa only [mul_one] using hm.mul hq).congr'
    filter_upwards with i
    have hs : 0 < (scale m i : ℝ) := by exact_mod_cast scale_pos m i
    change (scale m i : ℝ)⁻¹ * S (scale m i) * _ = _
    field_simp
  have hb (m : ℕ) {a b : ℝ} (ha : a < c 0 / ρ m) (hb : c 0 * ρ m < b) :
      ∀ᶠ n : ℕ in atTop, a < ((n + 1 : ℕ) : ℝ)⁻¹ * S (n + 1) ∧
        ((n + 1 : ℕ) : ℝ)⁻¹ * S (n + 1) < b := by
    have hp : 0 < ρ m := one_pos.trans (hr m)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((((hnorm m).div_const (ρ m)).eventually
      (lt_mem_nhds ha)).and ((((tendsto_add_atTop_iff_nat 1).mpr (hnorm m)).mul_const
        (ρ m)).eventually (gt_mem_nhds hb)))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (ρ m ^ N))]
      with n hn
    have hn' : ρ m ^ N ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((one_le_pow₀ (hr m).le).trans hn') (hr m)
    have hNi : N ≤ i := by
      by_contra! hiN
      exact hi'.not_ge ((pow_le_pow_right₀ (hr m).le hiN).trans hn')
    obtain ⟨hlo, hhi⟩ := hN i hNi
    rw [inv_mul_eq_div]
    constructor
    · refine lt_of_lt_of_le hlo ?_
      rw [div_div, ← pow_succ]
      apply div_le_div₀ (hS₀ _) _ (by positivity) hi'.le
      apply hS
      rw [hscale]
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ ρ m ^ i)).trans hi
    · refine lt_of_le_of_lt ?_ hhi
      rw [pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hp.ne']
      apply div_le_div₀ (hS₀ _) _ (by positivity) hi
      apply hS
      rw [hscale]
      exact Nat.le_floor hi'.le
  refine ⟨c 0, tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩⟩
  · have hh : Tendsto (fun m => c 0 / ρ m) atTop (𝓝 (c 0)) := by
      simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hr' one_ne_zero (a := c 0)
    obtain ⟨m, hm⟩ := (hh.eventually (lt_mem_nhds ha)).exists
    exact (hb m hm (lt_add_one _)).mono fun _ h => h.1
  · have hh : Tendsto (fun m => c 0 * ρ m) atTop (𝓝 (c 0)) := by
      simpa using hr'.const_mul (c 0)
    obtain ⟨m, hm⟩ := (hh.eventually (gt_mem_nhds hb')).exists
    exact (hb m (sub_one_lt _) hm).mono fun _ h => h.2

end PolynomialAverages
