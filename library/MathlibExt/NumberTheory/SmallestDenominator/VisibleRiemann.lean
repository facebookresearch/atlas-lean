/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import MathlibExt.NumberTheory.VisibleLatticeSquare

/-!
# Weighted sums over primitive lattice points in the unit square

Let `f : ℝ × ℝ → ℝ` be bounded and measurable, and continuous at Lebesgue-almost every point
of `[0, 1]²`. As `N → ∞` through the natural numbers, the sum of `f (i/N, j/N)` over coprime
`1 ≤ i, j ≤ N`, divided by `N²`, tends to `6 / π²` times the integral of `f` over the square.
-/

open MeasureTheory Filter Topology
open Finset
open scoped ArithmeticFunction.Moebius

namespace Farey

private abbrev cells (n : ℕ) := Finset.Ioc 0 n

private lemma integrate_cells {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, f ⌈n * x⌉₊ = (∑ i ∈ cells n, f i) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a (i : ℕ) : ℝ := i / n
  have hcell (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ioc (a k) (a (k + 1))) : ⌈n * x⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
    exact ⟨by simpa [a, mul_comm] using (div_lt_iff₀ hn').mp hx.1,
      by simpa [a, mul_comm] using (le_div_iff₀ hn').mp hx.2⟩
  have ham (k : ℕ) : a k ≤ a (k + 1) := div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ)
    hn'.le
  have hsum (k : ℕ) : ∫ x in (a k)..(a (k + 1)), f ⌈n * x⌉₊ = f (k + 1) / n := by
    rw [intervalIntegral.integral_of_le (ham k), setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ => f (k + 1)) (fun x hx => congrArg f (hcell k x hx)), setIntegral_const,
      Real.volume_real_Ioc_of_le (ham k), smul_eq_mul]
    dsimp [a]
    push_cast
    ring
  have hint (k : ℕ) : IntervalIntegrable (fun x : ℝ => f ⌈n * x⌉₊) volume (a k) (a (k + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ham k)]
    exact (integrableOn_congr_fun (g := fun _ => f (k + 1))
      (fun x hx => congrArg f (hcell k x hx)) measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have H := intervalIntegral.sum_integral_adjacent_intervals (n := n) (fun k _ => hint k)
  simp_rw [hsum] at H
  rw [intervalIntegral.integral_of_le (by simp [a, hn'.ne'] : a 0 ≤ a n)] at H
  simp only [a, Nat.cast_zero, zero_div, div_self hn'.ne'] at H
  rw [← H, ← sum_div]
  congr 1
  apply Finset.sum_bij' (fun i _ => i + 1) (fun i _ => i - 1)
  all_goals grind

local notation "μ₁" => (volume.restrict (Set.Ioc (0 : ℝ) 1))

private lemma integrate_grid {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℝ)
    {C : ℝ} (hC : ∀ i j, ‖f i j‖ ≤ C) :
    ∫ z : ℝ × ℝ, f ⌈m * z.1⌉₊ ⌈m * z.2⌉₊ ∂(Measure.prod μ₁ μ₁) =
      (∑ i ∈ cells m, ∑ j ∈ cells m, f i j) / (m : ℝ) ^ 2 := by
  have hmbl : Measurable (fun z : ℝ × ℝ => f ⌈m * z.1⌉₊ ⌈m * z.2⌉₊) :=
    (Measurable.of_discrete (f := Function.uncurry f)).comp
      ((by fun_prop : Measurable (fun z : ℝ × ℝ => ⌈m * z.1⌉₊)).prodMk
        (by fun_prop : Measurable (fun z : ℝ × ℝ => ⌈m * z.2⌉₊)))
  have hi : Integrable (fun z : ℝ × ℝ => f ⌈m * z.1⌉₊ ⌈m * z.2⌉₊) (Measure.prod μ₁ μ₁) :=
    .of_bound hmbl.aestronglyMeasurable C (.of_forall fun z => hC _ _)
  rw [integral_prod _ hi]
  simp_rw [integrate_cells hm]
  rw [integral_div, integrate_cells hm (fun i => ∑ j ∈ cells m, f i j)]
  ring

private lemma scaled_index_limit (d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => (d : ℝ) * ⌈((N / d : ℕ) : ℝ) * x⌉₊ / N) atTop (𝓝 x) := by
  have hdiv := (tendsto_nat_floor_mul_div_atTop (a := (d : ℝ)⁻¹) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (𝓝 (d : ℝ)⁻¹) := by
    simpa only [Function.comp_def, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv, Nat.floor_div_eq_div]
      using hdiv
  have hmain := (hlim.const_mul (d : ℝ)).mul_const x
  have h' : Tendsto (fun N : ℕ => (d : ℝ) * (((N / d : ℕ) : ℝ) * x) / N) atTop (𝓝 x) := by
    convert hmain using 1
    · ext N; ring
    · simp [Nat.ne_of_gt hd]
  have herr : Tendsto (fun N : ℕ => (d : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h' (by simpa using h'.add herr)
  · exact .of_forall fun N => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [← add_div, div_le_div_iff_of_pos_right hN']
    nlinarith [mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity :
      0 ≤ ((N / d : ℕ) : ℝ) * x)).le (Nat.cast_nonneg (α := ℝ) d)]

private noncomputable def subgrid (f : ℝ × ℝ → ℝ) (N d : ℕ) :=
  (∑ i ∈ cells (N / d), ∑ j ∈ cells (N / d), f (d * i / N, d * j / N)) / (N : ℝ) ^ 2

private lemma subgrid_limit {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (hc : ∀ᵐ z ∂(Measure.prod μ₁ μ₁), ContinuousAt f z) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => subgrid f N d) atTop
      (𝓝 ((∫ z, f z ∂(Measure.prod μ₁ μ₁)) / (d : ℝ) ^ 2)) := by
  let pt (N : ℕ) (x : ℝ) := (d : ℝ) * ⌈((N / d : ℕ) : ℝ) * x⌉₊ / N
  let G (N : ℕ) (z : ℝ × ℝ) := f (pt N z.1, pt N z.2)
  have hlim : Tendsto (fun N => ∫ z, G N z ∂(Measure.prod μ₁ μ₁)) atTop
      (𝓝 (∫ z, f z ∂(Measure.prod μ₁ μ₁))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro N
      exact (hf.comp (show Measurable (fun z : ℝ × ℝ => (pt N z.1, pt N z.2)) by
        dsimp [pt]; fun_prop)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun N => .of_forall fun z => hC _
    · have hmem : ∀ᵐ z ∂(Measure.prod μ₁ μ₁),
          z ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hmem, hc] with z hz hcont
      exact hcont.tendsto.comp ((scaled_index_limit d hd hz.1.1.le).prodMk_nhds
        (scaled_index_limit d hd hz.2.1.le))
  have hdiv := (tendsto_nat_floor_mul_div_atTop (a := (d : ℝ)⁻¹) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrat : Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (𝓝 (d : ℝ)⁻¹) := by
    simpa only [Function.comp_def, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv, Nat.floor_div_eq_div]
      using hdiv
  have Hlim := hlim.mul (hrat.pow 2)
  rw [inv_pow, ← div_eq_mul_inv] at Hlim
  apply Hlim.congr'
  filter_upwards [eventually_ge_atTop d] with N hN
  have hm : 0 < N / d := Nat.div_pos hN hd
  have H := integrate_grid hm (fun i j => f ((d : ℝ) * i / N, d * j / N)) (fun i j => hC _)
  change (∫ z, G N z ∂(Measure.prod μ₁ μ₁)) = _ at H
  change (∫ z, G N z ∂(Measure.prod μ₁ μ₁)) * (((N / d : ℕ) : ℝ) / N) ^ 2 = subgrid f N d
  rw [H, subgrid]
  field_simp [Nat.ne_of_gt hm, Nat.ne_of_gt (hd.trans_le hN)]

private lemma subgrid_bound {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (N d : ℕ) :
    ‖subgrid f N d‖ ≤ C / (d : ℝ) ^ 2 := by
  have h₀ := (norm_nonneg _).trans (hC (0, 0))
  by_cases hd : d = 0
  · simp [subgrid, hd, cells]
  by_cases hN : N = 0
  · simpa [subgrid, hN] using div_nonneg h₀ (sq_nonneg (d : ℝ))
  have hp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hq : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have H : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have H' := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) * d) H
  unfold subgrid
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
  apply le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _))
  calc
    _ ≤ (∑ _i ∈ cells (N / d), ∑ _j ∈ cells (N / d), C) / (N : ℝ) ^ 2 := by
      gcongr with i hi
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hC _)
    _ ≤ _ := by
      simp only [cells, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      rw [div_le_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos hp)]
      nlinarith only [mul_le_mul_of_nonneg_left H' h₀]

private lemma sum_on_multiples (N d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    ∑ i ∈ (cells N).filter (d ∣ ·), F i = ∑ i ∈ cells (N / d), F (d * i) := by
  apply sum_bij' (fun i _ => i / d) (fun i _ => d * i)
  · intro i hi
    obtain ⟨hI, hv⟩ := mem_filter.mp hi
    obtain ⟨hi', hiN⟩ := mem_Ioc.mp hI
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi' hv) hd, Nat.div_le_div_right hiN⟩
  · intro i hi
    obtain ⟨hi', hiN⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hi', by
      simpa only [Nat.mul_comm d i] using (Nat.le_div_iff_mul_le hd).mp hiN⟩, dvd_mul_right _ _⟩
  · intro i hi
    exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro i _
    exact Nat.mul_div_cancel_left i hd
  · intro i hi
    rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]

private lemma mobius_indicator {i j N : ℕ} (hi : i ∈ cells N) :
    (if i.Coprime j then (1 : ℝ) else 0) =
      ∑ d ∈ cells N, if d ∣ i ∧ d ∣ j then (μ d : ℝ) else 0 := by
  have hp := Nat.gcd_pos_of_pos_left j (mem_Ioc.mp hi).1
  have he : (cells N).filter (fun d => d ∣ i ∧ d ∣ j) = (i.gcd j).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2, hp.ne'⟩
    · exact fun h => ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 (mem_Ioc.mp hi).1,
        (Nat.le_of_dvd (mem_Ioc.mp hi).1 h.1.1).trans (mem_Ioc.mp hi).2⟩, h.1⟩
  rw [← sum_filter, he]
  have H := congrArg (fun f : ArithmeticFunction ℝ => f (i.gcd j))
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, Nat.Coprime] using H.symm

/-- The normalized square-grid sum restricted to coprime coordinates. -/
@[expose] public noncomputable def visibleGridSum (f : ℝ × ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ioc 0 N, ∑ j ∈ Finset.Ioc 0 N,
    if i.Coprime j then f ((i : ℝ) / N, (j : ℝ) / N) else 0) / (N : ℝ) ^ 2

private lemma grid_decompose (f : ℝ × ℝ → ℝ) (N : ℕ) :
    visibleGridSum f N = ∑ d ∈ cells N, (μ d : ℝ) * subgrid f N d := by
  let W (i j : ℕ) := f ((i : ℝ) / N, (j : ℝ) / N)
  let V (d i j : ℕ) := if d ∣ i ∧ d ∣ j then (μ d : ℝ) * W i j else 0
  have hterm {i j : ℕ} (hi : i ∈ cells N) :
      (if i.Coprime j then W i j else 0) = ∑ d ∈ cells N, V d i j := by
    have H := congrArg (· * W i j) (mobius_indicator (j := j) hi)
    simpa [sum_mul, ite_mul, V] using H
  have hmulti {d : ℕ} (hd : d ∈ cells N) :
      ∑ i ∈ cells N, ∑ j ∈ cells N, V d i j =
        (μ d : ℝ) * ∑ i ∈ cells (N / d), ∑ j ∈ cells (N / d), W (d * i) (d * j) := by
    rw [mul_sum]
    simp_rw [mul_sum]
    have h := (mem_Ioc.mp hd).1
    rw [← sum_on_multiples N d h (fun i => ∑ j ∈ cells (N / d), (μ d : ℝ) * W i (d * j))]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [← sum_on_multiples N d h (fun j => (μ d : ℝ) * W i j)]
    by_cases hdi : d ∣ i <;> simp [V, hdi, sum_filter]
  have he : (∑ i ∈ cells N, ∑ j ∈ cells N, if i.Coprime j then W i j else 0) =
      ∑ d ∈ cells N, (μ d : ℝ) * ∑ i ∈ cells (N / d), ∑ j ∈ cells (N / d), W (d * i) (d * j) := by
    calc
      _ = ∑ i ∈ cells N, ∑ j ∈ cells N, ∑ d ∈ cells N, V d i j :=
        sum_congr rfl fun i hi => sum_congr rfl fun _ _ => hterm hi
      _ = ∑ i ∈ cells N, ∑ d ∈ cells N, ∑ j ∈ cells N, V d i j := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ d ∈ cells N, ∑ i ∈ cells N, ∑ j ∈ cells N, V d i j := sum_comm
      _ = _ := sum_congr rfl fun _ hd => hmulti hd
  unfold visibleGridSum
  rw [he, sum_div]
  apply sum_congr rfl
  intro d _
  simp only [W, subgrid, Nat.cast_mul, mul_div_assoc]

private lemma grid_limit_series {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) (hc : ∀ᵐ z ∂(Measure.prod μ₁ μ₁), ContinuousAt f z) :
    Tendsto (visibleGridSum f) atTop (𝓝 ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2) *
      ∫ z, f z ∂(Measure.prod μ₁ μ₁))) := by
  let I := ∫ z, f z ∂(Measure.prod μ₁ μ₁)
  have hlim (d : ℕ) : Tendsto (fun N => (μ d : ℝ) * subgrid f N d) atTop
      (𝓝 (((μ d : ℝ) / (d : ℝ) ^ 2) * I)) := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp [subgrid, cells]
    · convert (subgrid_limit hf hC hc hd).const_mul (μ d : ℝ) using 1
      congr 1
      ring
  have hs : Summable (fun d : ℕ => C / (d : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv, one_mul] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  have hb : ∀ᶠ N : ℕ in atTop, ∀ d, ‖(μ d : ℝ) * subgrid f N d‖ ≤ C / (d : ℝ) ^ 2 := by
    apply Filter.Eventually.of_forall
    intro N d
    rw [norm_mul]
    have hμ : ‖(μ d : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans (subgrid_bound hC N d)
  have H := tendsto_tsum_of_dominated_convergence hs hlim hb
  rw [tsum_mul_right] at H
  apply H.congr
  intro N
  rw [grid_decompose, tsum_eq_sum (s := cells N)]
  intro d hd
  by_cases hd₀ : d = 0
  · simp [hd₀, subgrid, cells]
  · have hlt : N < d := by simpa [cells, Nat.pos_of_ne_zero hd₀] using hd
    simp [subgrid, Nat.div_eq_of_lt hlt, cells]

private lemma visibleGridSum_one (N : ℕ) : visibleGridSum (fun _ => 1) N =
    (MathlibExt.NumberTheory.visibleSquareCount N : ℝ) / (N : ℝ) ^ 2 := by
  unfold visibleGridSum MathlibExt.NumberTheory.visibleSquareCount
  rw [← sum_boole, sum_product]

/-- For a bounded measurable function continuous almost everywhere on the square, coprime
grid points yield `6 / π²` times the ordinary area integral after normalization by `N²`. -/
public theorem tendsto_visibleGridSum {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C) (hc : ∀ᵐ z ∂(Measure.prod μ₁ μ₁), ContinuousAt f z) :
    Tendsto (visibleGridSum f) atTop (𝓝 (6 / Real.pi ^ 2 * ∫ z, f z ∂(Measure.prod μ₁ μ₁))) := by
  have H := grid_limit_series (f := fun _ => 1) measurable_const (C := 1)
    (fun _ => by norm_num) (.of_forall fun _ => continuousAt_const)
  have hI : (∫ _ : ℝ × ℝ, (1 : ℝ) ∂(Measure.prod μ₁ μ₁)) = 1 := by
    rw [Measure.prod_restrict]
    simp [integral_const, measureReal_def, Measure.prod_prod, Real.volume_Ioc]
  rw [hI, mul_one] at H
  have H' := MathlibExt.NumberTheory.tendsto_visibleSquareCount.congr
    (fun N => (visibleGridSum_one N).symm)
  rw [← tendsto_nhds_unique H H']
  exact grid_limit_series hf hC hc

end Farey
