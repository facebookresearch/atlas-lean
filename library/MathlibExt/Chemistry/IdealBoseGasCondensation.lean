/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RiemannThetaBound
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Condensation of the ideal Bose gas

Write the particle number as a power series in the fugacity. Its coefficients are
three-dimensional lattice heat sums, which factor into cubes of a Jacobi theta function.
After separating the zero mode, the rescaled coefficient is bounded on the entire positive
axis: the theta transformation controls small arguments and exponential decay controls large
ones. This supplies a single summable majorant even as the fugacity tends to one.
-/

open Filter Topology Set
open scoped BigOperators

namespace WantedExt.Chemistry

private noncomputable def weight (j : ℕ) : ℝ := 1 / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)

private lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

private lemma weight_summable : Summable weight := by
  change Summable (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  simpa only [one_div] using (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))

private noncomputable def bose (z : ℝ) : ℝ := ∑' j : ℕ, z ^ (j + 1) * weight j

private lemma bose_summable {z : ℝ} (hz : z ∈ Icc 0 1) :
    Summable fun j : ℕ => z ^ (j + 1) * weight j := by
  refine weight_summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg hz.1 _) (weight_pos j).le)
    fun j => ?_
  exact mul_le_of_le_one_left (weight_pos j).le (pow_le_one₀ hz.1 hz.2)

private lemma bose_cont : ContinuousOn bose (Icc 0 1) := by
  refine continuousOn_tsum (u := weight) (fun j => by fun_prop) weight_summable fun j z hz => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (weight_pos j).le)]
  exact mul_le_of_le_one_left (weight_pos j).le (pow_le_one₀ hz.1 hz.2)

private lemma bose_mono : StrictMonoOn bose (Icc 0 1) := by
  intro x hx y hy hxy
  refine Summable.tsum_lt_tsum_of_nonneg (fun j => mul_nonneg (pow_nonneg hx.1 _) (weight_pos j).le)
    (fun j => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le _) (weight_pos j).le)
    (i := 0) ?_ (bose_summable hy)
  simpa only [zero_add, pow_one] using mul_lt_mul_of_pos_right hxy (weight_pos 0)

private lemma bose_zero : bose 0 = 0 := by simp [bose]

private lemma bose_one : bose 1 = (riemannZeta (3 / 2 : ℂ)).re := by
  have h : (bose 1 : ℂ) = riemannZeta (3 / 2 : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), bose, Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    simp only [weight, one_pow, one_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ))]
    push_cast
    rfl
  exact congrArg Complex.re h

private abbrev Mode := Fin 3 → ℤ

private noncomputable def radiusSq (q : Mode) : ℝ := ∑ i, (q i : ℝ) ^ 2

private noncomputable def heat (t : ℝ) (q : Mode) : ℝ := Real.exp (-Real.pi * t * radiusSq q)

private lemma heat_summable {t : ℝ} (ht : 0 < t) : Summable (heat t) := by
  change Summable (fun q : Mode => Real.exp (-Real.pi * t * ∑ i, (q i : ℝ) ^ 2))
  simpa only [Pi.zero_apply, add_zero, ← Finset.mul_sum, neg_mul] using
    Javanpeykar.summable_exp_neg_sum_mul_add_sq (g := 3) (a := fun _ => Real.pi * t)
      (fun _ => mul_pos Real.pi_pos ht) 0

private lemma heat_sum (t : ℝ) :
    ∑' q, heat t q = (∑' k : ℤ, Real.exp (-Real.pi * t * (k : ℝ) ^ 2)) ^ 3 := by
  simpa only [heat, radiusSq, Pi.zero_apply, add_zero, ← Finset.mul_sum, neg_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Javanpeykar.tsum_exp_neg_sum_mul_add_sq (fun _ : Fin 3 => Real.pi * t) 0

private lemma heat_pos (t : ℝ) (q : Mode) : 0 < heat t q := Real.exp_pos _

private lemma radius_nonneg (q : Mode) : 0 ≤ radiusSq q := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma heat_le_one {t : ℝ} (ht : 0 ≤ t) (q : Mode) : heat t q ≤ 1 :=
  Real.exp_le_one_iff.2 (by
    have := mul_nonneg (mul_nonneg Real.pi_pos.le ht) (radius_nonneg q)
    linarith)

private lemma heat_zero (t : ℝ) : heat t 0 = 1 := by simp [heat, radiusSq]

private noncomputable def mass (t : ℝ) := ∑' q, heat t q

private lemma mass_ge_one {t : ℝ} (ht : 0 < t) : 1 ≤ mass t := by
  simpa only [mass, heat_zero] using
    (heat_summable ht).le_tsum (0 : Mode) (fun q _ => (heat_pos _ q).le)

private lemma mass_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : mass t ≤ mass s := by
  refine (heat_summable (hs.trans_le hst)).tsum_le_tsum (fun q => Real.exp_le_exp.2 ?_)
    (heat_summable hs)
  have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hst)) (radius_nonneg q)
  linarith

private abbrev scale (j : ℕ) (t : ℝ) : ℝ := ((j + 1 : ℕ) : ℝ) * t

private lemma le_scale (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : t ≤ scale j t := by
  dsimp [scale]; push_cast; nlinarith [(j.cast_nonneg : 0 ≤ (j : ℝ))]

private noncomputable def number (t z : ℝ) := ∑' j : ℕ, z ^ (j + 1) * mass (scale j t)

private noncomputable def countMode (t z : ℝ) (q : Mode) := z * heat t q / (1 - z * heat t q)

private lemma number_dom {t z r : ℝ} (ht : 0 < t) (hz : 0 ≤ z) (hzr : z ≤ r) (j : ℕ) :
    ‖z ^ (j + 1) * mass (scale j t)‖ ≤ r ^ (j + 1) * mass t := by
  have h := mass_ge_one (ht.trans_le (le_scale j ht.le))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz _) (by linarith))]
  exact mul_le_mul (pow_le_pow_left₀ hz hzr _) (mass_anti ht (le_scale j ht.le))
    (by linarith) (pow_nonneg (hz.trans hzr) _)

private lemma geom_summable {z : ℝ} (hz : z ∈ Ico 0 1) (c : ℝ) :
    Summable fun j : ℕ => z ^ (j + 1) * c :=
  ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hz.1 hz.2)).mul_right c

private lemma number_summable {t z : ℝ} (ht : 0 < t) (hz : z ∈ Ico 0 1) :
    Summable fun j : ℕ => z ^ (j + 1) * mass (scale j t) :=
  Summable.of_norm_bounded (f := fun j : ℕ => z ^ (j + 1) * mass (scale j t))
    (geom_summable hz (mass t)) (number_dom ht hz.1 le_rfl)

private lemma mode_expansion {t z : ℝ} (ht : 0 < t) (hz : z ∈ Ico 0 1) (q : Mode) :
    ∑' j : ℕ, z ^ (j + 1) * heat (scale j t) q = countMode t z q := by
  let r := z * heat t q
  have hr : 0 ≤ r := mul_nonneg hz.1 (heat_pos _ _).le
  have hr' : r < 1 := (mul_le_of_le_one_right hz.1 (heat_le_one ht.le q)).trans_lt hz.2
  have hpow (j : ℕ) : z ^ (j + 1) * heat (scale j t) q = r ^ j * r := by
    rw [← pow_succ, mul_pow]
    congr 1
    rw [heat, heat, ← Real.exp_nat_mul]
    congr 1
    dsimp [scale]; ring
  rw [tsum_congr hpow, tsum_mul_right, tsum_geometric_of_lt_one hr hr']
  change (1 - r)⁻¹ * r = r / (1 - r)
  ring

private lemma count_sum {t z : ℝ} (ht : 0 < t) (hz : z ∈ Ico 0 1) :
    Summable (countMode t z) ∧ ∑' q, countMode t z q = number t z := by
  let f (j : ℕ) (q : Mode) := z ^ (j + 1) * heat (scale j t) q
  have hrow (j : ℕ) : ∑' q, f j q = z ^ (j + 1) * mass (scale j t) := tsum_mul_left
  have hcol (q : Mode) : ∑' j, f j q = countMode t z q := mode_expansion ht hz q
  have hnn (p : ℕ × Mode) : 0 ≤ f p.1 p.2 := mul_nonneg (pow_nonneg hz.1 _) (heat_pos _ _).le
  have hf : Summable (fun p : ℕ × Mode => f p.1 p.2) :=
    (summable_prod_of_nonneg hnn).2
      ⟨fun j => (heat_summable (ht.trans_le (le_scale j ht.le))).mul_left (z ^ (j + 1)),
       (number_summable ht hz).congr fun j => (hrow j).symm⟩
  have hf' : Summable fun p : Mode × ℕ => f p.2 p.1 := (Equiv.prodComm Mode ℕ).summable_iff.2 hf
  refine ⟨((summable_prod_of_nonneg (fun p : Mode × ℕ => hnn (p.2, p.1))).1 hf').2.congr hcol, ?_⟩
  calc ∑' q, countMode t z q = ∑' q, ∑' j, f j q := tsum_congr fun q => (hcol q).symm
    _ = ∑' j, ∑' q, f j q := hf.tsum_comm
    _ = number t z := tsum_congr hrow

private lemma number_mono {t : ℝ} (ht : 0 < t) : StrictMonoOn (number t) (Ico 0 1) := by
  intro x hx y hy hxy
  have hm (j : ℕ) : 0 < mass (scale j t) := zero_lt_one.trans_le
    (mass_ge_one (ht.trans_le (le_scale j ht.le)))
  refine Summable.tsum_lt_tsum_of_nonneg (fun j => mul_nonneg (pow_nonneg hx.1 _) (hm j).le)
    (fun j => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le _) (hm j).le)
    (i := 0) ?_ (number_summable ht hy)
  simpa using mul_lt_mul_of_pos_right hxy (hm 0)

private lemma number_cont {t r : ℝ} (ht : 0 < t) (hr : r ∈ Ico 0 1) :
    ContinuousOn (number t) (Icc 0 r) :=
  continuousOn_tsum (fun j => by fun_prop) (geom_summable hr (mass t))
    (fun j _ hz => number_dom ht hz.1 hz.2 j)

private lemma number_zero (t : ℝ) : number t 0 = 0 := by simp [number]

private lemma ground_le_number {t z : ℝ} (ht : 0 < t) (hz : z ∈ Ico 0 1) :
    z / (1 - z) ≤ number t z := by
  obtain ⟨hs, he⟩ := count_sum ht hz
  rw [← he]
  have hnn (q : Mode) : 0 ≤ countMode t z q :=
    div_nonneg (mul_nonneg hz.1 (heat_pos _ _).le)
      (sub_nonneg.2 ((mul_le_of_le_one_right hz.1 (heat_le_one ht.le q)).trans hz.2.le))
  simpa only [countMode, heat_zero, mul_one] using hs.le_tsum (0 : Mode) (fun q _ => hnn q)

private noncomputable def fug (b μ : ℝ) : ℝ := Real.exp (b * μ)

private lemma fug_pos (b μ : ℝ) : 0 < fug b μ := Real.exp_pos _

private lemma fug_mono {b : ℝ} (hb : 0 < b) : StrictMono (fug b) :=
  fun _ _ h => Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left h hb)

private lemma fug_mem {b μ : ℝ} (hb : 0 < b) (hμ : μ < 0) : fug b μ ∈ Ico 0 1 :=
  ⟨(fug_pos ..).le, Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg hb hμ)⟩

private lemma fug_cont (b : ℝ) : Continuous (fug b) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma finite_box {b t A : ℝ} (hb : 0 < b) (ht : 0 < t) (hA : 0 < A) :
    let F := fun μ => number t (fug b μ)
    StrictMonoOn F (Iio 0) ∧ ContinuousOn F (Iio 0) ∧ Tendsto F atBot (𝓝 0) ∧
      Tendsto F (𝓝[<] 0) atTop ∧ ∃! μ : ℝ, μ < 0 ∧ F μ = A := by
  intro F
  have hmon : StrictMonoOn F (Iio 0) := fun x hx y hy hxy =>
    number_mono ht (fug_mem hb hx) (fug_mem hb hy) (fug_mono hb hxy)
  have hcont : ContinuousOn F (Iio 0) := by
    intro μ hμ
    obtain ⟨r, hzr, hr⟩ := exists_between (fug_mem hb hμ).2
    have hr0 := (fug_pos b μ).trans hzr
    exact (((number_cont ht ⟨hr0.le, hr⟩).continuousAt (Icc_mem_nhds (fug_pos b μ) hzr)).comp
      (fug_cont b).continuousAt).continuousWithinAt
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h : Tendsto (fug b) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hb)
    have hm : ∀ᶠ x in atBot, fug b x ∈ Icc 0 (1 / 2) := by
      filter_upwards [h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      exact ⟨(fug_pos ..).le, hx.le⟩
    have hc := number_cont ht (show (1 / 2 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)
    have h0 : (0 : ℝ) ∈ Icc 0 (1 / 2) := by constructor <;> norm_num
    simpa only [F, Function.comp_def, number_zero] using
      (hc 0 h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hm⟩)
  have htop : Tendsto F (𝓝[<] 0) atTop := by
    have h1 : Tendsto (fug b) (𝓝[<] 0) (𝓝 1) := by
      simpa [fug] using ((fug_cont b).continuousAt (x := 0)).continuousWithinAt
        (s := Iio 0) |>.tendsto
    have had : Tendsto (fun x => 1 - fug b x) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
        exact sub_pos.2 (fug_mem hb hx).2
    have hg := (tendsto_inv_nhdsGT_zero.comp had).atTop_mul_pos zero_lt_one h1
    refine tendsto_atTop_mono' _ ?_ hg
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_comm] using
      ground_le_number ht (fug_mem hb hx)
  refine ⟨hmon, hcont, hbot, htop, ?_⟩
  have hneg : ∀ᶠ x : ℝ in 𝓝[<] 0, x < 0 := self_mem_nhdsWithin
  obtain ⟨v, hv, hvA⟩ := (hneg.and (htop.eventually_gt_atTop A)).exists
  obtain ⟨u, huv, huA⟩ := ((eventually_lt_atBot v).and (hbot.eventually_lt_const hA)).exists
  obtain ⟨x, hx, hxA⟩ := intermediate_value_Ioo huv.le
    (hcont.mono (fun y hy => lt_of_le_of_lt hy.2 hv)) ⟨huA, hvA⟩
  exact ⟨x, ⟨hx.2.trans hv, hxA⟩, fun y hy => hmon.injOn hy.1 (hx.2.trans hv) (hy.2.trans hxA.symm)⟩

open HurwitzZeta Asymptotics

private noncomputable abbrev theta := evenKernel 0

private lemma mass_theta {t : ℝ} (ht : 0 < t) : mass t = theta t ^ 3 := by
  rw [mass, heat_sum]
  congr 1
  calc ∑' k : ℤ, Real.exp (-Real.pi * t * (k : ℝ) ^ 2) =
      ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) + 0) ^ 2 * t) := by
        refine tsum_congr fun k => ?_; congr 1; ring
    _ = theta t := by
      simpa only [QuotientAddGroup.mk_zero] using (hasSum_int_evenKernel 0 ht).tsum_eq

-- Removing the zero mode before rescaling leaves a bounded kernel at both ends.
private noncomputable def kernel (t : ℝ) := t ^ (3 / 2 : ℝ) * (theta t ^ 3 - 1)

private lemma theta_limits : Tendsto theta atTop (𝓝 1) ∧ Tendsto kernel atTop (𝓝 0) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_evenKernel_sub 0
  have hO : (fun t => theta t - 1) =O[atTop] fun t => Real.exp (-p * t) := by simpa using h
  have h1 : Tendsto theta atTop (𝓝 1) := by
    have h' := (hO.trans_isLittleO (isLittleO_exp_neg_mul_rpow_atTop hp 0)).tendsto_div_nhds_zero
    have hd : Tendsto (fun t => theta t - 1) atTop (𝓝 0) := by simpa using h'
    simpa using hd.add_const 1
  have hs :=
    (hO.trans_isLittleO (isLittleO_exp_neg_mul_rpow_atTop hp (-(3 / 2)))).tendsto_div_nhds_zero
  have hw : Tendsto (fun t => (theta t - 1) * t ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Real.rpow_neg ht, div_eq_mul_inv]
  have hpoly := ((h1.pow 2).add h1).add_const 1
  refine ⟨h1, ?_⟩
  convert (hw.mul hpoly) using 1
  · ext t; unfold kernel; ring
  · norm_num

private lemma kernel_zero : Tendsto kernel (𝓝[>] 0) (𝓝 1) := by
  have ht := (theta_limits.1.comp tendsto_inv_nhdsGT_zero).pow 3
  have hr : Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (3 / 2) (Or.inr (by norm_num))
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine (show Tendsto (fun t : ℝ => theta t⁻¹ ^ 3 - t ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) by
    simpa only [Function.comp_apply, one_pow, sub_zero] using ht.sub hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h := evenKernel_functional_equation 0 t
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  have he : t ^ (3 / 2 : ℝ) = (t ^ (1 / 2 : ℝ)) ^ 3 := by
    rw [← Real.rpow_mul_natCast ht.le]; norm_num
  change evenKernel 0 t⁻¹ ^ 3 - _ = _ * (evenKernel 0 t ^ 3 - 1)
  rw [h, he, one_div t]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ht (1 / 2))]

private lemma kernel_bound : ∃ C : ℝ, ∀ t > 0, ‖kernel t‖ ≤ C := by
  obtain ⟨a, ha, hlow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (kernel_zero.norm.eventually_lt_const (by norm_num : ‖(1 : ℝ)‖ < 2))
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (theta_limits.2.norm.eventually_lt_const (by norm_num : ‖(0 : ℝ)‖ < 2))
  have hc : ContinuousOn kernel (Ioi 0) := by
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousOn.mul
      (((continuousOn_evenKernel 0).pow 3).sub continuousOn_const)
  obtain ⟨c, hc'⟩ := isCompact_Icc.bddAbove_image ((hc.mono (show Icc a b ⊆ Ioi 0 from
    fun x hx => lt_of_lt_of_le ha hx.1)).norm)
  refine ⟨max 2 c, fun t ht => ?_⟩
  rcases lt_or_ge t a with h | h
  · exact (show ‖kernel t‖ < 2 from hlow ⟨ht, h⟩).le.trans (le_max_left ..)
  rcases le_or_gt b t with h' | h'
  · exact (hb _ h').le.trans (le_max_left ..)
  exact (hc' (mem_image_of_mem _ ⟨h, h'.le⟩)).trans (le_max_right ..)

private noncomputable abbrev mesh (w L : ℝ) := (w / L) ^ 2

private noncomputable def excited (w L z : ℝ) :=
  ∑' j : ℕ, z ^ (j + 1) * weight j * kernel (scale j (mesh w L))

private lemma excited_limit {w : ℝ} (hw : 0 < w) {z : ℝ → ℝ} {a : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hmem : ∀ᶠ L in atTop, z L ∈ Icc 0 1) :
    Tendsto (fun L => excited w L (z L)) atTop (𝓝 (bose a)) := by
  obtain ⟨C, hC⟩ := kernel_bound
  refine tendsto_tsum_of_dominated_convergence (f := fun L j =>
    z L ^ (j + 1) * weight j * kernel (scale j (mesh w L))) (weight_summable.mul_right C)
    (fun j => ?_) ?_
  · have hm : Tendsto (fun L : ℝ => scale j (mesh w L)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa only [scale, mesh, id_eq, zero_pow (by decide : 2 ≠ 0), mul_zero] using
          ((tendsto_const_nhds.div_atTop (f := fun _ : ℝ => w) tendsto_id).pow 2).const_mul
            ((j + 1 : ℕ) : ℝ)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        change 0 < ((j + 1 : ℕ) : ℝ) * (w / L) ^ 2
        positivity
    simpa only [Function.comp_apply, mul_one] using
      (((hz.pow (j + 1)).mul_const (weight j)).mul (kernel_zero.comp hm))
  · filter_upwards [hmem, eventually_gt_atTop (0 : ℝ)] with L hL hL0 j
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hL.1 _),
      Real.norm_of_nonneg (weight_pos j).le]
    exact mul_le_mul (mul_le_of_le_one_left (weight_pos j).le (pow_le_one₀ hL.1 hL.2))
      (hC _ (by dsimp [scale, mesh]; positivity)) (norm_nonneg _) (weight_pos j).le

private lemma balance {w L z : ℝ} (hw : 0 < w) (hL : 0 < L) (hz : z ∈ Ico 0 1) :
    number (mesh w L) z / L ^ 3 = z / (1 - z) / L ^ 3 + excited w L z / w ^ 3 := by
  have hwl := div_pos hw hL
  have ht : 0 < mesh w L := sq_pos_of_pos hwl
  have hpow : (mesh w L) ^ (3 / 2 : ℝ) = (w / L) ^ 3 := by
    rw [mesh, ← Real.rpow_natCast_mul hwl.le]; norm_num
  have hterm (j : ℕ) : weight j * kernel (scale j (mesh w L)) =
      (w / L) ^ 3 * (mass (scale j (mesh w L)) - 1) := by
    have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [kernel, ← mass_theta (mul_pos hj ht), weight, scale, Real.mul_rpow hj.le ht.le, hpow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hj (3 / 2))]
  have hgeom : Summable (fun j : ℕ => z ^ (j + 1)) := (summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one hz.1 hz.2)
  have hsum : ∑' j : ℕ, z ^ (j + 1) = z / (1 - z) := by
    simpa only [heat_zero, countMode, mul_one] using mode_expansion ht hz (0 : Mode)
  have hexc : excited w L z = (w / L) ^ 3 * (number (mesh w L) z - z / (1 - z)) := by
    rw [← hsum, number, ← (number_summable ht hz).tsum_sub hgeom, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_assoc, hterm]; ring
  rw [hexc, div_pow]
  field_simp [hw.ne', hL.ne', sub_ne_zero.mpr hz.2.ne']
  ring

private lemma density_limit {w z : ℝ} (hw : 0 < w) (hz : z ∈ Ico 0 1) :
    Tendsto (fun L => number (mesh w L) z / L ^ 3) atTop (𝓝 (bose z / w ^ 3)) := by
  have hg : Tendsto (fun L : ℝ => z / (1 - z) / L ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  have he := (excited_limit hw (z := fun _ => z) tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨hz.1, hz.2.le⟩)).div_const (w ^ 3)
  refine (show Tendsto _ _ (𝓝 (bose z / w ^ 3)) by simpa only [zero_add] using hg.add he).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL using (balance hw hL hz).symm

private noncomputable def ground (b n : ℝ) (μL : ℝ → ℝ) (L : ℝ) :=
  fug b (μL L) / (1 - fug b (μL L)) / (n * L ^ 3)

private lemma phase_limits {b w n : ℝ} (hb : 0 < b) (hw : 0 < w) (hn : 0 < n)
    (μL : ℝ → ℝ) (hμ : ∀ L > 0, μL L < 0 ∧ number (mesh w L) (fug b (μL L)) = n * L ^ 3) :
    (n * w ^ 3 < bose 1 →
      ∃ v : ℝ, (v < 0 ∧ bose (fug b v) = n * w ^ 3) ∧
        (∀ x, x < 0 ∧ bose (fug b x) = n * w ^ 3 → x = v) ∧
        Tendsto μL atTop (𝓝 v) ∧ Tendsto (ground b n μL) atTop (𝓝 0)) ∧
    (bose 1 ≤ n * w ^ 3 → Tendsto μL atTop (𝓝 0) ∧
      Tendsto (ground b n μL) atTop (𝓝 (1 - bose 1 / (n * w ^ 3)))) := by
  have hpos : 0 < n * w ^ 3 := by positivity
  have hc (a : ℝ) (ha : a < 0) := density_limit hw (fug_mem hb ha)
  have hbelow (a : ℝ) (ha : a < 0) (h : bose (fug b a) < n * w ^ 3) :
      ∀ᶠ L in atTop, a < μL L := by
    filter_upwards [(hc a ha).eventually_lt_const ((div_lt_iff₀ (pow_pos hw 3)).2 h),
      eventually_gt_atTop (0 : ℝ)] with L hL hL0
    have hbox := number_mono (t := mesh w L) (sq_pos_of_pos (div_pos hw hL0))
    apply lt_of_not_ge; intro hle
    have hcontra := hbox.monotoneOn (fug_mem hb (hμ L hL0).1) (fug_mem hb ha)
      ((fug_mono hb).monotone hle)
    rw [(hμ L hL0).2] at hcontra
    exact (not_lt_of_ge hcontra) ((div_lt_iff₀ (pow_pos hL0 3)).1 hL)
  have habove (a : ℝ) (ha : a < 0) (h : n * w ^ 3 < bose (fug b a)) :
      ∀ᶠ L in atTop, μL L < a := by
    filter_upwards [(hc a ha).eventually_const_lt ((lt_div_iff₀ (pow_pos hw 3)).2 h),
      eventually_gt_atTop (0 : ℝ)] with L hL hL0
    have hbox := number_mono (t := mesh w L) (sq_pos_of_pos (div_pos hw hL0))
    apply lt_of_not_ge; intro hle
    have hcontra := hbox.monotoneOn (fug_mem hb ha) (fug_mem hb (hμ L hL0).1)
      ((fug_mono hb).monotone hle)
    rw [(hμ L hL0).2] at hcontra
    exact (not_lt_of_ge hcontra) ((lt_div_iff₀ (pow_pos hL0 3)).1 hL)
  have hneg : ∀ᶠ L in atTop, μL L < 0 := (eventually_gt_atTop (0 : ℝ)).mono fun L hL => (hμ L hL).1
  have hm (u : ℝ) (hu : u ≤ 0) : fug b u ∈ Icc 0 1 :=
    ⟨(fug_pos ..).le, Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hb.le hu)⟩
  have hinc : StrictMonoOn (fun x => bose (fug b x)) (Iic 0) := fun x hx y hy hxy =>
    bose_mono (hm x hx) (hm y hy) (fug_mono hb hxy)
  have hfrac (v : ℝ) (hv : Tendsto μL atTop (𝓝 v)) :
      Tendsto (ground b n μL) atTop (𝓝 (1 - bose (fug b v) / (n * w ^ 3))) := by
    have he := excited_limit hw ((fug_cont b).continuousAt.tendsto.comp hv)
      (hneg.mono fun L hL => hm (μL L) hL.le)
    refine ((he.div_const (n * w ^ 3)).const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have h := balance hw hL (fug_mem hb (hμ L hL).1)
    rw [(hμ L hL).2, mul_div_cancel_right₀ n (pow_ne_zero 3 hL.ne')] at h
    unfold ground
    simp only [Function.comp_apply]
    have hden : 1 - fug b (μL L) ≠ 0 := sub_ne_zero.mpr (fug_mem hb (hμ L hL).1).2.ne'
    field_simp [hn.ne', hw.ne', hL.ne', hden] at h ⊢
    linear_combination h
  constructor
  · intro hlt
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) bose_cont
      ⟨bose_zero.symm ▸ hpos, hlt⟩
    let v := Real.log z / b
    have hv : v < 0 := div_neg_of_neg_of_pos (Real.log_neg hz.1 hz.2) hb
    have hzv : fug b v = z := by
      change Real.exp (b * (Real.log z / b)) = z
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb.ne', Real.exp_log hz.1]
    have hvn : bose (fug b v) = n * w ^ 3 := by simpa only [hzv] using he
    have hvlim : Tendsto μL atTop (𝓝 v) := tendsto_order.2 ⟨fun a ha => hbelow a (ha.trans hv)
      ((hinc (ha.trans hv).le hv.le ha).trans_eq hvn), fun a ha => by
        by_cases ha0 : a < 0
        · exact habove a ha0 (hvn ▸ hinc hv.le ha0.le ha)
        · exact hneg.mono fun L hL => hL.trans_le (le_of_not_gt ha0)⟩
    refine ⟨v, ⟨hv, hvn⟩, fun x hx => hinc.injOn hx.1.le hv.le (hx.2.trans hvn.symm), hvlim, ?_⟩
    simpa [hvn, hpos.ne'] using hfrac v hvlim
  · intro hge
    have h0 : fug b 0 = 1 := by simp [fug]
    have hlim : Tendsto μL atTop (𝓝 0) := tendsto_order.2 ⟨fun a ha => hbelow a ha
      ((show bose (fug b a) < bose 1 by simpa only [h0] using hinc ha.le le_rfl ha).trans_le hge),
      fun a ha => hneg.mono fun L hL => hL.trans ha⟩
    exact ⟨hlim, by simpa only [h0] using hfrac 0 hlim⟩

-- The temperature formula uses only positivity and the two reciprocal exponents.
private lemma temperature_ratio {A T w n Z : ℝ} (hT : 0 < T) (hw : 0 < w) (hn : 0 < n)
    (hZ : 0 < Z) (hA : w ^ 2 * T = A) :
    (T / (A * (n / Z) ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ) = Z / (n * w ^ 3) := by
  have hd := div_pos hn hZ
  have hw3 : (w ^ 2) ^ (3 / 2 : ℝ) = w ^ 3 := by
    rw [← Real.rpow_natCast_mul hw.le]; norm_num
  have hd3 : ((n / Z) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = n / Z := by
    rw [← Real.rpow_mul hd.le]; norm_num
  have hdiv : T / (A * (n / Z) ^ (2 / 3 : ℝ)) = (w ^ 2 * (n / Z) ^ (2 / 3 : ℝ))⁻¹ := by
    rw [← hA]; field_simp [hT.ne', hw.ne', ne_of_gt (Real.rpow_pos_of_pos hd (2 / 3))]
  rw [hdiv, Real.inv_rpow (by positivity), Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hd.le _),
    hw3, hd3]
  field_simp [hw.ne', hn.ne', hZ.ne']

private lemma occupation_eq {b E μ t : ℝ} {q : Mode} (h : b * E = Real.pi * t * radiusSq q) :
    1 / (Real.exp (b * (E - μ)) - 1) = countMode t (fug b μ) q := by
  have e : fug b μ * heat t q = Real.exp (-(b * (E - μ))) := by
    rw [fug, heat, ← Real.exp_add]; congr 1; linarith
  rw [countMode, e, Real.exp_neg]
  have hpos := Real.exp_pos (b * (E - μ))
  by_cases he : Real.exp (b * (E - μ)) = 1
  · simp [he]
  · field_simp [hpos.ne', sub_ne_zero.mpr he, sub_ne_zero.mpr (Ne.symm he)]

/-- **Condensation of the ideal spinless Bose gas.** Fix positive mass `m`, reduced Planck
constant `ℏ`, Boltzmann constant `k`, temperature `T`, and density `n`. Put `β = 1 / (k * T)`
and `lambdaT = sqrt (2 * π * ℏ ^ 2 / (m * k * T))`. The Bose function is
`g z = ∑ j ≥ 1, z ^ j / j ^ (3 / 2)` for `0 ≤ z ≤ 1`, and `g 1 = ζ(3/2)`.

Modes `q : Fin 3 → ℤ` label the periodic momentum lattice `(2 * π / L) * ℤ³` in a cube
of side `L > 0`. Their energy is `ℏ ^ 2 * ∑ i, ((2 * π / L) * q i) ^ 2 / (2 * m)`;
there is one spinless mode per lattice point. For negative chemical potential `μ`, its mean
occupation is `1 / (exp (β * (energy - μ)) - 1)`. These occupations are summable. Their
sum is strictly increasing and continuous on `μ < 0`, tends to zero at minus infinity,
and tends to infinity as `μ` approaches zero from below. Thus there is a unique negative
`μ` for each `L > 0` with mean particle number `n * L ^ 3`.

For any family `μL` of these normalized chemical potentials, as `L → ∞`:
* if `n * lambdaT ^ 3 < ζ(3/2)`, `μL` tends to the unique negative `μinf` satisfying
  `g (exp (β * μinf)) = n * lambdaT ^ 3`, and the zero-mode fraction tends to zero;
* if `ζ(3/2) ≤ n * lambdaT ^ 3`, `μL` tends to zero, and the zero-mode fraction tends to
  `1 - ζ(3/2) / (n * lambdaT ^ 3)`.

The limiting fraction is `max 0 (1 - ζ(3/2) / (n * lambdaT ^ 3))`, positive exactly when
`ζ(3/2) < n * lambdaT ^ 3`. With critical temperature
`Tc = (2 * π * ℏ ^ 2 / (m * k)) * (n / ζ(3/2)) ^ (2 / 3)`, it is
`1 - (T / Tc) ^ (3 / 2)` for `T ≤ Tc` and zero for `Tc < T`.
All fractional powers are real powers. The Bose series is indexed by `j + 1` to start at
one, and the real zeta value is the real part of Mathlib's `riemannZeta`.

Sources: A. Einstein, *Quantentheorie des einatomigen idealen Gases. Zweite Abhandlung*,
Sitzungsberichte der Preußischen Akademie der Wissenschaften (1925), 3–14; English
translation, *The Essential Einstein: Scientific Writings* (2025), 354–368,
https://doi.org/10.1515/9780691272184-026. D. Tong, *Statistical Physics*, §§3.5.3 and 2.2,
https://www.damtp.cam.ac.uk/user/tong/statphys.html. R. M. Ziff, G. E. Uhlenbeck and M. Kac,
*The ideal Bose–Einstein gas, revisited*, Physics Reports 32 (1977), 169–248,
https://doi.org/10.1016/0370-1573(77)90052-7. -/
public theorem idealBoseGas_condensation
    (m ℏ k T n : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ) (hk : 0 < k)
    (hT : 0 < T) (hn : 0 < n) :
    let β : ℝ := 1 / (k * T)
    let lambdaT : ℝ := Real.sqrt (2 * Real.pi * ℏ ^ 2 / (m * k * T))
    let ζ : ℝ := (riemannZeta (3 / 2 : ℂ)).re
    let g : ℝ → ℝ := fun z =>
      ∑' j : ℕ, z ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
    let momentum : ℝ → (Fin 3 → ℤ) → Fin 3 → ℝ :=
      fun L q i => (2 * Real.pi / L) * (q i : ℝ)
    let energy : ℝ → (Fin 3 → ℤ) → ℝ :=
      fun L q => ℏ ^ 2 * (∑ i, (momentum L q i) ^ 2) / (2 * m)
    let occupation : ℝ → ℝ → (Fin 3 → ℤ) → ℝ :=
      fun L μ q => 1 / (Real.exp (β * (energy L q - μ)) - 1)
    let total : ℝ → ℝ → ℝ := fun L μ => ∑' q : Fin 3 → ℤ, occupation L μ q
    let fraction : (ℝ → ℝ) → ℝ → ℝ :=
      fun μL L => occupation L (μL L) 0 / (n * L ^ 3)
    let condensed : ℝ := max 0 (1 - ζ / (n * lambdaT ^ 3))
    let Tc : ℝ := (2 * Real.pi * ℏ ^ 2 / (m * k)) * (n / ζ) ^ (2 / 3 : ℝ)
    0 < ζ ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun j : ℕ => z ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ∧
    g 1 = ζ ∧
    (∀ L : ℝ, 0 < L →
      (∀ μ : ℝ, μ < 0 → Summable (occupation L μ)) ∧
      StrictMonoOn (total L) (Set.Iio 0) ∧
      ContinuousOn (total L) (Set.Iio 0) ∧
      Tendsto (total L) atBot (𝓝 0) ∧
      Tendsto (total L) (𝓝[<] 0) atTop ∧
      ∃! μ : ℝ, μ < 0 ∧ total L μ = n * L ^ 3) ∧
    (∀ μL : ℝ → ℝ, (∀ L : ℝ, 0 < L → μL L < 0 ∧ total L (μL L) = n * L ^ 3) →
      (n * lambdaT ^ 3 < ζ →
        ∃ μinf : ℝ, (μinf < 0 ∧ g (Real.exp (β * μinf)) = n * lambdaT ^ 3) ∧
          (∀ μ : ℝ, μ < 0 ∧ g (Real.exp (β * μ)) = n * lambdaT ^ 3 → μ = μinf) ∧
          Tendsto μL atTop (𝓝 μinf) ∧
          Tendsto (fraction μL) atTop (𝓝 0)) ∧
      (ζ ≤ n * lambdaT ^ 3 →
        Tendsto μL atTop (𝓝 0) ∧
          Tendsto (fraction μL) atTop (𝓝 (1 - ζ / (n * lambdaT ^ 3)))) ∧
      Tendsto (fraction μL) atTop (𝓝 condensed) ∧
      (0 < condensed ↔ ζ < n * lambdaT ^ 3) ∧
      0 < Tc ∧
      (T ≤ Tc → Tendsto (fraction μL) atTop (𝓝 (1 - (T / Tc) ^ (3 / 2 : ℝ)))) ∧
      (Tc < T → Tendsto (fraction μL) atTop (𝓝 0))) := by
  intro β lambdaT ζ g momentum energy occupation total fraction condensed Tc
  have hb : 0 < β := by dsimp [β]; positivity
  have hw : 0 < lambdaT := by dsimp [lambdaT]; positivity
  have hw2 : lambdaT ^ 2 = 2 * Real.pi * ℏ ^ 2 / (m * k * T) := Real.sq_sqrt (by positivity)
  have hd : 0 < n * lambdaT ^ 3 := by positivity
  have hζ : bose 1 = ζ := bose_one
  have hζpos : 0 < ζ := by
    rw [← hζ, ← bose_zero]; exact bose_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hg (z : ℝ) : g z = bose z := by
    apply tsum_congr; intro j; simp only [weight, div_eq_mul_inv, one_mul]
  have hocc (L : ℝ) (hL : 0 < L) (μ : ℝ) :
      occupation L μ = countMode (mesh lambdaT L) (fug β μ) := by
    funext q
    apply occupation_eq
    dsimp only [β, energy, momentum, radiusSq, mesh]
    simp only [mul_pow, ← Finset.mul_sum, div_pow, hw2]
    field_simp [hm.ne', hk.ne', hT.ne', hL.ne']
  have ht (L : ℝ) (hL : 0 < L) : 0 < mesh lambdaT L := sq_pos_of_pos (div_pos hw hL)
  have htotal (L : ℝ) (hL : 0 < L) (μ : ℝ) (hμ : μ < 0) :
      total L μ = number (mesh lambdaT L) (fug β μ) := by
    change ∑' q, occupation L μ q = _; rw [hocc L hL]; exact (count_sum (ht L hL) (fug_mem hb hμ)).2
  refine ⟨hζpos, fun z hz => ?_, (hg 1).trans hζ, fun L hL => ?_, fun μL hμL => ?_⟩
  · simpa only [weight, div_eq_mul_inv, one_mul] using bose_summable hz
  · obtain ⟨hmn, hcn, hbn, htn, u, hu, hun⟩ := finite_box hb (ht L hL) (mul_pos hn (pow_pos hL 3))
    refine ⟨fun μ hμ => ?_, fun x hx y hy hxy => ?_, hcn.congr (htotal L hL), ?_, ?_, u, ?_, ?_⟩
    · rw [hocc L hL]; exact (count_sum (ht L hL) (fug_mem hb hμ)).1
    · rw [htotal L hL x hx, htotal L hL y hy]; exact hmn hx hy hxy
    · exact hbn.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun μ hμ => (htotal L hL μ hμ).symm)
    · exact htn.congr' ((show ∀ᶠ x : ℝ in 𝓝[<] 0, x < 0 from self_mem_nhdsWithin).mono
        fun μ hμ => (htotal L hL μ hμ).symm)
    · exact ⟨hu.1, (htotal L hL u hu.1).trans hu.2⟩
    · exact fun v hv => hun v ⟨hv.1, (htotal L hL v hv.1).symm.trans hv.2⟩
  · have hp := phase_limits hb hw hn μL fun L hL =>
      ⟨(hμL L hL).1, (htotal L hL _ (hμL L hL).1).symm.trans (hμL L hL).2⟩
    have hf : ground β n μL =ᶠ[atTop] fraction μL := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      change _ = occupation L (μL L) 0 / (n * L ^ 3)
      rw [hocc L hL]; simp only [ground, countMode, heat_zero, mul_one]
    have hsub (h : n * lambdaT ^ 3 < ζ) := hp.1 (h.trans_eq hζ.symm)
    have hsup (h : ζ ≤ n * lambdaT ^ 3) := hp.2 (hζ.trans_le h)
    have hlim : Tendsto (fraction μL) atTop (𝓝 condensed) := by
      rcases lt_or_ge (n * lambdaT ^ 3) ζ with h | h
      · have he : condensed = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hd).2 h.le))
        rw [he]; exact (hsub h).choose_spec.2.2.2.congr' hf
      · have he : condensed = 1 - ζ / (n * lambdaT ^ 3) :=
          max_eq_right (sub_nonneg.2 ((div_le_one hd).2 h))
        rw [he, ← hζ]; exact (hsup h).2.congr' hf
    have hTc : 0 < Tc := by dsimp only [Tc]; positivity
    have hr : (T / Tc) ^ (3 / 2 : ℝ) = ζ / (n * lambdaT ^ 3) := by
      apply temperature_ratio hT hw hn hζpos
      rw [hw2]; field_simp [hm.ne', hk.ne', hT.ne']
    have hc : condensed = max 0 (1 - (T / Tc) ^ (3 / 2 : ℝ)) := by rw [hr]
    refine ⟨fun h => ?_, fun h => ?_, hlim, ?_, hTc, fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv, huv, hlv, hfv⟩ := hsub h
      refine ⟨v, ⟨hv.1, (hg _).trans hv.2⟩, fun x hx => huv x ⟨hx.1, (hg _).symm.trans hx.2⟩,
        hlv, hfv.congr' hf⟩
    · exact ⟨(hsup h).1, by rw [← hζ]; exact (hsup h).2.congr' hf⟩
    · simp [condensed, lt_max_iff, div_lt_one hd]
    · have hs := Real.rpow_le_one (div_nonneg hT.le hTc.le) ((div_le_one hTc).2 h)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      simpa only [hc, max_eq_right (sub_nonneg.2 hs)] using hlim
    · have hs := Real.one_le_rpow ((one_le_div hTc).2 h.le) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      simpa only [hc, max_eq_left (sub_nonpos.2 hs)] using hlim

end WantedExt.Chemistry
