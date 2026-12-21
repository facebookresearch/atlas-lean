/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
public import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
import MathlibExt.NumberTheory.MetricDiophantineApproximation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hausdorff dimension of Lüroth well approximable sets

`MetaMathlibExt.dimH_lurothWellApproximableSet_of_tendsto_sum` follows by summing
over finite digit strings for the upper bound and transferring mass from enlarged
approximation intervals for the lower bound.
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal Topology

@[expose] public section

section Helpers

open exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero (denominator_pos)

private lemma digit_two {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (n : ℕ) :
    2 ≤ lurothDigitSeq x n := by
  obtain ⟨ha, hb⟩ := lurothConvergent_lt_le x hx n
  have h : (1 : ℝ) < lurothDigitSeq x n :=
    sub_pos.mp (pos_of_mul_pos_left (one_div_pos.mp (ha.trans_le hb)) (Nat.cast_nonneg _))
  exact_mod_cast h

private lemma den_strict {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    StrictMono (lurothDenominator (lurothDigitSeq x)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [lurothDenominator_succ]
  have ha := digit_two hx n
  have hb := digit_two hx (n + 1)
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega))
    (lt_mul_of_one_lt_right (Nat.mul_pos (denominator_pos hx n) (by omega)) hb)

private def factor (k : ℕ) := (k + 2) * (k + 1)

private lemma factor_sum {p : ℝ} (hp : 1 < p) :
    Summable (fun k => (factor k : ℝ) ^ (-p)) ∧
    (∑' k, (factor k : ℝ) ^ (-p)) < 1 := by
  let g (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hs : HasSum (fun k => g k - g (k + 1)) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (f := fun k => g k - g (k + 1)) (fun k => sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))) _).mpr
    have hsum (n : ℕ) : ∑ k ∈ Finset.range n, (g k - g (k + 1)) = g 0 - g n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hsum]
    simpa [g] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlt (k : ℕ) : (factor k : ℝ) ^ (-p) < g k - g (k + 1) := by
    have h : (1 : ℝ) < factor k := by unfold factor; push_cast; nlinarith
    calc
      _ < (factor k : ℝ) ^ (-(1 : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt h (by linarith)
      _ = _ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one]
        unfold factor g
        push_cast
        field_simp
        ring
  have hm := Summable.of_nonneg_of_le (fun k => by positivity) (fun k => (hlt k).le) hs.summable
  exact ⟨hm, (hm.tsum_lt_tsum (fun k => (hlt k).le) (hlt 0) hs.summable).trans_eq hs.tsum_eq⟩

private def scale {n : ℕ} (v : Fin n → ℕ) := ∏ i, factor (v i)

private lemma scale_sum {p : ℝ} (hp : 1 < p) (n : ℕ) :
    Summable (fun v : Fin n → ℕ => (scale v : ℝ) ^ (-p)) ∧
    (∑' v : Fin n → ℕ, (scale v : ℝ) ^ (-p)) =
      (∑' k, (factor k : ℝ) ^ (-p)) ^ n := by
  induction n with
  | zero => exact ⟨Summable.of_finite, by simp [tsum_fintype, scale]⟩
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    rw [← e.summable_iff, ← e.tsum_eq]
    have he (z : ℕ × (Fin n → ℕ)) : (scale (e z) : ℝ) ^ (-p) =
        (factor z.1 : ℝ) ^ (-p) * (scale z.2 : ℝ) ^ (-p) := by
      simp only [scale, Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, Nat.cast_mul]
      exact Real.mul_rpow (by positivity) (by positivity)
    simp only [Function.comp_def, he]
    have h := (factor_sum hp).1
    have hm := h.mul_of_nonneg ih.1 (fun k => by positivity) (fun v => by positivity)
    exact ⟨hm, by rw [← h.tsum_mul_tsum ih.1 hm, ih.2, pow_succ']⟩

private abbrev WordIndex := Σ n : ℕ, ℕ × (Fin n → ℕ)

private def sizeOfWord (w : WordIndex) := (w.2.1 + 2) * scale w.2.2

private lemma word_sum {p : ℝ} (hp : 1 < p) :
    Summable (fun w => (sizeOfWord w : ℝ) ^ (-p)) := by
  have hd : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have hm n := hd.mul_of_nonneg (scale_sum hp n).1 (fun k => by positivity)
    (fun v => by positivity)
  simp only [sizeOfWord, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨hm, ?_⟩
  simp_rw [← hd.tsum_mul_tsum (scale_sum hp _).1 (hm _), (scale_sum hp _).2]
  exact (summable_geometric_of_lt_one (tsum_nonneg fun _ => by positivity)
    (factor_sum hp).2).mul_left _

private abbrev Triple := ↥lurothTripleSet

private def den (a : Triple) := a.val.2.1

private lemma den_pos (a : Triple) : 0 < den a := by
  rcases a with ⟨_, x, hx, n, rfl⟩
  exact denominator_pos hx n

private def decode (w : WordIndex) (i : ℕ) :=
  if h : i < w.1 then w.2.2 ⟨i, h⟩ + 2 else w.2.1 + 2

private lemma encode_exists (a : Triple) :
    ∃ w : WordIndex, sizeOfWord w = den a ∧
      (lurothConvergent (decode w) w.1, sizeOfWord w, w.2.1 + 2) = a.val := by
  rcases a with ⟨_, x, hx, n, rfl⟩
  let d := lurothDigitSeq x
  let w : WordIndex := ⟨n, d n - 2, fun i => d i - 2⟩
  have hd (j : ℕ) : 2 ≤ d j := digit_two hx j
  have he (j : ℕ) (hj : j ≤ n) : decode w j = d j := by
    rcases hj.eq_or_lt with rfl | h
    · simp [decode, w, Nat.sub_add_cancel (hd _)]
    · simp [decode, w, h, Nat.sub_add_cancel (hd _)]
  have hs : sizeOfWord w = lurothDenominator d n := by
    unfold sizeOfWord scale lurothDenominator
    rw [← Fin.prod_univ_eq_prod_range (fun j => d j * (d j - 1)) n]
    refine congrArg₂ (· * ·) (Nat.sub_add_cancel (hd n)) (Finset.prod_congr rfl ?_)
    intro i _
    change (d i - 2 + 2) * (d i - 2 + 1) = d i * (d i - 1)
    rw [Nat.sub_add_cancel (hd _), show d i - 2 + 1 = d i - 1 by have := hd i; omega]
  refine ⟨w, hs, Prod.ext ?_ (Prod.ext hs (Nat.sub_add_cancel (hd n)))⟩
  change lurothConvergent (decode w) n = lurothConvergent d n
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hq : lurothDenominator (decode w) j = lurothDenominator d j := by
    unfold lurothDenominator
    rw [he j hj']
    refine congrArg _ (Finset.prod_congr rfl ?_)
    intro i hi
    rw [he i ((Finset.mem_range.mp hi).le.trans hj')]
  rw [hq]

private lemma den_sum {p : ℝ} (hp : 1 < p) :
    Summable (fun a => (den a : ℝ) ^ (-p)) := by
  choose f hf hg using encode_exists
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact (hg a).symm.trans (by rw [hab]; exact hg b)
  exact ((word_sum hp).comp_injective hi).congr fun a => by simp only [Function.comp_apply, hf]

private noncomputable def atPoint (x : ℝ) (hx : x ∈ Set.Ioc 0 1) (n : ℕ) : Triple :=
  ⟨(lurothConvergent (lurothDigitSeq x) n, lurothDenominator (lurothDigitSeq x) n,
    lurothDigitSeq x n), x, hx, n, rfl⟩

private lemma enumeration : Nonempty (ℕ ≃ Triple) := by
  have hx : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have : Infinite Triple := Infinite.of_injective (atPoint 1 hx)
    (fun _ _ h => (den_strict hx).injective (congrArg den h))
  exact nonempty_equiv_of_countable

private lemma den_tendsto (e : ℕ ≃ Triple) : Tendsto (fun i => den (e i)) atTop atTop := by
  have ht := ((den_sum (by norm_num : (1 : ℝ) < 2)).comp_injective e.injective).tendsto_atTop_zero
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < ((k : ℝ) + 1) ^ (-(2 : ℝ))
    by positivity))] with i hi
  by_contra! h
  exact hi.not_ge (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (den_pos _))
    (by linarith [show (den (e i) : ℝ) < k by exact_mod_cast h]) (by norm_num))


private lemma upper (ψ : ℕ → ℝ) (hψ : ∀ q, 0 < ψ q) {v : ℝ} (hv : 0 ≤ v)
    (h : ENNReal.ofReal v < lowerOrderAtInfinity ψ) :
    dimH (lurothWellApproximableSet ψ) ≤ ENNReal.ofReal (1 / (1 + v)) := by
  let R (q : ℕ) := (q : ℝ) ^ (-(1 + v))
  let D (q : ℕ) := ENNReal.ofReal (R q)
  have hlim : Tendsto D atTop (𝓝 0) := by
    have hr : Tendsto R atTop (𝓝 0) := by
      simpa only [R, Real.rpow_neg (Nat.cast_nonneg _), Function.comp_def] using
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by positivity : 0 < 1 + v)).comp
          tendsto_natCast_atTop_atTop)
    simpa [D] using ENNReal.tendsto_ofReal hr
  have hle : ∀ᶠ q : ℕ in atTop, ψ q / q ≤ R q := by
    filter_upwards [eventually_lt_of_lt_liminf h, eventually_ge_atTop 2] with q he hq
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hq0 := zero_lt_one.trans hq'
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hv, lt_div_iff₀ (Real.log_pos hq')] at he
    apply (Real.log_le_log_iff (div_pos (hψ q) hq0) (Real.rpow_pos_of_pos hq0 _)).mp
    rw [Real.log_div (hψ q).ne' hq0.ne', Real.log_rpow hq0]
    linarith
  let T (N : ℕ) (a : Triple) : Set ℝ :=
    if N ≤ den a then Set.Ioo (a.val.1 : ℝ) (a.val.1 + R (den a)) else ∅
  have hdom N a : Metric.ediam (T N a) ≤ D (den a) := by
    unfold T D
    split_ifs <;> simp [Real.ediam_Ioo]
  have hbound : ∀ᶠ N in atTop, ∀ a, Metric.ediam (T N a) ≤ D N := by
    filter_upwards [eventually_ge_atTop 1] with N hN a
    by_cases ha : N ≤ den a
    · exact (hdom N a).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN) (by exact_mod_cast ha)
          (by linarith)))
    · simp [T, ha]
  have hcov N : lurothWellApproximableSet ψ ⊆ ⋃ a, T N a := by
    rintro x ⟨hx, hf⟩
    have ht := (den_strict hx).tendsto_atTop
    obtain ⟨n, hn, he, hN⟩ :=
      (hf.and_eventually (ht.eventually (hle.and (eventually_ge_atTop N)))).exists
    have hp := (lurothConvergent_lt_le x hx n).1
    rw [abs_of_pos hp] at hn
    refine Set.mem_iUnion.mpr ⟨atPoint x hx n, ?_⟩
    rw [show T N (atPoint x hx n) = _ from ite_eq_left (show N ≤ den (atPoint x hx n) from hN)]
    exact ⟨sub_pos.mp hp, (sub_lt_iff_lt_add').mp (hn.trans_le he)⟩
  apply dimH_le
  intro s hs
  by_contra! hh
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
    div_lt_iff₀ (by positivity), mul_comm] at hh
  have hsum : (∑' a, D (den a) ^ (s : ℝ)) ≠ ∞ := by
    have he (a : Triple) : D (den a) ^ (s : ℝ) =
        ENNReal.ofReal ((den a : ℝ) ^ (-((1 + v) * (s : ℝ)))) := by
      unfold D R
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (den a)) (-(1 + v)))
          (show 0 ≤ (s : ℝ) from s.2),
        ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul]
    simp_rw [he]
    exact (den_sum hh).tsum_ofReal_ne_top
  apply hsum (top_unique ?_)
  rw [← hs]
  exact (Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) _ D hlim T hbound
    (.of_forall hcov)).trans (liminf_le_of_frequently_le' (.of_forall fun N =>
      tsum_le_tsum fun a => ENNReal.rpow_le_rpow (hdom N a) s.2))


private lemma antitone_of_theta (ψ : ℕ → ℝ) (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ : AntitoneOn (fun q : ℕ => min 1 ((2 : ℝ) ^ (-t) * (q : ℝ) ^ (1 - t) * ψ q ^ t))
      (Set.Ici 1)) : AntitoneOn ψ (Set.Ici 1) := by
  let A (q : ℕ) := (2 : ℝ) ^ (-t) * (q : ℝ) ^ (1 - t)
  have hsmall q (hq : 1 ≤ q) : A q * ψ q ^ t < 1 := by
    have h := (hθ (Set.mem_Ici.mpr le_rfl) hq hq).trans (min_le_right ..)
    have h1 : A 1 * ψ 1 ^ t < 1 := by
      simp only [A, Nat.cast_one, Real.one_rpow, mul_one]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (hψ0 1).le (hψ1 1) ht.le)).trans_lt
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    exact (min_lt_iff.mp (h.trans_lt h1)).resolve_left (lt_irrefl _)
  intro q hq Q hQ hle
  have h : min 1 (A Q * ψ Q ^ t) ≤ min 1 (A q * ψ q ^ t) := hθ hq hQ hle
  rw [min_eq_right (hsmall Q hQ).le, min_eq_right (hsmall q hq).le] at h
  have hA : A q ≤ A Q := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (sub_nonneg.mpr ht1))
      (by positivity)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact (Real.rpow_le_rpow_iff (hψ0 Q).le (hψ0 q).le ht).mp
    (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hA
      (Real.rpow_nonneg (hψ0 Q).le t)).trans h) (by unfold A; positivity))

private lemma crossing_error {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (n : ℕ) :
    x - (lurothConvergent (lurothDigitSeq x) n : ℝ) ≤
      2 / (lurothDenominator (lurothDigitSeq x) (n + 1) : ℝ) := by
  have h := (lurothConvergent_lt_le x hx (n + 1)).2
  have hd : (2 : ℝ) ≤ lurothDigitSeq x (n + 1) := by exact_mod_cast digit_two hx _
  have hq := Nat.cast_pos (α := ℝ) |>.mpr (denominator_pos hx (n + 1))
  have he := h.trans (one_div_le_one_div_of_le hq
    (le_mul_of_one_le_left hq.le (by linarith)))
  rw [lurothConvergent_succ, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at he
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
  linarith only [he]

private lemma good_scales (ψ : ℕ → ℝ) (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1)
    {v s : ℝ} (h : lowerOrderAtInfinity ψ < ENNReal.ofReal v) (hs : 0 < s)
    (hvs : (1 + v) * s < 1) :
    ∃ᶠ Q : ℕ in atTop, 2 / (Q : ℝ) ≤ (ψ Q / Q / 4) ^ s := by
  have ht : Tendsto (fun Q : ℕ => (Q : ℝ) ^ (1 - (1 + v) * s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hvs)).comp tendsto_natCast_atTop_atTop
  apply ((frequently_lt_of_liminf_lt (by isBoundedDefault) h).and_eventually
    ((eventually_ge_atTop 2).and (ht.eventually_ge_atTop (2 * 4 ^ s)))).mono
  rintro Q ⟨he, hQ, hbig⟩
  have hQ' : (1 : ℝ) < Q := by exact_mod_cast hQ
  have h0 := zero_lt_one.trans hQ'
  have hlog := Real.log_nonpos (hψ0 Q).le (hψ1 Q)
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg (neg_nonneg.mpr hlog)
    (Real.log_pos hQ').le), div_lt_iff₀ (Real.log_pos hQ')] at he
  have hlow : (Q : ℝ) ^ (-(1 + v)) ≤ ψ Q / Q := by
    apply (Real.log_le_log_iff (by positivity) (div_pos (hψ0 Q) h0)).mp
    rw [Real.log_div (hψ0 Q).ne' h0.ne', Real.log_rpow h0]
    linarith
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hlow (by norm_num : (0 : ℝ) ≤ 4)) hs.le)
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul h0.le,
    div_le_div_iff₀ h0 (by positivity), neg_mul, mul_comm _ (Q : ℝ)]
  rw [sub_eq_add_neg, Real.rpow_add h0, Real.rpow_one] at hbig
  exact hbig


private lemma lower (ψ : ℕ → ℝ) (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1)
    (hτ : 1 < lowerOrderAtInfinity ψ) (hm : AntitoneOn ψ (Set.Ici 1))
    {v s : ℝ} (h : lowerOrderAtInfinity ψ < ENNReal.ofReal v) (hs : 0 < s)
    (hs' : s ≤ 1 / 2) (hvs : (1 + v) * s < 1) :
    ENNReal.ofReal s ≤ dimH (lurothWellApproximableSet ψ) := by
  obtain ⟨e⟩ := enumeration
  let q (i : ℕ) := den (e i)
  let b (i : ℕ) := ((e i).val.1 : ℝ)
  let r (i : ℕ) := ψ (q i) / q i / 4
  let c (i : ℕ) := b i + 2 * r i
  have hq i : (0 : ℝ) < q i := Nat.cast_pos.mpr (den_pos _)
  have hr i : 0 < r i := div_pos (div_pos (hψ0 _) (hq i)) (by norm_num)
  have hle i : r i ≤ 1 / (q i : ℝ) / 4 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hψ1 _) (hq i).le) (by norm_num)
  have hlim : Tendsto r atTop (𝓝 0) := by
    have ht : Tendsto (fun i => (q i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (den_tendsto e)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [one_div, zero_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp ht).div_const 4)
      (fun i => (hr i).le) hle
  have hin i : Metric.closedBall (c i) (r i) ⊆ Set.Ioo (b i) (b i + ψ (q i) / q i) := by
    rw [Real.closedBall_eq_Icc]
    rintro x ⟨hx, hy⟩
    have he : ψ (q i) / q i = 4 * r i := by unfold r; ring
    unfold c at hx hy
    constructor <;> linarith [hr i]
  have hI i : Metric.closedBall (c i) (r i) ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨ha, hb⟩ := hin i hx
    exact Set.Ioo_subset_Icc_self (Ioo_subset_Ioo_of_mem_lurothTripleSet (e i).property
      ⟨ha, hb.trans_le (add_le_add_right
        (div_le_div_of_nonneg_right (hψ1 _) (hq i).le) _)⟩)
  have hshift i : 2 * r i ≤ r i ^ s := by
    have h1 : (1 : ℝ) ≤ q i := by exact_mod_cast (show 1 ≤ q i from den_pos _)
    have h4 : r i ≤ 1 / 4 := (hle i).trans
      (div_le_div_of_nonneg_right (one_div_le_one_div_of_le zero_lt_one h1 |>.trans_eq
        (div_one _)) (by norm_num))
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (hr i) (by linarith) hs')
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (hr i).le (sub_nonneg.mpr h4)])
  have hfull : volume (Set.Icc (0 : ℝ) 1 ∩
      limsup (fun i => Metric.closedBall (c i) (r i ^ s)) atTop) = 1 := by
    apply le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (by simp [Real.volume_Icc]))
    rw [← show volume (Set.Ioc (0 : ℝ) 1) = 1 by simp [Real.volume_Ioc]]
    apply measure_mono
    intro x hx
    refine ⟨Set.Ioc_subset_Icc_self hx, mem_limsup_iff_frequently_mem.mpr
      (frequently_atTop.mpr fun N => ?_)⟩
    let j (n : ℕ) := e.symm (atPoint x hx n)
    have hj n : e (j n) = atPoint x hx n := e.apply_symm_apply _
    have hi : Function.Injective j := fun a b hab =>
      (den_strict hx).injective (congrArg den ((hj a).symm.trans
        ((congrArg e hab).trans (hj b))))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hi.nat_tendsto_atTop.eventually_ge_atTop N)
    obtain ⟨Q, hQ, hgood⟩ := frequently_atTop.mp (good_scales ψ hψ0 hψ1 h hs hvs)
      (lurothDenominator (lurothDigitSeq x) K)
    obtain ⟨n, hn, hlow, hhigh⟩ := (den_strict hx).tendsto_atTop.exists_le_lt_succ hQ
    refine ⟨j n, hK n hn, ?_⟩
    have hqn : q (j n) ≤ Q := by unfold q; rw [hj]; exact hlow
    have hQ0 := (hq (j n)).trans_le (Nat.cast_le.mpr hqn)
    have hrad : 2 / (Q : ℝ) ≤ r (j n) ^ s := by
      have hψ := hm (show q (j n) ∈ Set.Ici 1 from den_pos _)
        (show Q ∈ Set.Ici 1 from (den_pos _).trans_le hqn) hqn
      exact hgood.trans (Real.rpow_le_rpow (by have := hψ0 Q; positivity)
        (div_le_div_of_nonneg_right (div_le_div₀ (hψ0 _).le hψ (hq _) (Nat.cast_le.mpr hqn))
          (by norm_num)) hs.le)
    have he : x - b (j n) ≤ r (j n) ^ s := by
      unfold b
      rw [hj]
      exact (crossing_error hx n).trans ((div_le_div_of_nonneg_left zero_le_two hQ0
        (Nat.cast_le.mpr hhigh.le)).trans hrad)
    have hp : 0 < x - b (j n) := by
      unfold b
      rw [hj]
      exact (lurothConvergent_lt_le x hx n).1
    change x ∈ Metric.closedBall (c (j n)) (r (j n) ^ s)
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    unfold c
    constructor <;> linarith [hshift (j n), hr (j n)]
  refine (hausdorffMeasure_limsup_closedBall_of_volume c r s hs (by linarith)
    (fun i => (hr i).le) hI hlim hfull).2.trans (dimH_mono ?_)
  rw [lurothWellApproximableSet_eq_limsup ψ hψ0 hψ1 hτ]
  intro x hx
  have hf := Nat.frequently_atTop_iff_infinite.mp (mem_limsup_iff_frequently_mem.mp hx)
  apply (hf.image (f := fun i => (e i).val) (Subtype.val_injective.comp e.injective).injOn).mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨(e i).property, hin i hi⟩

end Helpers

/-- **Dimension of Lüroth well approximable sets under a divergence condition.** Let $\psi$ be a
function from the natural numbers to $(0, 1]$. Let $L(\psi)$ be the set of $x \in (0, 1]$ such
that $|x - P_n(x)/Q_n(x)| < \psi(Q_n(x))/Q_n(x)$ for infinitely many $n$, where $P_n(x)/Q_n(x)$
is the $n$-th Lüroth convergent of $x$ and $Q_n(x)$ its Lüroth denominator. Let
$\tau_\psi = \liminf_{q \to \infty} (-\log \psi(q) / \log q)$, taken in $[0, \infty]$, be the
lower order at infinity of $1/\psi$, and suppose $\tau_\psi > 1$. Put $t = 1/(1 + \tau_\psi)$,
with $t = 0$ if $\tau_\psi = \infty$, and $\theta_t(q) = \min\{1, 2^{-t} q^{1-t} \psi(q)^t\}$.
Suppose that $\theta_t$ is non-increasing on $\{q : q \ge 1\}$ and that the partial sums
$\sum_{q=1}^{N} -(\psi(q)/q)^t ((1 - t) \log q + t \log(\psi(q)/2))$ tend to $+\infty$ as
$N \to \infty$. Then the Hausdorff dimension of $L(\psi)$ is $1/(1 + \tau_\psi)$, read as $0$
when $\tau_\psi = \infty$.

The paper's monotonicity of $\theta_t$ on $\mathbb{N}$ is taken on $q \ge 1$ (at $q = 0$ the
formula gives $0$). The terms of the series need not be nonnegative, so its divergence to
$\infty$ is read as the partial sums tending to $+\infty$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 10
(`integers-2026-A45-thm-10`). -/
public theorem dimH_lurothWellApproximableSet_of_tendsto_sum (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1) (hτ : 1 < lowerOrderAtInfinity ψ) (t : ℝ)
    (ht : t = ((1 + lowerOrderAtInfinity ψ)⁻¹).toReal)
    (hθ : AntitoneOn (fun q : ℕ => min 1 ((2 : ℝ) ^ (-t) * (q : ℝ) ^ (1 - t) * ψ q ^ t))
      (Set.Ici 1))
    (hdiv : Tendsto (fun N : ℕ => ∑ q ∈ Finset.Icc 1 N,
        -((ψ q / q) ^ t * ((1 - t) * Real.log q + t * Real.log (ψ q / 2)))) atTop atTop) :
    dimH (lurothWellApproximableSet ψ) = (1 + lowerOrderAtInfinity ψ)⁻¹
    := by
  have hfin : lowerOrderAtInfinity ψ ≠ ∞ := by
    intro htop
    have ht0 : t = 0 := by simp [ht, htop]
    obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop 0).exists
    apply hN.not_ge
    apply Finset.sum_nonpos
    intro q hq
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    simpa [ht0] using Real.log_nonneg hq'
  let u := (lowerOrderAtInfinity ψ).toReal
  have hu : ENNReal.ofReal u = lowerOrderAtInfinity ψ := ENNReal.ofReal_toReal hfin
  have hu1 : 1 < u := by
    simpa [u] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin).mpr hτ
  have hu0 := zero_lt_one.trans hu1
  have he : ENNReal.ofReal (1 / (1 + u)) = (1 + lowerOrderAtInfinity ψ)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add zero_le_one hu0.le, hu]
    simp [one_div]
  have ht' : t = 1 / (1 + u) := by
    rw [ht, ← he, ENNReal.toReal_ofReal (by positivity)]
  have hm := antitone_of_theta ψ hψ0 hψ1 (show 0 < t by rw [ht']; positivity)
    (by rw [ht', div_le_iff₀ (by positivity)]; linarith) hθ
  have hc : Tendsto (fun w : ℝ => ENNReal.ofReal (1 / (1 + w))) (𝓝 u)
      (𝓝 (ENNReal.ofReal (1 / (1 + u)))) := by
    exact ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by positivity))
  rw [← he]
  apply le_antisymm
  · apply ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds : 𝓝[<] u ≤ 𝓝 u))
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hu0).filter_mono nhdsWithin_le_nhds]
      with w (hw : w < u) hw0
    exact upper ψ hψ0 hw0.le (((ENNReal.ofReal_lt_ofReal_iff hu0).mpr hw).trans_eq hu)
  · apply le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds : 𝓝[>] u ≤ 𝓝 u))
    filter_upwards [self_mem_nhdsWithin] with w (hw : u < w)
    obtain ⟨v, huv, hvw⟩ := exists_between hw
    have hw0 := hu0.trans hw
    refine lower ψ hψ0 hψ1 hτ hm
      (hu.symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hu0.trans huv)).mpr huv))
      (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith)) ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith

end

end MetaMathlibExt
