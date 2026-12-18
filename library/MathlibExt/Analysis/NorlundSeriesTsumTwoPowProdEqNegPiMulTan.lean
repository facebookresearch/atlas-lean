/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Gamma-limit and telescoping proof is adapted to complex denominator parameters from
facebookresearch/atlas-lean, commit aa27190d999f97b54625ee488c257c56ca277041,
MathlibExt/Analysis/CentralBinomDigammaSeries.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under Apache License 2.0.
The source does not identify individual authors.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Adegoke–Frontczak series for the tangent

We evaluate the product series as `-π * tan (π * z)` for complex `z` with
`-1 / 2 < z.re` and `z.re < 1 / 2`. Private helpers establish absolute convergence
and a telescoping digamma expansion with a complex denominator parameter.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
  Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343), Theorem 2.
-/

open Filter Finset Topology

namespace MetaMathlibExt

@[expose] public section

private noncomputable def coeff (a w : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ range n, (a + j)) / (∏ j ∈ range n, (w + j))

private lemma den_ne {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    (∏ j ∈ range n, (w + j)) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ h ↦ ?_
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma coeff_bound {a w : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (hw : 0 < w.re) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖coeff a w (n + 1)‖ ≤ C * (n : ℝ) ^ (a.re - w.re) := by
  have hlim := (Complex.GammaSeq_tendsto_Gamma w).div
    (Complex.GammaSeq_tendsto_Gamma a) (Complex.Gamma_ne_zero ha)
  refine ⟨‖Complex.Gamma w / Complex.Gamma a‖ + 1, ?_⟩
  filter_upwards [hlim.norm.eventually (Iio_mem_nhds (lt_add_one _)), eventually_gt_atTop 0]
    with n hC hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (∏ j ∈ range (n + 1), (a + j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ e ↦ ha j (eq_neg_of_add_eq_zero_left e)
  have heq : coeff a w (n + 1) =
      Complex.GammaSeq w n / Complex.GammaSeq a n * (n : ℂ) ^ (a - w) := by
    rw [Complex.cpow_sub _ _ hn', Complex.GammaSeq, Complex.GammaSeq, coeff]
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp [hp, den_ne hw, hf, Complex.cpow_eq_zero_iff, hn']
  rw [heq, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.sub_re]
  exact mul_le_mul_of_nonneg_right (le_of_lt hC) (by positivity)

private lemma coeff_limit {a w : ℂ} (ha : ∀ m : ℕ, a ≠ -m)
    (hw : 0 < w.re) (haw : a.re < w.re) :
    Tendsto (fun n ↦ coeff a w (n + 1)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := coeff_bound ha hw
  apply squeeze_zero_norm' hC
  simpa [neg_sub] using tendsto_const_nhds (x := C) |>.mul
    ((tendsto_rpow_neg_atTop (sub_pos.mpr haw)).comp tendsto_natCast_atTop_atTop)

private lemma coeff_summable {a w : ℂ} (ha : ∀ m : ℕ, a ≠ -m)
    (hw : 0 < w.re) (haw : a.re < w.re) :
    Summable (fun n : ℕ ↦ coeff a w (n + 1) / ((n : ℂ) + 1)) := by
  obtain ⟨C, hC⟩ := coeff_bound ha hw
  have hs := (Real.summable_nat_rpow.mpr (show a.re - w.re - 1 < -1 by linarith)).mul_left C
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hC, eventually_gt_atTop 0] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  calc
    _ ≤ ‖coeff a w (n + 1)‖ / n :=
      div_le_div_of_nonneg_left (norm_nonneg _) hn' (by linarith)
    _ ≤ (C * (n : ℝ) ^ (a.re - w.re)) / n := by gcongr
    _ = _ := by rw [Real.rpow_sub hn' (a.re - w.re) 1, Real.rpow_one, mul_div_assoc]

private lemma column {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (∏ j ∈ range (n + 2), (w + k + j))⁻¹)
      ((∏ j ∈ range (n + 1), (w + j))⁻¹ / (n + 1 : ℂ)) := by
  let f (k : ℕ) := (∏ j ∈ range (n + 1), (w + k + j))⁻¹ / ((n : ℂ) + 1)
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hstep (k : ℕ) : (∏ j ∈ range (n + 2), (w + k + j))⁻¹ = f k - f (k + 1) := by
    have hx : 0 < (w + k).re := by simp only [Complex.add_re, Complex.natCast_re]; positivity
    have hx' : 0 < (w + k + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      positivity
    have h : (∏ j ∈ range (n + 1), (w + k + 1 + j)) * (w + k) =
        (∏ j ∈ range (n + 1), (w + k + j)) * (w + k + (n + 1 : ℕ)) := by
      calc
        _ = ∏ j ∈ range (n + 2), (w + k + j) := by
          conv_rhs => rw [prod_range_succ']
          simp only [Nat.cast_zero, add_zero]
          congr 1
          exact prod_congr rfl fun j _ ↦ by push_cast; ring
        _ = _ := prod_range_succ _ _
    dsimp [f]
    simp only [Nat.cast_succ]
    rw [prod_range_succ]
    have hlast : w + k + (n + 1 : ℕ) ≠ 0 := by
      have hh := den_ne hx (n + 2)
      rw [prod_range_succ] at hh
      exact (mul_ne_zero_iff.mp hh).2
    have hp := den_ne hx (n + 1)
    have hp' := den_ne hx' (n + 1)
    simp only [Nat.cast_succ, add_assoc] at h hp hp' hlast ⊢
    field_simp [hn, hp, hp', hlast]
    linear_combination -h
  have hzero : Tendsto f atTop (𝓝 0) := by
    have h (j : ℕ) : Tendsto (fun k : ℕ ↦ (w + k + j)⁻¹) atTop (𝓝 0) := by
      have hbound (k : ℕ) : ‖(w + k + j)⁻¹‖ ≤ (w.re + k + j)⁻¹ := by
        rw [norm_inv, ← one_div, ← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        simpa using Complex.re_le_norm (w + k + j)
      apply squeeze_zero_norm hbound
      exact tendsto_inv_atTop_zero.comp <|
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    simpa [f, prod_inv_distrib] using
      (tendsto_finsetProd (range (n + 1)) (fun j _ ↦ h j)).div_const (n + 1 : ℂ)
  have hs : Summable (fun k : ℕ ↦ (∏ j ∈ range (n + 2), (w + k + j))⁻¹) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(n + 2 : ℝ))) := by
      exact Real.summable_nat_rpow.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    apply hp.of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [norm_inv, norm_prod, Real.rpow_neg (by positivity)]
    rw [show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    have hprod : 0 < ∏ j ∈ range (n + 2), ‖w + k + j‖ := by
      rw [← norm_prod]
      exact norm_pos_iff.mpr (den_ne (w := w + k)
        (by simp only [Complex.add_re, Complex.natCast_re]; positivity) (n + 2))
    apply (inv_le_inv₀ hprod (pow_pos (Nat.cast_pos.mpr hk) _)).mpr
    calc
      (k : ℝ) ^ (n + 2) = ∏ j ∈ range (n + 2), (k : ℝ) := by simp
      _ ≤ ∏ j ∈ range (n + 2), ‖w + k + j‖ := by
        apply prod_le_prod₀ (fun _ _ ↦ by positivity)
        intro j hj
        have hh := Complex.re_le_norm (w + k + j)
        simp only [Complex.add_re, Complex.natCast_re] at hh
        linarith [Nat.cast_nonneg (α := ℝ) j]
  apply hs.hasSum_iff_tendsto_nat.mpr
  simp_rw [hstep, sum_range_sub' f]
  simpa [f] using (tendsto_const_nhds (x := f 0)).sub hzero

private noncomputable def term (a w : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ range (n + 1), (a + j)) / (∏ j ∈ range (n + 2), (w + j))

private lemma column_sum (a : ℂ) {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    HasSum (fun k : ℕ ↦ term a (w + k) n) (coeff a w (n + 1) / ((n : ℂ) + 1)) := by
  simpa [term, coeff, div_eq_mul_inv, mul_assoc] using
    (column hw n).mul_left (∏ j ∈ range (n + 1), (a + j))

private lemma row_sum {a w : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (hw : 0 < w.re)
    (haw : a.re < w.re) (hs : Summable (term a w)) :
    HasSum (term a w) (1 / (w - a) - 1 / w) := by
  have hwa : w - a ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.zero_re] at h
    linarith
  have hstep (n : ℕ) : term a w n =
      coeff a w (n + 1) / (w - a) - coeff a w (n + 2) / (w - a) := by
    simp only [coeff, term, prod_range_succ _ (n + 1)]
    have hlast : w + (n + 1 : ℕ) ≠ 0 := by
      have h := den_ne hw (n + 2)
      rw [prod_range_succ] at h
      exact (mul_ne_zero_iff.mp h).2
    field_simp [hwa, den_ne hw (n + 1), hlast]
    ring
  apply hs.hasSum_iff_tendsto_nat.mpr
  simp_rw [hstep, sum_range_sub' (fun n ↦ coeff a w (n + 1) / (w - a))]
  have hl := (tendsto_const_nhds (x := coeff a w 1 / (w - a))).sub
    ((coeff_limit ha hw haw).div_const (w - a))
  have hw' : w ≠ 0 := by simpa using den_ne hw 1
  convert hl using 2
  simp [coeff]
  field_simp [hwa, hw']
  ring

private lemma double_summable {a w : ℂ} (ha : ∀ m : ℕ, a ≠ -m)
    (hw : 0 < w.re) (haw : a.re < w.re) :
    Summable (fun p : ℕ × ℕ ↦ ‖term a (w + p.2) p.1‖) := by
  let b := w.re
  let f (n k : ℕ) : ℝ := ‖∏ j ∈ range (n + 1), (a + j)‖ *
    (∏ j ∈ range (n + 2), (b + k + j))⁻¹
  have hb : 0 < b := hw
  have hcol (n : ℕ) : HasSum (f n) ‖coeff a (b : ℂ) (n + 1) / ((n : ℂ) + 1)‖ := by
    have hreal : HasSum (fun k : ℕ ↦ (∏ j ∈ range (n + 2), (b + k + j))⁻¹)
        ((∏ j ∈ range (n + 1), (b + j))⁻¹ / ((n : ℝ) + 1)) := by
      apply Complex.hasSum_ofReal.mp
      simpa using column (w := (b : ℂ)) (by simpa using hb) n
    have he (j : ℕ) : ‖(b : ℂ) + j‖ = b + j := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    have hresult : ‖coeff a (b : ℂ) (n + 1) / ((n : ℂ) + 1)‖ =
        ‖∏ j ∈ range (n + 1), (a + j)‖ *
          ((∏ j ∈ range (n + 1), (b + j))⁻¹ / ((n : ℝ) + 1)) := by
      simp only [coeff, norm_div, norm_prod, he, hn]
      ring
    rw [hresult]
    exact hreal.mul_left ‖∏ j ∈ range (n + 1), (a + j)‖
  have hnonneg (p : ℕ × ℕ) : 0 ≤ f p.1 p.2 := by dsimp [f]; positivity
  have hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun n ↦ (hcol n).summable, ?_⟩
    simpa only [(hcol _).tsum_eq] using
      (coeff_summable (w := (b : ℂ)) ha (by simpa using hb) (by simpa using haw)).norm
  apply hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro p
  rw [term, norm_div]
  dsimp [f]
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  rw [norm_prod]
  apply prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro j hj
  have h := Complex.re_le_norm (w + p.2 + j)
  simpa only [Complex.add_re, Complex.natCast_re, b] using h

private lemma expansion {a w : ℂ} (ha : ∀ m : ℕ, a ≠ -m)
    (hw : 0 < w.re) (haw : a.re < w.re) :
    ∑' n : ℕ, coeff a w (n + 1) / ((n : ℂ) + 1) =
      Complex.digamma w - Complex.digamma (w - a) := by
  have hnorm := double_summable ha hw haw
  have hs := hnorm.of_norm
  have hrow (k : ℕ) := row_sum (a := a) (w := w + k) ha
    (by simp only [Complex.add_re, Complex.natCast_re]; positivity)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    (hs.prod_symm.prod_factor k)
  have h := Summable.tsum_comm (f := fun n k : ℕ ↦ term a (w + k) n) hs
  simp_rw [(column_sum a hw _).tsum_eq, (hrow _).tsum_eq] at h
  rw [← h]
  have hu : 0 < (w - a).re := by simp; linarith
  have hp (s : ℂ) (hpos : 0 < s.re) (m : ℕ) : s ≠ -m := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := (Complex.hasSum_digamma_series (w + 1) (by simp; linarith)).sub
    (Complex.hasSum_digamma_series (w - a + 1) (by simp; linarith))
  rw [Complex.digamma_apply_add_one _ (hp w hw),
    Complex.digamma_apply_add_one _ (hp (w - a) hu)] at hd
  have hgap : HasSum (fun k : ℕ ↦ 1 / (w - a + k) - 1 / (w + k))
      (Complex.digamma w - Complex.digamma (w - a)) := by
    rw [← hasSum_nat_add_iff' 1]
    convert hd.congr_fun (g := fun k : ℕ ↦
      1 / (w - a + (k + 1 : ℕ)) - 1 / (w + (k + 1 : ℕ)))
      (fun k ↦ by unfold Complex.digammaSeriesTerm; push_cast; ring_nf) using 1
    simp only [sum_range_one, Nat.cast_zero, add_zero, one_div]
    ring
  convert hgap.tsum_eq using 2
  funext k
  ring_nf


/-- **Adegoke–Frontczak series for the tangent.** For every complex number $z$ with
$-\frac12 < \operatorname{Re} z < \frac12$,
$$
\sum_{n \ge 0} \frac{2^{n+1}}{n+1} \prod_{j=0}^{n} \frac{2z - j}{2z - (2j+1)} = -\pi \tan(\pi z).
$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 2 (`integers-2025-A18-thm-2`). -/
public theorem tsum_two_pow_prod_eq_neg_pi_mul_tan {z : ℂ} (hz₁ : -1 / 2 < z.re)
    (hz₂ : z.re < 1 / 2) :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1), (2 * z - j) / (2 * z - (2 * j + 1)) =
      -(Real.pi : ℂ) * Complex.tan (Real.pi * z) := by
  by_cases hz0 : z = 0
  · subst z
    have hp (n : ℕ) : (∏ j ∈ range (n + 1),
        (2 * (0 : ℂ) - j) / (2 * 0 - (2 * j + 1))) = 0 :=
      prod_eq_zero (show 0 ∈ range (n + 1) from mem_range.mpr (Nat.succ_pos n)) (by norm_num)
    simp_rw [hp]
    simp
  let a : ℂ := -2 * z
  let w : ℂ := 1 / 2 - z
  have hw : 0 < w.re := by dsimp [w]; simp; linarith
  have haw : a.re < w.re := by dsimp [a, w]; simp; linarith
  have ha (m : ℕ) : a ≠ -m := by
    intro he
    by_cases hm : m = 0
    · subst m
      apply hz0
      dsimp [a] at he
      linear_combination (-1 / 2 : ℂ) * he
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hh := congrArg Complex.re he
      dsimp [a] at hh
      simp at hh
      linarith
  have hterm (n : ℕ) : (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
      ∏ j ∈ range (n + 1), (2 * z - j) / (2 * z - (2 * j + 1)) =
      coeff a w (n + 1) / ((n : ℂ) + 1) := by
    have hfactor (j : ℕ) : (a + j) / (w + j) =
        2 * ((2 * z - j) / (2 * z - (2 * j + 1))) := by
      have hwj : w + j ≠ 0 := by
        intro he
        have hh := congrArg Complex.re he
        simp at hh
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have he : 2 * z - (2 * (j : ℂ) + 1) = -2 * (w + j) := by dsimp [w]; ring
      rw [he]
      dsimp [a]
      field_simp [hwj]
      ring
    rw [coeff, ← prod_div_distrib]
    simp_rw [hfactor]
    rw [prod_mul_distrib, prod_const, card_range]
    ring
  have hsum := expansion ha hw haw
  have harg : w - a = 1 - w := by dsimp [w, a]; ring
  rw [harg] at hsum
  have hwint (k : ℤ) : w ≠ k := by
    intro he
    have hh := congrArg Complex.re he
    have hw1 : w.re < 1 := by dsimp [w]; simp; linarith
    simp at hh
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  rw [Complex.digamma_one_sub hwint] at hsum
  have hc : Complex.cot (Real.pi * w) = Complex.tan (Real.pi * z) := by
    rw [show (Real.pi : ℂ) * w = Real.pi / 2 - Real.pi * z by dsimp [w]; ring,
      Complex.cot_eq_cos_div_sin, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub,
      Complex.tan_eq_sin_div_cos]
  rw [hc] at hsum
  calc
    _ = ∑' n : ℕ, coeff a w (n + 1) / ((n : ℂ) + 1) := tsum_congr hterm
    _ = _ := by linear_combination hsum


end

end MetaMathlibExt
