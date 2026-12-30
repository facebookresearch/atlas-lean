/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.XiGrowth
public import MathlibExt.NumberTheory.RobinCriterion.RobinEnvelope
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Finite disk sums for the logarithmic derivative of xi

Under the Riemann hypothesis there are radii tending to infinity and finite sets of all
positive critical ordinates below each radius such that the disk sums converge for every real
`x > 0` to the real part of the logarithmic derivative of centered xi.
-/

namespace MetaMathlibExt.Robin

/-- Positive imaginary ordinates of zeros of xi on the critical line. -/
public abbrev Ordinate := {t : ℝ // 0 < t ∧ centeredXi (t * Complex.I) = 0}

/-- Multiplicity of the zero of the centered xi function at `t i` for a positive
ordinate `t` on the critical line. -/
@[expose] public noncomputable def multiplicity (t : Ordinate) : ℕ :=
  analyticOrderNatAt centeredXi (t.1 * Complex.I)

private theorem ordinate_finite (A : ℝ) : {t : Ordinate | t.val < A}.Finite := by
  let Z := centeredXi ⁻¹' {0}
  have hA : AnalyticOnNhd ℂ centeredXi Set.univ :=
    fun x _ => differentiable_centeredXi.analyticAt x
  have hz : Zᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete centeredXi_zero_ne
  have hzd : IsClosed Z ∧ IsDiscrete Z := by simpa using mem_codiscrete'.mp hz
  have hfin := ((isCompact_closedBall (0 : ℂ) A).inter_right hzd.1).finite
    (hzd.2.mono Set.inter_subset_right)
  refine hfin.of_injOn (f := fun t : Ordinate => (t.val : ℂ) * Complex.I) ?_ ?_
  · intro t ht
    refine ⟨mem_closedBall_zero_iff.mpr ?_, t.property.2⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg t.property.1.le]
    exact le_of_lt ht
  · intro t _ u _ h
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h))

private theorem choose_radii :
    ∃ (R : ℕ → ℝ) (S : ℕ → Finset Ordinate),
      Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ n t, t ∈ S n ↔ t.val < R n) ∧ ∀ n (t : Ordinate), t.val ≠ R n := by
  classical
  have aux (n : ℕ) : ∃ R : ℝ, n < R ∧ ∀ t : Ordinate, t.val ≠ R := by
    obtain ⟨R, hR, hnot⟩ := (Set.Ioo_infinite (by linarith : (n : ℝ) < n + 1)).exists_notMem_finite
      ((ordinate_finite (n + 1)).image Subtype.val)
    exact ⟨R, hR.1, fun t he => hnot ⟨t, he.trans_lt hR.2, he⟩⟩
  choose R hR hR' using aux
  exact ⟨R, fun n => (ordinate_finite (R n)).toFinset,
    Filter.tendsto_atTop_mono (fun n => (hR n).le) tendsto_natCast_atTop_atTop,
    by simp, hR'⟩

private theorem on_axis (rh : RiemannHypothesis) {z : ℂ} (hz : centeredXi z = 0) :
    ∃ t : Ordinate, t.val = ‖z‖ ∧ z ^ 2 + (t.val : ℂ) ^ 2 = 0 := by
  let u := 1 / 2 + z
  have h : RiemannXi.riemannXi u = 0 := hz
  obtain ⟨hp, hu⟩ := RiemannXi.riemannXi_mem_strip h
  have h0 : u ≠ 0 := by rintro he; rw [he] at hp; simp at hp
  have h1 : u ≠ 1 := by rintro he; rw [he] at hu; simp at hu
  have hl : riemannZeta u = 0 := by
    rw [xi_factor hp h1] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero))).resolve_left
        (Complex.Gammaℝ_ne_zero_of_re_pos hp)
  have hh := rh u hl (by
    rintro ⟨n, he⟩
    rw [he] at hp
    simp at hp
    linarith [Nat.cast_nonneg (α := ℝ) n]) h1
  have hr : z.re = 0 := by simpa [u] using hh
  have hm : (z.im : ℂ) * Complex.I = z := by simpa [hr] using Complex.re_add_im z
  have he : ‖z‖ = |z.im| := by
    calc
      _ = ‖(z.im : ℂ) * Complex.I‖ := by rw [hm]
      _ = _ := by simp
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; exact centeredXi_zero_ne hz)
  have hroot : centeredXi (‖z‖ * Complex.I) = 0 := by
    rw [he]
    rcases le_total 0 z.im with hi | hi
    · rwa [abs_of_nonneg hi, hm]
    · rwa [abs_of_nonpos hi, Complex.ofReal_neg, neg_mul, hm, centeredXi_even]
  refine ⟨⟨‖z‖, hpos, hroot⟩, rfl, ?_⟩
  change z ^ 2 + (‖z‖ : ℂ) ^ 2 = 0
  rw [he, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  calc
    _ = ((z.im : ℂ) * Complex.I) ^ 2 + (z.im : ℂ) ^ 2 := by rw [hm]
    _ = 0 := by rw [mul_pow, Complex.I_sq]; ring

private theorem logDeriv_factor {R t x : ℝ} (hr : 0 < R) (ht : 0 < t) (hx : 0 < x) :
    pairFactor R t x ≠ 0 ∧ DifferentiableAt ℂ (pairFactor R t) x ∧
      logDeriv (pairFactor R t) x =
        ((2 * x / (x ^ 2 + t ^ 2) - 2 * x * t ^ 2 / (R ^ 4 + t ^ 2 * x ^ 2) : ℝ) : ℂ) := by
  let a := fun z : ℂ => z ^ 2 + (t : ℂ) ^ 2
  let b := fun z : ℂ => (R : ℂ) ^ 4 + (t : ℂ) ^ 2 * z ^ 2
  have ha : a x ≠ 0 := by
    dsimp [a]
    exact_mod_cast (show x ^ 2 + t ^ 2 ≠ 0 by positivity)
  have hb : b x ≠ 0 := by
    dsimp [b]
    exact_mod_cast (show R ^ 4 + t ^ 2 * x ^ 2 ≠ 0 by positivity)
  have hR : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (show R ^ 2 ≠ 0 by positivity)
  have da : HasDerivAt a (2 * (x : ℂ)) x := by
    simpa [a] using ((hasDerivAt_id' (x : ℂ)).pow 2).add_const ((t : ℂ) ^ 2)
  have db : HasDerivAt b ((t : ℂ) ^ 2 * (2 * (x : ℂ))) x := by
    simpa [b] using (((hasDerivAt_id' (x : ℂ)).pow 2).const_mul ((t : ℂ) ^ 2)).const_add
      ((R : ℂ) ^ 4)
  have dc := da.const_mul ((R : ℂ) ^ 2)
  refine ⟨div_ne_zero (mul_ne_zero hR ha) hb, (dc.div db hb).differentiableAt, ?_⟩
  change logDeriv ((fun z => (R : ℂ) ^ 2 * a z) / b) x = _
  rw [logDeriv_div (f := fun z => (R : ℂ) ^ 2 * a z) (x : ℂ) (mul_ne_zero hR ha) hb
      dc.differentiableAt db.differentiableAt,
    logDeriv_const_mul _ _ hR, logDeriv_apply, logDeriv_apply, da.deriv, db.deriv]
  dsimp [a, b]
  push_cast
  ring

private theorem logDeriv_product {R x : ℝ} (hr : 0 < R) (hx : 0 < x)
    (S : Finset Ordinate) :
    let B := diskProduct centeredXi R (S.image Subtype.val)
    B x ≠ 0 ∧ DifferentiableAt ℂ B x ∧ (logDeriv B x).re =
      ∑ t ∈ S, (multiplicity t : ℝ) * (2 * x / (x ^ 2 + t.val ^ 2) -
        2 * x * t.val ^ 2 / (R ^ 4 + t.val ^ 2 * x ^ 2)) := by
  classical
  let g := fun t : Ordinate => pairFactor R t.val ^ multiplicity t
  have he : diskProduct centeredXi R (S.image Subtype.val) = ∏ t ∈ S, g t :=
    Finset.prod_image Subtype.val_injective.injOn
  have hn (t : Ordinate) (_ : t ∈ S) : g t x ≠ 0 := by
    exact pow_ne_zero _ (logDeriv_factor hr t.property.1 hx).1
  have hd (t : Ordinate) (_ : t ∈ S) : DifferentiableAt ℂ (g t) x :=
    (logDeriv_factor hr t.property.1 hx).2.1.pow _
  dsimp only
  rw [he]
  refine ⟨by rw [Finset.prod_apply]; exact Finset.prod_ne_zero_iff.mpr hn, ?_, ?_⟩
  · exact DifferentiableAt.finsetProd hd
  rw [logDeriv_prod hn hd, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  change (logDeriv (fun z => pairFactor R t.val z ^ multiplicity t) x).re = _
  obtain ⟨_, hd', hh⟩ := logDeriv_factor hr t.property.1 hx
  rw [logDeriv_fun_pow hd', hh, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- The real logarithmic derivative contribution of a paired factor at the positive
real argument `x`, weighted by multiplicity when the ordinate lies inside radius `R`.
The rational expression is defined at all real `R` and `x`. -/
@[expose] public noncomputable def diskTerm (R x : ℝ) (t : Ordinate) : ℝ :=
  multiplicity t * (2 * x / (x ^ 2 + t.val ^ 2) -
    2 * x * t.val ^ 2 / (R ^ 4 + t.val ^ 2 * x ^ 2))

private theorem disk_error (rh : RiemannHypothesis) {R x : ℝ} (hR : 1 < R)
    (hx : 0 < x) (hxr : x < R / 4)
    (hg : ∀ z : ℂ, ‖z‖ = R → ‖centeredXi z‖ ≤ Real.exp (4 * R * Real.log R) * ‖centeredXi 0‖)
    (S : Finset Ordinate) (hs : ∀ t : Ordinate, t ∈ S ↔ t.val < R)
    (hn : ∀ t : Ordinate, t.val ≠ R) :
    dist (∑ t ∈ S, diskTerm R x t) (logDeriv centeredXi x).re ≤
      128 * x * (Real.log R / R) := by
  have hr : 0 < R := one_pos.trans hR
  have hm : 0 < 4 * R * Real.log R := by have := Real.log_pos hR; positivity
  have hS : ∀ t ∈ S.image Subtype.val, 0 < t ∧ t < R := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u.property.1, (hs u).mp hu⟩
  have hZ (z : ℂ) (hz : ‖z‖ ≤ R) (h : centeredXi z = 0) :
      ∃ t ∈ S.image Subtype.val, z ^ 2 + (t : ℂ) ^ 2 = 0 := by
    obtain ⟨t, ht, hq⟩ := on_axis rh h
    have hlt := (ht.trans_le hz).lt_of_ne (hn t)
    exact ⟨t.val, Finset.mem_image_of_mem _ ((hs t).mpr hlt), hq⟩
  obtain ⟨q, L, hq, hf, _, _, _, hL, he⟩ := exists_disk_envelope differentiable_centeredXi
    centeredXi_even centeredXi_zero_ne hr hm hS hZ hg
  let B := diskProduct centeredXi R (S.image Subtype.val)
  have hxR : ‖(x : ℂ)‖ < R := by rw [Complex.norm_of_nonneg hx.le]; linarith
  obtain ⟨hB, hd, hsum⟩ := logDeriv_product hr hx S
  have hEq : centeredXi =ᶠ[nhds (x : ℂ)] q * B := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxR)] with z hz
    exact (hf z (mem_ball_zero_iff.mp hz).le).2
  have h := (logDeriv_congr_nhds hEq).eq_of_nhds
  rw [logDeriv_mul _ (hf _ hxR.le).1 hB (hq _ (mem_closedBall_zero_iff.mpr hxR.le)).differentiableAt
    hd, ← (hL _ hxR).1.deriv] at h
  change dist (∑ t ∈ S, diskTerm R x t) _ ≤ _
  change (logDeriv B x).re = ∑ t ∈ S, diskTerm R x t at hsum
  rw [h, Complex.add_re, ← hsum, dist_comm, Real.dist_eq, add_sub_cancel_right]
  apply (Complex.abs_re_le_norm _).trans
  apply (he x (by rwa [Complex.norm_of_nonneg hx.le])).trans_eq
  rw [Complex.norm_of_nonneg hx.le]
  field_simp
  ring

/-- Under the Riemann hypothesis there exist radii `R n` tending to infinity and finite sets
`S n` consisting exactly of the positive critical ordinates strictly below `R n`, such that
for every `x > 0` the sums of `diskTerm (R n) x` over `S n` converge to the real part of the
logarithmic derivative of centered xi at `x`. -/
public theorem exists_disk_sums (rh : RiemannHypothesis) :
    ∃ (R : ℕ → ℝ) (S : ℕ → Finset Ordinate),
      Filter.Tendsto R Filter.atTop Filter.atTop ∧ (∀ n t, t ∈ S n ↔ t.val < R n) ∧
      ∀ x : ℝ, 0 < x → Filter.Tendsto (fun n => ∑ t ∈ S n, diskTerm (R n) x t)
        Filter.atTop (nhds (logDeriv centeredXi x).re) := by
  obtain ⟨R, S, hR, hs, hn⟩ := choose_radii
  refine ⟨R, S, hR, hs, fun x hx => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hlog : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have he : Filter.Tendsto (fun n => 128 * x * (Real.log (R n) / R n)) Filter.atTop (nhds 0) := by
    simpa using (hlog.comp hR).const_mul (128 * x)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [hR.eventually (Filter.eventually_gt_atTop 1),
    hR.eventually (Filter.eventually_gt_atTop (4 * x)), hR.eventually centeredXi_growth]
    with n hr hxr hg
  exact disk_error rh hr hx (by linarith) hg (S n) (hs n) (hn n)

end MetaMathlibExt.Robin
