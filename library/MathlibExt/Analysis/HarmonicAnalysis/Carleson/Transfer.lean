/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Forest
public import MathlibExt.Analysis.Fourier.Fejer
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# From the finite maximal estimate to almost-everywhere convergence on one period

Translate the sample grid and integrate over the translation. Apply the resulting
estimate to the Fourier coefficients outside a growing symmetric interval.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Finset
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- Symmetric polynomial for an arbitrary coefficient sequence. -/
def polynomial (a : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc (-(N : ℤ)) N, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- Absolute maximum over the first `B + 1` symmetric sums. -/
def envelope (a : ℤ → ℂ) (B : ℕ) (x : ℝ) : ℝ :=
  (range (B + 1)).sup' (nonempty_range_iff.mpr (by omega)) fun n => ‖polynomial a n x‖

/-- Integrated maximal inequality for symmetric Fourier polynomials. -/
def IntegralBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ) (a : ℤ → ℂ),
  (∫ x in (0 : ℝ)..2 * Real.pi, envelope a B x) ≤ C * Real.sqrt (energy B a)

private theorem continuous_polynomial (a : ℤ → ℂ) (N : ℕ) : Continuous (polynomial a N) := by
  unfold polynomial
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)

/-- Periodicity of the symmetric polynomial, including its constant term. -/
theorem polynomial_periodic (a : ℤ → ℂ) (N : ℕ) :
    Function.Periodic (polynomial a N) (2 * Real.pi) := by
  intro x
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show Complex.I * (n : ℂ) * (2 * Real.pi) = n * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem continuous_envelope (a : ℤ → ℂ) (B : ℕ) : Continuous (envelope a B) := by
  have hc := Continuous.finset_sup' (s := range (B + 1)) (f := fun i x => ‖polynomial a i x‖)
    (nonempty_range_iff.mpr (by omega)) (fun i _ => (continuous_polynomial a i).norm)
  have he : envelope a B = (range (B + 1)).sup' (nonempty_range_iff.mpr (by omega))
      (fun i x => ‖polynomial a i x‖) := by
    ext x; rw [Finset.sup'_apply]; rfl
  rwa [he]

private theorem periodic_envelope (a : ℤ → ℂ) (B : ℕ) : Function.Periodic (envelope a B)
    (2 * Real.pi) := by
  intro x
  simp only [envelope, polynomial_periodic a _ x]

private def angle {D : ℕ} (x : Point D) : ℝ := 2 * Real.pi * x.val / width (D + 6)

private def translate (a : ℤ → ℂ) (y : ℝ) (n : ℤ) : ℂ :=
  a n * Complex.exp (Complex.I * (n : ℂ) * y)

private theorem energy_translate (a : ℤ → ℂ) (B : ℕ) (y : ℝ) :
    energy B (translate a y) = energy B a := by
  refine sum_congr rfl fun n _ => ?_
  rw [translate, norm_mul, show Complex.I * (n : ℂ) * y = Complex.I * ↑((n : ℝ) * y) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem polynomial_grid {D B N : ℕ} (hN : N ≤ B) (a : ℤ → ℂ) (x : Point D) (y : ℝ) :
    polynomial a N (y + angle x) = gridPrefix B (translate a y) (N + 1 : ℤ) x -
      gridPrefix B (translate a y) (-(N : ℤ)) x := by
  have hw (n : ℤ) : wave n x = Complex.exp (Complex.I * (n : ℂ) * angle x) := by
    rw [wave, show (n : Point D) * x = ↑(n * (x.val : ℤ)) by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
    unfold angle; congr 1; push_cast; ring
  have hs : (Icc (-(B : ℤ)) B).filter (fun n => n < (N + 1 : ℤ)) =
      Icc (-(N : ℤ)) N ∪ (Icc (-(B : ℤ)) B).filter (fun n => n < -(N : ℤ)) := by
    ext n; simp only [mem_filter, mem_Icc, mem_union]; omega
  have hd : Disjoint (Icc (-(N : ℤ)) N) ((Icc (-(B : ℤ)) B).filter (fun n => n < -(N : ℤ))) := by
    exact disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2.not_ge (mem_Icc.mp hi).1
  rw [gridPrefix, gridPrefix, hs, sum_union hd, add_sub_cancel_right]
  refine sum_congr rfl fun n _ => ?_
  rw [translate, hw, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc (a n)]

private theorem envelope_grid {C : ℝ} (h : ∀ {B D : ℕ}, Fits B D →
    ∀ (a : ℤ → ℂ) (m : Point D → ℤ), (∀ x, m x ∈ Icc (-(B : ℤ)) ((B : ℤ) + 1)) →
    mass univ (fun x => ‖gridPrefix B a (m x) x‖) ≤ C * Real.sqrt (energy B a))
    {B D : ℕ} (hfit : Fits B D) (a : ℤ → ℂ) (y : ℝ) :
    mass (D := D) univ (fun x => envelope a B (y + angle x)) ≤ 2 * C * Real.sqrt (energy B a) := by
  have hmax (x : Point D) : ∃ N ≤ B,
      envelope a B (y + angle x) = ‖polynomial a N (y + angle x)‖ := by
    obtain ⟨N, hN, he⟩ := exists_mem_eq_sup' (s := range (B + 1))
      (nonempty_range_iff.mpr (by omega)) (fun i => ‖polynomial a i (y + angle x)‖)
    exact ⟨N, Nat.le_of_lt_succ (mem_range.mp hN), he⟩
  choose N hN he using hmax
  have hu := h hfit (translate a y) (fun x => (N x + 1 : ℤ)) (by
    intro x; have := hN x; rw [mem_Icc]; omega)
  have hl := h hfit (translate a y) (fun x => -(N x : ℤ)) (by
    intro x; have := hN x; rw [mem_Icc]; omega)
  rw [energy_translate] at hu hl
  apply le_trans _ ((add_le_add hu hl).trans_eq (by ring))
  rw [mass, mass, mass, ← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
  exact sum_le_sum fun x _ => by rw [he, polynomial_grid (hN x)]; exact norm_sub_le _ _

/-- Averaging translates of a single sufficiently fine grid gives the integral estimate. -/
theorem integralBound (h : GridBound) : IntegralBound := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨2 * Real.pi * (2 * C), by positivity, ?_⟩
  intro B a
  obtain ⟨D, hd⟩ : ∃ D, Fits B D := by
    let k := 4 * B + 12
    have hk : k < width k := Nat.lt_two_pow_self
    exact ⟨k, by unfold k; omega, by unfold k at *; omega⟩
  let F := fun (x : Point D) (y : ℝ) => envelope a B (y + angle x)
  have hc (x : Point D) : Continuous (F x) :=
    (continuous_envelope a B).comp (continuous_id.add continuous_const)
  have he (x : Point D) : (∫ y in (0 : ℝ)..2 * Real.pi, F x y) =
      ∫ y in (0 : ℝ)..2 * Real.pi, envelope a B y := by
    unfold F
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi)]
    simpa only [zero_add] using (periodic_envelope a B).intervalIntegral_add_eq (angle x) 0
  have hcont : Continuous (fun y => len (D + 6) * ∑ x, F x y) :=
    continuous_const.mul (continuous_finsetSum _ (fun x _ => hc x))
  have hi := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hcont.intervalIntegrable _ _) (intervalIntegrable_const (c := 2 * C * Real.sqrt (energy B a)))
    (fun y _ => envelope_grid hbound hd a y)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (f := F) (fun x _ => (hc x).intervalIntegrable _ _), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hi
  simp_rw [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul, len,
    inv_mul_cancel_left₀ (by positivity : (width (D + 6) : ℝ) ≠ 0)] at hi
  exact hi.trans_eq (by ring)

local notation "μ₀" => volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
local notation "T₀" => (2 * Real.pi)

private theorem integrable_poly (a : ℤ → ℂ) (M : ℕ) : MemLp (polynomial a M) 2 μ₀ := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_polynomial a M).aestronglyMeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    (((continuous_polynomial a M).norm.pow 2).intervalIntegrable _ _)

private theorem coeff_int (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos f n = (1 / T₀) •
      ∫ x in (0 : ℝ)..T₀, (fourier (-n) (x : AddCircle T₀) : ℂ) * f x := by
  simpa only [smul_eq_mul, fourier_coe_apply, sub_zero] using
    fourierCoeffOn_eq_integral f n Real.two_pi_pos

private theorem coeff_poly (a : ℤ → ℂ) (M : ℕ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (polynomial a M) n =
      if n ∈ Icc (-(M : ℤ)) M then a n else 0 := by
  let : Fact (0 < T₀) := ⟨Real.two_pi_pos⟩
  let χ := fun k : ℤ => fun x : ℝ => (fourier k (x : AddCircle T₀) : ℂ)
  have hc (k : ℤ) : Continuous (χ k) := (fourier k).continuous.comp (AddCircle.continuous_mk' _)
  have he (k : ℤ) : (1 / T₀) • (∫ x in (0 : ℝ)..T₀, χ (-n) x * χ k x) =
      if n = k then (1 : ℂ) else 0 := by
    have hh := congrFun (fourierCoeff_fourier (T := T₀) k) n
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Pi.single_apply] at hh
    simpa only [χ, smul_eq_mul, eq_comm] using hh
  have hf : polynomial a M = fun x => ∑ k ∈ Icc (-(M : ℤ)) M, a k * χ k x := by
    funext x; simp only [polynomial, χ, fourier_coe_two_pi]
  rw [coeff_int, hf]
  simp only [mul_sum]
  change (1 / T₀) • (∫ x in (0 : ℝ)..T₀, ∑ k ∈ Icc (-(M : ℤ)) M,
    χ (-n) x * (a k * χ k x)) = _
  rw [intervalIntegral.integral_finsetSum (f := fun k x => χ (-n) x * (a k * χ k x))
    (fun k _ => ((hc _).mul (continuous_const.mul (hc _))).intervalIntegrable _ _), smul_sum]
  have hterm (k : ℤ) : (1 / T₀) • (∫ x in (0 : ℝ)..T₀, χ (-n) x * (a k * χ k x)) =
      if n = k then a k else 0 := by
    simp_rw [mul_left_comm _ (a k)]
    rw [intervalIntegral.integral_const_mul, ← mul_smul_comm, he]
    split <;> simp
  simp_rw [hterm, sum_ite_eq]

private theorem coeff_remainder {f : ℝ → ℂ} (hf : MemLp f 2 μ₀) (M : ℕ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (f - fourierPartialSum f M) n =
      if n ∈ Icc (-(M : ℤ)) M then 0 else fourierCoeffOn Real.two_pi_pos f n := by
  let : Fact (0 < T₀) := ⟨Real.two_pi_pos⟩
  have hp : MemLp (fourierPartialSum f M) 2 μ₀ := integrable_poly _ _
  have hint (g : ℝ → ℂ) (hg : MemLp g 2 μ₀) :
      IntervalIntegrable (fun x : ℝ => (fourier (-n) (x : AddCircle T₀) : ℂ) * g x)
        volume 0 T₀ := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      (hg.integrable (by norm_num))
    exact hi.continuousOn_mul (((fourier (-n)).continuous.comp
      (AddCircle.continuous_mk' _)).continuousOn)
  have he : fourierCoeffOn Real.two_pi_pos (f - fourierPartialSum f M) n =
      fourierCoeffOn Real.two_pi_pos f n -
        fourierCoeffOn Real.two_pi_pos (fourierPartialSum f M) n := by
    simp only [coeff_int, Pi.sub_apply, mul_sub]
    rw [intervalIntegral.integral_sub (hint _ hf) (hint _ hp), smul_sub]
  rw [he, show fourierPartialSum f M = polynomial (fourierCoeffOn Real.two_pi_pos f) M from rfl,
    coeff_poly]
  split <;> simp

/-- Mean square of the Fourier remainder tends to zero. -/
private theorem mean_sq_tendsto {f : ℝ → ℂ} (hf : MemLp f 2 μ₀) :
    Tendsto (fun N => ∫ x in (0 : ℝ)..2 * Real.pi, ‖fourierPartialSum f N x - f x‖ ^ 2)
      atTop (𝓝 0) := by
  let c := fourierCoeffOn Real.two_pi_pos f
  let L := T₀⁻¹ * ∫ x in (0 : ℝ)..T₀, ‖f x‖ ^ 2
  have hs : HasSum (fun n : ℤ => ‖c n‖ ^ 2) L := by
    simpa only [sub_zero, smul_eq_mul] using hasSum_sq_fourierCoeffOn Real.two_pi_pos hf
  have hconv : Tendsto (fun M : ℕ => energy M c) atTop (𝓝 L) :=
    hs.comp (Finset.tendsto_Icc_neg (R := ℤ))
  have hrem := (tendsto_const_nhds (x := L) |>.sub hconv).const_mul T₀
  rw [sub_self, mul_zero] at hrem
  refine hrem.congr fun M => ?_
  let g := f - fourierPartialSum f M
  have hg : MemLp g 2 μ₀ := hf.sub (integrable_poly c M)
  let d := fourierCoeffOn Real.two_pi_pos g
  let S := Icc (-(M : ℤ)) M
  have hc : HasSum (fun n : ℤ => if n ∈ S then ‖c n‖ ^ 2 else 0) (energy M c) := by
    have h₀ : HasSum (fun n : ℤ => if n ∈ S then ‖c n‖ ^ 2 else 0)
        (∑ n ∈ S, if n ∈ S then ‖c n‖ ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
    rwa [sum_ite_of_true (fun _ hn => hn)] at h₀
  have hd : HasSum (fun n => ‖d n‖ ^ 2) (L - energy M c) := by
    convert hs.sub hc using 1
    funext n
    simp only [d, g, c, coeff_remainder hf, S]
    split <;> simp
  have he := hd.unique (hasSum_sq_fourierCoeffOn Real.two_pi_pos hg)
  change T₀ * (L - energy M c) = _
  rw [he, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  exact intervalIntegral.integral_congr fun x _ =>
    congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev (f x) (fourierPartialSum f M x))

private theorem partial_tail {f : ℝ → ℂ} (hf : MemLp f 2 μ₀) {M N : ℕ} (h : M ≤ N) (x : ℝ) :
    polynomial (fourierCoeffOn Real.two_pi_pos (f - fourierPartialSum f M)) N x =
      fourierPartialSum f N x - fourierPartialSum f M x := by
  have hs : Icc (-(M : ℤ)) M ⊆ Icc (-(N : ℤ)) N := by
    intro n hn; rw [mem_Icc] at hn ⊢; omega
  let F := fun n => fourierCoeffOn Real.two_pi_pos f n * Complex.exp (Complex.I * (n : ℂ) * x)
  have he : (∑ n ∈ Icc (-(N : ℤ)) N, if n ∈ Icc (-(M : ℤ)) M then F n else 0) =
      fourierPartialSum f M x := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]; rfl
  rw [← he, fourierPartialSum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_remainder hf]
  split <;> simp [F]

private theorem max_integral_le {C : ℝ} (hC : 0 < C)
    (hb : ∀ B a, (∫ x in (0 : ℝ)..T₀, envelope a B x) ≤ C * Real.sqrt (energy B a))
    {g : ℝ → ℂ} (hg : MemLp g 2 μ₀) (K : ℕ) :
    (∫ x, envelope (fourierCoeffOn Real.two_pi_pos g) K x ∂μ₀) ≤
      C * Real.sqrt (T₀⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂μ₀) := by
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  apply (hb _ _).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.sqrt_le_sqrt
  have hs := hasSum_sq_fourierCoeffOn Real.two_pi_pos hg
  have he := hs.summable.sum_le_tsum (Icc (-(K : ℤ)) K) (fun i _ => sq_nonneg _)
  rw [hs.tsum_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le, sub_zero, smul_eq_mul] at he
  exact he

private theorem ae_tail {C : ℝ} (hC : 0 < C)
    (hb : ∀ B a, (∫ x in (0 : ℝ)..T₀, envelope a B x) ≤ C * Real.sqrt (energy B a))
    {f : ℝ → ℂ} (hf : MemLp f 2 μ₀) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂μ₀, ∀ᶠ N : ℕ in atTop, dist (fourierPartialSum f N x) (f x) < ε := by
  let bad := {x | ¬∀ᶠ N : ℕ in atTop, dist (fourierPartialSum f N x) (f x) < ε}
  let η := min (ε / 2) ((ε / 2) ^ 2)
  have hη : 0 < η := by unfold η; positivity
  let g := fun M => f - fourierPartialSum f M
  let E := fun M => ∫ x, ‖g M x‖ ^ 2 ∂μ₀
  have he : Tendsto E atTop (𝓝 0) := by
    have h := mean_sq_tendsto hf
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    exact h.congr fun M => integral_congr_ae (ae_of_all _ fun x =>
      congrArg (fun r : ℝ => r ^ 2) (norm_sub_rev (fourierPartialSum f M x) (f x)))
  have hlim := ENNReal.tendsto_ofReal (he.add ((he.const_mul T₀⁻¹).sqrt.const_mul C))
  simp only [mul_zero, Real.sqrt_zero, add_zero, ENNReal.ofReal_zero] at hlim
  have hη' := ENNReal.ofReal_ne_zero_iff.mpr hη
  rw [ae_iff]
  change μ₀ bad = 0
  suffices μ₀ bad * ENNReal.ofReal η ≤ 0 from
    (mul_eq_zero.mp (le_antisymm this bot_le)).resolve_right hη'
  refine ge_of_tendsto hlim (Eventually.of_forall fun M => ?_)
  have hg : MemLp (g M) 2 μ₀ := hf.sub (integrable_poly _ _)
  let c := fourierCoeffOn Real.two_pi_pos (g M)
  let F := fun K x => ‖g M x‖ ^ 2 + envelope c K x
  let A := fun K => {x | ENNReal.ofReal η ≤ ENNReal.ofReal (F K x)}
  have hmono : Monotone A := by
    intro i j hij x hx
    refine le_trans hx (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
    unfold envelope
    apply (sup'_le_iff _ _).mpr
    intro N hN
    exact le_sup' (fun n => ‖polynomial c n x‖) (mem_range.mpr (by rw [mem_range] at hN; omega))
  have hsub : bad ⊆ ⋃ K, A K := by
    intro x hx
    by_contra hn
    apply hx
    filter_upwards [eventually_ge_atTop M] with N hN
    have hsmall : F N x < η := lt_of_not_ge fun h => hn (Set.mem_iUnion.mpr
      ⟨N, ENNReal.ofReal_le_ofReal h⟩)
    have henv : ‖fourierPartialSum f N x - fourierPartialSum f M x‖ ≤ envelope c N x := by
      rw [← partial_tail hf hN]
      exact le_sup' (fun i => ‖polynomial c i x‖) (mem_range.mpr (Nat.lt_succ_self N))
    have henv' := (norm_nonneg _).trans henv
    have hsmall' : ‖g M x‖ < ε / 2 := by
      have ht := hsmall.trans_le (min_le_right _ _)
      unfold F at ht; nlinarith
    have hdist := dist_triangle (fourierPartialSum f N x) (fourierPartialSum f M x) (f x)
    rw [dist_comm (fourierPartialSum f M x) (f x), dist_eq_norm, dist_eq_norm,
      dist_eq_norm] at hdist
    rw [dist_eq_norm]
    have ht := hsmall.trans_le (min_le_left _ _)
    unfold F at ht
    change ‖f x - fourierPartialSum f M x‖ < ε / 2 at hsmall'
    linarith [sq_nonneg ‖g M x‖]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hη') (Or.inl ENNReal.ofReal_ne_top)).mp
  apply (measure_mono hsub).trans
  apply le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
  refine Eventually.of_forall fun K => ?_
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hj : Integrable (envelope c K) μ₀ := (continuous_envelope c K).integrableOn_Ioc
  have hF : Integrable (F K) μ₀ := hi.add hj
  have hp : 0 ≤ᵐ[μ₀] F K := ae_of_all _ fun x => add_nonneg (sq_nonneg _)
    ((norm_nonneg (polynomial c 0 x)).trans (le_sup' (fun i => ‖polynomial c i x‖)
      (mem_range.mpr (by omega : 0 < K + 1))))
  apply (meas_ge_le_lintegral_div hF.aemeasurable.ennreal_ofReal hη' ENNReal.ofReal_ne_top).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hF hp]
  gcongr
  rw [show (∫ x, F K x ∂μ₀) = _ from integral_add hi hj]
  exact add_le_add le_rfl (max_integral_le hC hb hg K)

/-- Assuming `IntegralBound`, the symmetric sums of any `f` square-integrable on `(0,2π]`
converge almost everywhere on that interval to `f`. -/
theorem tendsto_on_period (h : IntegralBound) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∀ᵐ x ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) := by
  obtain ⟨C, hC, hb⟩ := h
  have he := ae_all_iff.mpr (fun j : ℕ => ae_tail hC hb hf (1 / (j + 1)) (by positivity))
  filter_upwards [he] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact (hx j).mono fun _ hn => hn.trans hj

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
