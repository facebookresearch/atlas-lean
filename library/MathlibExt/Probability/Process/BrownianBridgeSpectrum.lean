/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import MathlibExt.Analysis.ODE.GreensOperator
import MathlibExt.Probability.CramerWold
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MathlibExt.Probability.Distributions.GaussianSeries
import MathlibExt.Probability.Distributions.GaussianContrast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# Spectral fluctuations of the Brownian bridge

The diagonal tail of the sine expansion survives multiplication by the cutoff. Away from the
diagonal, summation by parts gains another inverse power of the cutoff. The same estimates
apply to each linear combination of observations. The Cramér–Wold device identifies the
joint limit, including at endpoints where the variance is zero.
-/

noncomputable section

open MeasureTheory Filter Real Set Topology ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory.BridgeSpectrum

open MathlibExt.Analysis.ODE.GreensOperator (sineBasisFun greensEigenvalueSqrt)

private def w (k : ℕ) (t : ℝ) :=
  sineBasisFun ⟨k + 1, Nat.succ_pos k⟩ t * greensEigenvalueSqrt ⟨k + 1, Nat.succ_pos k⟩

private lemma w_formula (k : ℕ) (t : ℝ) :
    w k t = √2 * sin (((k : ℝ) + 1) * π * t) / (((k : ℝ) + 1) * π) := by
  simp [w, sineBasisFun, greensEigenvalueSqrt, div_eq_mul_inv]

private abbrev K (s t : ℝ) := min s t - s * t
private abbrev q (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ 2
private abbrev cterm (x : ℝ) (k : ℕ) := q k * cos (2 * π * ((k : ℝ) + 1) * x)

private lemma cosine (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (cterm x) (π ^ 2 * (x ^ 2 - x + 6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 6⁻¹ :=
    bernoulliFun_two x
  norm_num [hb] at h
  have hh := (hasSum_nat_add_iff' 1).2 h
  convert hh using 1
  · ext k; simp [cterm, q, div_eq_mul_inv]
  · norm_num; ring_nf; simp

private lemma prod_eq (s t : ℝ) (k : ℕ) : w k s * w k t =
    (cterm ((t - s) / 2) k - cterm ((t + s) / 2) k) / π ^ 2 := by
  let a := ((k : ℝ) + 1) * π
  have h := Real.two_mul_sin_mul_sin (a * t) (a * s)
  have h₁ : 2 * π * ((k : ℝ) + 1) * ((t - s) / 2) = a * t - a * s := by dsimp [a]; ring
  have h₂ : 2 * π * ((k : ℝ) + 1) * ((t + s) / 2) = a * t + a * s := by dsimp [a]; ring
  simp only [cterm, q, w_formula]; rw [h₁, h₂]
  rw [← mul_sub, ← h]; dsimp [a]; field_simp
  ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma kernel_sorted {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s ≤ t) : HasSum (fun k ↦ w k s * w k t) (K s t) := by
  have h := ((cosine ((t - s) / 2) ⟨by linarith, by linarith [hs.1, ht.2]⟩).sub
    (cosine ((t + s) / 2) ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩)).div_const (π ^ 2)
  convert h using 1
  · funext k; exact prod_eq s t k
  · rw [K, min_eq_left hst]; field_simp; ring

private lemma kernel {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k ↦ w k s * w k t) (K s t) := by
  rcases le_total s t with h | h
  · exact kernel_sorted hs ht h
  · simpa only [K, min_comm t s, mul_comm (w _ t), mul_comm t s] using kernel_sorted ht hs h

private lemma antiq : Antitone q := by intro i j hij; dsimp [q]; gcongr

private lemma abel_bound (f g : ℕ → ℝ) (hf : Antitone f) (hpos : ∀ k, 0 ≤ f k)
    {C : ℝ} (hb : ∀ k, |∑ j ∈ Finset.range k, g j| ≤ C) (m : ℕ) :
    |∑ j ∈ Finset.range m, f j * g j| ≤ f 0 * C := by
  cases m with
  | zero => simpa using mul_nonneg (hpos 0) (by simpa using hb 0)
  | succ m =>
    change |∑ j ∈ Finset.range (m + 1), f j • g j| ≤ _
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_one_sub_one, smul_eq_mul]
    apply (abs_sub _ _).trans
    have he (i : ℕ) : |(f (i + 1) - f i) * ∑ j ∈ Finset.range (i + 1), g j| ≤
        (f i - f (i + 1)) * C := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.2 (hf (Nat.le_succ i))), neg_sub]
      exact mul_le_mul_of_nonneg_left (hb _) (sub_nonneg.2 (hf (Nat.le_succ i)))
    rw [abs_mul, abs_of_nonneg (hpos m)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hb _) (hpos m))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ he i)))
    rw [← Finset.sum_mul, Finset.sum_range_sub' f]; linarith

private lemma sumq : Summable q := by
  unfold q; simpa using (summable_nat_add_iff 1).2 hasSum_zeta_two.summable

private lemma ct_summable (x : ℝ) : Summable (cterm x) := by
  apply Summable.of_norm_bounded sumq
  intro i; rw [Real.norm_eq_abs, cterm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q i)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

private lemma oscillation {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ N * ∑' k : ℕ, cterm x (k + N)) atTop (𝓝 0) := by
  let a := 2 * π * x
  have hsin : 0 < sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by dsimp [a]; positivity [hx.1])
    (by dsimp [a]; nlinarith [mul_lt_mul_of_pos_left hx.2 Real.pi_pos])
  let C := 1 / sin (a / 2)
  have hb (b : ℝ) (m : ℕ) : |∑ i ∈ Finset.range m, cos (a * i + b)| ≤ C := by
    apply (le_div_iff₀ hsin).2
    rw [mul_comm, ← abs_of_pos hsin, ← abs_mul, Real.sin_mul_sum_cos, abs_mul]
    simpa using mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one
  have hs (N : ℕ) : |∑' k : ℕ, cterm x (k + N)| ≤ q N * C := by
    apply le_of_tendsto (((summable_nat_add_iff N).2 (ct_summable x)).hasSum.tendsto_sum_nat.abs)
    refine .of_forall fun m ↦ ?_
    have h := abel_bound (fun i ↦ q (i + N)) (fun i ↦ cos (a * i + a * (N + 1)))
      (fun _ _ hij ↦ antiq (by omega)) (fun i ↦ by dsimp [q]; positivity) (hb _) m
    convert h using 1
    · congr 1; apply Finset.sum_congr rfl; intro i _
      dsimp [cterm]; congr 2; dsimp [a]; push_cast; ring
    · simp
  have small : Tendsto (fun N : ℕ ↦ C / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.2; apply squeeze_zero (fun _ ↦ norm_nonneg _) _ small
  intro N; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply le_trans (mul_le_mul_of_nonneg_left (hs N) (Nat.cast_nonneg _))
  dsimp [q, C]; field_simp; nlinarith [inv_pos.2 hsin]

private lemma telescopic (b : ℝ) (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + b) - 1 / (((k + 1 : ℕ) : ℝ) + b)) (1 / b) := by
  let f (k : ℕ) := 1 / ((k : ℝ) + b)
  have h : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ sub_nonneg.2 (by push_cast; gcongr; linarith)) _).2
  change Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (f k - f (k + 1))) atTop _
  simp_rw [Finset.sum_range_sub' f]; simpa [f] using (tendsto_const_nhds (x := 1 / b)).sub h

-- Two telescoping reciprocal series squeeze the nonoscillating tail.
private lemma plain_tail : Tendsto (fun N : ℕ ↦ N * ∑' k : ℕ, q (k + N)) atTop (𝓝 1) := by
  have low : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards with N
    have h := telescopic (N + 1) (by positivity)
    have hle := h.summable.tsum_le_tsum (g := fun k : ℕ ↦ q (k + N)) (fun k ↦ by
      dsimp [q]; push_cast; field_simp; nlinarith) ((summable_nat_add_iff N).2 sumq)
    rw [h.tsum_eq] at hle
    calc 1 - 1 / ((N : ℝ) + 1) = N * (1 / ((N : ℝ) + 1)) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h := telescopic N (by exact_mod_cast hN)
    have hle := ((summable_nat_add_iff N).2 sumq).tsum_le_tsum (g := _) (fun k ↦ by
      dsimp [q]; push_cast; field_simp [show (0 : ℝ) < k + N by positivity]; nlinarith) h.summable
    rw [h.tsum_eq] at hle
    exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans_eq (by field_simp)

private lemma cos_tail {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ N * ∑' k : ℕ, cterm x (k + N)) atTop
      (𝓝 (if x = 0 ∨ x = 1 then 1 else 0)) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x; simpa [cterm] using plain_tail
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · subst x
    have he (i : ℕ) : cterm 1 i = q i := by
      have hc := Real.cos_nat_mul_two_pi (i + 1); push_cast at hc
      rw [cterm, mul_one, mul_comm (2 * π), hc, mul_one]
    simpa only [he, or_true, ite_true] using plain_tail
  · simpa [h.ne', h'.ne] using oscillation ⟨h, h'⟩

private def residual (N : ℕ) (s t : ℝ) := K s t - ∑ k ∈ Finset.range N, w k s * w k t

private lemma residual_limit {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ N * residual N s t) atTop
      (𝓝 (if s = t ∧ 0 < t ∧ t < 1 then 1 / π ^ 2 else 0)) := by
  wlog hst : s ≤ t generalizing s t
  · have hts : t < s := lt_of_not_ge hst
    simpa only [residual, K, min_comm t s, mul_comm t s, mul_comm (w _ t),
      hts.ne, hts.ne', false_and, ite_false] using this ht hs hts.le
  let u := (t - s) / 2; let v := (t + s) / 2
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [hs.1, ht.2]⟩
  have hv : v ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [v]; linarith [hs.1, ht.1], by dsimp [v]; linarith [hs.2, ht.2]⟩
  have he (N : ℕ) : N * residual N s t =
      (N * (∑' k : ℕ, cterm u (k + N)) - N * (∑' k : ℕ, cterm v (k + N))) / π ^ 2 := by
    have ha := (hasSum_nat_add_iff' N).2 (kernel hs ht)
    rw [residual, ← ha.tsum_eq]
    have eqs : (fun k : ℕ ↦ w (k + N) s * w (k + N) t) = fun k ↦
        (cterm u (k + N) - cterm v (k + N)) / π ^ 2 := funext fun k ↦ prod_eq s t (k + N)
    rw [eqs, tsum_div_const, ((summable_nat_add_iff N).2 (ct_summable u)).tsum_sub
      ((summable_nat_add_iff N).2 (ct_summable v))]; ring
  simp_rw [he]; convert ((cos_tail hu).sub (cos_tail hv)).div_const (π ^ 2) using 2
  dsimp [u, v]; split_ifs <;> first | solve | ring | grind [hs.1, hs.2, ht.1, ht.2]

private lemma w_mul_w (k : ℕ) (s t : ℝ) : w k s * w k t =
    2 * sin (((k : ℝ) + 1) * π * s) * sin (((k : ℝ) + 1) * π * t) /
      (((k : ℝ) + 1) ^ 2 * π ^ 2) := by
  simp only [w_formula]; field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- **Fluctuations of the Brownian bridge covariance kernel.** If $s,t\in[0,1]$, subtract the
first $N$ sine modes from $\min(s,t)-st$ and multiply by $N$. The result converges to
$1/\pi^2$ when $s=t\in(0,1)$ and to zero in all other cases.

Source: J. Foster and K. Habermann, *Brownian bridge expansions for Lévy area approximations
and particular values of the Riemann zeta function*,
[Theorem 1.2, p. 3](https://arxiv.org/pdf/2102.10095v2#page=3). -/
public theorem _root_.ProbabilityTheory.brownianBridge_sine_covariance_fluctuation
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ N * (min s t - s * t - ∑ k ∈ Finset.range N,
      2 * sin (((k : ℝ) + 1) * π * s) * sin (((k : ℝ) + 1) * π * t) /
        (((k : ℝ) + 1) ^ 2 * π ^ 2))) atTop
      (𝓝 (if s = t ∧ 0 < t ∧ t < 1 then 1 / π ^ 2 else 0)) := by
  simpa only [residual, K, w_mul_w] using residual_limit hs ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private abbrev I := Icc (0 : ℝ) 1
private abbrev normal (v : ℝ) := gaussianReal 0 v.toNNReal
private abbrev part (Z : ℕ → Ω → ℝ) (t : ℝ) (N : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range N, w k t * Z k ω
private abbrev block (Z : ℕ → Lp ℝ 2 P) (a : ℕ → ℝ) (m : ℕ) :=
  ∑ k ∈ Finset.range m, a k • Z k

omit [IsProbabilityMeasure P] in
private lemma coe_sum {ι : Type*} (F : ι → Lp ℝ 2 P) (s : Finset ι) (a : ι → ℝ) :
    ⇑(∑ i ∈ s, a i • F i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, a i * F i ω := by
  classical
  filter_upwards [Lp.coeFn_finsetSum s (fun i ↦ a i • F i),
    (s.eventually_all).2 fun i _ ↦ Lp.coeFn_smul (a i) (F i)] with ω he hf
  rw [he, Finset.sum_apply]; exact Finset.sum_congr rfl (fun i hi ↦ hf i hi)

omit [IsProbabilityMeasure P] in
private lemma scaled {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) (a : ℝ) :
    HasLaw (fun ω ↦ a * X ω) (normal (a ^ 2)) P := by
  simpa [normal, Real.toNNReal, max_eq_left (sq_nonneg a)] using gaussianReal_const_mul h a

omit [IsProbabilityMeasure P] in
private lemma series {Z : ℕ → Lp ℝ 2 P} (hZ : ∀ i, HasLaw (⇑(Z i)) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun i ↦ ⇑(Z i)) P) {a : ℕ → ℝ} {V : ℝ}
    (ha : HasSum (fun k ↦ a k ^ 2) V) :
    ∃ S : Lp ℝ 2 P, Tendsto (block Z a) atTop (𝓝 S) ∧ HasLaw (⇑S) (normal V) P := by
  let v (k : ℕ) := (a k ^ 2).toNNReal
  let Y (k : ℕ) (ω : Ω) := a k * Z k ω
  have hy (k) : HasLaw (Y k) (gaussianReal 0 (v k)) P := scaled (hZ k) (a k)
  have hind : iIndepFun Y P := hi.comp (fun i ↦ (a i * ·)) (fun i ↦ by fun_prop)
  have hv : Summable v := NNReal.summable_coe.1 (by
    simpa only [v, Real.coe_toNNReal _ (sq_nonneg _)] using ha.summable)
  obtain ⟨S, hlim, hS⟩ := hind.exists_tendsto_eLpNorm_sum_hasLaw_gaussianReal hy hv
  have hmem := hS.hasGaussianLaw.memLp_two
  refine ⟨hmem.toLp S, ?_, ?_⟩
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ S hmem).2
    apply hlim.congr; intro m
    rw [← eLpNorm_neg]; apply eLpNorm_congr_ae
    filter_upwards [coe_sum Z (Finset.range m) a] with ω he
    change -(S ω - _) = block Z a m ω - S ω; rw [he]; ring
  · have he : V.toNNReal = ∑' k, v k := by
      ext; rw [NNReal.coe_tsum, Real.coe_toNNReal _ (ha.nonneg fun i ↦ sq_nonneg _)]
      simpa only [v, Real.coe_toNNReal _ (sq_nonneg _)] using ha.tsum_eq.symm
    rw [normal, he]; exact hS.congr hmem.coeFn_toLp

private lemma tail_sum {d : ℕ} (t : Fin d → I) (c : Fin d → ℝ) (N : ℕ) :
    HasSum (fun k : ℕ ↦ (∑ i, c i * w (k + N) (t i)) ^ 2)
      (∑ i, ∑ j, c i * c j * residual N (t i) (t j)) := by
  have h := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
    hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) ↦
      ((hasSum_nat_add_iff' N).2 (kernel (t i).property (t j).property)).mul_left (c i * c j)))
  apply h.congr_fun; intro k
  rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

-- Uniqueness in L² identifies the shifted series with the same bridge minus its first N modes.
omit [IsProbabilityMeasure P] in
private lemma lin_series {Z : ℕ → Lp ℝ 2 P} (hZ : ∀ i, HasLaw (⇑(Z i)) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun i ↦ ⇑(Z i)) P) {X : I → Lp ℝ 2 P}
    (hX : ∀ t, Tendsto (block Z (fun k ↦ w k t.val)) atTop (𝓝 (X t)))
    {d : ℕ} (t : Fin d → I) (c : Fin d → ℝ) (N : ℕ) :
    HasLaw (fun ω ↦ ∑ i, c i * (X (t i) ω - part (fun i ↦ ⇑(Z i)) (t i) N ω))
      (normal (∑ i, ∑ j, c i * c j * residual N (t i) (t j))) P := by
  let a (k : ℕ) := ∑ i, c i * w (k + N) (t i)
  let Y (i : Fin d) := X (t i) - block Z (fun k ↦ w k (t i)) N
  obtain ⟨S, hlim, hl⟩ := series (Z := fun k ↦ Z (k + N)) (fun k ↦ hZ _)
    (hi.precomp (g := (· + N)) (add_left_injective N)) (tail_sum t c N)
  have hblock (m : ℕ) : block (fun k ↦ Z (k + N)) a m = ∑ i, c i •
      (block Z (fun k ↦ w k (t i)) (m + N) - block Z (fun k ↦ w k (t i)) N) := by
    have blocks (i : Fin d) : block Z (fun k ↦ w k (t i)) (m + N) - block Z (fun k ↦ w k (t i)) N =
        ∑ k ∈ Finset.range m, w (k + N) (t i) • Z (k + N) := by
      rw [add_comm m N, block, Finset.sum_range_add]
      simp only [block, add_sub_cancel_left, Nat.add_comm N]
    simp_rw [blocks]
    simp only [block, Finset.smul_sum, a, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
  have he : S = ∑ i, c i • Y i := by
    apply tendsto_nhds_unique hlim
    change Tendsto (block (fun k ↦ Z (k + N)) a) atTop _
    exact (tendsto_finsetSum _ fun i _ ↦ (tendsto_const_nhds (x := c i)).smul
      (((hX (t i)).comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds)).congr
        fun m ↦ (hblock m).symm
  rw [he] at hl; apply hl.congr
  filter_upwards [coe_sum Y Finset.univ c, ae_all_iff.2 fun i ↦ Lp.coeFn_sub (X (t i))
    (block Z (fun k ↦ w k (t i)) N),
    ae_all_iff.2 fun i ↦ coe_sum Z (Finset.range N) (fun k ↦ w k (t i))] with ω H Hsub Hb
  rw [H]; apply Finset.sum_congr rfl; intro i _; dsimp only [Y]; rw [Hsub i, Pi.sub_apply, Hb i]

private abbrev factor (t : I) := if 0 < t.val ∧ t.val < 1 then 1 / π else 0

private lemma var_limit {d : ℕ} (t : Fin d → I) (ht : Function.Injective t) (c : Fin d → ℝ) :
    Tendsto (fun N : ℕ ↦ N * ∑ i, ∑ j, c i * c j * residual N (t i) (t j)) atTop
      (𝓝 (∑ i, (c i * factor (t i)) ^ 2)) := by
  have term (i j : Fin d) : Tendsto (fun N : ℕ ↦ (c i * c j) * (N * residual N (t i) (t j))) atTop
      (𝓝 (if i = j then (c i * factor (t i)) ^ 2 else 0)) := by
    convert (residual_limit (t i).property (t j).property).const_mul (c i * c j) using 2
    by_cases h : i = j
    · subst j; simp only [factor, true_and, ite_true]; split_ifs <;> ring
    · have h' : (t i).val ≠ (t j).val := fun he ↦ h (ht (Subtype.ext he))
      simp [h, h']
  have h := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ term i j
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  apply h.congr; intro N; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

omit [IsProbabilityMeasure P] in
private lemma scale_normal {Y : Ω → ℝ} {V : ℝ} (h : HasLaw Y (normal V) P) (hV : 0 ≤ V)
    (a : ℝ) : HasLaw (fun ω ↦ a * Y ω) (normal (a ^ 2 * V)) P := by
  have he : (a ^ 2 * V).toNNReal = NNReal.mk (a ^ 2) (sq_nonneg a) * V.toNNReal := by
    ext; simp [Real.coe_toNNReal _ hV, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg a) hV)]
  simpa only [normal, mul_zero, he] using gaussianReal_const_mul h a

private lemma normal_limit {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {A : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {v : ℕ → ℝ} {V : ℝ}
    (h : ∀ n, HasLaw (A n) (normal (v n)) P) (hY : HasLaw Y (normal V) P')
    (hv : Tendsto v atTop (𝓝 V)) : TendstoInDistribution A atTop Y (fun _ ↦ P) P' := by
  apply (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ (h n).aemeasurable) hY.aemeasurable).2
  intro u; simp only [(h _).map_eq, hY.map_eq, normal, charFun_gaussianReal]
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (NNReal.continuous_coe.continuousAt.tendsto.comp
      (continuous_real_toNNReal.continuousAt.tendsto.comp hv))
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub ((hc.mul tendsto_const_nhds).div_const _))

omit [IsProbabilityMeasure P] in
private lemma finite_normal {d : ℕ} {Z : Fin d → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (hi : iIndepFun Z P) (a : Fin d → ℝ) :
    HasLaw (fun ω ↦ ∑ i, a i * Z i ω) (normal (∑ i, (a i) ^ 2)) P := by
  have he : (∑ i, a i ^ 2).toNNReal = ∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _) := by
    ext; simp [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
  simpa only [normal, he, zero_add, Function.comp_apply] using
    (hasLaw_affine_normal a 0).fun_comp (hi.hasLaw_pi hZ)

private lemma fluctuations {Z : ℕ → Lp ℝ 2 P} (hZ : ∀ i, HasLaw (⇑(Z i)) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun i ↦ ⇑(Z i)) P) {X : I → Lp ℝ 2 P}
    (hX : ∀ t, Tendsto (block Z (fun k ↦ w k t.val)) atTop (𝓝 (X t)))
    {d : ℕ} (t : Fin d → I) (ht : Function.Injective t) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (fun i ↦ √(N : ℝ) *
      (X (t i) ω - part (fun k ↦ ⇑(Z k)) (t i) N ω))) atTop
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ factor (t i) * Z i.val ω)) (fun _ ↦ P) P := by
  apply MathlibExt.Probability.CramerWoldWanted.cramer_wold_device; intro c
  let S (N : ℕ) (ω : Ω) := ∑ i, c i * (X (t i) ω - part (fun k ↦ ⇑(Z k)) (t i) N ω)
  let V (N : ℕ) := ∑ i, ∑ j, c i * c j * residual N (t i) (t j)
  have hL (N : ℕ) : HasLaw (fun ω ↦ √(N : ℝ) * S N ω) (normal (N * V N)) P := by
    have hnon : 0 ≤ V N := (tail_sum t (fun i ↦ c i) N).nonneg fun _ ↦ sq_nonneg _
    simpa only [Real.sq_sqrt (Nat.cast_nonneg N)] using
      scale_normal (lin_series hZ hi hX t (fun i ↦ c i) N) hnon (√(N : ℝ))
  have hY := finite_normal (fun i : Fin d ↦ hZ i.val) (hi.precomp Fin.val_injective)
    (fun i ↦ c i * factor (t i))
  have h := normal_limit hL hY (var_limit t ht _)
  apply h.congr
  · intro N; apply ae_of_all; intro ω
    dsimp only; rw [PiLp.inner_apply]; dsimp only [S, WithLp.ofLp_toLp]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp only [RCLike.inner_apply, conj_trivial]; ring
  · apply ae_of_all; intro ω; dsimp only; rw [PiLp.inner_apply]; dsimp only [WithLp.ofLp_toLp]
    apply Finset.sum_congr rfl; intro i _
    simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **Finite sine expansion of the Brownian bridge.** With mode coefficients $Z_0,Z_1,\ldots$,
the $N$-term sum at $t$ is $\sum_{k=1}^N \sqrt{2}\sin(k\pi t)Z_{k-1}/(k\pi)$.

Source: J. Foster and K. Habermann, *Brownian bridge expansions for Lévy area approximations
and particular values of the Riemann zeta function*,
[§2.1, p. 8](https://arxiv.org/pdf/2102.10095v2#page=8), gives the sine modes of the given
bridge on $[0,1]$. Here the weights absorb the standard deviations, so the random mode
coefficients are standard normals; the finite sum itself allows arbitrary coefficients. -/
@[expose] public noncomputable def _root_.ProbabilityTheory.brownianBridgeSineSum
    (Z : ℕ → Ω → ℝ) (N : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, √2 * sin (((k : ℝ) + 1) * π * t) / (((k : ℝ) + 1) * π) * Z k ω

omit [IsProbabilityMeasure P] in
/-- **Joint fluctuations of Brownian bridge sine truncations.** Independent standard normal
modes give partial sums $S_N(t)$ with a mean-square limit $X(t)$ at each $t\in[0,1]$.
Every finite linear combination of the remainders $X(t)-S_N(t)$ is centered Gaussian.
Its kernel is $\min(s,t)-st$ minus the first $N$ sine-mode products. At $N=0$
this gives the finite-dimensional laws of the standard Brownian bridge. At fixed distinct
times, the vector of errors multiplied by $\sqrt N$ converges in distribution to independent
centered normals of variance $1/\pi^2$ at interior times and zeros at the endpoints.

Source: J. Foster and K. Habermann, *Brownian bridge expansions for Lévy area approximations
and particular values of the Riemann zeta function*,
[§2.1 and Lemma 2.2, p. 8](https://arxiv.org/pdf/2102.10095v2#page=8), give the sine modes of a
given bridge and its Gaussian truncation-error covariance for $N\ge1$.
[Theorems 1.1–1.2, p. 3](https://arxiv.org/pdf/2102.10095v2#page=3) give the $\sqrt N$ scaling,
the independent $N(0,1/\pi^2)$ limits at distinct interior times, and zero limits at the endpoints.
The construction from arbitrary independent standard normals and the $N=0$ law are proved here.
Convergence of the fluctuations is finite-dimensional, not a statement about paths. -/
public theorem _root_.ProbabilityTheory.brownianBridge_sine_fluctuations
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (hi : iIndepFun Z P) :
    have : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
    ∃ X : Icc (0 : ℝ) 1 → Ω → ℝ,
      (∀ t : Icc (0 : ℝ) 1,
        Tendsto (fun N ↦ eLpNorm (brownianBridgeSineSum Z N t - X t) 2 P) atTop (𝓝 0)) ∧
      (∀ (d : ℕ) (t : Fin d → Icc (0 : ℝ) 1) (c : Fin d → ℝ) (N : ℕ),
        HasLaw (fun ω ↦ ∑ i, c i * (X (t i) ω - brownianBridgeSineSum Z N (t i) ω))
          (gaussianReal 0 (∑ i, ∑ j, c i * c j * (min (t i).val (t j).val - (t i).val * (t j).val -
            ∑ k ∈ Finset.range N, 2 * sin (((k : ℝ) + 1) * π * (t i).val) *
              sin (((k : ℝ) + 1) * π * (t j).val) /
              (((k : ℝ) + 1) ^ 2 * π ^ 2))).toNNReal) P) ∧
      ∀ (d : ℕ) (t : Fin d → Icc (0 : ℝ) 1), Function.Injective t →
        TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 fun i ↦ √(N : ℝ) *
          (X (t i) ω - brownianBridgeSineSum Z N (t i) ω)) atTop
          (fun ω ↦ WithLp.toLp 2 fun i ↦ if 0 < (t i).val ∧ (t i).val < 1 then Z i.val ω / π else 0)
          (fun _ ↦ P) P := by
  intro _
  let A (k : ℕ) := (hZ k).hasGaussianLaw.memLp_two.toLp (Z k)
  have he (k) : ⇑(A k) =ᵐ[P] Z k := (hZ k).hasGaussianLaw.memLp_two.coeFn_toLp
  have hA (k) := (hZ k).congr (he k)
  have hind : iIndepFun (fun k ↦ ⇑(A k)) P := hi.congr (fun k ↦ (he k).symm)
  have hs (t : I) : HasSum (fun k ↦ w k t ^ 2) (K t t) := by
    simpa only [sq] using kernel t.property t.property
  choose X hX _ using fun t : I ↦ series hA hind (hs t)
  have hall := ae_all_iff.2 he
  have heq (t : I) (N : ℕ) : part (fun k ↦ ⇑(A k)) t N =ᵐ[P] brownianBridgeSineSum Z N t := by
    filter_upwards [hall] with ω h; unfold part brownianBridgeSineSum; simp only [w_formula, h]
  refine ⟨fun t ↦ ⇑(X t), ?_, ?_, ?_⟩
  · intro t; apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hX t)).congr; intro N
    apply eLpNorm_congr_ae; apply Filter.EventuallyEq.sub _ .rfl
    exact (coe_sum A (Finset.range N) (fun k ↦ w k t)).trans (heq t N)
  · intro d t c N
    have h := lin_series hA hind hX t c N
    simp only [normal, residual, K, w_mul_w] at h; apply h.congr
    filter_upwards [ae_all_iff.2 fun i ↦ heq (t i) N] with ω hh
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hh i]
  · intro d t ht; apply (fluctuations hA hind hX t ht).congr
    · intro N; filter_upwards [ae_all_iff.2 fun i ↦ heq (t i) N] with ω hh
      congr 1; funext i; rw [hh i]
    · filter_upwards [hall] with ω hh; congr 1; funext i; rw [hh]
      dsimp [factor]; split_ifs <;> ring

private abbrev bridge {Ω' : Type*} (B : ℝ≥0 → Ω' → ℝ) (t : I) (ω : Ω') :=
  B t.val.toNNReal ω - t.val * B 1 ω

private lemma bridge_contrast {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P') {d : ℕ} (t : Fin d → I) (c : Fin d → ℝ) :
    HasLaw (fun ω ↦ ∑ i, c i * bridge B (t i) ω)
      (normal (∑ i, ∑ j, c i * c j * K (t i) (t j))) P' := by
  have : IsProbabilityMeasure P' := (hB.hasLaw_eval 1).isProbabilityMeasure
  have hG : IsGaussianProcess (bridge B) P' := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro s; let J : Finset ℝ≥0 := {s.val.toNNReal, 1}
    let u : J := ⟨s.val.toNNReal, by simp [J]⟩
    let v : J := ⟨1, by simp [J]⟩
    exact ⟨J, ContinuousLinearMap.proj u - s.val • ContinuousLinearMap.proj v, fun _ ↦ rfl⟩
  have l2 (s) := (hB.hasLaw_eval s).hasGaussianLaw.memLp_two
  have hK (s t : I) : cov[bridge B s, bridge B t; P'] = K s t := by
    have h := (hG.hasGaussianLaw_eval t).memLp_two
    unfold bridge; rw [covariance_fun_sub_left (l2 _) ((l2 1).const_mul _) h,
      covariance_const_mul_left]; unfold bridge
    rw [covariance_fun_sub_right (l2 s.val.toNNReal) (l2 t.val.toNNReal) ((l2 1).const_mul t.val),
      covariance_fun_sub_right (l2 1) (l2 t.val.toNNReal) ((l2 1).const_mul t.val),
      covariance_const_mul_right,
      covariance_const_mul_right]; simp only [hB.covariance_eval, NNReal.coe_min,
        Real.coe_toNNReal _ s.property.1, Real.coe_toNNReal _ t.property.1, NNReal.coe_one,
        min_eq_left s.property.2, min_eq_right t.property.2, min_self, K]; ring
  let Y (i : Fin d) (ω : Ω') := c i * bridge B (t i) ω
  have hy (i) : MemLp (Y i) 2 P' := (hG.hasGaussianLaw_eval (t i)).memLp_two.const_mul _
  have hg := ((hG.comp_right t).smul c).hasGaussianLaw_fun_sum (I := Finset.univ)
  have hga : HasGaussianLaw (fun ω ↦ ∑ i, Y i ω) P' := hg
  refine ⟨hga.aemeasurable, ?_⟩; rw [hga.map_eq_gaussianReal]; congr 1
  · rw [integral_finsetSum _ (fun i _ ↦ (hy i).integrable one_le_two)]
    apply Finset.sum_eq_zero; intro i _
    dsimp [Y, bridge]; rw [integral_const_mul, integral_sub ((l2 _).integrable one_le_two)
      (((l2 1).const_mul _).integrable one_le_two), integral_const_mul]; simp [hB.integral_eval]
  · rw [variance_fun_sum hy]; congr 1; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; dsimp only [Y]; rw [covariance_const_mul_left,
      covariance_const_mul_right, hK]; ring

omit [IsProbabilityMeasure P] in
/-- **Sine sums converge to the finite-dimensional laws of a Brownian bridge.** For independent
standard normal modes, the vector of truncated sine sums at any fixed finite list of times
$t_i\in[0,1]$ converges in distribution to $(B_{t_i}-t_iB_1)_i$ for standard Brownian $B$.
The two processes may live on different probability spaces.

Source: J. Foster and K. Habermann, *Brownian bridge expansions for Lévy area approximations
and particular values of the Riemann zeta function*,
[§2.1, p. 8](https://arxiv.org/pdf/2102.10095v2#page=8), gives the Karhunen–Loève sine expansion
with coefficients obtained from the given bridge. The finite-dimensional comparison between
arbitrary independent standard normal modes and a supplied process with Brownian
finite-dimensional laws on a possibly different probability space is proved here. No coupling
or path-space convergence is asserted. -/
public theorem _root_.ProbabilityTheory.IsPreBrownianReal.sineSum_tendsto_bridge
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P') {Z : ℕ → Ω → ℝ} (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    (hi : iIndepFun Z P) {d : ℕ} (t : Fin d → Icc (0 : ℝ) 1) :
    have : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
    have : IsProbabilityMeasure P' := (hB.hasLaw_eval 1).isProbabilityMeasure
    TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 fun i ↦ brownianBridgeSineSum Z N (t i) ω) atTop
      (fun ω ↦ WithLp.toLp 2 fun i ↦ B (t i).val.toNNReal ω - (t i).val * B 1 ω)
      (fun _ ↦ P) P' := by
  intro _ _; apply MathlibExt.Probability.CramerWoldWanted.cramer_wold_device; intro c
  let a (k : ℕ) := ∑ i, c i * w k (t i)
  have h (N : ℕ) : HasLaw (fun ω ↦ ∑ k ∈ Finset.range N, a k * Z k ω)
      (normal (∑ k ∈ Finset.range N, (a k) ^ 2)) P := by
    have h := hasLaw_partialSum (fun k ω ↦ a k * Z k ω) (fun k ↦ (a k ^ 2).toNNReal)
      (hi.comp (fun i ↦ (a i * ·)) (fun i ↦ by fun_prop)) (fun k ↦ scaled (hZ k) _) N
    simpa only [normal, Real.toNNReal_sum_of_nonneg (fun i _ ↦ sq_nonneg (a i))] using h
  have hs : HasSum (fun k ↦ (a k) ^ 2) (∑ i, ∑ j, c i * c j * K (t i) (t j)) := by
    simpa only [a, Nat.add_zero, residual, Finset.range_zero, Finset.sum_empty, sub_zero] using
      tail_sum t (fun i ↦ c i) 0
  apply (normal_limit h (bridge_contrast hB t (fun i ↦ c i)) hs.tendsto_sum_nat).congr
  · intro N; apply ae_of_all; intro ω; dsimp only; rw [PiLp.inner_apply]
    dsimp only [WithLp.ofLp_toLp]
    simp only [a, brownianBridgeSineSum, Finset.sum_mul, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _; simp only [w_formula]; ring
  · apply ae_of_all; intro ω; dsimp only; rw [PiLp.inner_apply]; dsimp only [WithLp.ofLp_toLp]
    apply Finset.sum_congr rfl; intro i _; rw [RCLike.inner_apply, conj_trivial]; exact mul_comm ..

end ProbabilityTheory.BridgeSpectrum
