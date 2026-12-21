/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.FunctionalInequalities.LogSobolevTalagrand
import MathlibExt.Analysis.InnerProductSpace.SpectralLinearStatistics
import MathlibExt.Probability.FunctionalInequalities.OttoVillani
import MathlibExt.MeasureTheory.OptimalTransport.Existence
import MathlibExt.InformationTheory.DonskerVaradhan
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration of Lipschitz spectral statistics

Hoffman–Wielandt bounds the variation of a spectral sum by the Euclidean distance between
upper-triangular arrays. For independent entries, the dual quadratic transport bound for each
marginal tensorizes with the sum of the squared coordinate distances as cost.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal
open MathlibExt.Probability.LogSobolevTalagrand
open MathlibExt.Probability.OttoVillaniWanted (satisfiesTalagrand_of_satisfiesLogSobolev)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)
open MathlibExt.MeasureTheory.OptimalTransport.Existence
  (exists_isCoupling_lintegral_eq_transportCost)
open MathlibExt.InformationTheory.DonskerVaradhan (integrable_of_bounded toReal_klDiv_tilted)

namespace MathlibExt.Probability.WignerMatrixMomentsWanted

/-- **Symmetric matrix of an upper-triangular array**: the real symmetric `N × N` matrix with
upper-triangular entries `X i j` (`i ≤ j`), as a complex matrix so that Mathlib's spectral theorem
for Hermitian matrices gives its eigenvalues. -/
noncomputable def symmetricMatrix {Ω : Type*} {N : ℕ} (X : Fin N → Fin N → Ω → ℝ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ((X (min i j) (max i j) ω : ℝ) : ℂ)

/-- **The symmetric matrix of an array is Hermitian.** -/
theorem symmetricMatrix_isHermitian {Ω : Type*} {N : ℕ} (X : Fin N → Fin N → Ω → ℝ) (ω : Ω) :
    (symmetricMatrix X ω).IsHermitian := by
  ext i j
  simp [symmetricMatrix, Matrix.conjTranspose_apply, min_comm i j, max_comm i j]

/-! ## Dual transport bound -/

private lemma dual_marginal (m : Measure ℝ) [IsProbabilityMeasure m] {α : ℝ} (hα : 0 < α)
    (hLSI : SatisfiesLogSobolev m α) {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    {U V : ℝ} (huB : ∀ x, |u x| ≤ U) (hvB : ∀ x, |v x| ≤ V)
    (huv : ∀ x y, u x - v y ≤ α / 2 * (x - y) ^ 2) :
    log (∫ x, exp (u x) ∂m) ≤ ∫ x, v x ∂m := by
  -- Couple the exponential tilt to the marginal, then use the exact entropy of the tilt.
  have : IsProbabilityMeasure (m.tilted u) := isProbabilityMeasure_tilted
    (integrable_of_bounded (μ := m) hu huB).2
  let μ : ProbabilityMeasure ℝ := ⟨m.tilted u, inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨m, inferInstance⟩
  obtain ⟨γ, hγ, he⟩ := exists_isCoupling_lintegral_eq_transportCost 2 μ ν
  have ht := satisfiesTalagrand_of_satisfiesLogSobolev ν hα hLSI μ
  rw [wasserstein, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ← he] at ht
  have hc (z : ℝ × ℝ) : edist z.1 z.2 ^ (2 : ℝ) = ENNReal.ofReal ((z.1 - z.2) ^ 2) := by
    rw [ENNReal.rpow_two, edist_dist, ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, sq_abs]
  simp_rw [hc] at ht
  obtain ⟨hKL, hid⟩ := toReal_klDiv_tilted (ν := m) hu huB
  have hfin := ht.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKL.lt_top)
  have hiC : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) (γ : Measure (ℝ × ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa [hasFiniteIntegral_iff_norm, Real.norm_eq_abs, abs_pow] using hfin
  have hcost := ENNReal.toReal_mono
    (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKL.lt_top)) ht
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hiC.aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hcost
  have hui := (integrable_of_bounded (μ := (γ : Measure (ℝ × ℝ))) (hu.comp measurable_fst)
    fun z => huB z.1).1
  have hvi := (integrable_of_bounded (μ := (γ : Measure (ℝ × ℝ))) (hv.comp measurable_snd)
    fun z => hvB z.2).1
  have hab := integral_mono (hui.sub hvi) (hiC.const_mul (α / 2))
    (fun (z : ℝ × ℝ) => huv z.1 z.2)
  simp only [Pi.sub_apply] at hab
  rw [integral_sub hui hvi, integral_const_mul] at hab
  simp only [Function.comp_apply] at hab
  have h1 : ∫ x, u x ∂(μ : Measure _) = ∫ z : ℝ × ℝ, u z.1 ∂(γ : Measure (ℝ × ℝ)) := by
    rw [hγ.1, integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable]
  have h2 : ∫ y, v y ∂m = ∫ z : ℝ × ℝ, v z.2 ∂(γ : Measure (ℝ × ℝ)) := by
    change ∫ y, v y ∂(ν : Measure _) = _
    rw [hγ.2, integral_map measurable_snd.aemeasurable hv.aestronglyMeasurable]
  rw [← h1, ← h2] at hab
  change _ ≤ (2 / α) * (InformationTheory.klDiv (m.tilted u) m).toReal at hcost
  rw [hid] at hcost
  change (∫ x, u x ∂(m.tilted u)) - _ ≤ _ at hab
  have hmul := mul_le_mul_of_nonneg_left hcost (show 0 ≤ α / 2 by positivity)
  rw [← mul_assoc, show α / 2 * (2 / α) = 1 by field_simp, one_mul] at hmul
  linarith

private lemma log_integral_bound {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    [IsProbabilityMeasure m] {u : Ω → ℝ} (hu : Measurable u) {U : ℝ} (hU : ∀ x, |u x| ≤ U) :
    |log (∫ x, exp (u x) ∂m)| ≤ U := by
  have hi := (integrable_of_bounded (μ := m) hu hU).2
  have hlo : exp (-U) ≤ ∫ x, exp (u x) ∂m := by
    simpa using integral_mono (integrable_const (exp (-U))) hi
      (fun x => exp_le_exp.mpr (abs_le.mp (hU x)).1)
  have hhi : (∫ x, exp (u x) ∂m) ≤ exp U := by
    simpa using integral_mono hi (integrable_const (exp U))
      (fun x => exp_le_exp.mpr (abs_le.mp (hU x)).2)
  exact abs_le.mpr ⟨(le_log_iff_exp_le (integral_exp_pos hi)).2 hlo,
    (log_le_iff_le_exp (integral_exp_pos hi)).2 hhi⟩

private lemma dual_pi {α : ℝ} (hα : 0 < α) : ∀ (n : ℕ) (m : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)], (∀ i, SatisfiesLogSobolev (m i) α) →
    ∀ {u v : (Fin n → ℝ) → ℝ}, Measurable u → Measurable v → ∀ {U V : ℝ},
    (∀ x, |u x| ≤ U) → (∀ x, |v x| ≤ V) →
    (∀ x y, u x - v y ≤ α / 2 * ∑ i, (x i - y i) ^ 2) →
    log (∫ x, exp (u x) ∂Measure.pi m) ≤ ∫ x, v x ∂Measure.pi m
  | 0, m, _, _, u, v, _, _, _, _, _, _, huv => by
    have hu : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    have hv : v = fun _ => v 0 := funext fun x => congrArg v (Subsingleton.elim x 0)
    rw [hu, hv]
    simpa using (show u 0 ≤ v 0 by simpa using huv 0 0)
  | n + 1, m, _, hLSI, u, v, hu, hv, U, V, hU, hV, huv => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he := measurePreserving_piFinSuccAbove m 0
    let m' := fun j => m (Fin.succAbove 0 j)
    let f : ℝ × (Fin n → ℝ) → ℝ := fun p => u (e.symm p)
    let g : ℝ × (Fin n → ℝ) → ℝ := fun p => v (e.symm p)
    have hf : Measurable f := hu.comp e.symm.measurable
    have hg : Measurable g := hv.comp e.symm.measurable
    -- Integrating out the first coordinate produces another feasible pair for the remaining cost.
    let F (r : Fin n → ℝ) := log (∫ a, exp (f (a, r)) ∂m 0)
    let G (r : Fin n → ℝ) := ∫ a, g (a, r) ∂m 0
    have hF : Measurable F := hf.exp.stronglyMeasurable.integral_prod_left'.measurable.log
    have hG : Measurable G := hg.stronglyMeasurable.integral_prod_left'.measurable
    have hFB (r) : |F r| ≤ U := log_integral_bound _ (hf.comp measurable_prodMk_right)
      fun a => hU (e.symm (a, r))
    have hGB (r) : |G r| ≤ V := by
      simpa [Real.norm_eq_abs, G] using norm_integral_le_of_norm_le_const (μ := m 0)
        (f := fun a => g (a, r)) (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hV _))
    have hFG (r s : Fin n → ℝ) : F r - G s ≤ α / 2 * ∑ i, (r i - s i) ^ 2 := by
      let C := α / 2 * ∑ i, (r i - s i) ^ 2
      have hall (a b : ℝ) : f (a, r) - (g (b, s) + C) ≤ α / 2 * (a - b) ^ 2 := by
        have h := huv (e.symm (a, r)) (e.symm (b, s))
        rw [Fin.sum_univ_succAbove _ 0] at h
        change f (a, r) - g (b, s) ≤ α / 2 * (_ + _) at h
        have ins (a : ℝ) (r : Fin n → ℝ) : e.symm (a, r) = Fin.insertNth 0 a r := rfl
        simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        dsimp [C]
        linarith
      have h := dual_marginal (m 0) hα (hLSI 0) (hf.comp measurable_prodMk_right)
        ((hg.comp measurable_prodMk_right).add_const C) (fun a => hU (e.symm (a, r)))
        (fun b => (abs_add_le _ _).trans (add_le_add_left (hV (e.symm (b, s))) _)) hall
      rw [integral_add ((integrable_of_bounded (hg.comp measurable_prodMk_right)
        (fun b => hV (e.symm (b, s)))).1) (integrable_const C), integral_const] at h
      simpa [F, G, sub_le_iff_le_add, C, add_comm] using h
    have ih := dual_pi hα n m' (fun j => hLSI _) hF hG hFB hGB hFG
    have hfI := (integrable_of_bounded (μ := (m 0).prod (Measure.pi m')) hf
      (fun p => hU (e.symm p))).2
    have hgI := (integrable_of_bounded (μ := (m 0).prod (Measure.pi m')) hg
      (fun p => hV (e.symm p))).1
    have hExp (r) : exp (F r) = ∫ a, exp (f (a, r)) ∂m 0 :=
      exp_log (integral_exp_pos (integrable_of_bounded (hf.comp measurable_prodMk_right)
        (fun a => hU (e.symm (a, r)))).2)
    calc
      _ = log (∫ p, exp (f p) ∂(m 0).prod (Measure.pi m')) := by
        congr 1
        convert he.integral_comp' (fun p => exp (f p)) using 1
        simp [f, e]
      _ = log (∫ r, exp (F r) ∂Measure.pi m') := by
        simp_rw [hExp]; rw [integral_prod_symm _ hfI]
      _ ≤ _ := ih
      _ = ∫ p, g p ∂(m 0).prod (Measure.pi m') := (integral_prod_symm _ hgI).symm
      _ = _ := by
        convert (he.integral_comp' g).symm using 1
        simp [g, e]

private lemma log_mgf_bound {n : ℕ} {α K : ℝ} (hα : 0 < α) (hK : 0 < K)
    (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
    (hLSI : ∀ i, SatisfiesLogSobolev (m i) α) {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ x, |F x| ≤ B) (hlip : ∀ x y, (F x - F y) ^ 2 ≤ K * ∑ i, (x i - y i) ^ 2)
    (t : ℝ) : log (∫ x, exp (t * F x) ∂Measure.pi m) ≤
      t * (∫ x, F x ∂Measure.pi m) + K / α * t ^ 2 / 2 := by
  let C := K / α * t ^ 2 / 2
  have htB (x) : |t * F x| ≤ |t| * B := by rw [abs_mul]; gcongr; exact hB x
  -- Young’s inequality converts the squared oscillation bound into a feasible dual pair.
  have h := dual_pi hα n m hLSI (u := fun x => t * F x) (v := fun y => t * F y + C)
    (hF.const_mul t) ((hF.const_mul t).add_const C) htB
    (fun y => (abs_add_le _ _).trans (add_le_add_left (htB y) _)) (fun x y => ?_)
  · simpa [integral_add ((integrable_of_bounded (hF.const_mul t) htB).1) (integrable_const C),
      integral_const_mul, C] using h
  · have h₁ := mul_le_mul_of_nonneg_left (hlip x y) (sq_nonneg α)
    have h₂ := sq_nonneg (α * (F x - F y) - K * t)
    have hC : (2 * α * K) * C = K ^ 2 * t ^ 2 := by dsimp [C]; field_simp
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * α * K by positivity)).mp
    nlinarith only [h₁, h₂, hC]

private lemma fatou_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ} (hm : Measurable f) (hm' : ∀ n, Measurable (g n))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ n x, 0 ≤ g n x) (hi : ∀ n, Integrable (g n) μ)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) (hB : ∀ n, ∫ x, g n x ∂μ ≤ B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  have hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B := calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ :=
      lintegral_congr fun x =>
        ((ENNReal.continuous_ofReal.tendsto _ |>.comp (hlim x)).liminf_eq).symm
    _ ≤ _ := lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp (hm' n)
    _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' <| Frequently.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hg n))]
      exact ENNReal.ofReal_le_ofReal (hB n)
  have hi' : Integrable f μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_norm, Real.norm_eq_abs, abs_of_nonneg (hf _)] using
      hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi', ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hf)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ((integral_nonneg (hg 0)).trans (hB 0))).mp hle

private lemma sq_le_sq_of_abs_le {u v : ℝ} (h : |u| ≤ |v|) : u ^ 2 ≤ v ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h

private lemma product_mgf {n : ℕ} {α K : ℝ} (hα : 0 < α) (hK : 0 < K)
    (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
    (hLSI : ∀ i, SatisfiesLogSobolev (m i) α) {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (hlip : ∀ x y, (F x - F y) ^ 2 ≤ K * ∑ i, (x i - y i) ^ 2) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂Measure.pi m) ⟨K / α, by positivity⟩
      (Measure.pi m) := by
  let μ := Measure.pi m
  let H (k : ℕ) (x : Fin n → ℝ) := min (k : ℝ) |F x|
  have hAbs : Measurable (fun x => |F x|) := continuous_abs.measurable.comp hF
  have hH (k) : Measurable (H k) := measurable_const.min hAbs
  have hH0 (k x) : 0 ≤ H k x := le_min (Nat.cast_nonneg _) (abs_nonneg _)
  have hHB (k x) : |H k x| ≤ (k : ℝ) := (abs_of_nonneg (hH0 k x)).trans_le (min_le_left _ _)
  have hHL (k x y) : (H k x - H k y) ^ 2 ≤ K * ∑ i, (x i - y i) ^ 2 := by
    have h := abs_min_sub_min_le_max (k : ℝ) |F x| (k : ℝ) |F y|
    refine (sq_le_sq_of_abs_le (h.trans ?_)).trans (hlip x y)
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (F x) (F y)
  -- Testing the negative exponential of the truncated absolute value bounds its mean.
  have hI : Integrable (fun x => exp (-|F x|)) μ :=
    Integrable.of_bound (hAbs.neg.exp.aestronglyMeasurable) 1 <| ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff] using neg_nonpos.mpr
        (abs_nonneg (F x))
  have hmean (k) : ∫ x, H k x ∂μ ≤ K / α / 2 - log (∫ x, exp (-|F x|) ∂μ) := by
    have h := log_mgf_bound hα hK m hLSI (hH k) (hHB k) (hHL k) (-1)
    have h' := integral_mono hI (integrable_of_bounded (μ := μ) (hH k).neg
      (fun x => (abs_neg _).trans_le (hHB k x))).2
      (fun x => exp_le_exp.mpr (neg_le_neg (min_le_right (k : ℝ) |F x|)))
    have h'' := log_le_log (integral_exp_pos hI) h'
    dsimp [μ] at h'' ⊢
    simp only [neg_one_mul, even_two.neg_one_pow, mul_one] at h
    linarith
  have hHl (x) : Tendsto (fun k => H k x) atTop (𝓝 |F x|) := by
    obtain ⟨k, hk⟩ := exists_nat_ge |F x|
    exact tendsto_const_nhds.congr' <| (eventually_ge_atTop k).mono fun l hl =>
      (min_eq_right (hk.trans (by exact_mod_cast hl))).symm
  have hFin := (fatou_bound μ hAbs hH (fun x => abs_nonneg _) hH0
    (fun k => (integrable_of_bounded (hH k) (hHB k)).1) hHl hmean).1
  -- The resulting first moment dominates both-sided truncations; Fatou handles their MGFs.
  let G (k : ℕ) (x : Fin n → ℝ) := max (-(k : ℝ)) (min k (F x))
  have hG (k) : Measurable (G k) := measurable_const.max (measurable_const.min hF)
  have hGB (k x) : |G k x| ≤ (k : ℝ) := abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)⟩
  have hGL (k x y) : (G k x - G k y) ^ 2 ≤ K * ∑ i, (x i - y i) ^ 2 := by
    apply le_trans _ (hlip x y)
    apply sq_le_sq_of_abs_le
    refine (abs_max_sub_max_le_max ..).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) le_rfl)
  have hGl (x) : Tendsto (fun k => G k x) atTop (𝓝 (F x)) := by
    obtain ⟨k, hk⟩ := exists_nat_ge |F x|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with l hl
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hk.trans (by exact_mod_cast hl : (k : ℝ) ≤ l))
    simp [G, min_eq_right h₂, max_eq_right h₁]
  have hlim : Tendsto (fun k => ∫ x, G k x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x|)
      (fun k => (hG k).aestronglyMeasurable) hFin (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ hGl)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [G]; constructor <;> grind [abs_le.mp (le_refl |F x|), Nat.cast_nonneg (α := ℝ) k]
  have hmg (t : ℝ) : Integrable (fun x => exp (t * (F x - ∫ y, F y ∂μ))) μ ∧
      ∫ x, exp (t * (F x - ∫ y, F y ∂μ)) ∂μ ≤ exp (K / α * t ^ 2 / 2) := by
    let E (k : ℕ) (x : Fin n → ℝ) := exp (t * (G k x - ∫ y, G k y ∂μ))
    have hI' (k) := (integrable_of_bounded (μ := μ) ((hG k).const_mul t)
      (fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hGB k x) (abs_nonneg t)))).2
    have hEq (k x) : E k x = exp (t * G k x) / exp (t * ∫ y, G k y ∂μ) := by
      simp [E, mul_sub, exp_sub]
    refine fatou_bound (g := E) μ (by fun_prop) (fun k => by dsimp [E]; fun_prop)
      (fun _ => (exp_pos _).le) (fun _ _ => (exp_pos _).le) (fun k => ?_)
      (fun x => (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ((hGl x).sub hlim)))
      fun k => ?_
    · simp_rw [funext (hEq k)]; exact (hI' k).div_const _
    · simp_rw [hEq]
      rw [integral_div, div_le_iff₀ (exp_pos _), ← exp_add, add_comm]
      have h := exp_le_exp.mpr (log_mgf_bound hα hK m hLSI (hG k) (hGB k) (hGL k) t)
      rwa [exp_log (integral_exp_pos (hI' k))] at h
  exact ⟨fun t => (hmg t).1, fun t => (hmg t).2⟩

private abbrev Upper (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}

private def upperIndex {N : ℕ} (i j : Fin N) : Upper N := ⟨(min i j, max i j), min_le_max⟩

private lemma upper_sum {N : ℕ} (w : Upper N → ℝ) (hw : ∀ p, 0 ≤ w p) :
    ∑ i, ∑ j, w (upperIndex i j) ≤ 2 * ∑ p, w p := by
  classical
  let tag (p : Fin N × Fin N) : Bool × Upper N := (decide (p.1 ≤ p.2), upperIndex p.1 p.2)
  have ht : Function.Injective tag := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun q : Bool × Upper N => q.2.val) h
    by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d <;>
      simp_all [tag, upperIndex, min_def, max_def]
  let val (q : Bool × Upper N) := w q.2
  calc
    _ = ∑ p : Fin N × Fin N, val (tag p) := (Fintype.sum_prod_type _).symm
    _ = ∑ q ∈ Finset.univ.image tag, val q := (Finset.sum_image fun _ _ _ _ h => ht h).symm
    _ ≤ ∑ q, val q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun q _ _ => hw q.2)
    _ = _ := by simp [Fintype.sum_prod_type, val, two_mul]

private lemma measurable_of_sq_bound {n : ℕ} {F : (Fin n → ℝ) → ℝ} {K : ℝ}
    (h : ∀ x y, (F x - F y) ^ 2 ≤ K * ∑ i, (x i - y i) ^ 2) : Measurable F := by
  apply Continuous.measurable
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : Continuous (fun y : Fin n → ℝ => K * ∑ i, (y i - x i) ^ 2) := by fun_prop
  have hz : K * ∑ i, (x i - x i) ^ 2 < ε ^ 2 := by simpa using sq_pos_of_pos hε
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hz] with y hy
  rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
  exact (h y x).trans_lt hy

/-- **Concentration of linear spectral statistics** (Anderson, Guionnet and Zeitouni, *An
Introduction to Random Matrices*, Theorem 2.3.5, inequality (2.3.9); Guionnet and Zeitouni 2000).
Let the entries `X i j` (`i ≤ j`) of a real symmetric `N × N` random matrix be independent, and let
the law of each satisfy the logarithmic Sobolev inequality with constant `c / N` in the source's
normalisation, `Ent(f²) ≤ 2 (c/N) ∫ |f'|²` (this is `SatisfiesLogSobolev` with `α = N / c`). Then
for every `L`-Lipschitz `f : ℝ → ℝ` and `δ > 0`,
`P(|tr f(X_N) - 𝔼 tr f(X_N)| ≥ δ N) ≤ 2 exp(-N² δ² / (4 c L²))`,
where `tr f(X_N) = ∑ᵢ f(λᵢ)` over the eigenvalues. -/
theorem concentration_trace_lipschitz {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (X : Fin N → Fin N → Ω → ℝ) (hmeas : ∀ i j, i ≤ j → Measurable (X i j))
    (hindep : iIndepFun (fun p : {p : Fin N × Fin N // p.1 ≤ p.2} => X p.1.1 p.1.2) P)
    (hLSI : ∀ i j, i ≤ j → SatisfiesLogSobolev (P.map (X i j)) (N / c))
    {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | δ * N ≤ |∑ i, f ((symmetricMatrix_isHermitian X ω).eigenvalues i) -
        ∫ ω', ∑ i, f ((symmetricMatrix_isHermitian X ω').eigenvalues i) ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-(N : ℝ) ^ 2 * δ ^ 2 / (4 * c * (L : ℝ) ^ 2))) := by
  classical
  by_cases hL : L = 0
  · subst L
    have heq : f = fun _ => f 0 :=
      funext fun x => dist_le_zero.mp (by simpa using hf.dist_le_mul x 0)
    rw [heq]
    simp [not_le_of_gt (mul_pos hδ (Nat.cast_pos.mpr hN))]
  have hα : 0 < (N : ℝ) / c := div_pos (by exact_mod_cast hN) hc
  let e := Fintype.equivFin (Upper N)
  let Z (ω : Ω) (k : Fin (Fintype.card (Upper N))) := X (e.symm k).1.1 (e.symm k).1.2 ω
  let m (k : Fin (Fintype.card (Upper N))) := P.map (fun ω => Z ω k)
  let Y (i j : Fin N) (x : Fin (Fintype.card (Upper N)) → ℝ) :=
    if h : i ≤ j then x (e ⟨(i, j), h⟩) else 0
  let F (x : Fin (Fintype.card (Upper N)) → ℝ) :=
    ∑ i, f ((symmetricMatrix_isHermitian Y x).eigenvalues i)
  let K := 2 * (N : ℝ) * (L : ℝ) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity [show 0 < L from pos_iff_ne_zero.mpr hL]
  have hE (x i j) : symmetricMatrix Y x i j = (x (e (upperIndex i j)) : ℂ) := by
    simp [symmetricMatrix, Y, upperIndex]
  have hLip (x y) : (F x - F y) ^ 2 ≤ K * ∑ k, (x k - y k) ^ 2 := by
    let w (p : Upper N) := (x (e p) - y (e p)) ^ 2
    have h := (symmetricMatrix_isHermitian Y x).abs_sum_sub_sum_le_of_lipschitzWith
      (symmetricMatrix_isHermitian Y y) hf
    have h₁ := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).2 h
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Complex.normSq_nonneg _)] at h₁
    have h₂ := upper_sum w (fun p => sq_nonneg _)
    have heq (i j) : Complex.normSq (symmetricMatrix Y x i j - symmetricMatrix Y y i j) =
        w (upperIndex i j) := by simp [hE, w, ← Complex.ofReal_sub, Complex.normSq_ofReal, pow_two]
    simp_rw [heq] at h₁
    have hw : ∑ p, w p = ∑ k, (x k - y k) ^ 2 := e.sum_comp (fun k => (x k - y k) ^ 2)
    rw [hw] at h₂
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_)
    dsimp [K]; ring
  have hF := measurable_of_sq_bound hLip
  have hZ (k) : Measurable (fun ω => Z ω k) := hmeas _ _ (e.symm k).2
  have hZ' : Measurable Z := Measurable.of_eval hZ
  have hind : iIndepFun (fun k ω => Z ω k) P := hindep.precomp e.symm.injective
  have hp : P.map Z = Measure.pi m :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hZ k).aemeasurable)).mp hind
  let μ := Measure.pi m
  have hsub := product_mgf hα hK m (fun k => hLSI _ _ (e.symm k).2) hF hLip
  let D (x : Fin (Fintype.card (Upper N)) → ℝ) := F x - ∫ y, F y ∂μ
  have hs (ω) : F (Z ω) = ∑ i, f ((symmetricMatrix_isHermitian X ω).eigenvalues i) := by
    have hm : symmetricMatrix Y (Z ω) = symmetricMatrix X ω := by
      ext i j
      simp [Z, symmetricMatrix, Y]
    let S (A : Matrix (Fin N) (Fin N) ℂ) (h : A.IsHermitian) := ∑ i, f (h.eigenvalues i)
    change S _ _ = S _ _
    congr 1
  have hi : ∫ ω, F (Z ω) ∂P = ∫ y, F y ∂μ := by
    rw [← integral_map hZ'.aemeasurable hF.aestronglyMeasurable, hp]
  let t := δ * (N : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hset : {x | t ≤ |D x|} = {x | t ≤ D x} ∪ {x | t ≤ (-D) x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, le_abs]
  have htail := (measureReal_union_le (μ := μ) {x | t ≤ D x} {x | t ≤ (-D) x}).trans
    (add_le_add (hsub.measure_ge_le ht) (hsub.neg.measure_ge_le ht))
  rw [← hset] at htail
  have hP : P {ω | t ≤ |D (Z ω)|} = μ {x | t ≤ |D x|} := by
    change _ = (Measure.pi m) _
    have hD : Measurable (fun x => |D x|) := continuous_abs.measurable.comp (hF.sub_const _)
    rw [← hp, Measure.map_apply hZ' (measurableSet_le measurable_const hD)]
    rfl
  simp_rw [← hs]; rw [hi]
  change P {ω | t ≤ |D (Z ω)|} ≤ _
  rw [hP, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
  change exp (-t ^ 2 / (2 * (K / ((N : ℝ) / c)))) + exp (-t ^ 2 / (2 * (K / (N / c)))) = _
  rw [← two_mul]
  congr 2
  dsimp [K, t]
  field_simp [hα.ne', hc.ne', (Nat.cast_pos.mpr hN : 0 < (N : ℝ)).ne',
    (NNReal.coe_ne_zero.mpr hL)]
  ring

end MathlibExt.Probability.WignerMatrixMomentsWanted
