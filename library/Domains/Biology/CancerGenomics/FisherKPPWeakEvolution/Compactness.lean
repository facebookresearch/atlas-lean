/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Entropy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness of bounded weak evolutions

Weak convergence of the derivatives gives pointwise convergence of scalar pairings
with each spatial test. The finite-test estimate upgrades this to strong convergence
of a subsequence of the cylinder fields.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Set Filter Function Topology ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {T C K : ℝ} {A : V Ω →L[ℝ] V Ω}

private lemma test_at {g : Lp (V Ω) 2 (times T)} {y : ℝ → H Ω}
    (h0 : y 0 = 0) (hp : Primitive T (fun s => (coord Ω none).adjoint (y s)) g)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : V Ω) :
    ⟪coord Ω none z, y t⟫ =
      ⟪g, indicatorConstLp 2 measurableSet_Ioc (measure_ne_top (times T) (Ioc 0 t)) z⟫ := by
  have h := hp 0 t le_rfl ht.1 ht.2
  simp only [h0, map_zero, sub_zero] at h
  have hr : (times T).restrict (Ioc 0 t) = volume.restrict (Ioc 0 t) := by
    rw [times, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := T)),
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
        (Ioc_subset_Ioc_right ht.2)]
  rw [real_inner_comm _ g, L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, hr, ← h,
    adjoint_inner_right]

private lemma test_limit (g : ℕ → Lp (V Ω) 2 (times T)) (hg : ∀ n, ‖g n‖ ≤ C)
    (y : ℕ → ℝ → H Ω) (h0 : ∀ n, y n 0 = 0)
    (hp : ∀ n, Primitive T (fun s => (coord Ω none).adjoint (y n s)) (g n)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ z : V Ω, ∀ t ∈ Icc 0 T, ∃ b : ℝ,
      Tendsto (fun n => ⟪coord Ω none z, y (m n) t⟫) atTop (𝓝 b) := by
  obtain ⟨m, hm, w, hw⟩ := weak_extraction (X := ↥(Lp (V Ω) 2 (times T))) (v := g) hg
  refine ⟨m, hm, fun z t ht => ?_⟩
  simp_rw [fun n => test_at (h0 (m n)) (hp (m n)) ht z]
  exact ⟨_, hw _⟩

private lemma scalar_cauchy (y : ℕ → ℝ → H Ω) (hc : ∀ n, ContinuousOn (y n) (Icc 0 T))
    (hb : ∀ n, ∀ᵐ t ∂times T, ‖y n t‖ ≤ C)
    (hl : ∀ z : V Ω, ∀ t ∈ Icc 0 T, ∃ b : ℝ,
      Tendsto (fun n => ⟪coord Ω none z, y n t⟫) atTop (𝓝 b)) (z : V Ω) :
    Tendsto (fun p : ℕ × ℕ => ∫ t, |⟪coord Ω none z, y p.1 t - y p.2 t⟫| ∂times T)
      atTop (𝓝 0) := by
  let F := fun (p : ℕ × ℕ) (t : ℝ) => |⟪coord Ω none z, y p.1 t - y p.2 t⟫|
  have hm (p) : AEStronglyMeasurable (F p) (times T) :=
    (((continuousOn_const.inner ((hc p.1).sub (hc p.2))).abs).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hh (p : ℕ × ℕ) : ∀ᵐ t ∂times T, ‖F p t‖ ≤ ‖coord Ω none z‖ * (C + C) := by
    filter_upwards [hb p.1, hb p.2] with t h1 h2
    unfold F
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _))
  have ht : ∀ᵐ t ∂times T, Tendsto (fun p => F p t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    obtain ⟨b, he⟩ := hl z t (Ioo_subset_Icc_self hmem)
    rw [← prod_atTop_atTop_eq]
    simpa only [F, inner_sub_right, sub_self, abs_zero, Function.comp_apply] using
      ((he.comp tendsto_fst).sub (he.comp tendsto_snd)).abs
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := times T) (F := F) (f := fun _ => (0 : ℝ)) (fun _ => ‖coord Ω none z‖ * (C + C))
    (Eventually.of_forall hm) (Eventually.of_forall hh) (integrable_const _) ht

private lemma value_norm (hΩ : IsSmoothBoundedDomain Ω) (u : Lp ℝ 2 (cylinder Ω T))
    {y : ℝ → H Ω} (hu : ∀ᵐ t ∂times T, y t =ᵐ[volume.restrict Ω] fun r => u (t, r)) :
    ‖u‖ ^ 2 = ∫ t, ‖y t‖ ^ 2 ∂times T := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨J, hJ⟩ := cylinder_equiv (μ := volume.restrict Ω) (times T)
  have he : ‖u‖ = ‖J u‖ := (J.norm_map _).symm
  rw [he]
  refine (real_inner_self_eq_norm_sq (J u)).symm.trans ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hJ u] with t ht ht'
  rw [real_inner_self_eq_norm_sq, Lp.ext (ht'.trans ht.symm)]

private lemma finite_difference (hΩ : IsSmoothBoundedDomain Ω) (hC : 0 ≤ C)
    (u : ℕ → Lp ℝ 2 (cylinder Ω T)) (v : ℕ → Lp (V Ω) 2 (times T))
    (y : ℕ → ℝ → H Ω) (hv : ∀ n, ‖v n‖ ≤ C)
    (hb : ∀ n, ∀ᵐ t ∂times T, ‖y n t‖ ≤ C) (hc : ∀ n, ContinuousOn (y n) (Icc 0 T))
    (he : ∀ n, ∀ᵐ t ∂times T, y n t = coord Ω none (v n t) ∧
      y n t =ᵐ[volume.restrict Ω] fun r => u n (t, r))
    {ε : ℝ} (hε : 0 < ε) {ι : Type} [Fintype ι] (z : ι → V Ω)
    (hz : ∀ w : V Ω, ‖coord Ω none w‖ ≤ ε * ‖w‖ +
      ∑ j, |⟪coord Ω none (z j), coord Ω none w⟫|) (n m : ℕ) :
    dist (u n) (u m) ^ 2 ≤ 2 * C * (ε * (2 * C * ‖Lp.const 2 (times T) (1 : ℝ)‖) +
      ∑ j, ∫ t, |⟪coord Ω none (z j), y n t - y m t⟫| ∂times T) := by
  let a := v n - v m
  have hs : ∀ᵐ t ∂times T, y n t - y m t = coord Ω none (a t) ∧
      (y n t - y m t : H Ω) =ᵐ[volume.restrict Ω] fun r => (u n - u m) (t, r) := by
    filter_upwards [he n, he m, Lp.coeFn_sub (v n) (v m),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (u n) (u m))] with t ht ht' hh hu
    constructor
    · unfold a; rw [hh, Pi.sub_apply, map_sub, ht.1, ht'.1]
    · filter_upwards [ht.2, ht'.2, Lp.coeFn_sub (y n t) (y m t), hu] with r h1 h2 h3 h4
      rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
  have h1 : (∫ t, ‖a t‖ ∂times T) ≤ 2 * C * ‖Lp.const 2 (times T) (1 : ℝ)‖ := by
    let e := Lp.const 2 (times T) (1 : ℝ)
    have hm := (Lp.memLp a).norm
    have hh : (∫ t, ‖a t‖ ∂times T) = ⟪hm.toLp _, e⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp, Lp.coeFn_const 2 (times T) (1 : ℝ)] with t ht he
      change e t = (1 : ℝ) at he
      simp only [ht, he, RCLike.inner_apply, conj_trivial, one_mul]
    have hn : ‖hm.toLp _‖ = ‖a‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, toReal_eLpNorm, toReal_eLpNorm,
        lpNorm_norm (Lp.aestronglyMeasurable a)]
    have hle : ‖a‖ ≤ 2 * C := (norm_sub_le (v n) (v m)).trans
      ((add_le_add (hv n) (hv m)).trans_eq (two_mul C).symm)
    rw [hh]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hn.le.trans hle)
      (norm_nonneg e))
  let b := fun j t => |⟪coord Ω none (z j), y n t - y m t⟫|
  have hi (j) : Integrable (b j) (times T) :=
    ((show ContinuousOn (b j) (Icc 0 T) from (continuousOn_const.inner
      ((hc n).sub (hc m))).abs).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hj := ((Lp.memLp a).norm.integrable one_le_two).const_mul ε
  have hk := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hle : (∫ t, ‖y n t - y m t‖ ^ 2 ∂times T) ≤
      ∫ t, 2 * C * (ε * ‖a t‖ + ∑ j, b j t) ∂times T := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((hj.add hk).const_mul _) ?_
    filter_upwards [hs, hb n, hb m] with t ht hn hm
    have hl := (norm_sub_le (y n t) (y m t)).trans ((add_le_add hn hm).trans_eq (two_mul C).symm)
    have hh := hz (a t)
    rw [← ht.1] at hh
    rw [sq]
    exact mul_le_mul hl hh (norm_nonneg _) (by positivity)
  rw [integral_const_mul, integral_add hj hk, integral_const_mul,
    integral_finsetSum _ (fun j _ => hi j)] at hle
  rw [dist_eq_norm, value_norm hΩ _ (hs.mono fun _ h => h.2)]
  exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h1 hε.le) le_rfl) (by positivity))

private lemma compact_values (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hC : 0 ≤ C)
    (u : ℕ → Lp ℝ 2 (cylinder Ω T)) (v g : ℕ → Lp (V Ω) 2 (times T))
    (y : ℕ → ℝ → H Ω) (hv : ∀ n, ‖v n‖ ≤ C) (hg : ∀ n, ‖g n‖ ≤ C)
    (hb : ∀ n, ∀ᵐ t ∂times T, ‖y n t‖ ≤ C) (hc : ∀ n, ContinuousOn (y n) (Icc 0 T))
    (he : ∀ n, ∀ᵐ t ∂times T, y n t = coord Ω none (v n t) ∧
      y n t =ᵐ[volume.restrict Ω] fun r => u n (t, r)) (h0 : ∀ n, y n 0 = 0)
    (hp : ∀ n, Primitive T (fun s => (coord Ω none).adjoint (y n s)) (g n)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ w, Tendsto (fun n => u (m n)) atTop (𝓝 w) := by
  obtain ⟨m, hm, hl⟩ := test_limit g hg y h0 hp
  refine ⟨m, hm, cauchySeq_tendsto_of_complete ?_⟩
  rw [Metric.cauchySeq_iff]
  intro η hη
  let D := 2 * C * ‖Lp.const 2 (times T) (1 : ℝ)‖
  have hD : 0 ≤ D := by unfold D; positivity
  let ε := η ^ 2 / (2 * C * D + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : 2 * C * (ε * D + 0) < η ^ 2 := by
    have he : ε * (2 * C * D + 1) = η ^ 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he, hε]
  obtain ⟨ι, hi, z, hz⟩ := finite_test_two hΩ hd hε
  let b := fun (j : ι) (p : ℕ × ℕ) =>
    ∫ t, |⟪coord Ω none (z j), y (m p.1) t - y (m p.2) t⟫| ∂times T
  have hs : Tendsto (fun p => ∑ j, b j p) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, b, Function.comp_apply] using tendsto_finsetSum Finset.univ
      (fun j _ => scalar_cauchy (y ∘ m) (fun n => hc _) (fun n => hb _) hl (z j))
  obtain ⟨⟨N, M⟩, h⟩ := eventually_atTop.1 (((hs.const_add (ε * D)).const_mul (2 * C)).eventually
    (gt_mem_nhds hsmall))
  refine ⟨max N M, fun n hn k hk => ?_⟩
  have ht := h (n, k) ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hk⟩
  have hi := finite_difference hΩ hC u v y hv hb hc he hε z hz (m n) (m k)
  exact lt_of_pow_lt_pow_left₀ 2 hη.le (hi.trans_lt ht)

/-! ### Uniformly bounded data -/

/-- On a finite measure space, a real `L²` class bounded in magnitude by `B` almost
everywhere has norm at most that of the constant `B`, by `Lp.norm_le_norm_of_ae_le`. -/
public theorem norm_of_bound {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : Lp ℝ 2 μ} {B : ℝ} (h : ∀ᵐ r ∂μ, |f r| ≤ B) :
    ‖f‖ ≤ ‖Lp.const 2 μ B‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h, Lp.coeFn_const 2 μ B] with r hr he
  rw [he, Function.const_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hr.trans (le_abs_self _)

private lemma force_bound {u q : E d → ℝ} {b v : V Ω} {y : H Ω}
    (hy : y = coord Ω none v) (hu : u =ᵐ[volume.restrict Ω] y)
    (hq : MemLp q 2 (volume.restrict Ω)) (hb : ∀ z, ⟪b, z⟫ = ∫ r in Ω, q r * coord Ω none z r)
    (h : ∀ᵐ r ∂(volume.restrict Ω), |u r| ≤ C ∧ |q r| ≤ C)
    [IsFiniteMeasure (volume.restrict Ω)] :
    let L := ‖Lp.const 2 (volume.restrict Ω) C‖
    ‖y‖ ≤ L ∧ ‖b‖ ≤ L ∧ ⟪v, b⟫ ≤ L ^ 2 := by
  let L := ‖Lp.const 2 (volume.restrict Ω) C‖
  have hL : 0 ≤ L := norm_nonneg _
  have hn : ‖y‖ ≤ L := norm_of_bound (by
    filter_upwards [h, hu] with r hr he
    rw [← he]; exact hr.1)
  have hq' : ‖hq.toLp q‖ ≤ L := norm_of_bound (by
    filter_upwards [h, hq.coeFn_toLp] with r hr he
    rw [he]; exact hr.2)
  have hh (z) : ⟪b, z⟫ ≤ L * ‖coord Ω none z‖ := by
    have he : ⟪b, z⟫ = ⟪hq.toLp q, coord Ω none z⟫ := by
      rw [hb, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hq.coeFn_toLp] with r hr
      simp [RCLike.inner_apply, hr, mul_comm]
    rw [he]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))
  refine ⟨hn, ?_, ?_⟩
  · have hbb := (hh b).trans (mul_le_mul_of_nonneg_left (norm_coord_le _ _) hL)
    rw [real_inner_self_eq_norm_sq] at hbb
    change ‖b‖ ≤ L
    nlinarith
  · rw [real_inner_comm, sq]
    rw [hy] at hn
    exact (hh v).trans (mul_le_mul_of_nonneg_left hn hL)

private lemma energy_bound (hT : 0 < T) (hD : Diffusion (coord Ω none) A K) {L : ℝ}
    {v f : Lp (V Ω) 2 (times T)} {y : ℝ → H Ω}
    (he : Evolution (coord Ω none) A T 0 f v y)
    (hb : ∀ᵐ t ∂times T, ‖y t‖ ≤ L ∧ ‖f t‖ ≤ L ∧ ⟪v t, f t⟫ ≤ L ^ 2) :
    ‖v‖ ^ 2 ≤ (times T).real univ * (L ^ 2 + K * L ^ 2) := by
  have hk := hD.nonneg
  have hnorm : ‖v‖ ^ 2 = ∫ t, ‖v t‖ ^ 2 ∂times T := by
    refine (real_inner_self_eq_norm_sq v).symm.trans ?_
    rw [L2.inner_def]; simp
  have hen := he.energy hT 0 T le_rfl hT.le le_rfl
  dsimp only at hen
  rw [he.initial, norm_zero, integral_Ioc_eq_integral_Ioo] at hen
  let p := fun t => ⟪v t, f t - A (v t)⟫
  have hp : 0 ≤ ∫ t, p t ∂times T := by
    change 0 ≤ ∫ t in Ioo 0 T, ⟪v t, f t - A (v t)⟫
    rw [← hen]; nlinarith [sq_nonneg ‖y T‖]
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  have hi : Integrable p (times T) := by
    refine ((Lp.memLp v).norm.integrable_mul hg.norm).mono'
      ((Lp.aestronglyMeasurable v).inner hg.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  rw [hnorm]
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hk hp)) ?_
  rw [← integral_const_mul, ← integral_add hv (hi.const_mul K), ← smul_eq_mul,
    ← integral_const]
  refine integral_mono_ae (hv.add (hi.const_mul K)) (integrable_const _) ?_
  filter_upwards [he.val, hb] with t ht ht'
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ht'.1 2
  rw [ht] at h1
  change ‖v t‖ ^ 2 + K * ⟪v t, f t - A (v t)⟫ ≤ _
  rw [inner_sub_right]
  nlinarith only [h1, hD.estimate (v t), mul_le_mul_of_nonneg_left ht'.2.2 hk]

private lemma uniform_paths (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u Q, Carries A T 0 u Q →
      (∀ᵐ p ∂cylinder Ω T, |u p.1 p.2| ≤ C ∧ |Q p.1 p.2| ≤ C) →
      ∃ (v g : Lp (V Ω) 2 (times T)) (y : ℝ → H Ω), ‖v‖ ≤ M ∧ ‖g‖ ≤ M ∧
        (∀ᵐ t ∂times T, ‖y t‖ ≤ M) ∧ ContinuousOn y (Icc 0 T) ∧
        (∀ᵐ t ∂times T, y t = coord Ω none (v t) ∧ y t =ᵐ[volume.restrict Ω] u t) ∧
        y 0 = 0 ∧ Primitive T (fun t => (coord Ω none).adjoint (y t)) g := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let L := ‖Lp.const 2 (volume.restrict Ω) C‖
  have hL : 0 ≤ L := norm_nonneg _
  let V₀ := Real.sqrt ((times T).real univ * (L ^ 2 + K * L ^ 2))
  let F₀ := ‖Lp.const 2 (times T) L‖
  have hn : 0 ≤ V₀ := Real.sqrt_nonneg _
  have hn' : 0 ≤ F₀ := norm_nonneg _
  let M := max L (max V₀ (F₀ + ‖A‖ * V₀))
  refine ⟨M, hL.trans (le_max_left _ _), ?_⟩
  rintro u Q ⟨x, v, f, y, he, hx, hy, hf⟩ h
  have hx' : x = 0 := Lp.ext (hx.symm.trans (Lp.coeFn_zero _ _ _).symm)
  subst x
  have hb : ∀ᵐ t ∂times T, ‖y t‖ ≤ L ∧ ‖f t‖ ≤ L ∧ ⟪v t, f t⟫ ≤ L ^ 2 := by
    filter_upwards [hf, he.val, Measure.ae_ae_of_ae_prod h, ae_restrict_mem measurableSet_Ioo]
      with t ht ht' hh hm
    exact force_bound ht' (hy t (Ioo_subset_Icc_self hm)) ht.1 ht.2 hh
  have hv : ‖v‖ ≤ V₀ := Real.le_sqrt_of_sq_le (energy_bound hT hD he hb)
  have hg : ‖f‖ ≤ F₀ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hb, Lp.coeFn_const 2 (times T) L] with t ht hh
    rw [hh, Function.const_apply, Real.norm_eq_abs, abs_of_nonneg hL]
    exact ht.2.1
  refine ⟨v, f - A.compLp v, y, hv.trans (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right ?_), hb.mono fun _ ht => ht.1.trans (le_max_left _ _),
    he.cont, ?_, he.initial, ?_⟩
  · have ha : ‖A.compLp v‖ ≤ ‖A‖ * V₀ :=
      (A.norm_compLp_le v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg A))
    exact (norm_sub_le f (A.compLp v)).trans (add_le_add hg ha)
  · filter_upwards [he.val, ae_restrict_mem measurableSet_Ioo] with t ht hm
    exact ⟨ht, (hy t (Ioo_subset_Icc_self hm)).symm⟩
  · intro a b ha hab hb'
    have hs : volume.restrict (Ioc a b) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc ha hb') le_rfl
    refine (he.equation a b ha hab hb').trans (integral_congr_ae ?_)
    filter_upwards [(A.coeFn_compLp v).filter_mono (ae_mono hs),
      (Lp.coeFn_sub f (A.compLp v)).filter_mono (ae_mono hs)] with t ht ht'
    rw [ht', Pi.sub_apply, ht]

/-- On a smooth bounded domain of dimension at most three for positive horizon and
a common diffusion with the energy estimate, variational solutions with zero initial data
and uniformly bounded values and sources almost everywhere on the cylinder have a
subsequence converging strongly in cylinder `L²`. The input value fields must be
square-integrable. -/
public theorem compact_cylinder (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (u Q : ℕ → ℝ → E d → ℝ)
    (he : ∀ n, Carries A T 0 (u n) (Q n))
    (hb : ∀ n, ∀ᵐ p ∂cylinder Ω T, |u n p.1 p.2| ≤ C ∧ |Q n p.1 p.2| ≤ C)
    (hm : ∀ n, MemLp (uncurry (u n)) 2 (cylinder Ω T)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ w, Tendsto (fun n => (hm (m n)).toLp _) atTop (𝓝 w) := by
  obtain ⟨M, hM, H⟩ := uniform_paths hΩ hT hD C
  choose v g y hv hg hy hc hval h0 hp using fun n => H _ _ (he n) (hb n)
  refine compact_values hΩ hd hM (fun n => (hm n).toLp _) v g y hv hg hy hc ?_ h0 hp
  intro n
  filter_upwards [hval n, Measure.ae_ae_of_ae_prod (hm n).coeFn_toLp] with t ht ht'
  exact ⟨ht.1, ht.2.trans (EventuallyEq.symm ht')⟩

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
