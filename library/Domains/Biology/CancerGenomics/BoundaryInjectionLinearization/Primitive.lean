/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Paths
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time integration for the boundary injection graph

Use terminal primitives as tests. Coercivity controls their norm by the norm of the
adjoint equation, even when the spatial value projection has a kernel. A bounded
extension on the range gives the solution without any assumption of time regularity
on the coefficients.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

private theorem triangle {f g : ℝ → V} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ t, ⟪∫ s in Iic t, f s ∂μ, g t⟫ ∂μ) = ∫ s, ⟪f s, ∫ t in Ioi s, g t ∂μ⟫ ∂μ := by
  let k := fun t s => (Iio t).indicator (fun r => ⟪g t, f r⟫) s
  have hi : Integrable (Function.uncurry k) (μ.prod μ) := by
    have hi' : Integrable (fun p : ℝ × ℝ => ⟪g p.1, f p.2⟫) (μ.prod μ) :=
      (hg.norm.mul_prod hf.norm).mono'
        (hg.aestronglyMeasurable.comp_fst.inner hf.aestronglyMeasurable.comp_snd)
        (.of_forall fun p => norm_inner_le_norm (g p.1) (f p.2))
    exact hi'.indicator (show MeasurableSet {p : ℝ × ℝ | p.2 < p.1} from
      measurableSet_lt measurable_snd measurable_fst)
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    rw [integral_Iic_eq_integral_Iio, real_inner_comm, ← integral_inner hf.integrableOn,
      ← integral_indicator measurableSet_Iio]
  · apply integral_congr_ae
    filter_upwards with s
    rw [← integral_inner hg.integrableOn, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    simp [k, indicator, real_inner_comm (f s)]

private theorem half_square (K : V →L[ℝ] V) (hk : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    {f : ℝ → V} (hf : Integrable f μ) :
    ⟪K (∫ t, f t ∂μ), ∫ t, f t ∂μ⟫ =
      2 * ∫ t, ⟪K (∫ s in Iic t, f s ∂μ), f t⟫ ∂μ := by
  have hg := K.integrable_comp hf
  have htri := triangle hg hf
  simp_rw [K.integral_comp_comm hf.integrableOn] at htri
  let b := fun t => ⟪K (∫ s in Iic t, f s ∂μ), f t⟫
  have hc : Continuous fun t => ∫ s in Iic t, f s ∂μ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hf.integrableOn (s := Iic (t + 1))).continuousOn_Iic_primitive_Iic.continuousAt
      (Iic_mem_nhds (by linarith))
  have hb : Integrable b μ := by
    refine (hf.norm.const_mul (‖K‖ * ∫ t, ‖f t‖ ∂μ)).mono'
      ((K.continuous.comp hc).aestronglyMeasurable.inner hf.aestronglyMeasurable) ?_
    filter_upwards with t
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg K))) (norm_nonneg _))
    exact (norm_integral_le_integral_norm _).trans (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun x => norm_nonneg _) hf.norm)
  let a := fun t => ⟪K (∫ s, f s ∂μ), f t⟫
  have ha : Integrable a μ := (innerSL ℝ (K (∫ s, f s ∂μ))).integrable_comp hf
  have hsub : (fun s => ⟪K (f s), ∫ t in Ioi s, f t ∂μ⟫) = fun t => a t - b t := by
    funext t
    have he := integral_add_compl (measurableSet_Iic (a := t)) hf
    rw [compl_Iic] at he
    rw [hk, real_inner_comm, eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he), map_sub,
      inner_sub_left]
  rw [hsub, integral_sub ha hb] at htri
  rw [← integral_inner hf]
  unfold a b at htri
  linarith

omit [NullSingletonClass μ] [CompleteSpace V] in
private theorem primitive_mem (z : Lp V 2 μ) (S : ℝ → Set ℝ)
    (hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S p.1}) :
    MemLp (fun t => ∫ s in S t, z s ∂μ) 2 μ := by
  have hi := (Lp.memLp z).integrable (by norm_num)
  refine MemLp.of_bound ?_ (∫ s, ‖z s‖ ∂μ) (.of_forall fun t => ?_)
  · have hS (t : ℝ) : MeasurableSet (S t) := hs.preimage (measurable_const.prodMk measurable_id)
    simp_rw [← integral_indicator (hS _)]
    exact (StronglyMeasurable.integral_prod_right
      (f := fun t => (S t).indicator (⇑z))
      (((Lp.stronglyMeasurable z).comp_measurable measurable_snd).indicator hs))
      |>.aestronglyMeasurable
  · exact (norm_integral_le_integral_norm _).trans (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun _ => norm_nonneg _) hi.norm)

private def back (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Lp V 2 μ →ₗ[ℝ] Lp V 2 μ where
  toFun z := (primitive_mem z Ioi (measurableSet_lt measurable_fst measurable_snd)).toLp _
  map_add' x y := by
    let p (z : Lp V 2 μ) := primitive_mem z Ioi (measurableSet_lt measurable_fst measurable_snd)
    apply Lp.ext
    refine (p _).coeFn_toLp.trans (EventuallyEq.trans ?_
      ((Lp.coeFn_add _ _).trans ((p x).coeFn_toLp.add (p y).coeFn_toLp)).symm)
    filter_upwards with t
    exact (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add x y))).trans
      (integral_add ((Lp.memLp x).integrable (by norm_num)).restrict
        ((Lp.memLp y).integrable (by norm_num)).restrict)
  map_smul' c x := by
    let p (z : Lp V 2 μ) := primitive_mem z Ioi (measurableSet_lt measurable_fst measurable_snd)
    apply Lp.ext
    refine (p _).coeFn_toLp.trans (EventuallyEq.trans ?_
      ((Lp.coeFn_smul c _).trans ((p x).coeFn_toLp.const_smul c)).symm)
    filter_upwards with t
    exact (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c x))).trans (integral_smul c _)

omit [NullSingletonClass μ] [CompleteSpace V] in
private theorem back_ae (z : Lp V 2 μ) :
    ⇑(back μ z) =ᵐ[μ] fun t => ∫ s in Ioi t, z s ∂μ :=
  (primitive_mem z Ioi (measurableSet_lt measurable_fst measurable_snd)).coeFn_toLp

private theorem solve_range {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (J A : X →L[ℝ] X) (P : X →ₗ[ℝ] X) (F : X)
    (hP : ∀ z, 0 ≤ ⟪J (P z), z⟫) (hJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫)
    {c : ℝ} (hc : 0 < c) (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) :
    ∃ u, ∀ z, ⟪J u, z⟫ = ⟪F - A u, P z⟫ := by
  let B := J.toLinearMap + A.adjoint.toLinearMap.comp P
  let L := (innerₗ X F).comp P
  have hb (z : X) : c * ‖P z‖ ^ 2 ≤ ⟪P z, B z⟫ := by
    change _ ≤ ⟪P z, J z + A.adjoint (P z)⟫
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, ← hJ]
    exact (hA _).trans (le_add_of_nonneg_left (hP z))
  have hbound (z : X) : ‖L z‖ ≤ (‖F‖ / c) * ‖B z‖ := by
    have h : ‖P z‖ ≤ ‖B z‖ / c := by
      rw [le_div_iff₀ hc]
      rcases (norm_nonneg (P z)).eq_or_lt with hz | hz
      · rw [← hz, zero_mul]; exact norm_nonneg _
      apply le_of_mul_le_mul_right _ hz
      nlinarith [hb z, real_inner_le_norm (P z) (B z)]
    exact (norm_inner_le_norm F (P z)).trans
      ((mul_le_mul_of_nonneg_left h (norm_nonneg F)).trans_eq (by ring))
  have hk : B.ker ≤ L.ker := by
    intro z hz
    have he : B z = 0 := hz
    have hx := hbound z
    rw [he, norm_zero, mul_zero, norm_le_zero_iff] at hx
    exact hx
  let m := (B.ker.liftQ L hk).comp B.quotKerEquivRange.symm.toLinearMap
  have hm (z : X) : m (B.rangeRestrict z) = L z := by
    change B.ker.liftQ L hk (B.quotKerEquivRange.symm (B.quotKerEquivRange (B.ker.mkQ z))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have hmb : ∀ q : B.range, ‖m q‖ ≤ (‖F‖ / c) * ‖q‖ := by
    rintro ⟨_, z, rfl⟩
    change ‖m (B.rangeRestrict z)‖ ≤ _
    rw [hm]; exact hbound z
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq B.range (m.mkContinuous (‖F‖ / c) hmb)
  let u := (InnerProductSpace.toDual ℝ X).symm G
  refine ⟨u, fun z => ?_⟩
  have hu : ⟪u, J z + A.adjoint (P z)⟫ = ⟪F, P z⟫ := by
    unfold u
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hG (B.rangeRestrict z)).trans (hm z)
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right] at hu
  rw [hJ, inner_sub_left]
  linarith

private theorem solve_primitive (j : V →L[ℝ] H) (A : Lp V 2 μ →L[ℝ] Lp V 2 μ)
    (F : Lp V 2 μ) {c : ℝ} (hc : 0 < c) (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) :
    ∃ u : Lp V 2 μ, ∀ᵐ t ∂μ, j.adjoint (j (u t)) = ∫ s in Iic t, (F - A u) s ∂μ := by
  let K := j.adjoint.comp j
  let J := ContinuousLinearMap.compLpL 2 μ K
  have hk (x y : V) : ⟪K x, y⟫ = ⟪x, K y⟫ := by
    simp only [K, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  have hJ (x y : Lp V 2 μ) : ⟪J x, y⟫ = ⟪x, J y⟫ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [K.coeFn_compLpL x, K.coeFn_compLpL y] with t hx hy
    exact (congrArg (fun v => ⟪v, y t⟫) hx).trans
      ((hk _ _).trans (congrArg (fun v => ⟪x t, v⟫) hy.symm))
  have hP (z : Lp V 2 μ) : 0 ≤ ⟪J (back μ z), z⟫ := by
    have hz := (Lp.memLp z).integrable (by norm_num)
    have hs := half_square K hk hz
    have ht := triangle (K.integrable_comp hz) hz
    simp_rw [K.integral_comp_comm hz.integrableOn] at ht
    rw [ht] at hs
    have hnon : 0 ≤ ⟪K (∫ t, z t ∂μ), ∫ t, z t ∂μ⟫ := by
      rw [show K = j.adjoint.comp j from rfl, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    rw [hs, two_mul] at hnon
    rw [hJ, real_inner_comm, L2.inner_def]
    refine le_trans (show 0 ≤ ∫ s, ⟪K (z s), ∫ t in Ioi s, z t ∂μ⟫ ∂μ by linarith) ?_
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [K.coeFn_compLpL z, back_ae z] with t ht₁ ht₂
    change ⟪K (z t), _⟫ = ⟪(ContinuousLinearMap.compLpL 2 μ K z) t, back μ z t⟫
    rw [ht₁, ht₂]
  obtain ⟨u, hu⟩ := solve_range J A (back μ) F hP hJ hc hA
  let G := F - A u
  have hm := primitive_mem G Iic (measurableSet_le measurable_snd measurable_fst)
  have he : J u = hm.toLp _ := by
    apply ext_inner_right ℝ
    intro z
    rw [hu, L2.inner_def, L2.inner_def]
    have ht := triangle ((Lp.memLp G).integrable (by norm_num))
      ((Lp.memLp z).integrable (by norm_num))
    refine Eq.trans ?_ (ht.symm.trans ?_)
    · apply integral_congr_ae
      filter_upwards [back_ae z] with t ht'
      rw [ht']
    · apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with t ht'
      rw [ht']
  exact ⟨u, (K.coeFn_compLpL u).symm.trans ((EventuallyEq.of_eq (congrArg
    (fun f : Lp V 2 μ => ⇑f) he)).trans hm.coeFn_toLp)⟩

private theorem regularize (j : V →L[ℝ] H) {a : ℝ} (ha : 0 < a) :
    ∃ R : V →L[ℝ] V, ∀ f y, ⟪f, y⟫ = ⟪j (R f), j y⟫ + a * ⟪R f, y⟫ := by
  let A := j.adjoint.comp j + a • ContinuousLinearMap.id ℝ V
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB (x y : V) : B x y = ⟪j x, j y⟫ + a * ⟪x, y⟫ := by
    change ⟪j.adjoint (j x) + a • x, y⟫ = _
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
  have hc : IsCoercive B := by
    refine ⟨a, ha, fun x => ?_⟩
    rw [hB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let e := hc.continuousLinearEquivOfBilin
  refine ⟨e.symm.toContinuousLinearMap, fun f y => ?_⟩
  exact (congrArg (fun z => ⟪z, y⟫) (e.apply_symm_apply f)).symm.trans
    ((hc.continuousLinearEquivOfBilin_apply _ _).trans (hB _ _))

omit [CompleteSpace V] [CompleteSpace H] in
private theorem compare_reg (j : V →L[ℝ] H) {f x y : V} {a b : ℝ} (hb : 0 ≤ b) (ha : b < a)
    (hx : ∀ z, ⟪f, z⟫ = ⟪j x, j z⟫ + a * ⟪x, z⟫)
    (hy : ∀ z, ⟪f, z⟫ = ⟪j y, j z⟫ + b * ⟪y, z⟫) :
    ‖x - y‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖x‖ ^ 2 ∧
    ‖j x - j y‖ ^ 2 ≤ ⟪f, y⟫ - ⟪f, x⟫ ∧ ‖j x - j y‖ ^ 2 ≤ a * ‖y‖ ^ 2 := by
  have hxx := hx x
  have hxy := hx y
  have hyx := hy x
  have hyy := hy y
  rw [real_inner_comm (j x) (j y), real_inner_comm x y] at hyx
  simp only [real_inner_self_eq_norm_sq] at hxx hyy
  have h₁ : (a - b) * (‖x‖ ^ 2 - ⟪x, y⟫) ≤ 0 := by
    have hu := sq_nonneg ‖j x - j y‖
    have hv := mul_nonneg hb (sq_nonneg ‖x - y‖)
    rw [norm_sub_sq_real] at hu hv
    linarith
  have h₂ := nonpos_of_mul_nonpos_right h₁ (sub_pos.mpr ha)
  have h₃ := mul_nonneg (sub_pos.mpr ha).le (sq_nonneg ‖x‖)
  have h₄ := mul_nonneg (hb.trans ha.le) (sq_nonneg ‖x - y‖)
  have h₅ := mul_nonneg hb (sq_nonneg ‖x - y‖)
  rw [norm_sub_sq_real] at h₄ h₅
  rw [norm_sub_sq_real, norm_sub_sq_real]
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [mul_nonneg hb (sq_nonneg ‖x‖), mul_nonneg hb (sq_nonneg ‖y‖)]

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
private theorem norm_cauchy (x : ℕ → V) (B : ℝ) (hb : ∀ n, ‖x n‖ ≤ B)
    (hd : ∀ n m, n < m → ‖x n - x m‖ ^ 2 ≤ ‖x m‖ ^ 2 - ‖x n‖ ^ 2) : CauchySeq x := by
  let q := fun n => ‖x n‖ ^ 2
  have hq : Monotone q := by
    intro n m h
    rcases h.eq_or_lt with rfl | h'
    · exact le_rfl
    exact sub_nonneg.mp ((sq_nonneg _).trans (hd _ _ h'))
  have hsup : BddAbove (range q) := ⟨B ^ 2, by
    rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ (norm_nonneg _) (hb n) _⟩
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := ((tendsto_atTop_ciSup hq hsup).eventually
    (lt_mem_nhds (show (⨆ n, q n) - ε ^ 2 < ⨆ n, q n by linarith [sq_pos_of_pos hε]))).exists
  refine ⟨N, fun m hm => ?_⟩
  rcases hm.eq_or_lt with rfl | hlt
  · simpa using hε
  rw [dist_comm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
  exact (hd _ _ hlt).trans_lt (by change q m - q N < _; linarith [le_ciSup hsup m])

omit [IsFiniteMeasure μ] [NullSingletonClass μ] in
private theorem projected_limit (j : V →L[ℝ] H) (u G : Lp V 2 μ) (x : ℕ → ℝ → V)
    (hc : ∀ n, Continuous (x n)) (hb : ∀ n, ∀ᵐ t ∂μ, ‖x n t‖ ≤ ‖u t‖)
    (hx : ∀ᵐ t ∂μ, CauchySeq fun n => x n t)
    (hd : ∀ n m, n < m → ∀ t, ‖j (x n t) - j (x m t)‖ ^ 2 ≤
      2 * ∫ s in Iic t, ⟪x m s - x n s, G s⟫ ∂μ) :
    ∃ p : ℝ → H, Continuous p ∧ ∀ t, Tendsto (fun n => j (x n t)) atTop (𝓝 (p t)) := by
  let D := fun (k : ℕ × ℕ) (t : ℝ) => ‖x k.2 t - x k.1 t‖ * ‖G t‖
  let b := fun t => 2 * (‖u t‖ * ‖G t‖)
  have hi : Integrable b μ := ((Lp.memLp u).norm.integrable_mul (Lp.memLp G).norm).const_mul 2
  have hmeas (k) : AEStronglyMeasurable (D k) μ :=
    ((hc k.2).sub (hc k.1)).norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G).norm
  have hdom (k) : ∀ᵐ t ∂μ, ‖D k t‖ ≤ b t := by
    filter_upwards [hb k.1, hb k.2] with t h₁ h₂
    dsimp [D, b]
    rw [abs_of_nonneg (by positivity), ← mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
      (norm_nonneg _)
  have hlim : Tendsto (fun k => ∫ t, D k t ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence b (.of_forall hmeas) (.of_forall hdom) hi
    filter_upwards [hx] with t ht
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ht
    rw [← prod_atTop_atTop_eq]
    simpa [D] using (((hy.comp tendsto_snd).sub (hy.comp tendsto_fst)).norm.mul_const ‖G t‖)
  have hu (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t,
      dist (j (x n t)) (j (x m t)) < ε := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually
      (gt_mem_nhds (show 0 < ε ^ 2 / 2 by positivity)))
    let N := max k.1 k.2
    have hlt (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) (hnm : n < m) (t : ℝ) :
        dist (j (x n t)) (j (x m t)) < ε := by
      have hdi := hi.mono' (hmeas (n, m)) (hdom _)
      have hh : (∫ s in Iic t, ⟪x m s - x n s, G s⟫ ∂μ) ≤ ∫ s, D (n, m) s ∂μ := by
        refine le_trans (le_trans (Real.le_norm_self _) (norm_integral_le_integral_norm
          (fun s => ⟪x m s - x n s, G s⟫))) ?_
        refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s := Iic t))
          (show 0 ≤ᵐ[μ] D (n, m) from .of_forall fun _ => mul_nonneg (norm_nonneg _)
            (norm_nonneg _)) hdi)
        exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hdi.restrict
          (.of_forall fun s => norm_inner_le_norm (𝕜 := ℝ) (x m s - x n s) (G s))
      rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
      have he := hk (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
      linarith [hd n m hnm t]
    refine ⟨N, fun n hn m hm t => ?_⟩
    rcases lt_trichotomy n m with h | rfl | h
    · exact hlt n m hn hm h t
    · simpa using hε
    · rw [dist_comm]; exact hlt m n hm hn h t
  have hp (t : ℝ) : CauchySeq (fun n => j (x n t)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun n hn m hm => hN n hn m hm t⟩
  choose p h using fun t => cauchySeq_tendsto_of_complete (hp t)
  have hl : TendstoUniformly (fun n t => j (x n t)) p atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hu _ (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn t
    exact lt_of_le_of_lt (le_of_tendsto ((h t).dist tendsto_const_nhds)
      ((eventually_ge_atTop N).mono fun m hm => (hN m hm n hn t).le)) (half_lt_self hε)
  exact ⟨p, hl.continuous (.of_forall fun n => j.continuous.comp (hc n)), h⟩

private theorem continuous_values (j : V →L[ℝ] H) (u G : Lp V 2 μ)
    (he : ∀ᵐ t ∂μ, j.adjoint (j (u t)) = ∫ s in Iic t, G s ∂μ) :
    ∃ p : ℝ → H, Continuous p ∧ (∀ t, μ (Iic t) = 0 → p t = 0) ∧
      ∀ᵐ t ∂μ, p t = j (u t) := by
  let a := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)
  have ha (n) : 0 < a n := by unfold a; positivity
  have hl {n m} (h : n < m) : a m < a n :=
    one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  choose R hR using fun n => regularize j (ha n)
  have hs (n) (y z : V) : ⟪R n y, z⟫ = ⟪y, R n z⟫ := by
    rw [real_inner_comm, hR n z, hR n y, real_inner_comm (j (R n y)) (j (R n z)),
      real_inner_comm (R n y) (R n z)]
  let W := fun t => ∫ s in Iic t, G s ∂μ
  let x := fun n t => R n (W t)
  have hi := (Lp.memLp G).integrable (by norm_num)
  have hc : Continuous W := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hi.integrableOn (s := Iic (t + 1))).continuousOn_Iic_primitive_Iic.continuousAt
      (Iic_mem_nhds (by linarith))
  have hb : ∀ᵐ t ∂μ, ∀ n, ‖x n t‖ ≤ ‖u t‖ ∧
      ‖j (x n t) - j (u t)‖ ^ 2 ≤ a n * ‖u t‖ ^ 2 := by
    filter_upwards [he] with t ht n
    have h₀ (y : V) : ⟪W t, y⟫ = ⟪j (u t), j y⟫ + 0 * ⟪u t, y⟫ := by
      rw [show W t = j.adjoint (j (u t)) from ht.symm,
        ContinuousLinearMap.adjoint_inner_left, zero_mul, add_zero]
    have hq := compare_reg j le_rfl (ha n) (hR n (W t)) h₀
    exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (sub_nonneg.mp ((sq_nonneg _).trans hq.1)), hq.2.2⟩
  have hx : ∀ᵐ t ∂μ, CauchySeq fun n => x n t := by
    filter_upwards [hb] with t ht
    exact norm_cauchy _ ‖u t‖ (fun n => (ht n).1) fun n m h =>
      (compare_reg j (ha m).le (hl h) (hR n (W t)) (hR m (W t))).1
  have hd (n m) (hnm : n < m) (t : ℝ) : ‖j (x n t) - j (x m t)‖ ^ 2 ≤
      2 * ∫ s in Iic t, ⟪x m s - x n s, G s⟫ ∂μ := by
    refine (compare_reg j (ha m).le (hl hnm) (hR n (W t)) (hR m (W t))).2.1.trans_eq ?_
    let K := R m - R n
    have hk (y z : V) : ⟪K y, z⟫ = ⟪y, K z⟫ := by
      simp only [K, sub_apply, inner_sub_left, inner_sub_right, hs]
    rw [← inner_sub_right, real_inner_comm]
    refine (half_square K hk (hi.restrict (s := Iic t))).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hst
    rw [Measure.restrict_restrict_of_subset (Iic_subset_Iic.mpr hst)]
    rfl
  obtain ⟨p, hp, hp'⟩ := projected_limit j u G x (fun n => (R n).continuous.comp hc)
    (fun n => hb.mono fun _ ht => (ht n).1) hx hd
  refine ⟨p, hp, ?_, ?_⟩
  · intro t ht
    refine tendsto_nhds_unique (hp' t) ?_
    simp [x, W, Measure.restrict_eq_zero.mpr ht]
  · filter_upwards [hb] with t ht
    have hlim : Tendsto (fun n => a n * ‖u t‖ ^ 2) atTop (𝓝 0) := by
      simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖u t‖ ^ 2)
    have hle := le_of_tendsto_of_tendsto (((hp' t).sub
      (tendsto_const_nhds (x := j (u t)))).norm.pow 2) hlim (.of_forall fun n => (ht n).2)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p t - j (u t))]))

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- For a finite atomless time measure on the line and a real Hilbert space embedded
isometrically in the spatial triples, let `A` be a bounded coercive operator on the
four-component `L²` path space and let `F` be a forcing path. Some graph path `u` has a
continuous volume projection, zero whenever the preceding time interval has measure zero.
Pairing the projected values against the projection of `z` is equivalent to pairing `F - A u`
against the terminal primitive of `z`. -/
public theorem evolution {n : ℕ} {Ω : Set (E n)} (e : V →ₗᵢ[ℝ] Triple Ω)
    (A : Lp (Four V) 2 μ →L[ℝ] Lp (Four V) 2 μ) (F : Lp (Four V) 2 μ)
    {c : ℝ} (hc : 0 < c) (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) :
    ∃ (u : Lp (Four V) 2 μ) (p : ℝ → Values Ω), Continuous p ∧ (∀ t, μ (Iic t) = 0 → p t = 0) ∧
      (∀ᵐ t ∂μ, p t = project e (u t)) ∧ ∀ z : Lp (Four V) 2 μ,
        (∫ t, ⟪project e (u t), project e (z t)⟫ ∂μ) =
          ∫ s, ⟪(F - A u) s, ∫ t in Ioi s, z t ∂μ⟫ ∂μ := by
  obtain ⟨u, hu⟩ := solve_primitive (project e) A F hc hA
  obtain ⟨p, hp, hz, he⟩ := continuous_values (project e) u (F - A u) hu
  refine ⟨u, p, hp, hz, he, fun z => ?_⟩
  rw [← triangle ((Lp.memLp (F - A u)).integrable (by norm_num))
    ((Lp.memLp z).integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  rw [← ht, ContinuousLinearMap.adjoint_inner_left]

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
