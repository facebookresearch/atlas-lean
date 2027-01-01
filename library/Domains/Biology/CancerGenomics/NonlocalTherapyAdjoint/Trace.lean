/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Time traces in the pivot Hilbert space

For a bounded linear injection `i : V → H`, the scalar time equation gives a primitive of
`g` in `V` that agrees with `i† i z` almost everywhere. Inverting `i† i + ε I` on that
primitive gives absolutely continuous paths up to both endpoints. The energy estimate for
their differences gives uniform convergence in `H`. The construction uses no prescribed
initial or final value.
-/

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} {z g b : ℝ → V}

local notation "μ" => volume.restrict (Ioo 0 T)

private lemma test_primitive (hT : 0 < T) {f : ℝ → ℝ} (hf : IsTimeTest T f)
    (h0 : ∫ t in Ioo 0 T, f t = 0) : ∃ θ, IsTimeTest T θ ∧ deriv θ = f := by
  let θ (t : ℝ) := ∫ x in (0 : ℝ)..t, f x
  have hc := hf.1.continuous
  have hd (t : ℝ) : HasDerivAt θ (f t) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have he : deriv θ = f := funext fun t => (hd t).deriv
  refine ⟨θ, ⟨contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, he.symm ▸ hf.1⟩,
    ?_⟩, he⟩
  let K := insert (T / 2) (tsupport f)
  have hk : IsCompact K := hf.2.1.isCompact.insert _
  have hk' : K ⊆ Ioo 0 T := insert_subset ⟨by linarith, by linarith⟩ hf.2.2
  obtain ⟨a, ha⟩ := hk.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b, hb⟩ := hk.exists_isGreatest (insert_nonempty _ _)
  have ha' := (hk' ha.1).1
  have hb' := (hk' hb.1).2
  have hθ : tsupport θ ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change θ x ≠ 0 at hx
    constructor
    · by_contra! h
      apply hx
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
        intervalIntegral.integral_zero
      intro y hy
      by_contra hne
      have hyf : y ∈ tsupport f := subset_closure (show y ∈ Function.support f from hne)
      have hya := ha.2 (mem_insert_of_mem _ hyf)
      exact (max_lt ha' h).not_ge (hya.trans hy.2)
    · by_contra! h
      apply hx
      have hT0 : θ T = 0 := by
        rw [show θ T = ∫ t in (0 : ℝ)..T, f t from rfl, intervalIntegral.integral_of_le hT.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact h0
      have hTx : (∫ t in T..x, f t) = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
          intervalIntegral.integral_zero
        intro y hy
        by_contra hne
        have hyf : y ∈ tsupport f := subset_closure (show y ∈ Function.support f from hne)
        have hyb := hb.2 (mem_insert_of_mem _ hyf)
        exact (lt_min hb' h).not_ge (hy.1.trans hyb)
      exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 T)
        (hc.intervalIntegrable T x)).symm.trans (by rw [hTx, add_zero]; exact hT0)
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hθ,
    hθ.trans (Icc_subset_Ioo ha' hb')⟩

private lemma test_one (hT : 0 < T) : ∃ φ, IsTimeTest T φ ∧ ∫ t in Ioo 0 T, φ t = 1 := by
  let B : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  have hs : tsupport (B.normed volume) ⊆ Ioo 0 T := by
    rw [B.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(T / 4) ≤ x - T / 2 ∧ x - T / 2 ≤ T / 4 at hx
    constructor <;> linarith
  refine ⟨B.normed volume, ⟨B.contDiff_normed, B.hasCompactSupport_normed, hs⟩, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    not_not.mp fun h => hx (hs (subset_closure
      (show x ∈ Function.support (B.normed volume) from h)))]
  exact B.integral_normed

private lemma ae_const (hT : 0 < T) {f : ℝ → V} (hf : Integrable f μ)
    (hd : ∀ θ, IsTimeTest T θ → ∫ t in Ioo 0 T, deriv θ t • f t = 0) :
    ∃ c : V, ∀ᵐ t ∂μ, f t = c := by
  obtain ⟨φ, hφ, hone⟩ := test_one hT
  let c := ∫ t in Ioo 0 T, φ t • f t
  refine ⟨c, ?_⟩
  have hmul {p : ℝ → ℝ} (hp : Continuous p) : Integrable (fun t => p t • f t) μ := by
    rw [restrict_Ioo_eq_restrict_Icc] at hf ⊢
    exact IntegrableOn.continuousOn_smul hf hp.continuousOn isCompact_Icc
  have hf' : IntegrableOn (fun t => f t - c) (Ioo 0 T) := hf.sub (integrable_const _)
  have hz : ∀ᵐ t ∂μ, f t - c = 0 := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf'.locallyIntegrableOn
    intro p hp hpc hps
    let a := ∫ t in Ioo 0 T, p t
    let q (t : ℝ) := p t - a * φ t
    have hq : IsTimeTest T q := by
      have hs : tsupport q ⊆ Ioo 0 T := (tsupport_sub p (fun t => a * φ t)).trans
        (union_subset hps ((tsupport_smul_subset_right (fun _ => a) φ).trans hφ.2.2))
      exact ⟨hp.sub (contDiff_const.mul hφ.1),
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport q) (hs.trans Ioo_subset_Icc_self), hs⟩
    have hq0 : ∫ t in Ioo 0 T, q t = 0 := by
      have int (w : ℝ → ℝ) (hw : Continuous w) : Integrable w μ := by
        rw [restrict_Ioo_eq_restrict_Icc]
        exact hw.integrableOn_Icc
      unfold q
      rw [integral_sub (int _ hp.continuous) (int (fun t => a * φ t)
        (continuous_const.mul hφ.1.continuous)),
        integral_const_mul, hone, mul_one, sub_self]
    obtain ⟨θ, hθ, he⟩ := test_primitive hT hq hq0
    have h := hd θ hθ
    rw [he] at h
    simp only [q, sub_smul, mul_smul] at h
    have hi : Integrable (fun t => a • φ t • f t) μ := (hmul hφ.1.continuous).smul a
    rw [integral_sub (hmul hp.continuous) hi, integral_smul] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (by
      intro x hx
      have heq : p x = 0 := by
        by_contra hne
        exact hx (hps (subset_closure (show x ∈ Function.support p from hne)))
      simp [heq])]
    simp only [smul_sub]
    have hip : Integrable p μ := hp.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [integral_sub (hmul hp.continuous) (hip.smul_const c), integral_smul_const]
    exact h
  exact hz.mono fun t ht => sub_eq_zero.mp ht

omit [CompleteSpace V] in
private lemma ac_primitive (hT : 0 < T) (hg : Integrable g μ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in (0 : ℝ)..x, g t) 0 T := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  have hnorm := hi.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  unfold AbsolutelyContinuousOnInterval at hnorm ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ hnorm
  rw [eventually_inf_principal]
  filter_upwards with p hp
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨h₁, h₂⟩ := hp.1 j hj
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc h₁))
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc h₂)),
    intervalIntegral.integral_interval_sub_left
    (hi.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc h₁))
    (hi.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc h₂))]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

omit [CompleteSpace H] in
/-- For `T > 0`, on each closed subinterval of `[0,T]`, the change in squared norm of an
absolutely continuous path in a real inner product space is twice the integral of its
pairing with its almost-everywhere derivative. -/
public theorem ac_energy {x y : ℝ → H} (hT : 0 < T)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hy : ∀ᵐ t ∂μ, HasDerivAt x (y t) t) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) : ‖x t‖ ^ 2 - ‖x s‖ ^ 2 = 2 * ∫ r in Ioo s t, ⟪y r, x r⟫ := by
  have hsub : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT.le]
    exact uIcc_subset_Icc hs ht
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hx.mono hsub)
  have hsq : AbsolutelyContinuousOnInterval (fun r => ‖x r‖ ^ 2) s t := by
    simp only [sq]
    exact hn.mul hn
  have hi := hsq.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst, ← restrict_Ioo_eq_restrict_Ioc] at hi
  rw [← hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 ht.2) hy] with r hr
  rw [hr.norm_sq.deriv, real_inner_comm]

omit [CompleteSpace V] in
private lemma ac_pairing (hT : 0 < T) (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hd : ∀ᵐ t ∂μ, HasDerivAt b (g t) t) (v : V) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    (∫ t in Ioo 0 T, ⟪b t, v⟫ * deriv θ t + ⟪g t, v⟫ * θ t) =
      ⟪b T, v⟫ * θ T - ⟪b 0, v⟫ * θ 0 := by
  have hp : AbsolutelyContinuousOnInterval (fun t => ⟪b t, v⟫) 0 T := by
    simp_rw [real_inner_comm v]
    exact (innerSL ℝ v).lipschitzWith.comp_absolutelyContinuousOnInterval hb
  have hac : AbsolutelyContinuousOnInterval θ 0 T :=
    (hθ.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
  have h := (hp.mul hac).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hd] with t ht
  have hθ' := (contDiff_infty_iff_deriv.mp hθ).1
  have hd' := (ht.inner ℝ (hasDerivAt_const t v)).mul (hθ' t).hasDerivAt
  simp only [inner_zero_right, zero_add] at hd'
  rw [add_comm]
  exact hd'.deriv.symm

private lemma primitive_pairing (hT : 0 < T) (hg : Integrable g μ) (v : V) {θ : ℝ → ℝ}
    (hθ : IsTimeTest T θ) :
    ∫ t in Ioo 0 T, ⟪(∫ r in (0 : ℝ)..t, g r), v⟫ * deriv θ t + ⟪g t, v⟫ * θ t = 0 := by
  have he (t : ℝ) (ht : t ∉ Ioo 0 T) : θ t = 0 := by
    by_contra hne
    exact ht (hθ.2.2 (subset_closure (show t ∈ Function.support θ from hne)))
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
  have hd : ∀ᵐ t ∂μ, HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, g r) (g t) t := by
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioo]
      with t ht hmem
    have hmem' : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hmem
    exact ht hmem' 0 left_mem_uIcc
  rw [ac_pairing hT (ac_primitive hT hg) hd v hθ.1, he T (by simp), he 0 (by simp),
    mul_zero, mul_zero, sub_zero]

private lemma recover_primitive (hT : 0 < T) (i : V →L[ℝ] H)
    (hz : MemLp z 2 μ) (hg : MemLp g 2 μ)
    (hw : ∀ v : V, ∀ θ, IsTimeTest T θ →
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + ⟪g t, v⟫ * θ t = 0) :
    ∃ b : ℝ → V, AbsolutelyContinuousOnInterval b 0 T ∧
      (∀ᵐ t ∂μ, HasDerivAt b (g t) t) ∧ ∀ᵐ t ∂μ, b t = i.adjoint (i (z t)) := by
  let A (t : ℝ) := i.adjoint (i (z t))
  let G (t : ℝ) := ∫ r in (0 : ℝ)..t, g r
  have hg' : Integrable g μ := hg.integrable (by norm_num)
  have hA : Integrable A μ := ((hz.continuousLinearMap_comp i).continuousLinearMap_comp
    i.adjoint).integrable (by norm_num)
  have hG : AbsolutelyContinuousOnInterval G 0 T := ac_primitive hT hg'
  have hGi : Integrable G μ := by
    rw [restrict_Ioo_eq_restrict_Icc, ← uIcc_of_le hT.le]
    exact hG.continuousOn.integrableOn_compact isCompact_uIcc
  have hmul {p : ℝ → ℝ} (hp : Continuous p) {f : ℝ → V} (hf : Integrable f μ) :
      Integrable (fun t => p t • f t) μ := by
    rw [restrict_Ioo_eq_restrict_Icc] at hf ⊢
    exact IntegrableOn.continuousOn_smul hf hp.continuousOn isCompact_Icc
  have hder : ∀ θ, IsTimeTest T θ → ∫ t in Ioo 0 T, deriv θ t • (A t - G t) = 0 := by
    intro θ hθ
    have hθ' := (contDiff_infty_iff_deriv.mp hθ.1).2.continuous
    have h1 := hmul hθ' hA
    have h2 := hmul hθ' hGi
    have h3 := hmul hθ.1.continuous hg'
    simp only [smul_sub]
    rw [integral_sub h1 h2, sub_eq_zero]
    apply ext_inner_left ℝ
    intro v
    have he {f : ℝ → V} (hf : Integrable (fun t => deriv θ t • f t) μ)
        (hf' : ∫ t in Ioo 0 T, ⟪f t, v⟫ * deriv θ t + ⟪g t, v⟫ * θ t = 0) :
        ⟪v, ∫ t in Ioo 0 T, deriv θ t • f t⟫ = -⟪v, ∫ t in Ioo 0 T, θ t • g t⟫ := by
      rw [← integral_inner hf, ← integral_inner h3, eq_neg_iff_add_eq_zero,
        ← integral_add (hf.const_inner _) (h3.const_inner _)]
      simp_rw [real_inner_smul_right, real_inner_comm _ v, mul_comm (deriv θ _), mul_comm (θ _)]
      exact hf'
    rw [he h1 (by simp only [A, ContinuousLinearMap.adjoint_inner_left]; exact hw v θ hθ),
      he h2 (primitive_pairing hT hg' v hθ)]
  obtain ⟨c, hc⟩ := ae_const hT (hA.sub hGi) hder
  have hcon : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
    contDiffOn_const.absolutelyContinuousOnInterval
  refine ⟨fun t => c + G t, hcon.add hG, ?_, ?_⟩
  · have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg'
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioo]
      with t ht hmem
    have hmem' : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hmem
    exact (ht hmem' 0 left_mem_uIcc).const_add c
  · filter_upwards [hc] with t ht
    exact (sub_eq_iff_eq_add.mp ht).symm

/-- Let `T > 0` and let `i` be a bounded linear map between real Hilbert spaces.
For square-integrable `z` and `g` satisfying `(i† i z)' = g` in distributions, integration
by parts against a smooth scalar function recovers the two endpoint pairings of any
continuous representative of `i z` on `[0,T]`. -/
public theorem trace_pairing (hT : 0 < T) (i : V →L[ℝ] H)
    (hz : MemLp z 2 μ) (hg : MemLp g 2 μ)
    (hw : ∀ v : V, ∀ θ, IsTimeTest T θ →
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + ⟪g t, v⟫ * θ t = 0)
    {u : ℝ → H} (hu : ContinuousOn u (Icc 0 T)) (hrep : ∀ᵐ t ∂μ, u t = i (z t))
    (v : V) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    (∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + ⟪g t, v⟫ * θ t) =
      ⟪u T, i v⟫ * θ T - ⟪u 0, i v⟫ * θ 0 := by
  obtain ⟨b, hb, hd, he⟩ := recover_primitive hT i hz hg hw
  have hc : ContinuousOn b (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hb.continuousOn
  have heq : EqOn b (fun t => i.adjoint (u t)) (Icc 0 T) := by
    have h : b =ᵐ[volume.restrict (Icc 0 T)] (fun t => i.adjoint (u t)) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [he, hrep] with t ht hut
      rw [ht, hut]
    exact Measure.eqOn_of_ae_eq h hc (i.adjoint.continuous.comp_continuousOn hu)
      (by rw [interior_Icc, closure_Ioo hT.ne])
  have h := ac_pairing hT hb hd v hθ
  rw [heq (right_mem_Icc.mpr hT.le), heq (left_mem_Icc.mpr hT.le),
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [he] with t ht
  rw [ht, ContinuousLinearMap.adjoint_inner_left]

private lemma resolvent (i : V →L[ℝ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ R S : V →L[ℝ] V, (∀ x, R (i.adjoint (i x)) = S x) ∧
      (∀ x, i.adjoint (i (R x)) = S x) ∧ (∀ x, ‖S x‖ ≤ ‖x‖) ∧
      ∀ x, S x = x - ε • R x := by
  let A := i.adjoint.comp i
  let L := A + ε • ContinuousLinearMap.id ℝ V
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hB : IsCoercive B := by
    refine ⟨ε, hε, fun x => ?_⟩
    change ε * ‖x‖ * ‖x‖ ≤ ⟪i.adjoint (i x) + ε • x, x⟫
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc, ← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let e := hB.continuousLinearEquivOfBilin
  have hL (x : V) : e x = A x + ε • x :=
    ext_inner_right ℝ fun y => hB.continuousLinearEquivOfBilin_apply x y
  let R := e.symm.toContinuousLinearMap
  have hAR (x : V) : A (R x) = x - ε • R x :=
    eq_sub_iff_add_eq.mpr ((hL (R x)).symm.trans (e.apply_symm_apply x))
  have hRA (x : V) : R (A x) = x - ε • R x := by
    have h : R (e x) = x := e.symm_apply_apply x
    rw [hL, map_add, map_smul] at h
    exact eq_sub_iff_add_eq.mpr h
  refine ⟨R, A.comp R, fun x => (hRA x).trans (hAR x).symm, fun _ => rfl, ?_, hAR⟩
  intro x
  change ‖A (R x)‖ ≤ ‖x‖
  have hpos : 0 ≤ ⟪A (R x), R x⟫ := by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, sq_nonneg]
  have hle := real_inner_le_norm (A (R x)) x
  have hrel : ‖A (R x)‖ ^ 2 ≤ ⟪A (R x), x⟫ := by
    conv_rhs => rhs; rw [← sub_add_cancel x (ε • R x), ← hAR x]
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    exact le_add_of_nonneg_right (mul_nonneg hε.le hpos)
  nlinarith [norm_nonneg x]

private lemma regularizers (i : V →L[ℝ] H) (hi : Function.Injective i) :
    ∃ R S : ℕ → V →L[ℝ] V, (∀ n x, R n (i.adjoint (i x)) = S n x) ∧
      (∀ n x, i.adjoint (i (R n x)) = S n x) ∧ (∀ n x, ‖S n x‖ ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x) := by
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose R S hR hS hc hE using fun n => resolvent i (hε n)
  refine ⟨R, S, hR, hS, hc, fun x => ?_⟩
  let A := i.adjoint.comp i
  have htop : A.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro y hy
    have h := (Submodule.mem_orthogonal A.range y).mp hy (A y) ⟨y, rfl⟩
    change ⟪i.adjoint (i y), y⟫ = 0 at h
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h
    exact show y = 0 from hi (h.trans (map_zero i).symm)
  have hmem : x ∈ closure (A.range : Set V) := by
    rw [← Submodule.topologicalClosure_coe, htop]; exact Submodule.mem_top
  have hlip (n : ℕ) : LipschitzWith 1 (S n) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact hc n _
  have hu := LipschitzWith.uniformEquicontinuous (fun n => ⇑(S n)) 1 hlip
  apply (hu.equicontinuous x).tendsto_of_mem_closure
    (continuousWithinAt_id (s := (A.range : Set V))) _ hmem
  rintro _ ⟨y, rfl⟩
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => ε n * ‖y‖) atTop (𝓝 0) := by
    simpa using he.mul_const ‖y‖
  change Tendsto (fun n => S n (i.adjoint (i y))) atTop (𝓝 (i.adjoint (i y)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hv
  intro n
  rw [hE, hR, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg (hε n).le]
  exact mul_le_mul_of_nonneg_left (hc n _) (hε n).le

private lemma regularized_energy (hT : 0 < T) (i : V →L[ℝ] H)
    (hb : AbsolutelyContinuousOnInterval b 0 T) (hd : ∀ᵐ t ∂μ, HasDerivAt b (g t) t)
    (he : ∀ᵐ t ∂μ, b t = i.adjoint (i (z t))) (R S : V →L[ℝ] V)
    (hR : ∀ x, R (i.adjoint (i x)) = S x) (hS : ∀ x, i.adjoint (i (R x)) = S x)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ‖i (R (b t))‖ ^ 2 - ‖i (R (b s))‖ ^ 2 =
      2 * ∫ r in Ioo s t, ⟪S (g r), S (z r)⟫ := by
  let L := i.comp R
  have hx := L.lipschitzWith.comp_absolutelyContinuousOnInterval hb
  have hy : ∀ᵐ r ∂μ, HasDerivAt (L ∘ b) (L (g r)) r := by
    filter_upwards [hd] with r hr
    exact L.hasFDerivAt.comp_hasDerivAt r hr
  refine (ac_energy hT hx hy hs ht hst).trans (congrArg (fun u : ℝ => 2 * u) ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 ht.2) he] with r hr
  change ⟪i (R (g r)), i (R (b r))⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, hS, hr, hR]

omit [CompleteSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma energy_bound (hT : 0 < T) {x : ℝ → H} (hx : ContinuousOn x (Icc 0 T))
    (hz : MemLp z 2 μ) (hg : MemLp g 2 μ)
    (he : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖x t‖ ^ 2 - ‖x s‖ ^ 2 = 2 * ∫ r in Ioo s t, ⟪g r, z r⟫)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t‖ ^ 2 ≤ (∫ r in Ioo 0 T, ‖x r‖ ^ 2) / T +
      2 * Real.sqrt (∫ r in Ioo 0 T, ‖g r‖ ^ 2) * Real.sqrt (∫ r in Ioo 0 T, ‖z r‖ ^ 2) := by
  have hx' : ContinuousOn (fun r => ‖x r‖ ^ 2) (Icc 0 T) := hx.norm.pow 2
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hx'
  have hmean : ‖x u‖ ^ 2 ≤ (∫ r in Ioo 0 T, ‖x r‖ ^ 2) / T := by
    rw [le_div_iff₀ hT, mul_comm]
    have h := integral_mono_ae (show Integrable (fun _ => ‖x u‖ ^ 2) μ from integrable_const _)
      (hx'.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hmin (Ioo_subset_Icc_self hr))
    simpa [integral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT.le] using h
  have hi : IntegrableOn (fun r => ‖g r‖ * ‖z r‖) (Ioo 0 T) :=
    hg.norm.integrable_mul hz.norm
  have hCS : (∫ r in Ioo 0 T, ‖g r‖ * ‖z r‖) ≤
      Real.sqrt (∫ r in Ioo 0 T, ‖g r‖ ^ 2) * Real.sqrt (∫ r in Ioo 0 T, ‖z r‖ ^ 2) := by
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_two]
    exact integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun r => norm_nonneg _) (Eventually.of_forall fun r => norm_nonneg _)
      (by simpa using hg.norm) (by simpa using hz.norm)
  have hbd (a : ℝ) (ha : a ∈ Icc 0 T) (b : ℝ) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      |‖x b‖ ^ 2 - ‖x a‖ ^ 2| ≤ 2 * ∫ r in Ioo 0 T, ‖g r‖ * ‖z r‖ := by
    rw [he a ha b hb hab, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsub := Ioo_subset_Ioo ha.1 hb.2
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.mono_set hsub)
      (Eventually.of_forall fun r => norm_inner_le_norm (g r) (z r))).trans ?_
    exact setIntegral_mono_set hi (Eventually.of_forall fun r =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Eventually.of_forall fun _ h => hsub h)
  have hm := mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2)
  rcases le_total u t with hut | htu
  · linarith [(abs_le.mp (hbd u hu t ht hut)).2]
  · linarith [(abs_le.mp (hbd t ht u hu htu)).1]

omit [CompleteSpace V] [CompleteSpace H] in
private lemma sq_diff_tendsto (i : V →L[ℝ] H) (hz : MemLp z 2 μ)
    (S : ℕ → V →L[ℝ] V) (hS : ∀ n x, ‖S n x‖ ≤ ‖x‖)
    (hl : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x)) :
    Tendsto (fun p : ℕ × ℕ => ∫ t in Ioo 0 T, ‖i ((S p.1 - S p.2) (z t))‖ ^ 2)
      atTop (𝓝 0) := by
  have hf : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have hs : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hb : Integrable (fun t => (‖i‖ * 2) ^ 2 * ‖z t‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz).const_mul _
  have heq : (∫ _t in Ioo 0 T, (0 : ℝ)) = 0 := integral_zero _ _
  suffices h : Tendsto (fun p : ℕ × ℕ => ∫ t in Ioo 0 T, ‖i ((S p.1 - S p.2) (z t))‖ ^ 2)
      atTop (𝓝 (∫ _t in Ioo 0 T, (0 : ℝ))) by rwa [heq] at h
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p =>
      Eventually.of_forall fun t => ?_) hb (Eventually.of_forall fun t => ?_)
  · have hp := hz.continuousLinearMap_comp (S p.1 - S p.2)
    exact (hp.continuousLinearMap_comp i).aestronglyMeasurable.norm.pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, mul_assoc]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (i.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hS _ _) (hS _ _))
  · have h := (((i.continuous.tendsto _).comp
      (((hl (z t)).comp hf).sub ((hl (z t)).comp hs))).norm.pow 2)
    simpa [Function.comp_def] using h

private lemma uniform_cauchy (hT : 0 < T) (i : V →L[ℝ] H) (hz : MemLp z 2 μ)
    (hg : MemLp g 2 μ) (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hd : ∀ᵐ t ∂μ, HasDerivAt b (g t) t) (he : ∀ᵐ t ∂μ, b t = i.adjoint (i (z t)))
    (R S : ℕ → V →L[ℝ] V) (hR : ∀ n x, R n (i.adjoint (i x)) = S n x)
    (hS : ∀ n x, i.adjoint (i (R n x)) = S n x) (hc : ∀ n x, ‖S n x‖ ≤ ‖x‖)
    (hl : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x)) :
    UniformCauchySeqOn (fun n t => i (R n (b t))) atTop (Icc 0 T) := by
  have h0 := (sq_diff_tendsto i hz S hc hl).div_const T
  have h1 := (sq_diff_tendsto (ContinuousLinearMap.id ℝ V) hg S hc hl).sqrt
  have h2 := (sq_diff_tendsto (ContinuousLinearMap.id ℝ V) hz S hc hl).sqrt
  have hlim := h0.add ((h1.const_mul 2).mul h2)
  simp only [ContinuousLinearMap.id_apply, zero_div, Real.sqrt_zero, mul_zero, add_zero] at hlim
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (pow_pos hε 2)))
  refine ⟨max p.1 p.2, fun m hm n hn t ht => ?_⟩
  have hmn := hp (m, n) ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩
  let D := R m - R n
  let E := S m - S n
  have hD (x : V) : D (i.adjoint (i x)) = E x := by simp [D, E, hR]
  have hE (x : V) : i.adjoint (i (D x)) = E x := by simp [D, E, hS]
  have hbc : ContinuousOn b (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hb.continuousOn
  have hx : ContinuousOn (fun r => i (D (b r))) (Icc 0 T) :=
    i.continuous.comp_continuousOn (D.continuous.comp_continuousOn hbc)
  have hbnd := energy_bound hT hx (hz.continuousLinearMap_comp E)
    (hg.continuousLinearMap_comp E) (fun _ hs _ ht hst =>
      regularized_energy hT i hb hd he D E hD hE hs ht hst) ht
  have heq : (∫ r in Ioo 0 T, ‖i (D (b r))‖ ^ 2) = ∫ r in Ioo 0 T, ‖i (E (z r))‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [he] with r hr
    rw [hr, hD]
  rw [heq] at hbnd
  have hlt : ‖i (D (b t))‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hbnd hmn
  rw [dist_eq_norm, ← map_sub, ← sub_apply]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

omit [CompleteSpace V] in
private lemma energy_limit (hz : MemLp z 2 μ) (hg : MemLp g 2 μ)
    (S : ℕ → V →L[ℝ] V) (hc : ∀ n x, ‖S n x‖ ≤ ‖x‖)
    (hl : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ r in Ioo s t, ⟪S n (g r), S n (z r)⟫) atTop
      (𝓝 (∫ r in Ioo s t, ⟪g r, z r⟫)) := by
  have hμ := Measure.restrict_mono (Ioo_subset_Ioo hs.1 ht.2) (le_refl (volume : Measure ℝ))
  have hi : Integrable (fun r => ‖g r‖ * ‖z r‖) (volume.restrict (Ioo s t)) :=
    (hg.norm.integrable_mul hz.norm).mono_measure hμ
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi
    (fun n => Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => ?_)
  · exact ((hg.continuousLinearMap_comp (S n)).aestronglyMeasurable.mono_measure hμ).inner
      ((hz.continuousLinearMap_comp (S n)).aestronglyMeasurable.mono_measure hμ)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hc n _) (hc n _) (norm_nonneg _) (norm_nonneg _))
  · exact (hl _).inner (hl _)

/-- Let `T > 0` and let `i` be a bounded linear injection between real Hilbert spaces.
If `z` and `g` are square-integrable and `(i† i z)' = g` in distributions, `i z` has a
continuous representative on `[0,T]`. Its squared norm satisfies the energy identity on
each closed subinterval, including those meeting either endpoint. -/
public theorem exists_energy_trace (hT : 0 < T) (i : V →L[ℝ] H) (hi : Function.Injective i)
    (hz : MemLp z 2 μ) (hg : MemLp g 2 μ)
    (hw : ∀ v : V, ∀ θ, IsTimeTest T θ →
      ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + ⟪g t, v⟫ * θ t = 0) :
    ∃ u : ℝ → H, ContinuousOn u (Icc 0 T) ∧ (∀ᵐ t ∂μ, u t = i (z t)) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        ‖u t‖ ^ 2 - ‖u s‖ ^ 2 = 2 * ∫ r in Ioo s t, ⟪g r, z r⟫ := by
  obtain ⟨b, hb, hd, he⟩ := recover_primitive hT i hz hg hw
  obtain ⟨R, S, hR, hS, hc, hl⟩ := regularizers i hi
  have h := uniform_cauchy hT i hz hg hb hd he R S hR hS hc hl
  let u (t : ℝ) := limUnder atTop (fun n => i (R n (b t)))
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n => i (R n (b t))) atTop (𝓝 (u t)) :=
    (h.cauchySeq ht).tendsto_limUnder
  have hbc : ContinuousOn b (Icc 0 T) := by simpa [uIcc_of_le hT.le] using hb.continuousOn
  refine ⟨u, (h.tendstoUniformlyOn_of_tendsto hu).continuousOn
    (Eventually.frequently (Eventually.of_forall fun n =>
      i.continuous.comp_continuousOn ((R n).continuous.comp_continuousOn hbc))), ?_, ?_⟩
  · filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    apply tendsto_nhds_unique (hu t (Ioo_subset_Icc_self hmem))
    simp_rw [ht, hR]
    exact (i.continuous.tendsto _).comp (hl _)
  · intro s hs t ht hst
    exact tendsto_nhds_unique (((hu t ht).norm.pow 2).sub ((hu s hs).norm.pow 2))
      ((tendsto_const_nhds (x := (2 : ℝ)) |>.mul (energy_limit hz hg S hc hl hs ht)).congr'
        (Eventually.of_forall fun n => (regularized_energy hT i hb hd he (R n) (S n)
          (hR n) (hS n) hs ht hst).symm))

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
