/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness for smooth functions supported in a bounded planar set

Extract a weak subsequence. Ball averages of differences along it go to zero pointwise,
so also in square mean on the bounded set. The translation estimate makes the error in this
averaging small uniformly in the sequence.
-/

open MeasureTheory Set Filter Topology Function Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)

/-- On a set of finite measure, the square of the integral of a real `L²` function is at
most the measure times its integral of the square, by Cauchy–Schwarz. -/
public lemma integral_sq_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS : μ S ≠ ⊤) {f : X → ℝ} (hf : MemLp f 2 (μ.restrict S)) :
    (∫ x in S, f x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, f x ^ 2 ∂μ := by
  have ho : MemLp (fun _ => (1 : ℝ)) 2 (μ.restrict S) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr (integrableOn_const hS)
  let F := hf.toLp f
  let O := ho.toLp (fun _ => 1)
  have e : ⟪F, O⟫ = ∫ x in S, f x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, ho.coeFn_toLp] with x hx hx'
    simp only [F, O, Real.inner_apply, hx, hx', mul_one]
  have eo : ‖O‖ ^ 2 = μ.real S := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← mul_one (μ.real S), ← smul_eq_mul,
      ← setIntegral_const]
    apply integral_congr_ae
    filter_upwards [ho.coeFn_toLp] with x hx
    simp [O, hx]
  have ef : ‖F‖ ^ 2 = ∫ x in S, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp only [F, hx, Real.inner_apply, sq]
  rw [← e, ← eo, ← ef, mul_comm, ← mul_pow, ← sq_abs ⟪F, O⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- A smooth function on the Euclidean plane has squared increment at most the squared
step length times the mean squared differential along the segment. -/
public lemma segment_bound {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x h : E) :
    (u (x + h) - u x) ^ 2 ≤ ‖h‖ ^ 2 *
      ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • h)‖ ^ 2 := by
  let γ (t : ℝ) := x + t • h
  let g (t : ℝ) := fderiv ℝ u (γ t) h
  have hγ (t) : HasDerivAt γ h t := by
    simpa [γ] using (((hasDerivAt_id' t).smul_const h).const_add x)
  have hd (t : ℝ) : HasDerivAt (u ∘ γ) (g t) t :=
    ((hu.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hc : Continuous (fun t => fderiv ℝ u (γ t)) :=
    (hu.continuous_fderiv (by simp)).comp (by unfold γ; fun_prop)
  have hg : Continuous g := hc.clm_apply continuous_const
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at e
  simp only [comp_apply, γ, zero_smul, one_smul, add_zero] at e
  have hm : MemLp g 2 (volume.restrict (Ioc 0 1)) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hg.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hsq := integral_sq_bound (μ := volume) (S := Ioc 0 1) (by simp [Real.volume_Ioc]) hm
  rw [e, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_mul] at hsq
  refine hsq.trans ?_
  rw [← integral_const_mul]
  refine integral_mono hm.integrable_sq
    (((continuous_const.mul (hc.norm.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (fun t => ?_)
  change (g t) ^ 2 ≤ ‖h‖ ^ 2 * ‖fderiv ℝ u (γ t)‖ ^ 2
  rw [mul_comm, ← mul_pow, ← sq_abs (g t)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((fderiv ℝ u (γ t)).le_opNorm h) 2

/-- If an integrable real function on the plane is bounded by the squared step length times
the segment average of a continuous integrable function, the same bound holds on integration. -/
public lemma integrate_segments {p q : E → ℝ} (h : E) (hd : Integrable p) (hq : Continuous q)
    (hqi : Integrable q) (hbound : ∀ x, p x ≤ ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, q (x + t • h)) :
    (∫ x, p x) ≤ ‖h‖ ^ 2 * ∫ x, q x := by
  let F (x : E) (t : ℝ) := q (x + t • h)
  have hf : Continuous (uncurry F) := hq.comp (by fun_prop)
  have hi : Integrable (uncurry F) (volume.prod (volume.restrict (Ioc 0 1))) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun t =>
        (measurePreserving_add_right volume (t • h)).integrable_comp_of_integrable hqi
    · have e (t : ℝ) : (∫ x, ‖uncurry F (x, t)‖) = ∫ x, ‖q x‖ :=
        integral_add_right_eq_self (fun x => ‖q x‖) (t • h)
      simp_rw [e]
      exact integrableOn_const (by simp [Real.volume_Ioc])
  refine (integral_mono hd (hi.integral_prod_left.const_mul (‖h‖ ^ 2)) hbound).trans_eq ?_
  change (∫ x, ‖h‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, F x t) = _
  rw [integral_const_mul, integral_integral_swap hi]
  have e (t : ℝ) : (∫ x, F x t) = ∫ x, q x := integral_add_right_eq_self q (t • h)
  simp_rw [e]
  simp [Real.volume_real_Ioc]

/-- A smooth compactly supported real function in the plane has squared translation error in
`L²` at most the squared step length times the squared `L²` norm of its differential. -/
public lemma translation_sq {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h : E) : (∫ x, (u (x + h) - u x) ^ 2) ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  have hd : MemLp (fun x => u (x + h) - u x) 2 := by
    have hm : MemLp u 2 := hu.continuous.memLp_of_hasCompactSupport hc
    exact (hm.comp_measurePreserving (measurePreserving_add_right volume h)).sub hm
  have hq : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) := (hu.continuous_fderiv (by simp)).norm.pow 2
  have hi := hq.integrable_of_hasCompactSupport (μ := volume)
    ((hc.fderiv ℝ).comp_left (g := fun a => ‖a‖ ^ 2) (by simp))
  exact integrate_segments h hd.integrable_sq hq hi (fun x => segment_bound hu x h)

private lemma average_bound {S : Set E} (hS : Bornology.IsBounded S) {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : support u ⊆ S)
    (r : ℝ) :
    let B := ball (0 : E) r
    let m := volume.real B
    m ^ 2 * (∫ x, u x ^ 2) ≤ 2 * (∫ x in S, (∫ h in B, u (x + h)) ^ 2) +
      2 * m ^ 2 * r ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  intro B m
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hb : volume B ≠ ⊤ := measure_ball_ne_top
  let F (x h : E) := (u (x + h) - u x) ^ 2
  let A (x : E) := ∫ h in B, u (x + h)
  let G := ∫ x, ‖fderiv ℝ u x‖ ^ 2
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hcF : Continuous (uncurry F) := by unfold F uncurry; have := hu.continuous; fun_prop
  have hi : Integrable (uncurry F) ((volume.restrict S).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hcF.continuousOn.integrableOn_compact
      (hS.isCompact_closure.prod isBounded_ball.isCompact_closure)).mono_set
        (prod_mono subset_closure subset_closure)
  have h2 : MemLp u 2 := hu.continuous.memLp_of_hasCompactSupport hc
  have ha (x : E) : MemLp (fun h => u (x + h)) 2 (volume.restrict B) :=
    (h2.comp_measurePreserving (measurePreserving_add_left volume x)).restrict B
  have ham : StronglyMeasurable A := StronglyMeasurable.integral_prod_right
    (f := fun x h => u (x + h))
    (hu.continuous.comp (continuous_fst.add continuous_snd)).stronglyMeasurable
  have hai : IntegrableOn (fun x => A x ^ 2) S := by
    refine (integrableOn_const (C := m * ∫ x, u x ^ 2) hS.measure_lt_top.ne).mono'
      (ham.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (integral_sq_bound hb (ha x)).trans (mul_le_mul_of_nonneg_left ?_ hm)
    exact (setIntegral_le_integral
      (h2.comp_measurePreserving (measurePreserving_add_left volume x)).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
        (integral_add_left_eq_self (fun y => u y ^ 2) x)
  have hp (x : E) : m ^ 2 * u x ^ 2 ≤ 2 * A x ^ 2 + 2 * m * ∫ h in B, F x h := by
    have hconst : MemLp (fun _ => u x) 2 (volume.restrict B) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_const).mpr (integrableOn_const hb)
    have h := integral_sq_bound hb ((ha x).sub hconst)
    have hux : IntegrableOn (fun h => u (x + h)) B :=
      ((hu.continuous.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isBounded_ball.isCompact_closure)).mono_set subset_closure
    simp only [Pi.sub_apply] at h
    rw [integral_sub hux (integrableOn_const hb), setIntegral_const, smul_eq_mul] at h
    change (A x - m * u x) ^ 2 ≤ m * ∫ h in B, F x h at h
    nlinarith [sq_nonneg (2 * A x - m * u x)]
  have hf : (∫ x in S, ∫ h in B, F x h) ≤ m * (r ^ 2 * G) := by
    rw [integral_integral_swap hi]
    have he : m * (r ^ 2 * G) = ∫ _ in B, r ^ 2 * G := by rw [setIntegral_const, smul_eq_mul]
    rw [he]
    refine integral_mono_ae hi.integral_prod_right (integrableOn_const hb) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with h hh
    have ih := ((h2.comp_measurePreserving
      (measurePreserving_add_right volume h)).sub h2).integrable_sq
    refine (setIntegral_le_integral ih (Eventually.of_forall fun _ => sq_nonneg _)).trans
      ((translation_sq hu hc h).trans ?_)
    have hhr : ‖h‖ < r := by simpa [B, mem_ball] using hh
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hhr.le 2) hG
  have hi' := integral_mono (h2.integrable_sq.integrableOn.const_mul (m ^ 2))
    ((hai.const_mul 2).add (hi.integral_prod_left.const_mul (2 * m))) hp
  simp only [Pi.add_apply] at hi'
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun x => u x ^ 2) (fun x hx => by
      rw [show u x = 0 by by_contra h; exact hx (hs h), sq, mul_zero]),
    integral_add (hai.const_mul 2) (hi.integral_prod_left.const_mul (2 * m)),
    integral_const_mul, integral_const_mul] at hi'
  refine hi'.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * m)).trans_eq (by unfold G; ring)

private lemma average_tendsto {S : Set E} (hS : Bornology.IsBounded S) (w : ℕ → E → ℝ)
    (hw : ∀ i, Continuous (w i)) (h2 : ∀ i, MemLp (w i) 2) (hbound : ∀ i, (∫ x, w i x ^ 2) ≤ 4)
    (hweak : ∀ y : H, Tendsto (fun i => ⟪(h2 i).toLp (w i), y⟫) atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun i => ∫ x in S, (∫ h in ball (0 : E) r, w i (x + h)) ^ 2) atTop (𝓝 0) := by
  let B := ball (0 : E) r
  have hb : volume B ≠ ⊤ := measure_ball_ne_top
  have ht (x : E) : Tendsto (fun i => ∫ h in B, w i (x + h)) atTop (𝓝 0) := by
    let y : H := indicatorConstLp 2 (measurableSet_ball (x := x) (ε := r))
      measure_ball_ne_top (1 : ℝ)
    refine (hweak y).congr' (Eventually.of_forall fun i => ?_)
    rw [real_inner_comm, L2.inner_indicatorConstLp_one]
    have mp := (measurePreserving_add_left volume x).restrict_preimage
      (measurableSet_ball (x := x) (ε := r))
    have e : (fun h => x + h) ⁻¹' ball x r = B := by
      ext h
      simp [B, mem_ball, dist_eq_norm]
    rw [e] at mp
    rw [← mp.integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding]
    exact integral_congr_ae (mp.quasiMeasurePreserving.ae_eq_comp
      ((h2 i).coeFn_toLp.filter_mono (ae_restrict_le)))
  rw [← integral_zero E ℝ (μ := volume.restrict S)]
  refine tendsto_integral_of_dominated_convergence (fun _ => volume.real B * 4) (fun i => ?_)
    (integrableOn_const hS.measure_lt_top.ne) (fun i => ?_) ?_
  · have hm : StronglyMeasurable (fun x => ∫ h in B, w i (x + h)) :=
      StronglyMeasurable.integral_prod_right (f := fun x h => w i (x + h))
        ((hw i).comp (continuous_fst.add continuous_snd)).stronglyMeasurable
    exact (hm.measurable.pow_const 2).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hi := (h2 i).comp_measurePreserving (measurePreserving_add_left volume x)
    refine (integral_sq_bound hb (hi.restrict B)).trans (mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg)
    exact (setIntegral_le_integral hi.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans
      ((integral_add_left_eq_self (fun y => w i y ^ 2) x).trans_le (hbound i))
  · exact Eventually.of_forall fun x => by simpa using (ht x).pow 2

private lemma derivative_integrable {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
  ((hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (p := 2) (hc.fderiv ℝ)).norm.integrable_sq

set_option maxHeartbeats 600000 in
-- The two varying subsequences require repeated comparisons of their dependent `toLp` terms.
private lemma cauchy_of_weak {S : Set E} (hS : Bornology.IsBounded S) (u : ℕ → E → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n))
    (hs : ∀ n, support (u n) ⊆ S) (h2 : ∀ n, MemLp (u n) 2) (hn : ∀ n, ‖(h2 n).toLp (u n)‖ ≤ 1)
    (M : ℝ) (hg : ∀ n, (∫ x, ‖fderiv ℝ (u n) x‖ ^ 2) ≤ M)
    (z : H) (hweak : ∀ y : H, Tendsto (fun n => ⟪(h2 n).toLp (u n), y⟫) atTop (𝓝 ⟪z, y⟫)) :
    CauchySeq (fun n => (h2 n).toLp (u n)) := by
  by_contra h
  rw [Metric.cauchySeq_iff] at h
  push Not at h
  obtain ⟨ε, he, hsep⟩ := h
  choose i hi j hj hij using hsep
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have tj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let w (n : ℕ) := u (i n) - u (j n)
  have hw (n) : ContDiff ℝ ∞ (w n) := (hu _).sub (hu _)
  have hwc (n) : HasCompactSupport (w n) := (hc _).sub (hc _)
  have hws (n) : support (w n) ⊆ S := by
    intro x hx
    by_contra h
    have hz (k) : u k x = 0 := by by_contra h'; exact h (hs k h')
    exact hx (by simp [w, hz])
  have hw2 (n) : MemLp (w n) 2 := (h2 _).sub (h2 _)
  have heq (n) : (∫ x, w n x ^ 2) = ‖(h2 (i n)).toLp _ - (h2 (j n)).toLp _‖ ^ 2 := by
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hw2 n).coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, sq]
  have hb (n) : (∫ x, w n x ^ 2) ≤ 4 := by
    rw [heq]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hn _) (hn _))) 2).trans (by norm_num)
  have weak (y : H) : Tendsto (fun n => ⟪(hw2 n).toLp _, y⟫) atTop (𝓝 0) := by
    have eq (k) : (hw2 k).toLp _ = (h2 (i k)).toLp _ - (h2 (j k)).toLp _ :=
      MemLp.toLp_sub (h2 (i k)) (h2 (j k))
    simp_rw [eq, inner_sub_left]
    simpa only [sub_self, comp_def] using ((hweak y).comp ti).sub ((hweak y).comp tj)
  have hwg (n) : (∫ x, ‖fderiv ℝ (w n) x‖ ^ 2) ≤ 4 * M := by
    have hiw := derivative_integrable (hw n) (hwc n)
    have l := (derivative_integrable (hu (i n)) (hc (i n))).const_mul 2
    have r := (derivative_integrable (hu (j n)) (hc (j n))).const_mul 2
    refine (integral_mono hiw (l.add r) ?_).trans ?_
    · intro x
      simp only [w, Pi.add_apply, fderiv_sub ((hu _).differentiable (by simp) x)
        ((hu _).differentiable (by simp) x)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖fderiv ℝ (u (i n)) x‖ - ‖fderiv ℝ (u (j n)) x‖)]
    · simp only [Pi.add_apply, integral_add l r, integral_const_mul]
      linarith [hg (i n), hg (j n)]
  have hct : Continuous (fun r : ℝ => 2 * r ^ 2 * (4 * M)) := by fun_prop
  have hlim : Tendsto (fun r : ℝ => 2 * r ^ 2 * (4 * M)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr'⟩ := (hrpos.and (hlim.eventually
    (gt_mem_nhds (pow_pos he 2)))).exists
  let m := volume.real (ball (0 : E) r)
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top
  have hp : 0 < m ^ 2 * (ε ^ 2 - 2 * r ^ 2 * (4 * M)) :=
    mul_pos (pow_pos hm 2) (sub_pos.mpr hr')
  have ha := (average_tendsto hS w (fun n => (hw n).continuous) hw2 hb weak r).const_mul 2
  rw [mul_zero] at ha
  obtain ⟨n, hsmall⟩ := (ha.eventually (gt_mem_nhds hp)).exists
  have hbig := hij n
  rw [dist_eq_norm] at hbig
  have hd : ε ^ 2 ≤ ∫ x, w n x ^ 2 := by rw [heq]; exact pow_le_pow_left₀ he.le hbig 2
  have hbound := average_bound hS (hw n) (hwc n) (hws n) r
  dsimp only at hbound
  have he₁ := mul_le_mul_of_nonneg_left hd (sq_nonneg m)
  have he₂ := mul_le_mul_of_nonneg_left (hwg n) (by positivity : 0 ≤ 2 * m ^ 2 * r ^ 2)
  unfold m at *
  linarith only [he₁, he₂, hsmall, hbound]

/-- Smooth functions supported in a common bounded planar set with `L²` norm at most one
and uniformly bounded squared `L²` norm of the differential have an `L²`-Cauchy subsequence. -/
public theorem compact_tests {S : Set E} (hS : Bornology.IsBounded S) (u : ℕ → E → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n))
    (hs : ∀ n, support (u n) ⊆ S) (h2 : ∀ n, MemLp (u n) 2) (hn : ∀ n, ‖(h2 n).toLp (u n)‖ ≤ 1)
    (M : ℝ) (hg : ∀ n, (∫ x, ‖fderiv ℝ (u n) x‖ ^ 2) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => (h2 (φ n)).toLp (u (φ n))) := by
  obtain ⟨φ, hφ, z, -, hz⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner
    (𝕜 := ℝ) (fun n => (h2 n).toLp (u n)) hn
  exact ⟨φ, hφ, cauchy_of_weak hS (u ∘ φ) (fun n => hu (φ n)) (fun n => hc (φ n))
    (fun n => hs (φ n)) (fun n => h2 (φ n)) (fun n => hn (φ n)) M (fun n => hg (φ n)) z hz⟩

end MathlibExt.Analysis.TwoPhaseSquare
