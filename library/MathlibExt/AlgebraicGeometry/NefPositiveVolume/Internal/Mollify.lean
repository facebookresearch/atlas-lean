/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Averages
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mollification of functions with a Monge-Ampère lower bound

For `r > 0`, the mollifier `mollifier n r` is a smooth nonnegative function on `ℂⁿ` of integral `1`
supported in the ball of radius `r`, and `mollify p U` is the average of `U` against the kernel `p`.
The set `mongeAmpereSet n` consists of the pairs `(A, s)` with `A` a nonnegative form of type (1,1)
and `exp s ≤ formDet A`. It is closed and convex, and `mongeAmpereSet_average` proves closure under
averaging pairs continuous on the support of a continuous compactly supported nonnegative kernel of
mass one, with membership required wherever the kernel is nonzero.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology Convolution ComplexOrder

variable {n : ℕ}

-- A smooth nonnegative function on `ℂⁿ` with integral `1` which vanishes at the points of norm at
-- least `r`, for a given radius `r > 0`.
def mollifier (n : ℕ) (r : ℝ) (hr : 0 < r) : En n → ℝ :=
  (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump (0 : En n)).normed volume

section Kernel

variable {r : ℝ} (hr : 0 < r)

theorem mollifier_contDiff : ContDiff ℝ ∞ (mollifier n r hr) := ContDiffBump.contDiff_normed _

theorem mollifier_nonneg (y : En n) : 0 ≤ mollifier n r hr y := ContDiffBump.nonneg_normed _ _

theorem mollifier_integral : ∫ y, mollifier n r hr y = 1 := ContDiffBump.integral_normed _

theorem mollifier_compact : HasCompactSupport (mollifier n r hr) :=
    ContDiffBump.hasCompactSupport_normed _

theorem mollifier_zero {y : En n} (hy : r < ‖y‖) : mollifier n r hr y = 0 := by
  by_contra h
  have h1 : y ∈ Function.support (mollifier n r hr) := h
  rw [mollifier, ContDiffBump.support_normed_eq] at h1
  simp at h1
  linarith

-- The constant `2 ^ (2 * n) / vol B`, where `B` is the closed unit ball of `ℂⁿ`. It bounds
-- `r ^ (2 * n)` times the mollifier of radius `r`.
def kernelConst (n : ℕ) : ℝ := 2 ^ (2 * n) / (volume : Measure (En n)).real (Metric.closedBall 0 1)

theorem kernelConst_nonneg : 0 ≤ kernelConst n := by unfold kernelConst; positivity

theorem mollifier_le (y : En n) : mollifier n r hr y ≤ kernelConst n / r ^ (2 * n) := by
  have h := ContDiffBump.normed_le_div_measure_closedBall_rOut (μ := (volume : Measure (En n)))
    (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump (0 : En n)) 2
      (by change r ≤ 2 * (r / 2); linarith) y
  have hfin : Module.finrank ℝ (En n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  have h2 : (volume : Measure (En n)).real (Metric.closedBall 0 r) =
      r ^ (2 * n) * (volume : Measure (En n)).real (Metric.closedBall 0 1) := by
    rw [Measure.real, Measure.addHaar_closedBall' _ _ hr.le, hfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hfin] at h
  simp only at h
  rw [h2] at h
  rw [mollifier, kernelConst, div_div, mul_comm ((volume : Measure (En n)).real _)]
  exact h

end Kernel

-- The average `∫ q, p q * U (x - q)` of a function `U` on `ℂⁿ` against a kernel `p`.
def mollify (p U : En n → ℝ) (x : En n) : ℝ := ∫ q, p q * U (x - q)

theorem mollify_contDiff {p U : En n → ℝ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hU : Continuous U) : ContDiff ℝ ∞ (mollify p U) := by
  have h := hpc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hp
    (hU.locallyIntegrable (μ := volume))
  exact h

theorem mollify_integrable {p g : En n → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hg : Continuous g) : Integrable fun q ↦ p q * g q :=
  (hp.mul hg).integrable_of_hasCompactSupport hpc.mul_right

theorem mollify_deriv {p g : En n → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hg : ContDiff ℝ 1 g) (x u : En n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mollify p g (x + t • u))
      (mollify p (fun y ↦ fderiv ℝ g y u) (x + t • u)) t := by
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have cF : Continuous fun a : ℝ × En n ↦ fderiv ℝ g (x + a.1 • u - a.2) u := by
    have : Continuous fun a : ℝ × En n ↦ fderiv ℝ g (x + a.1 • u - a.2) := hd.comp (by fun_prop)
    exact this.clm_apply continuous_const
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    hpc.isCompact).exists_bound_of_continuousOn cF.continuousOn
  have hm : ∀ s : ℝ, Continuous fun q : En n ↦ g (x + s • u - q) := fun s ↦
    hg.continuous.comp (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (t : ℝ) (q : En n) ↦ p q * g (x + t • u - q))
    (F' := fun (t : ℝ) (q : En n) ↦ p q * fderiv ℝ g (x + t • u - q) u)
    (bound := fun q ↦ ‖p q‖ * B) (s := Icc (t - 1) (t + 1))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s ↦ (hp.mul (hm s)).aestronglyMeasurable
  · exact mollify_integrable hp hpc (hm t)
  · have : Continuous fun q : En n ↦ fderiv ℝ g (x + t • u - q) := hd.comp (by fun_prop)
    exact (hp.mul (this.clm_apply continuous_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun q s hs ↦ ?_
    rw [norm_mul]
    by_cases hq : p q = 0
    · rw [hq]; simp
    · exact mul_le_mul_of_nonneg_left (hB (s, q) ⟨hs, subset_tsupport _ hq⟩) (norm_nonneg _)
  · exact (hp.integrable_of_hasCompactSupport hpc).norm.mul_const B
  · refine Eventually.of_forall fun q s _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • u - q) u s := by
      simpa using (((hasDerivAt_id s).smul_const u).const_add x).sub_const q
    exact (((hg.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s h1).const_mul _

theorem secondDeriv_mollify {p g : En n → ℝ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hg : ContDiff ℝ 2 g) (x u : En n) : secondDeriv (mollify p g) x u =
      mollify p (fun y ↦ secondDeriv g y u) x := by
  have hm : ContDiff ℝ 2 (mollify p g) := (mollify_contDiff hp hpc hg.continuous).of_le (by simp)
  obtain ⟨h1, h2⟩ := hasDerivAt_line (u := u) (hm.contDiffAt (x := x))
  have hg1 : ContDiff ℝ 1 fun y ↦ fderiv ℝ g y u :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h3 : ∀ t : ℝ, fderiv ℝ (mollify p g) (x + t • u) u =
    mollify p (fun y ↦ fderiv ℝ g y u) (x + t • u) :=
    fun t ↦ by
      have h4 := mollify_deriv hp.continuous hpc (hg.of_le (by norm_num)) x u t
      have h5 : HasDerivAt (fun s : ℝ ↦ mollify p g (x + s • u))
        (fderiv ℝ (mollify p g) (x + t • u) u) t := by
        have h6 : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
          simpa using ((hasDerivAt_id t).smul_const u).const_add x
        exact ((hm.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h6
      exact h5.unique h4
  have h7 := mollify_deriv hp.continuous hpc hg1 x u 0
  simp only [h3] at h2
  have h8 := h2.unique h7
  rw [h8]
  simp only [zero_smul, add_zero, mollify]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only
  congr 1
  have h9 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    (x - q)).hasFDerivAt.clm_apply (hasFDerivAt_const u (x - q))
  have h10 : fderiv ℝ (fun y ↦ fderiv ℝ g y u) (x - q) = _ := h9.fderiv
  rw [h10]; simp [secondDeriv_eq]

-- The set of the pairs `(A, s)` of a nonnegative form `A` of type (1,1) on `ℂⁿ` and a real number
-- `s` with `exp s ≤ formDet A`.
def mongeAmpereSet (n : ℕ) : Set (TwoForm n × ℝ) := {y | Psd y.1 ∧ Real.exp y.2 ≤ formDet y.1}

private theorem isClosed_oneOne : IsClosed {A : TwoForm n | OneOne A} := by
  have : {A : TwoForm n | OneOne A} = ⋂ u : En n, ⋂ v :
    En n, {A | A ![I • u, I • v] = A ![u, v]} := by
    ext A; simp [OneOne]
  rw [this]
  exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
    isClosed_eq (continuous_eval_const _) (continuous_eval_const _)

theorem isClosed_psd : IsClosed {A : TwoForm n | Psd A} := by
  have : {A : TwoForm n | Psd A} = {A | OneOne A} ∩ ⋂ v : En n, {A | 0 ≤ A ![v, I • v]} := by
    ext A; simp [Psd]
  rw [this]
  exact isClosed_oneOne.inter (isClosed_iInter fun v ↦
    isClosed_le continuous_const (continuous_eval_const _))

private theorem isClosed_mongeAmpereSet : IsClosed (mongeAmpereSet n) :=
  (isClosed_psd.preimage continuous_fst).inter
    (isClosed_le (Real.continuous_exp.comp continuous_snd) (continuous_formDet.comp continuous_fst))

theorem Psd.pos_of_formDet {A : TwoForm n} (hA : Psd A) (h : 0 < formDet A) : Pos A := by
  refine ⟨hA.1, fun v hv ↦ ?_⟩
  have h1 : (formMat A).PosDef := by
    refine (hA.posSemidef.posDef_iff_det_ne_zero).mpr fun h0 ↦ ?_
    rw [formDet, h0] at h; simp at h
  have h2 := h1.dotProduct_mulVec_pos (x := ⇑v) (fun h0 ↦ hv (by ext i; exact congrFun h0 i))
  rw [hA.1.quad] at h2
  exact_mod_cast h2

theorem mem_mongeAmpereSet_pos {y : TwoForm n × ℝ} (hy : y ∈ mongeAmpereSet n) : Pos y.1 :=
  hy.1.pos_of_formDet ((Real.exp_pos _).trans_le hy.2)

theorem convex_mongeAmpereSet : Convex ℝ (mongeAmpereSet n) := by
  rintro ⟨A, s⟩ hA ⟨B, t⟩ hB a b ha hb hab
  have pA := mem_mongeAmpereSet_pos hA
  have pB := mem_mongeAmpereSet_pos hB
  refine ⟨(hA.1.smul ha).add (hB.1.smul hb), ?_⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  have h1 := formDet_log_concave pA pB hb (by linarith)
  refine le_trans ?_ h1
  have h2 : Real.exp s ≤ formDet A := hA.2
  have h3 : Real.exp t ≤ formDet B := hB.2
  calc Real.exp ((1 - b) • s + b • t) = Real.exp s ^ (1 - b) * Real.exp t ^ b := by
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; simp only [smul_eq_mul]; ring
    _ ≤ formDet A ^ (1 - b) * formDet B ^ b := by
        have := pA.formDet_pos.le
        gcongr

theorem mongeAmpereSet_average {p : En n → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hp0 : ∀ q, 0 ≤ p q) (hp1 : ∫ q, p q = 1) {A : En n → TwoForm n} {s : En n → ℝ}
    (hA : ContinuousOn A (tsupport p)) (hs : ContinuousOn s (tsupport p))
    (hK : ∀ q, p q ≠ 0 → (A q, s q) ∈ mongeAmpereSet n) :
    ((∫ q, p q • A q), ∫ q, p q * s q) ∈ mongeAmpereSet n := by
  let ν : Measure (En n) := volume.withDensity fun q ↦ ENNReal.ofReal (p q)
  have hpm : Measurable fun q ↦ ENNReal.ofReal (p q) := hp.measurable.ennreal_ofReal
  have hpi : Integrable p := hp.integrable_of_hasCompactSupport hpc
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpi (Eventually.of_forall hp0), hp1]
    simp⟩
  let F : En n → TwoForm n × ℝ := fun q ↦ (A q, s q)
  have hsupp : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : En n → G),
      ContinuousOn g (tsupport p) → Integrable fun q ↦ p q • g q := by
    intro G _ _ g hg
    have h1 : IntegrableOn (fun q ↦ p q • g q) (tsupport p) :=
      (hp.continuousOn.smul hg).integrableOn_compact hpc.isCompact
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
    intro q hq
    refine subset_tsupport _ fun h0 ↦ hq ?_
    simp only; rw [h0, zero_smul]
  have hreal : ∀ q, (ENNReal.ofReal (p q)).toReal = p q := fun q ↦ ENNReal.toReal_ofReal (hp0 q)
  have hFi : Integrable F ν := by
    rw [integrable_withDensity_iff_integrable_smul' hpm (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]
    simp only [hreal]
    exact hsupp F (hA.prodMk hs)
  have hmem : (∫ q, F q ∂ν) ∈ mongeAmpereSet n := by
    refine convex_mongeAmpereSet.integral_mem isClosed_mongeAmpereSet ?_ hFi
    rw [ae_withDensity_iff hpm]
    refine Eventually.of_forall fun q hq ↦ hK q fun h0 ↦ hq ?_
    rw [h0]; simp
  have hval : (∫ q, F q ∂ν) = ((∫ q, p q • A q), ∫ q, p q * s q) := by
    rw [integral_withDensity_eq_integral_toReal_smul hpm (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_lt_top)]
    simp only [hreal]
    exact integral_pair (hsupp A hA) (hsupp s hs)
  rwa [hval] at hmem

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
