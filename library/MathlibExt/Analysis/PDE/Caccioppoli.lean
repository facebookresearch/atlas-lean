/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The interior Caccioppoli inequality

We test the weak equation with a cutoff squared times a mollification of the solution. The
pairings converge because translations act continuously on `L²`. The cutoff is obtained from
a fixed smooth transition, so its Lipschitz constant scales inversely with the annulus width.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.PDE.EllipticRegularityWanted

open MeasureTheory Filter Set Metric Function ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Convolution RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ}

private lemma transition_lipschitz : ∃ L : ℝ≥0, LipschitzWith L Real.smoothTransition := by
  let T := Real.smoothTransition
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have hcont : Continuous (fun x => ‖deriv T x‖₊) := (hT.continuous_deriv (by simp)).nnNorm
  obtain ⟨L, hL⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image hcont.continuousOn
  refine ⟨L, lipschitzWith_of_nnNorm_deriv_le (hT.differentiable (by simp)) fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact hL ⟨x, hx, rfl⟩
  · have hz : deriv T x = 0 := by
      rcases lt_or_ge x 0 with h | h
      · have he : T =ᶠ[𝓝 x] fun _ => 0 := (gt_mem_nhds h).mono fun _ hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
        simpa using he.deriv_eq
      · have h' : 1 < x := lt_of_not_ge (fun hy => hx ⟨h, hy⟩)
        have he : T =ᶠ[𝓝 x] fun _ => 1 := (lt_mem_nhds h').mono fun _ hy =>
          Real.smoothTransition.one_of_one_le hy.le
        simpa using he.deriv_eq
    change ‖deriv T x‖₊ ≤ L
    simp [hz]

private lemma cutoff {L : ℝ≥0} (hL : LipschitzWith L Real.smoothTransition)
    (c : E n) {r s : ℝ} (hr : 0 < r) (hrs : r < s) : ∃ η : E n → ℝ,
    ContDiff ℝ ∞ η ∧ tsupport η ⊆ closedBall c s ∧ EqOn η 1 (ball c r) ∧
    ∀ i x, |partialDeriv i η x| ≤ L / (s - r) := by
  let η (x : E n) := Real.smoothTransition ((s - dist x c) / (s - r))
  have hδ := sub_pos.mpr hrs
  have hone : EqOn η 1 (ball c r) := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (sub_le_sub_left (le_of_lt hx) _))
  refine ⟨η, ?_, ?_, hone, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = c
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq (hone.eventuallyEq_of_mem (ball_mem_nhds c hr))
    · change ContDiffAt ℝ ∞ (Real.smoothTransition ∘ _) x
      apply Real.smoothTransition.contDiffAt.comp
      simp only [dist_eq_norm]
      exact (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm ℝ
        (sub_ne_zero.mpr hx))).div_const _
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_ge h)) hδ.le))
  · let D := L / (s - r).toNNReal
    have hd (x y : E n) : dist (η x) (η y) ≤ D * dist x y := by
      apply (hL.dist_le_mul _ _).trans
      rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hδ]
      simp only [D, NNReal.coe_div, Real.coe_toNNReal _ hδ.le, div_mul_eq_mul_div,
        ← mul_div_assoc]
      gcongr
      simpa only [dist_comm y x] using (abs_dist_sub_le y x c)
    have hlip : LipschitzWith D η := LipschitzWith.of_dist_le_mul hd
    intro i x
    have h := (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    simpa [partialDeriv, D, Real.coe_toNNReal _ hδ.le] using
      (show ‖fderiv ℝ η x (EuclideanSpace.single i 1)‖ ≤ D by
        simpa using h.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip)
          (norm_nonneg _)))

private abbrev kernel (B : ContDiffBump (0 : E n)) := B.normed volume
private abbrev moll (B : ContDiffBump (0 : E n)) (f : E n → ℝ) :=
  kernel B ⋆[lsmul ℝ ℝ] f

-- A matrix coefficient of the translation action on real L².
private lemma continuous_correlation {f g : E n → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Continuous (fun y => ∫ x, g x * f (y + x)) := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hc : Continuous (fun y : E n => DomAddAct.mk y +ᵥ hf.toLp f) :=
    DomAddAct.continuous_mk.vadd continuous_const
  convert (continuous_const.inner hc : Continuous (fun y : E n =>
    ⟪hg.toLp g, DomAddAct.mk y +ᵥ hf.toLp f⟫)) using 1
  funext y
  rw [DomAddAct.mk_vadd_toLp, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp,
    (hf.comp_measurePreserving (measurePreserving_add_left volume y)).coeFn_toLp] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx]
  exact (mul_comm _ _).trans (congrArg (· * g x) hy.symm)

private lemma moll_pair {f g : E n → ℝ} (hf : MemLp f 2) (hg : MemLp g 2)
    {B : ℕ → ContDiffBump (0 : E n)} (hB : Tendsto (fun m => (B m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, g x * moll (B m) f x) atTop (𝓝 (∫ x, g x * f x)) := by
  let q (y : E n) := ∫ x, g x * f (y + x)
  have hq : Continuous q := continuous_correlation hf hg
  have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hB hq 0
  have hq0 : q 0 = ∫ x, g x * f x := by simp [q]
  rw [hq0] at ht
  refine ht.congr fun m => ?_
  let K := kernel (B m)
  let H (x y : E n) := K y * (g x * f (x - y))
  have hK : Continuous K := ((B m).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hH : Integrable (uncurry H) (volume.prod volume) := by
    apply (integrable_prod_iff' _).2
    · refine ⟨.of_forall fun y => ?_, ?_⟩
      · have htr := hf.comp_measurePreserving (measurePreserving_add_left volume (-y))
        simpa [H, Function.comp_def, sub_eq_neg_add] using (hg.integrable_mul htr).const_mul (K y)
      · have hc := (continuous_correlation hf.norm hg.norm).comp continuous_neg
        have hi := (hK.norm.mul hc).integrable_of_hasCompactSupport
          (μ := (volume : Measure (E n))) ((B m).hasCompactSupport_normed.norm.mul_right)
        change Integrable (fun y => ∫ x, ‖K y * (g x * f (x - y))‖)
        simp only [norm_mul, integral_const_mul, sub_eq_neg_add]
        exact hi
    · exact (hK.aestronglyMeasurable.comp_snd.mul
        (hg.aestronglyMeasurable.comp_fst.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume))))
  calc
    _ = ∫ y, ∫ x, H x y := by simp only [q, H, convolution_lsmul, add_zero, smul_eq_mul,
                                 integral_const_mul, sub_eq_neg_add, K]
    _ = ∫ x, ∫ y, H x y := (integral_integral_swap (f := H) hH).symm
    _ = _ := by simp only [H, moll, convolution_lsmul, smul_eq_mul, mul_left_comm (K _) (g _),
                  integral_const_mul, K]

private lemma indicator_pair {S : Set (E n)} (hS : MeasurableSet S) (f g : E n → ℝ) :
    (∫ x, S.indicator f x * g x) = ∫ x in S, f x * g x := by
  rw [← integral_indicator hS]
  congr 1
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

private lemma set_moll_pair {S : Set (E n)} (hS : MeasurableSet S)
    {f g : E n → ℝ} (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S))
    {B : ℕ → ContDiffBump (0 : E n)} (hB : Tendsto (fun m => (B m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x in S, g x * moll (B m) (S.indicator f) x) atTop
      (𝓝 (∫ x in S, g x * f x)) := by
  have ht := moll_pair ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hf)
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hg) hB
  simp only [indicator_pair hS] at ht
  convert ht using 2
  apply setIntegral_congr_fun hS
  intro x hx
  simp [hx]

private lemma change_domain {S U : Set (E n)} {f : E n → ℝ} (h : S ⊆ U)
    (hf : ∀ x ∉ S, f x = 0) : (∫ x in U, f x) = ∫ x in S, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf x (mt (@h x) hx))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

private lemma partial_off {φ : E n → ℝ} (i : Fin n) {x : E n} (hx : x ∉ tsupport φ) :
    partialDeriv i φ x = 0 := by simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hx]

private lemma partial_cont {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    Continuous (partialDeriv i φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma weak_on_ball {S U : Set (E n)} (hSU : S ⊆ U) {i : Fin n} {u D : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict S)) (h : IsWeakPartialDerivOn U i u D) (k : ℝ) :
    IsWeakPartialDerivOn S i (fun x => u x - k) D := by
  intro φ hφ
  have hc := partial_cont hφ.1 i
  have hs := hφ.2.1.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))
  have hi : Integrable (partialDeriv i φ) := hc.integrable_of_hasCompactSupport hs
  have hφi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  have hz : (∫ x, partialDeriv i φ x) = 0 := by
    simpa [partialDeriv] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i 1)
      (by simp) (by simp only [one_mul]; exact hi) (by simpa using hφi)
      (fun _ _ => differentiableAt_const _) (fun x _ => hφ.1.differentiable (by simp) x)
  have hzero (x : E n) (hx : x ∉ S) := partial_off i (mt (@hφ.2.2 x) hx)
  have hW := h φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hSU⟩
  rw [change_domain hSU (fun x hx => by simp [hzero x hx]),
    change_domain hSU (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (mt (@hφ.2.2 x) hx)])]
    at hW
  simp_rw [sub_mul]
  have hm : MemLp (partialDeriv i φ) 2 (volume.restrict S) := hc.memLp_of_hasCompactSupport hs
  rw [integral_sub (f := fun x => u x * partialDeriv i φ x) (hu.integrable_mul hm)
    (hi.restrict.const_mul k), integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hz, mul_zero, sub_zero]
  exact hW

private lemma moll_partial {S : Set (E n)} (hS : MeasurableSet S) {w D : E n → ℝ}
    (hw : MemLp w 2 (volume.restrict S)) {i : Fin n} (hD : IsWeakPartialDerivOn S i w D)
    (B : ContDiffBump (0 : E n)) (x : E n) (hx : closedBall x B.rOut ⊆ S) :
    partialDeriv i (moll B (S.indicator w)) x = moll B (S.indicator D) x := by
  let K := kernel B
  let v := EuclideanSpace.single i (1 : ℝ)
  let φ (y : E n) := K (x - y)
  have hK : ContDiff ℝ ∞ K := B.contDiff_normed
  have hKc : HasCompactSupport K := B.hasCompactSupport_normed
  have hφ : IsTestFunctionOn S φ := by
    refine ⟨hK.comp (contDiff_const.sub contDiff_id),
      hKc.comp_homeomorph (Homeomorph.subLeft x), (closure_minimal ?_ isClosed_closedBall).trans hx⟩
    intro y hy
    have hmem : x - y ∈ support K := hy
    rw [show support K = ball 0 B.rOut from B.support_normed_eq] at hmem
    simpa [dist_eq_norm_sub'] using (mem_ball_zero_iff.mp hmem).le
  have hd (y : E n) : partialDeriv i φ y = -fderiv ℝ K (x - y) v := by
    have hs : HasFDerivAt (fun z : E n => x - z) (-(ContinuousLinearMap.id ℝ (E n))) y :=
      ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    change fderiv ℝ (K ∘ (x - ·)) y v = _
    rw [((hK.differentiable (by simp) _).hasFDerivAt.comp y hs).fderiv]
    simp
  have h := hD φ hφ
  simp only [hd, mul_neg, integral_neg, neg_inj] at h
  let W := S.indicator w
  have hW : LocallyIntegrable W volume :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hw).locallyIntegrable (by norm_num)
  have hcomm : moll B W = W ⋆[lsmul ℝ ℝ] K := by
    funext z
    simp only [moll, convolution_lsmul_swap (f := kernel B), convolution_lsmul, smul_eq_mul]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  rw [partialDeriv, hcomm, (hKc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hW
    (hK.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hW (hKc.fderiv ℝ)
    (hK.continuous_fderiv (by simp))]
  change (∫ y, S.indicator w y * fderiv ℝ K (x - y) v) = _
  rw [indicator_pair hS, h, ← indicator_pair hS]
  rw [moll, convolution_lsmul_swap]
  exact integral_congr_ae (.of_forall fun y => mul_comm _ _)

private lemma cont_ball_lp {c : E n} {R : ℝ} {f : E n → ℝ} (p : ℝ≥0∞) (hf : Continuous f) :
    MemLp f p (volume.restrict (ball c R)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall c R).bddAbove_image hf.norm.continuousOn
  let _ : IsFiniteMeasure (volume.restrict (ball c R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  apply MemLp.of_bound hf.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem (μ := volume) isOpen_ball.measurableSet] with x hx
  exact hM ⟨x, ball_subset_closedBall hx, rfl⟩

private lemma cutoff_identity {c : E n} {s R : ℝ} (hsR : s < R) {w : E n → ℝ}
    {D F : Fin n → E n → ℝ} (hw : MemLp w 2 (volume.restrict (ball c R)))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict (ball c R)) ∧
      IsWeakPartialDerivOn (ball c R) i w (D i))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (ball c R)))
    (heq : ∀ φ, IsTestFunctionOn (ball c R) φ →
      (∫ x in ball c R, ∑ i, F i x * partialDeriv i φ x) = 0)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ closedBall c s) :
    (∫ x in ball c R, ∑ i, F i x * (η x ^ 2 * D i x + 2 * η x * partialDeriv i η x * w x)) = 0 := by
  let S := ball c R
  let μ := volume.restrict S
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  obtain ⟨ρ, -, hρ, ht⟩ := exists_seq_strictAnti_tendsto' (sub_pos.mpr hsR)
  let B (m : ℕ) : ContDiffBump (0 : E n) := ⟨ρ m / 2, ρ m, half_pos (hρ m).1,
    half_lt_self (hρ m).1⟩
  let u (m : ℕ) := moll (B m) (S.indicator w)
  let G (m : ℕ) (i : Fin n) := moll (B m) (S.indicator (D i))
  have hsm {f : E n → ℝ} (hf : MemLp f 2 μ) (m : ℕ) :
      ContDiff ℝ ∞ (moll (B m) (S.indicator f)) :=
    (B m).hasCompactSupport_normed.contDiff_convolution_left _ (B m).contDiff_normed
      (((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hf).locallyIntegrable (by norm_num))
  have hu (m : ℕ) : ContDiff ℝ ∞ (u m) := hsm hw m
  have hgrad (m : ℕ) (i : Fin n) (x : E n) (hx : x ∈ tsupport η) :
      partialDeriv i (u m) x = G m i x := by
    apply moll_partial hS hw (hD i).2
    intro y hy
    have hxy : dist y x ≤ ρ m := hy
    have hxc : dist x c ≤ s := hs hx
    exact (dist_triangle y x c).trans_lt (by linarith [(hρ m).2])
  let P (i : Fin n) (x : E n) := F i x * η x ^ 2
  let Q (i : Fin n) (x : E n) := F i x * (2 * η x * partialDeriv i η x)
  have hP (i : Fin n) : MemLp (P i) 2 μ :=
    (hF i).mul (cont_ball_lp ⊤ (hη.continuous.pow 2))
  have hQ (i : Fin n) : MemLp (Q i) 2 μ :=
    (hF i).mul (cont_ball_lp ⊤ ((continuous_const.mul hη.continuous).mul (partial_cont hη i)))
  have assemble (v : E n → ℝ) (d : Fin n → E n → ℝ) (hv : MemLp v 2 μ)
      (hd : ∀ i, MemLp (d i) 2 μ) :
      (∫ x in S, ∑ i, F i x * (η x ^ 2 * d i x + 2 * η x * partialDeriv i η x * v x)) =
      ∑ i, ((∫ x in S, P i x * d i x) + ∫ x in S, Q i x * v x) := by
    have h (i : Fin n) (x : E n) : F i x * (η x ^ 2 * d i x + 2 * η x * partialDeriv i η x * v x) =
        P i x * d i x + Q i x * v x := by dsimp [P, Q]; ring
    simp_rw [h]
    have h₁ (i : Fin n) : Integrable (fun x => P i x * d i x) μ := (hP i).integrable_mul (hd i)
    have h₂ (i : Fin n) : Integrable (fun x => Q i x * v x) μ := (hQ i).integrable_mul hv
    rw [integral_finsetSum _ (f := fun i x => P i x * d i x + Q i x * v x)
      (fun i _ => (h₁ i).add (h₂ i))]
    exact Finset.sum_congr rfl fun i _ => integral_add (h₁ i) (h₂ i)
  have hz (m : ℕ) : (∑ i, ((∫ x in S, P i x * G m i x) + ∫ x in S, Q i x * u m x)) = 0 := by
    rw [← assemble (u m) (G m) (cont_ball_lp 2 (hu m).continuous)
      (fun i => cont_ball_lp 2 (hsm (hD i).1 m).continuous)]
    let φ (x : E n) := η x * (η x * u m x)
    have hηc : HasCompactSupport η := (isCompact_closedBall c s).of_isClosed_subset
      (isClosed_tsupport _) hs
    have hφ : IsTestFunctionOn S φ := ⟨hη.mul (hη.mul (hu m)), hηc.mul_right,
      tsupport_mul_subset_left.trans (hs.trans (closedBall_subset_ball hsR))⟩
    refine Eq.trans (integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_))
      (heq φ hφ)
    have hη' := hη.differentiable (by simp) x
    have hu' := (hu m).differentiable (by simp) x
    have hd : partialDeriv i φ x = η x ^ 2 * partialDeriv i (u m) x +
        2 * η x * partialDeriv i η x * u m x := by
      dsimp only [φ, partialDeriv]
      rw [fderiv_fun_mul hη' (hη'.fun_mul hu'), fderiv_fun_mul hη' hu']
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hd]
    by_cases hx : x ∈ tsupport η
    · rw [hgrad m i x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hlim := tendsto_finsetSum Finset.univ (fun i _ =>
    (set_moll_pair hS (hD i).1 (hP i) (B := B) ht).add (set_moll_pair hS hw (hQ i) (B := B) ht))
  rw [assemble w D hw (fun i => (hD i).1)]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun m => (hz m).symm)

-- Young's inequality, summed over coefficient entries. No symmetry is required.
private lemma absorb (a : Fin n → Fin n → ℝ) (D z : Fin n → ℝ)
    {l Λ d : ℝ} (hlpos : 0 < l) (hΛ : 0 ≤ Λ) (hd : 0 ≤ d) (t w : ℝ)
    (hell : ∀ ξ : Fin n → ℝ, l * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j)
    (ha : ∀ i j, |a i j| ≤ Λ) (hz : ∀ i, |z i| ≤ d) :
    l ^ 2 * ∑ j, (t * D j) ^ 2 ≤ 2 * l *
      (∑ i, (∑ j, a i j * D j) * (t ^ 2 * D i + 2 * t * z i * w)) +
      (4 * (n : ℝ) ^ 3 * Λ ^ 2 * d ^ 2) * w ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  let e (j : Fin n) := (t * D j) ^ 2
  let b (i j : Fin n) := a i j * (t * D j) * (z i * w)
  let M := (2 * N * Λ * d * w) ^ 2
  have term (i j : Fin n) : 0 ≤ l ^ 2 * e j + (4 * l * N) * b i j + M := by
    have h : |2 * N * a i j * z i * w| ≤ |2 * N * Λ * d * w| := by
      simp only [abs_mul, abs_of_nonneg hΛ, abs_of_nonneg hd]
      gcongr
      · exact ha i j
      · exact hz i
    have hs := sq_le_sq.mpr h
    dsimp [e, b, M]
    nlinarith only [sq_nonneg (l * (t * D j) + 2 * N * a i j * z i * w), hs]
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => term i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hy : 0 ≤ l ^ 2 * (∑ j, e j) + 4 * l * (∑ i, ∑ j, b i j) + N * M := by
    apply nonneg_of_mul_nonneg_right _ hN
    dsimp [N] at *
    linarith only [hsum]
  have hmain := mul_le_mul_of_nonneg_left (hell (fun i => t * D i)) hlpos.le
  have hsplit : (∑ i, (∑ j, a i j * D j) * (t ^ 2 * D i + 2 * t * z i * w)) =
      (∑ i, ∑ j, a i j * (t * D i) * (t * D j)) + 2 * ∑ i, ∑ j, b i j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    ring
  rw [hsplit]
  change l ^ 2 * (∑ j, e j) ≤ _
  change l * (l * ∑ j, e j) ≤ _ at hmain
  dsimp [M, N] at hy
  linarith only [hy, hmain]

private lemma flux_equation {U S : Set (E n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {a : Fin n → Fin n → E n → ℝ} {u : E n → ℝ} {D : Fin n → E n → ℝ}
    (ha : ∀ i j, MemLp (a i j) ⊤ (volume.restrict U))
    (hsol : IsWeakSolutionOn U (fun i j x => a j i x) 0 0 0 u)
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (D i))
    {φ : E n → ℝ} (hφ : IsTestFunctionOn S φ) :
    (∫ x in S, ∑ i, (∑ j, a i j x * D j x) * partialDeriv i φ x) = 0 := by
  obtain ⟨hu, D', hD', h⟩ := hsol
  let W (j : Fin n) (x : E n) := ∑ i, a i j x * partialDeriv i φ x
  have hW (j : Fin n) : MemLp (W j) 2 (volume.restrict U) := by
    apply memLp_finsetSum
    intro i _
    have hp : MemLp (partialDeriv i φ) 2 (volume.restrict U) :=
      (partial_cont hφ.1 i).memLp_of_hasCompactSupport
        (hφ.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1))
    exact (ha i j).mul hp
  -- On the support of the test, both mollified representatives are derivatives of the same
  -- smooth function. Off that support their multiplier is zero.
  obtain ⟨δ, hδ, hδU⟩ := hφ.2.1.isCompact.exists_cthickening_subset_open hU (hφ.2.2.trans hSU)
  obtain ⟨ρ, -, hρ, ht⟩ := exists_seq_strictAnti_tendsto' hδ
  let B (m : ℕ) : ContDiffBump (0 : E n) := ⟨ρ m / 2, ρ m, half_pos (hρ m).1,
    half_lt_self (hρ m).1⟩
  have pair (j : Fin n) : (∫ x in U, W j x * D j x) = ∫ x in U, W j x * D' j x := by
    refine tendsto_nhds_unique (set_moll_pair hU.measurableSet (hD j).1 (hW j) (B := B) ht)
      ((set_moll_pair hU.measurableSet (hD' j).1 (hW j) (B := B) ht).congr fun m => ?_)
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · have hball : closedBall x (B m).rOut ⊆ U :=
        (closedBall_subset_closedBall (hρ m).2.le).trans
          ((closedBall_subset_cthickening hx δ).trans hδU)
      rw [← moll_partial hU.measurableSet hu (hD' j).2 (B m) x hball,
        ← moll_partial hU.measurableSet hu (hD j).2 (B m) x hball]
    · simp [W, partial_off _ hx]
  have eval (d : Fin n → E n → ℝ) (hd : ∀ j, MemLp (d j) 2 (volume.restrict U)) :
      (∫ x in U, ∑ j, ∑ i, a i j x * d j x * partialDeriv i φ x) =
        ∑ j, ∫ x in U, W j x * d j x := by
    refine Eq.trans (integral_congr_ae ?_) (integral_finsetSum Finset.univ
      (f := fun j x => W j x * d j x) (fun j _ => (hW j).integrable_mul (hd j)))
    filter_upwards with x
    apply Finset.sum_congr rfl
    intro j _
    simp only [W, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  have he := h φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hSU⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, integral_zero] at he
  rw [← change_domain hSU (fun x hx => by simp [partial_off _ (mt (@hφ.2.2 x) hx)])]
  simp only [Finset.sum_mul]
  refine (integral_congr_ae (.of_forall fun _ => Finset.sum_comm)).trans
    ((eval D (fun j => (hD j).1)).trans ?_)
  simpa only [pair] using ((eval D' (fun j => (hD' j).1)).symm.trans he)

-- Preserve the names of the hypotheses under `∀` in the published statement. They are used
-- in the proof, not in the types of the subsequent binders.
set_option linter.unusedVariables false in
/-- **Caccioppoli energy inequality.** For each dimension `n` and ellipticity ratio `κ`,
there is `C > 0` such that every weak solution `u ∈ H¹(U)` of `-div(A ∇u) = 0` on an open
set `U ⊆ ℝⁿ`, with measurable, essentially bounded coefficients satisfying
`λ ∑ᵢ ξᵢ² ≤ ∑ᵢⱼ aⁱʲ(x) ξᵢ ξⱼ` and `|aⁱʲ(x)| ≤ Λ` almost everywhere, where
`0 < λ ≤ Λ` and `Λ / λ = κ`, satisfies
`∫_{B_r(x₀)} ∑ᵢ |∂ᵢu|² ≤ C / (R - r)² * ∫_{B_R(x₀)} |u - k|²`
for every `0 < r < R`, every outer ball with compact closure contained in `U`, and every
`k ∈ ℝ`. The derivatives are arbitrary `L²(U)` representatives of the weak partial
derivatives. The coefficient indices in `IsWeakSolutionOn` are transposed so that the flux
has components `∑ⱼ aⁱʲ ∂ⱼu`. The constant is chosen before all data except `n` and `κ`.

Sources: J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure
Appl. Math. 14 (1961), 577–591, Section 2, pp. 579–581,
https://doi.org/10.1002/cpa.3160140329; D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, Springer, 2001, Section 8.6, proof of Theorem 8.17,
pp. 194–196, https://doi.org/10.1007/978-3-642-61798-0. -/
theorem caccioppoli_energy_inequality (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam Λ : ℝ) (hlam : 0 < lam) (hlam_le : lam ≤ Λ) (hratio : Λ / lam = κ)
        (U : Set (E n)) (hU : IsOpen U) (a : Fin n → Fin n → E n → ℝ)
        (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
        (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Fin n → ℝ,
          lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
        (hbound : ∀ᵐ x ∂volume.restrict U, ∀ i j, |a i j x| ≤ Λ)
        (u : E n → ℝ) (hu : MemH1On U u)
        (hsol : IsWeakSolutionOn U (fun i j x => a j i x) 0 0 0 u)
        (Du : Fin n → E n → ℝ)
        (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧
          IsWeakPartialDerivOn U i u (Du i))
        (x₀ : E n) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
        (hcompact : IsCompact (closure (Metric.ball x₀ R)))
        (hball : closure (Metric.ball x₀ R) ⊆ U) (k : ℝ),
        (∫ x in Metric.ball x₀ r, ∑ i, (Du i x) ^ 2) ≤
          C / (R - r) ^ 2 * ∫ x in Metric.ball x₀ R, (u x - k) ^ 2 := by
  obtain ⟨L, hL⟩ := transition_lipschitz
  let A := 16 * (n : ℝ) ^ 3 * κ ^ 2 * (L : ℝ) ^ 2
  refine ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro lam Λ hlam hlam_le hratio U hU a ha hell hbound u hu hsol Du hDu x₀ r R hr hrR
    hcompact hball k
  let S := ball x₀ R
  let μ := volume.restrict S
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  obtain ⟨η, hη, hs, hone, hdη⟩ := cutoff hL x₀ hr hrs
  have hSU : S ⊆ U := subset_closure.trans hball
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono_set volume hSU
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (measure_lt_top_of_subset subset_closure hcompact.measure_lt_top.ne).ne
  let w (x : E n) := u x - k
  let F (i : Fin n) (x : E n) := ∑ j, a i j x * Du j x
  have hw : MemLp w 2 μ := (hu.1.mono_measure hμ).sub (memLp_const k)
  have hD (i : Fin n) : MemLp (Du i) 2 μ := (hDu i).1.mono_measure hμ
  have hF (i : Fin n) : MemLp (F i) 2 μ :=
    memLp_finsetSum _ (fun j _ => ((ha i j).mono_measure hμ).mul (hD j))
  let energy (x : E n) := ∑ i, F i x *
    (η x ^ 2 * Du i x + 2 * η x * partialDeriv i η x * w x)
  have hzero : (∫ x in S, energy x) = 0 := cutoff_identity hsR hw
    (fun i => ⟨hD i, weak_on_ball hSU (hu.1.mono_measure hμ) (hDu i).2 k⟩) hF
    (fun _ hφ => flux_equation hU hSU ha hsol hDu hφ) hη hs
  have hi : Integrable energy μ := by
    apply integrable_finsetSum
    intro i _
    apply (hF i).integrable_mul (q := 2)
    exact ((cont_ball_lp ⊤ (hη.continuous.pow 2)).mul (hD i) : MemLp _ 2 μ).add
      ((cont_ball_lp ⊤ ((continuous_const.mul hη.continuous).mul (partial_cont hη i))).mul hw)
  let H (x : E n) := ∑ i, (η x * Du i x) ^ 2
  have hH : Integrable H μ := integrable_finsetSum _ (fun i _ =>
    ((cont_ball_lp ⊤ hη.continuous).mul (hD i) : MemLp _ 2 μ).integrable_sq)
  let d := (L : ℝ) / (s - r)
  let K := 4 * (n : ℝ) ^ 3 * Λ ^ 2 * d ^ 2
  have hineq : (∫ x in S, lam ^ 2 * H x) ≤
      ∫ x in S, (2 * lam) * energy x + K * w x ^ 2 := by
    refine integral_mono_ae (hH.const_mul _)
      ((hi.const_mul _).add (hw.integrable_sq.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSU hell,
      ae_restrict_of_ae_restrict_of_subset hSU hbound] with x hx hb
    exact absorb (fun i j => a i j x) (fun j => Du j x) (fun i => partialDeriv i η x)
      hlam (hlam.le.trans hlam_le) (div_nonneg L.coe_nonneg (sub_nonneg.mpr hrs.le))
      (η x) (w x) hx hb (fun i => hdη i x)
  rw [integral_const_mul, integral_add (hi.const_mul _) (hw.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, hzero, mul_zero, zero_add] at hineq
  calc
    _ = ∫ x in ball x₀ r, H x := by
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro x hx
      simp [H, show η x = 1 from hone hx]
    _ ≤ ∫ x in S, H x := setIntegral_mono_set hH (.of_forall fun x => Finset.sum_nonneg
      fun i _ => sq_nonneg (η x * Du i x)) (.of_forall (ball_subset_ball hrR.le))
    _ ≤ (K / lam ^ 2) * ∫ x in S, w x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlam), mul_comm]
      exact hineq
    _ = A / (R - r) ^ 2 * ∫ x in S, w x ^ 2 := by
      congr 1
      dsimp [K, A, d, s]
      rw [← hratio]
      have hk : (r + R) / 2 - r = (R - r) / 2 := by ring
      rw [hk]
      field_simp [sub_ne_zero.mpr hrR.ne', hlam.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
      (sq_nonneg _)) (integral_nonneg fun x => sq_nonneg (w x))

end MathlibExt.Analysis.PDE.EllipticRegularityWanted
