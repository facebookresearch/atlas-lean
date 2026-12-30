/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.Tangential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normal derivative

The normal component of the flux has a weak normal derivative given by the divergence equation.
Its tangential derivatives follow from the tangential components of the gradient by symmetry of
weak derivatives. Recover the normal component of the gradient by scalar division.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Topology
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.DirichletRegularity.Frozen
open MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet
open MathlibExt.Analysis.PDE.DirichletRegularity.Regularity
open MathlibExt.Analysis.PDE.DirichletRegularity.Excess
open MathlibExt.Analysis.PDE.DirichletRegularity.Tangential
open MathlibExt.Analysis.PDE.DirichletRegularity.Scalar

noncomputable section
namespace MathlibExt.Analysis.PDE.DirichletRegularity.Normal

variable {d : ℕ} {n v : E d} {r : ℝ} {O : Set (E d)} {u φ b : E d → ℝ}
  {B : E d → E d →L[ℝ] E d} {g : E d → E d}

private def HasPartial (O : Set (E d)) (u : E d → ℝ) (v : E d) (b : E d → ℝ) : Prop :=
  ∀ φ, IsTestFunctionOn O φ → (∫ x, u x * fderiv ℝ φ x v) = -∫ x, b x * φ x

private def HasPartialC (O : Set (E d)) (u : E d → ℝ) (v : E d) (b : E d → ℝ) : Prop :=
  ∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∫ x, u x * fderiv ℝ φ x v) = -∫ x, b x * φ x

private lemma test_integrable {f h : E d → ℝ} (hf : ContinuousOn f O) (hh : Continuous h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ O) : Integrable (fun x => f x * h x) := by
  have hi := ((hf.mono hs).mul hh.continuousOn).integrableOn_compact (μ := volume) hc
  exact hi.integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

private lemma c1_partial (ho : IsOpen O) (hu : ContDiffOn ℝ 1 u O) (v : E d) :
    ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, u x * fderiv ℝ φ x v) = -∫ x, fderiv ℝ u x v * φ x := by
  intro ψ hψ hc hs
  have hD := (hu.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply (continuousOn_const (c := v))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (test_integrable hD hψ.continuous hc hs)
    (test_integrable hu.continuousOn ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs))
    (test_integrable hu.continuousOn hψ.continuous hc hs)
    (fun x hx => (hu.contDiffAt (ho.mem_nhds (hs hx))).differentiableAt one_ne_zero)
    (fun x _ => hψ.differentiable one_ne_zero x)

private lemma weak_cut (ho : IsOpen O) (hu : ContinuousOn u O) (hg : ContinuousOn g O)
    (h : ∀ v, HasPartial O u v (fun x => ⟪v, g x⟫)) {χ : E d → ℝ}
    (hχ : IsTestFunctionOn O χ) :
    ∃ w : Jet d, WeakJet w ∧ (⇑w.fst =ᵐ[volume] fun x => u x * χ x) ∧
      (⇑w.snd =ᵐ[volume] fun x => χ x • g x + u x • gradient χ x) ∧
      Continuous (fun x => χ x • g x + u x • gradient χ x) := by
  let f := fun x => u x * χ x
  let G := fun x => χ x • g x + u x • gradient χ x
  have hcf : Continuous f := (hu.mul hχ.1.continuous.continuousOn).continuous_of_tsupport_subset
    ho (tsupport_mul_subset_right.trans hχ.2.2)
  have hG : tsupport G ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    exact Function.support_subset_iff'.mpr fun x hx => by
      simp [G, image_eq_zero_of_notMem_tsupport hx, gradient, fderiv_of_notMem_tsupport ℝ hx]
  have hd : Continuous (gradient χ) := (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hχ.1.continuous_fderiv (by simp))
  have hcG : Continuous G := ContinuousOn.continuous_of_tsupport_subset
    ((hχ.1.continuous.continuousOn.smul hg).add (hu.smul hd.continuousOn)) ho (hG.trans hχ.2.2)
  have hf : MemLp f 2 volume := hcf.memLp_of_hasCompactSupport hχ.2.1.mul_left
  have hm : MemLp G 2 volume := hcG.memLp_of_hasCompactSupport
    (hχ.2.1.of_isClosed_subset (isClosed_tsupport _) hG)
  let w : Jet d := WithLp.toLp 2 (hf.toLp f, hm.toLp G)
  have hv : ⇑w.fst =ᵐ[volume] f := hf.coeFn_toLp
  have hw : ⇑w.snd =ᵐ[volume] G := hm.coeFn_toLp
  refine ⟨w, ?_, hv, hw, hcG⟩
  intro ψ hψ v
  have H := h v (χ * ψ) ⟨hχ.1.mul hψ.1, hχ.2.1.mul_right, tsupport_mul_subset_left.trans hχ.2.2⟩
  have hf' : Integrable (fun x => f x * fderiv ℝ ψ x v) :=
    (hcf.mul ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport (hχ.2.1.mul_left.mul_right)
  have hj : Integrable (fun x => u x * ψ x * fderiv ℝ χ x v) :=
    test_integrable (hu.mul hψ.1.continuous.continuousOn)
      ((hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hχ.2.1.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hχ.2.2)
  have hk : Integrable (fun x => ⟪v, g x⟫ * (χ * ψ) x) :=
    test_integrable ((innerSL ℝ v).continuous.comp_continuousOn hg)
      (hχ.1.continuous.mul hψ.1.continuous) hχ.2.1.mul_right
      (tsupport_mul_subset_left.trans hχ.2.2)
  have hprod (x : E d) : u x * fderiv ℝ (χ * ψ) x v =
      f x * fderiv ℝ ψ x v + u x * ψ x * fderiv ℝ χ x v := by
    rw [fderiv_mul (hχ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, f]; ring
  simp_rw [hprod] at H
  rw [integral_add hf' hj] at H
  have hL : (∫ x, ⟪v, w.snd x⟫ * ψ x) =
      ∫ x, ⟪v, g x⟫ * (χ * ψ) x + u x * ψ x * fderiv ℝ χ x v := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
    simp only [G, inner_add_right, real_inner_smul_right, Pi.mul_apply]
    rw [real_inner_comm (gradient χ x) v, inner_gradient_left]; ring
  have hR : (∫ x, w.fst x * fderiv ℝ ψ x v) = ∫ x, f x * fderiv ℝ ψ x v :=
    integral_congr_ae (hv.mul EventuallyEq.rfl)
  rw [hL, hR, integral_add hk hj]
  linarith

private lemma weak_classical (ho : IsOpen O) (hu : ContinuousOn u O) (hg : ContinuousOn g O)
    (h : ∀ v, HasPartial O u v (fun x => ⟪v, g x⟫)) :
    ∀ x ∈ O, HasGradientAt u (g x) x := by
  intro x hx
  obtain ⟨R, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let χ : ContDiffBump x := ⟨R / 2, R, half_pos hr, half_lt_self hr⟩
  have hχ : IsTestFunctionOn O χ :=
    ⟨χ.contDiff, χ.hasCompactSupport, by rw [χ.tsupport_eq]; exact hs⟩
  obtain ⟨w, hw, hv, hd, hc⟩ := weak_cut ho hu hg h hχ
  obtain ⟨f, hf, he⟩ := value_representative hw
  let G := fun x => χ x • g x + u x • gradient χ x
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hc.continuousOn
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  obtain ⟨hl, hder⟩ := he x (R / 2) M (half_pos hr) h0 (by
    filter_upwards [hd] with y hy hxy
    rw [hy]
    apply hM y
    apply ball_subset_closedBall
    rwa [show 2 * (R / 2) = R by ring] at hxy)
  have hf' : ContinuousOn f (ball x (R / 2)) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨M, h0⟩) hl).continuousOn
  have hsub : ball x (R / 2) ⊆ O := (ball_subset_ball (half_lt_self hr).le).trans
    (ball_subset_closedBall.trans hs)
  have e : EqOn u f (ball x (R / 2)) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_ball (hu.mono hsub) hf'
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hf,
      ae_restrict_of_ae hv] with y hy hfy hvy
    rw [← hfy, hvy, χ.one_of_mem_closedBall (ball_subset_closedBall hy), mul_one]
  have h1 := hder _ G isOpen_ball Subset.rfl hc.continuousOn
    (hd.mono fun _ h _ => h) x (mem_ball_self (half_pos hr))
  have h2 : G x = g x := by
    unfold G
    rw [χ.eventuallyEq_one.eq_of_nhds, χ.eventuallyEq_one.gradient_eq]
    simp [gradient]
  rw [h2] at h1
  exact h1.congr_of_eventuallyEq (e.eventuallyEq_of_mem (ball_mem_nhds _ (half_pos hr)))

private lemma weak_curl (ho : IsOpen O) (hu : ∀ x ∈ O, HasGradientAt u (g x) x)
    (hg : ContinuousOn g O) (hv : ContDiffOn ℝ 1 (fun x => ⟪v, g x⟫) O)
    (a : E d) : HasPartialC O (fun x => ⟪a, g x⟫) v
      (fun x => fderiv ℝ (fun y => ⟪v, g y⟫) x a) := by
  intro χ hχ hc hs
  have huc : ContDiffOn ℝ 1 u O := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (n := 0) ho.uniqueDiffOn).mpr
    exact ⟨by simp, fun x => InnerProductSpace.toDual ℝ (E d) (g x),
      contDiffOn_zero.mpr ((InnerProductSpace.toDual ℝ (E d)).continuous.comp_continuousOn hg),
      fun x hx => (hu x hx).hasFDerivAt.hasFDerivWithinAt⟩
  have h1 (p q : E d) : (∫ x, ⟪p, g x⟫ * fderiv ℝ χ x q) =
      -∫ x, u x * fderiv ℝ (fun y => fderiv ℝ χ y q) x p := by
    have h := c1_partial ho huc p _
      ((hχ.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const)
      (hc.fderiv_apply ℝ q) ((tsupport_fderiv_apply_subset ℝ q).trans hs)
    rw [h, neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ O
    · rw [← (hu x hx).gradient, real_inner_comm, inner_gradient_left]
    · simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport χ from fun h => hx (hs h))]
  have he (x : E d) : fderiv ℝ (fun y => fderiv ℝ χ y v) x a =
      fderiv ℝ (fun y => fderiv ℝ χ y a) x v := by
    have hd : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
    rw [fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const v),
      fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const a)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact (hχ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [h1 a v, ← c1_partial ho hv a χ (hχ.of_le (by norm_num)) hc hs, h1 v a]
  simp_rw [he]

private lemma product (ho : IsOpen O) {f p : E d → ℝ} (hf : ContinuousOn f O)
    (hb : ContinuousOn b O) (hp : ContDiffOn ℝ 2 p O) (h : HasPartialC O f v b) :
    HasPartial O (fun x => p x * f x) v
      (fun x => fderiv ℝ p x v * f x + p x * b x) := by
  intro χ hχ
  have hs : tsupport (p * χ) ⊆ O := (tsupport_mul_subset_right.trans hχ.2.2)
  have hd : ContDiff ℝ 2 (p * χ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact (hp.contDiffAt (ho.mem_nhds hx)).mul (hχ.1.contDiffAt.of_le (by simp))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))
  have he := h _ hd hχ.2.1.mul_left hs
  have hdp := (hp.continuousOn_fderiv_of_isOpen ho (by norm_num)).clm_apply
    (continuousOn_const (c := v))
  have hi : Integrable (fun x => fderiv ℝ p x v * f x * χ x) :=
    test_integrable (hdp.mul hf) hχ.1.continuous hχ.2.1 hχ.2.2
  have hj : Integrable (fun x => p x * f x * fderiv ℝ χ x v) :=
    test_integrable (hp.continuousOn.mul hf)
    ((hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hχ.2.1.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hχ.2.2)
  have hk : Integrable (fun x => p x * b x * χ x) :=
    test_integrable (hp.continuousOn.mul hb) hχ.1.continuous hχ.2.1 hχ.2.2
  have hprod (x : E d) : f x * fderiv ℝ (p * χ) x v =
      p x * f x * fderiv ℝ χ x v + fderiv ℝ p x v * f x * χ x := by
    by_cases hx : x ∈ O
    · rw [fderiv_mul ((hp.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num))
        (hχ.1.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have h1 : x ∉ tsupport χ := fun h => hx (hχ.2.2 h)
    have h2 : x ∉ tsupport (p * χ) := fun h => hx (hs h)
    simp [fderiv_of_notMem_tsupport ℝ h1, fderiv_of_notMem_tsupport ℝ h2,
      image_eq_zero_of_notMem_tsupport h1]
  have hswap (x : E d) : b x * (p * χ) x = p x * b x * χ x := by rw [Pi.mul_apply]; ring
  simp_rw [hprod, hswap] at he
  rw [integral_add hj hi] at he
  simp_rw [add_mul]
  rw [integral_add hi hk]
  linarith

private def RegularPartial (O : Set (E d)) (u : E d → ℝ) (v : E d) :=
  ∃ q, ContinuousOn q (closure O) ∧ HasPartial O u v q

private lemma sum_identity (F Q : Fin d → E d → ℝ) (V : Fin d → E d)
    (hF : ∀ i, ContinuousOn (F i) O) (hQ : ∀ i, ContinuousOn (Q i) O)
    (h : ∀ i, HasPartial O (F i) (V i) (Q i)) (hφ : IsTestFunctionOn O φ) :
    (∫ x, ∑ i, F i x * fderiv ℝ φ x (V i)) = -∫ x, (∑ i, Q i x) * φ x := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => test_integrable (hF i)
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hφ.2.1.fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ (V i)).trans hφ.2.2)),
    integral_finsetSum _ (fun i _ => test_integrable (hQ i) hφ.1.continuous hφ.2.1 hφ.2.2),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h i _ hφ

/-- For a `C¹` vector field on an open set, the distributional divergence tested inside the
set is the sum of the diagonal entries of the derivative in Euclidean coordinates. -/
public lemma divergence_test (ho : IsOpen O) (hg : ContDiffOn ℝ 1 g O)
    (hφ : IsTestFunctionOn O φ) :
    (∫ x, fderiv ℝ φ x (g x)) =
      -∫ x, (∑ i : Fin d, (fderiv ℝ g x (EuclideanSpace.single i 1)) i) * φ x := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let F := fun i x => ⟪e i, g x⟫
  let Q := fun i x => ⟪e i, fderiv ℝ g x (e i)⟫
  have hf (i) : ContDiffOn ℝ 1 (F i) O := contDiffOn_const.inner ℝ hg
  have hq (i) : ContinuousOn (Q i) O := (innerSL ℝ (e i)).continuous.comp_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const)
  have h (i) : HasPartial O (F i) (e i) (Q i) := by
    intro ψ hψ
    rw [c1_partial ho (hf i) _ _ (hψ.1.of_le (by simp)) hψ.2.1 hψ.2.2]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ O
    · have hd := (innerSL ℝ (e i)).hasFDerivAt.comp x
        ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hd' : fderiv ℝ (F i) x = (innerSL ℝ (e i)).comp (fderiv ℝ g x) := hd.fderiv
      rw [hd']; rfl
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from fun h => hx (hψ.2.2 h))]
  have hs := sum_identity F Q e (fun i => (hf i).continuousOn) hq h hφ
  have he (x : E d) : ∑ i, F i x * fderiv ℝ φ x (e i) = fderiv ℝ φ x (g x) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fderiv ℝ φ x) (e.sum_repr' (g x))
  simp_rw [he] at hs
  simpa [Q, e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hs

private lemma sum_regular {F : Fin d → E d → ℝ}
    (hc : ∀ i, ContinuousOn (F i) O) (h : ∀ i, RegularPartial O (F i) v) :
    RegularPartial O (fun x => ∑ i, F i x) v := by
  choose Q hQ hp using h
  refine ⟨fun x => ∑ i, Q i x, continuousOn_finsetSum _ (fun i _ => hQ i), ?_⟩
  intro ψ hψ
  simp only [Finset.sum_mul]
  have he := sum_identity F Q (fun _ => v) hc (fun i => (hQ i).mono subset_closure) hp hψ
  simpa only [Finset.sum_mul] using he

private lemma tangent_flux (hr : 0 < r) (a : E d)
    (hu : ∀ x ∈ patch n r, HasGradientAt u (g x) x)
    (hg : ContinuousOn g (closure (patch n r)))
    (hB : ContDiffOn ℝ 2 B (closure (patch n r)))
    (ht : ContDiffOn ℝ 1 (fun y => ⟪v, g y⟫) (closure (patch n r))) :
    RegularPartial (patch n r) (fun x => ⟪a, B x (g x)⟫) v := by
  let O := patch n r
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let p := fun i x => ⟪a, B x (e i)⟫
  let f := fun i x => ⟪e i, g x⟫
  let z := fun x => ⟪v, g x⟫
  have hp (i) : ContDiffOn ℝ 2 (p i) (closure O) :=
    contDiffOn_const.inner ℝ (hB.clm_apply contDiffOn_const)
  have hf (i) : ContinuousOn (f i) (closure O) :=
    (innerSL ℝ (e i)).continuous.comp_continuousOn hg
  have hrep : (fun x => ⟪a, B x (g x)⟫) = fun x => ∑ i, p i x * f i x := by
    funext x
    have h := congrArg ((innerSL ℝ a).comp (B x)) (e.sum_repr' (g x))
    simpa only [p, f, map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, mul_comm] using h.symm
  rw [hrep]
  apply sum_regular (F := fun i x => p i x * f i x)
    (fun i => ((hp i).continuousOn.mul (hf i)).mono subset_closure)
  intro i
  have ho := open_patch n r
  have hd := unique_patch n hr
  have hp' := ((hp i).continuousOn_fderivWithin hd (by norm_num)).clm_apply
    (continuousOn_const (c := v))
  have ht' := (ht.continuousOn_fderivWithin hd le_rfl).clm_apply
    (continuousOn_const (c := e i))
  have orig : ContinuousOn (fun x => fderiv ℝ z x (e i)) O := by
    apply (ht'.mono subset_closure).congr
    intro x hx
    change fderiv ℝ z x (e i) = fderivWithin ℝ z (closure O) x (e i)
    rw [fderivWithin_of_mem_nhds (show closure O ∈ 𝓝 x from
      mem_of_superset (ho.mem_nhds hx) subset_closure)]
  have h := product ho ((hf i).mono subset_closure) orig ((hp i).mono subset_closure)
    (weak_curl ho hu (hg.mono subset_closure) (ht.mono subset_closure) (e i))
  refine ⟨fun x => fderivWithin ℝ (p i) (closure O) x v * f i x +
    p i x * fderivWithin ℝ z (closure O) x (e i),
    (hp'.mul (hf i)).add ((hp i).continuousOn.mul ht'), ?_⟩
  intro ψ hψ
  refine (h _ hψ).trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards with x
  by_cases hx : x ∈ O
  · have hm : closure O ∈ 𝓝 x := mem_of_superset (ho.mem_nhds hx) subset_closure
    simp only [fderivWithin_of_mem_nhds hm]
  · simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport ψ from fun h => hx (hψ.2.2 h))]

private lemma from_partials (hr : 0 < r) {f : E d → ℝ}
    (hc : ContinuousOn f (closure (patch n r)))
    (h : ∀ a, RegularPartial (patch n r) f a) : ContDiffOn ℝ 1 f (closure (patch n r)) := by
  let O := patch n r
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  choose q hq hp using fun i => h (e i)
  let G := fun x => ∑ i, q i x • e i
  have hG : ContinuousOn G (closure O) := continuousOn_finsetSum _ fun i _ =>
    (hq i).smul continuousOn_const
  have he (v : E d) : HasPartial O f v (fun x => ⟪v, G x⟫) := by
    have hs (i) : HasPartial O f (⟪v, e i⟫ • e i) (fun x => q i x * ⟪v, e i⟫) := by
      intro ψ hψ
      simp only [map_smul, smul_eq_mul, mul_left_comm (f _) ⟪v, e i⟫ _,
        mul_comm (q i _) ⟪v, e i⟫, mul_assoc, integral_const_mul, hp i ψ hψ, mul_neg]
    intro ψ hψ
    have H := sum_identity (fun _ => f) (fun i x => q i x * ⟪v, e i⟫)
      (fun i => ⟪v, e i⟫ • e i) (fun _ => hc.mono subset_closure)
      (fun i => ((hq i).mul continuousOn_const).mono subset_closure) hs hψ
    have hev : ∑ i, ⟪v, e i⟫ • e i = v := by
      simpa only [real_inner_comm v] using e.sum_repr' v
    simp only [← Finset.mul_sum, ← map_sum, hev] at H
    simpa only [G, inner_sum, real_inner_smul_right] using H
  have he' := weak_classical (open_patch n r) (hc.mono subset_closure) (hG.mono subset_closure) he
  have hd : ContinuousOn (fun x => InnerProductSpace.toDual ℝ (E d) (G x)) (closure O) :=
    (InnerProductSpace.toDual ℝ (E d)).continuous.comp_continuousOn hG
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) (unique_patch n hr)).mpr
  exact ⟨by simp, _, contDiffOn_zero.mpr hd, fun x hx =>
    extend_patch_derivative hc hd (fun y hy => (he' y hy).hasFDerivAt) hx⟩

private lemma normal_flux (hr : 0 < r) (hn : ‖n‖ = 1)
    (hu : ∀ x ∈ patch n r, HasGradientAt u (g x) x)
    (hg : ContinuousOn g (closure (patch n r)))
    (hB : ContDiffOn ℝ 2 B (closure (patch n r))) (hb : ContinuousOn b (closure (patch n r)))
    (ht : ∀ v : E d, ⟪n, v⟫ = 0 → ContDiffOn ℝ 1 (fun y => ⟪v, g y⟫) (closure (patch n r)))
    (he : ∀ φ, IsTestFunctionOn (patch n r) φ →
      (∫ x, fderiv ℝ φ x (B x (g x))) = ∫ x, b x * φ x) :
    ContDiffOn ℝ 1 (fun x => ⟪n, B x (g x)⟫) (closure (patch n r)) := by
  let O := patch n r
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let T := fun a : E d => a - ⟪n, a⟫ • n
  let Q := fun x => B x (g x)
  let f := fun x => ⟪n, Q x⟫
  have hQ : ContinuousOn Q (closure O) := hB.continuousOn.clm_apply hg
  have hf : ContinuousOn f (closure O) := (innerSL ℝ n).continuous.comp_continuousOn hQ
  have ho (a) : ⟪n, T a⟫ = 0 := by simp [T, inner_sub_right, real_inner_smul_right, hn]
  have htan (a v : E d) : RegularPartial O (fun x => ⟪a, Q x⟫) (T v) :=
    tangent_flux hr a hu hg hB (ht (T v) (ho _))
  choose q hq hp using fun i => htan (e i) (e i)
  let A := fun x => ∑ i, q i x
  have hA : ContinuousOn A (closure O) := continuousOn_finsetSum _ fun i _ => hq i
  have hnormal : HasPartial O f n (fun x => -(b x + A x)) := by
    intro ψ hψ
    have hsum := sum_identity (fun i x => ⟪e i, Q x⟫) q (fun i => T (e i))
      (fun i => (innerSL ℝ (e i)).continuous.comp_continuousOn (hQ.mono subset_closure))
      (fun i => (hq i).mono subset_closure) hp hψ
    have eh (x : E d) : ∑ i, ⟪e i, Q x⟫ * fderiv ℝ ψ x (T (e i)) =
        fderiv ℝ ψ x (Q x) - f x * fderiv ℝ ψ x n := by
      have h0 := congrArg (fderiv ℝ ψ x) (e.sum_repr' (Q x))
      simp only [map_sum, map_smul, smul_eq_mul] at h0
      have h1 : ∑ i, ⟪e i, Q x⟫ * ⟪n, e i⟫ = f x := by
        simp_rw [mul_comm ⟪_, Q x⟫]
        exact e.sum_inner_mul_inner _ _
      simp only [T, map_sub, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        h0, ← mul_assoc, ← Finset.sum_mul, h1]
    simp_rw [eh] at hsum
    have hi : Integrable (fun x => fderiv ℝ ψ x (Q x)) := by
      have hc := ((hψ.1.continuous_fderiv (by simp)).continuousOn.clm_apply
        (hQ.mono (hψ.2.2.trans subset_closure))).integrableOn_compact (μ := volume) hψ.2.1
      exact hc.integrable_of_forall_notMem_eq_zero fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ hx]
    have hj := test_integrable (hf.mono subset_closure)
      ((hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := n)))
      (hψ.2.1.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ n).trans hψ.2.2)
    have hk := test_integrable (hb.mono subset_closure) hψ.1.continuous hψ.2.1 hψ.2.2
    have hl := test_integrable (hA.mono subset_closure) hψ.1.continuous hψ.2.1 hψ.2.2
    have he' : (∫ x, fderiv ℝ ψ x (Q x)) = ∫ x, b x * ψ x := he _ hψ
    rw [integral_sub hi hj, he'] at hsum
    simp only [neg_mul, add_mul, integral_neg, neg_neg]
    rw [integral_add hk hl]
    change (∫ x, b x * ψ x) - (∫ x, f x * fderiv ℝ ψ x n) = -∫ x, A x * ψ x at hsum
    linarith
  apply from_partials hr hf
  intro v
  obtain ⟨p, hp', he'⟩ := htan n v
  have hq' : ContinuousOn (fun x => -(b x + A x)) (closure O) := (hb.add hA).neg
  refine ⟨fun x => p x + ⟪n, v⟫ * -(b x + A x), hp'.add (continuousOn_const.mul hq'), ?_⟩
  intro ψ hψ
  have hi (a : E d) : Integrable (fun x => f x * fderiv ℝ ψ x a) :=
    test_integrable (hf.mono subset_closure)
      ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψ.2.1.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hψ.2.2)
  have hj := test_integrable (hp'.mono subset_closure) hψ.1.continuous hψ.2.1 hψ.2.2
  have hk := test_integrable (hq'.mono subset_closure) hψ.1.continuous hψ.2.1 hψ.2.2
  have h1 : (∫ x, f x * fderiv ℝ ψ x (T v)) = -∫ x, p x * ψ x := he' _ hψ
  have h2 := hnormal _ hψ
  have hv (x : E d) : f x * fderiv ℝ ψ x v = f x * fderiv ℝ ψ x (T v) +
      ⟪n, v⟫ * (f x * fderiv ℝ ψ x n) := by simp only [T, map_sub, map_smul, smul_eq_mul]; ring
  simp_rw [hv, add_mul, mul_assoc ⟪n, v⟫]
  rw [integral_add (hi _) ((hi _).const_mul _), integral_add hj (hk.const_mul _),
    integral_const_mul, integral_const_mul, h1, h2]
  ring

private lemma recover (hn : n = 0 ∨ ‖n‖ = 1) (hB : ContDiffOn ℝ 2 B O)
    (hpos : ∀ x ∈ O, ∀ v, v ≠ 0 → 0 < ⟪B x v, v⟫)
    (ht : ∀ v : E d, ⟪n, v⟫ = 0 → ContDiffOn ℝ 1 (fun y => ⟪v, g y⟫) O)
    (hflux : ‖n‖ = 1 → ContDiffOn ℝ 1 (fun x => ⟪n, B x (g x)⟫) O) :
    ContDiffOn ℝ 1 g O := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let t (i : Fin d) := e i - ⟪n, e i⟫ • n
  have horth (i : Fin d) : ⟪n, t i⟫ = 0 := by
    rcases hn with h | h <;> simp [t, inner_sub_right, real_inner_smul_right, h]
  let z := fun x => ∑ i, ⟪t i, g x⟫ • e i
  have hz : ContDiffOn ℝ 1 z O :=
    ContDiffOn.sum fun i _ => (ht _ (horth i)).smul_const (e i)
  have he (x : E d) : z x = g x - ⟪n, g x⟫ • n := by
    have hm (i : Fin d) : (⟪n, e i⟫ * ⟪n, g x⟫) • e i =
        ⟪n, g x⟫ • ⟪e i, n⟫ • e i := by
      rw [← smul_smul, smul_comm, real_inner_comm (e i) n]
    simp only [z, t, inner_sub_left, real_inner_smul_left, sub_smul, Finset.sum_sub_distrib,
      e.sum_repr', hm, ← Finset.smul_sum]
  rcases hn with h | h
  · exact hz.congr fun x _ => by simp [he, h]
  have hB' : ContDiffOn ℝ 1 B O := hB.of_le (by norm_num)
  let a := fun x => ⟪n, B x n⟫
  have ha : ContDiffOn ℝ 1 a O := contDiffOn_const.inner ℝ (hB'.clm_apply contDiffOn_const)
  have hp (x : E d) (hx : x ∈ O) : a x ≠ 0 := by
    rw [show a x = ⟪B x n, n⟫ from real_inner_comm _ _]
    exact (hpos x hx n (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))).ne'
  have hg : ContDiffOn ℝ 1 (fun x => ⟪n, g x⟫) O := by
    have ht' : ContDiffOn ℝ 1 (fun x => ⟪n, B x (z x)⟫) O :=
      contDiffOn_const.inner ℝ (hB'.clm_apply hz)
    apply (((hflux h).sub ht').div ha hp).congr
    intro x hx
    change ⟪n, g x⟫ = (⟪n, B x (g x)⟫ - ⟪n, B x (z x)⟫) / a x
    rw [eq_div_iff (hp x hx), he, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
      sub_sub_cancel]
  exact (hz.add (hg.smul_const n)).congr fun x _ => by simp [he]

/-- On a positive-radius ball or flat half-ball, assume the scalar is continuous on the
closure with classical gradient `g` inside and `g` continuous up to the boundary. Suppose
all tangential components of `g` are `C¹` on the closure and the weak divergence equation
holds with continuous load and `C²` positive definite matrix on the closure. Then the scalar
is `C²` on the closure. The normal is zero for a ball and unit for a half-ball. -/
public theorem upgrade (hr : 0 < r) (hn : n = 0 ∨ ‖n‖ = 1)
    (hc : ContinuousOn u (closure (patch n r)))
    (hu : ∀ x ∈ patch n r, HasGradientAt u (g x) x)
    (hg : ContinuousOn g (closure (patch n r)))
    (hB : ContDiffOn ℝ 2 B (closure (patch n r))) (hb : ContinuousOn b (closure (patch n r)))
    (hpos : ∀ x ∈ closure (patch n r), ∀ v, v ≠ 0 → 0 < ⟪B x v, v⟫)
    (ht : ∀ v : E d, ⟪n, v⟫ = 0 → ContDiffOn ℝ 1 (fun y => ⟪v, g y⟫) (closure (patch n r)))
    (he : ∀ φ, IsTestFunctionOn (patch n r) φ →
      (∫ x, fderiv ℝ φ x (B x (g x))) = ∫ x, b x * φ x) :
    ContDiffOn ℝ 2 u (closure (patch n r)) := by
  have h1 := recover hn hB hpos ht (fun h => normal_flux hr h hu hg hB hb ht he)
  let T := (InnerProductSpace.toDual ℝ (E d)).toContinuousLinearEquiv
  have hd : ContDiffOn ℝ 1 (fun x => T (g x)) (closure (patch n r)) :=
    T.contDiff.comp_contDiffOn h1
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (n := 1) (unique_patch n hr)).mpr
  exact ⟨by simp, _, hd, fun x hx => extend_patch_derivative hc hd.continuousOn
    (fun y hy => (hu y hy).hasFDerivAt) hx⟩

end MathlibExt.Analysis.PDE.DirichletRegularity.Normal
