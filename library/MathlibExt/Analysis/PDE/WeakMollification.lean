/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.CylinderSobolev

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
# One-sided mollification of weak derivatives

The closure of a bounded Lipschitz domain has a finite cover by patches with inward cones.
For a smooth, compactly supported, nonnegative unit-mass kernel in a cone of inward directions,
its reflected dilations approximate `Lᵖ` functions for `1 ≤ p < ∞`; on the patch, differentiating
the mollified function gives the mollification of its weak derivative.
-/

namespace MathlibExt.Analysis.PDE.WeakMollification

open MeasureTheory Set Metric Filter ContinuousLinearMap Function
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff Distributions Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn weakDerivNorm)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

private lemma mem_chart_closure {d : ℕ} {D : Set (E d)} {b ν : E d} {r : ℝ}
    {γ : E d → ℝ} (hγ : Continuous γ)
    (hchart : D ∩ ball b r = {y | y ∈ ball b r ∧ γ y < ⟪y, ν⟫})
    {x : E d} (hx : x ∈ closure D) (hr : x ∈ ball b r) : γ x ≤ ⟪x, ν⟫ := by
  have hcl : x ∈ closure (D ∩ ball b r) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.mp hx (U ∩ ball b r)
      (inter_mem hU (isOpen_ball.mem_nhds hr))
    exact ⟨y, hy.1, hyD, hy.2⟩
  apply closure_minimal (t := {y | γ y ≤ ⟪y, ν⟫}) _ (isClosed_le hγ (by fun_prop)) hcl
  intro y hy
  exact ((hchart ▸ hy : y ∈ {y | y ∈ ball b r ∧ γ y < ⟪y, ν⟫}).2).le

private lemma inward_cone {d : ℕ} {D : Set (E d)} (hD : IsBoundedLipschitzDomain D)
    {b : E d} (hb : b ∈ closure D) :
    ∃ ρ > 0, ∃ a : E d, ∃ δ > 0, ∀ x ∈ closure D ∩ ball b ρ,
      ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ D := by
  by_cases hbD : b ∈ D
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD.1 b hbD
    refine ⟨r / 2, half_pos hr, 0, r / 2, half_pos hr, ?_⟩
    intro x hx w hw t ht
    apply hball
    have hdist : dist (x + t • w) x = t * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    refine (dist_triangle _ x b).trans_lt ?_
    rw [hdist]
    exact add_lt_add ((mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt
      (mem_ball_zero_iff.mp hw)) hx.2 |>.trans_le (by linarith)
  · have hf : b ∈ frontier D := ⟨hb, fun h => hbD (interior_subset h)⟩
    obtain ⟨r, hr, ν, hν, K, γ, hγ, hinv, hchart⟩ := hD.2.2 b hf
    let a := (r / 4) • ν
    let V : Set (E d) := {w | (K : ℝ) * ‖w - a‖ < ⟪w, ν⟫} ∩ ball 0 (r / 2)
    have hopen : IsOpen V := (isOpen_lt (by fun_prop) (by fun_prop)).inter isOpen_ball
    have ha : a ∈ V := by
      constructor
      · simp [a, real_inner_smul_left, hν, hr]
      · rw [mem_ball_zero_iff, norm_smul, hν, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith
    obtain ⟨δ, hδ, hdV⟩ := Metric.isOpen_iff.mp hopen a ha
    refine ⟨r / 2, half_pos hr, a, δ, hδ, ?_⟩
    intro x hx w hw t ht
    have hwV := hdV hw
    have hx' := mem_chart_closure hγ.continuous hchart hx.1
      (ball_subset_ball (half_le_self hr.le) hx.2)
    have hdist : dist (x + t • w) x = t * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hball : x + t • w ∈ ball b r := by
      refine (dist_triangle _ x b).trans_lt ?_
      rw [hdist]
      exact add_lt_add ((mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt
        (mem_ball_zero_iff.mp hwV.2)) hx.2 |>.trans_le (by linarith)
    have haγ : γ (x + t • a) = γ x := by
      rw [show t • a = (t * (r / 4)) • ν from smul_smul .., hinv]
    have hdiff := hγ.dist_le_mul (x + t • w) (x + t • a)
    rw [haγ, Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.1.le] at hdiff
    have hlt := mul_lt_mul_of_pos_left hwV.1 ht.1
    have hgraph : γ (x + t • w) < ⟪x + t • w, ν⟫ := by
      rw [inner_add_left, real_inner_smul_left]
      linarith [le_abs_self (γ (x + t • w) - γ x), mul_left_comm (K : ℝ) t ‖w - a‖]
    have hmem : x + t • w ∈ D ∩ ball b r := hchart.symm ▸ ⟨hball, hgraph⟩
    exact hmem.1

private lemma weak_deriv_unique {d : ℕ} {D : Set (E d)} (hD : IsOpen D) {m : Fin d → ℕ}
    {u g k : E d → ℝ} (hg : IsWeakDerivOn D m u g) (hk : IsWeakDerivOn D m u k) :
    g =ᵐ[volume.restrict D] k := by
  have hz : ∀ᵐ x ∂volume, x ∈ D → (g - k) x = 0 := by
    apply hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.2.1.sub hk.2.1)
    intro φ hφ hc hs
    let U : TopologicalSpace.Opens (E d) := ⟨D, hD⟩
    let ψ : 𝓓(U, ℝ) := ⟨φ, hφ, hc, hs⟩
    have hi (f : E d → ℝ) (hl : LocallyIntegrableOn f D) :
        IntegrableOn (fun x => f x * φ x) D :=
      (ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ).flip hl).restrict
    have he := (hg.2.2 φ ⟨hφ, hc, hs⟩).symm.trans (hk.2.2 φ ⟨hφ, hc, hs⟩)
    have he' := mul_left_cancel₀ (pow_ne_zero (∑ i, m i) (by norm_num : (-1 : ℝ) ≠ 0)) he
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun y hy =>
      show φ y • (g - k) y = 0 by
        rw [show φ y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), zero_smul])]
    simp only [smul_eq_mul, Pi.sub_apply, mul_comm (φ _) _, sub_mul]
    rw [integral_sub (hi g hg.2.1) (hi k hk.2.1), he', sub_self]
  apply (ae_restrict_iff' hD.measurableSet).2
  filter_upwards [hz] with x hx hxD
  exact sub_eq_zero.mp (hx hxD)

/-- On an open set, an a.e. strongly measurable weak derivative realizes the infimum
defining `weakDerivNorm`. -/
public lemma norm_of_weak_deriv {d : ℕ} {D : Set (E d)} (hD : IsOpen D)
    {m : Fin d → ℕ} {u g : E d → ℝ} {p : ℝ≥0∞} (hw : IsWeakDerivOn D m u g)
    (hg : AEStronglyMeasurable g (volume.restrict D)) :
    weakDerivNorm D p m u = eLpNorm g p (volume.restrict D) := by
  apply le_antisymm (iInf₂_le g ⟨hg, hw⟩)
  refine le_iInf₂ fun k hk => ?_
  exact (eLpNorm_congr_ae (weak_deriv_unique hD hw hk.2)).le

/-- The closure of a bounded Lipschitz domain has a finite cover by balls, each carrying
a common cone of inward displacements. -/
public lemma finite_cone_cover {d : ℕ} {D : Set (E d)} (hD : IsBoundedLipschitzDomain D) :
    ∃ (I : Finset (closure D)) (ρ : closure D → ℝ) (a : closure D → E d) (δ : closure D → ℝ),
      closure D ⊆ ⋃ b ∈ I, ball (b : E d) (ρ b) ∧
      ∀ b ∈ I, 0 < ρ b ∧ 0 < δ b ∧ ∀ x ∈ closure D ∩ ball (b : E d) (ρ b),
        ∀ w ∈ ball (a b) (δ b), ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ D := by
  classical
  choose ρ hρ a δ hδ hcone using fun b : closure D => inward_cone hD b.property
  have hc : IsCompact (closure D) := hD.2.1.isCompact_closure
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover (fun b : closure D => ball (b : E d) (ρ b))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ _)⟩)
  exact ⟨I, ρ, a, δ, hI, fun b _ => ⟨hρ b, hδ b, hcone b⟩⟩

/-- Iterate coordinate derivatives in the order prescribed by a list, with its head
applied last. -/
@[expose] public noncomputable def wordDiff {d : ℕ} (l : List (Fin d)) (K : E d → ℝ) : E d → ℝ :=
  l.foldr partialDeriv K

/-- Iterated coordinate derivatives preserve smoothness. -/
public lemma word_smooth {d : ℕ} (l : List (Fin d)) {K : E d → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (wordDiff l K) := by
  induction l with
  | nil => exact hK
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma word_compact {d : ℕ} (l : List (Fin d)) {K : E d → ℝ} (hc : HasCompactSupport K) :
    HasCompactSupport (wordDiff l K) := by
  induction l with
  | nil => exact hc
  | cons i l ih => exact ih.fderiv_apply ℝ (EuclideanSpace.single i 1)

private lemma word_convolution {d : ℕ} {u K : E d → ℝ} (hu : LocallyIntegrable u volume)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (l : List (Fin d)) :
    wordDiff l (u ⋆[lsmul ℝ ℝ] K) = u ⋆[lsmul ℝ ℝ] wordDiff l K := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change partialDeriv i (wordDiff l _) = _
    rw [ih]
    funext x
    have hsm := word_smooth l hK
    have hcs := word_compact l hc
    rw [partialDeriv, (hcs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu
      (hsm.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hu (hcs.fderiv ℝ)
        (hsm.continuous_fderiv (by simp))]
    rfl

private lemma word_reflection {d : ℕ} (l : List (Fin d)) {K : E d → ℝ} (hK : ContDiff ℝ ∞ K)
    (x : E d) : wordDiff l (fun y => K (x - y)) =
      fun y => (-1 : ℝ) ^ l.length * wordDiff l K (x - y) := by
  induction l with
  | nil => simp [wordDiff]
  | cons i l ih =>
    change partialDeriv i (wordDiff l _) = _
    rw [ih]
    funext y
    let e := EuclideanSpace.single i (1 : ℝ)
    have hs : HasFDerivAt (fun z : E d => x - z) (-ContinuousLinearMap.id ℝ (E d)) y :=
      ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    have hD :=
      (((word_smooth l hK).differentiable (by simp) (x - y)).hasFDerivAt.comp y hs).const_mul
      ((-1 : ℝ) ^ l.length)
    change fderiv ℝ _ y e = _
    simp only [Function.comp_apply] at hD
    rw [hD.fderiv]
    simp [wordDiff, partialDeriv, e, pow_succ]

/-- Replace each coordinate `i` in a list by `m i` copies of that coordinate. -/
@[expose] public def multiWord {d : ℕ} (m : Fin d → ℕ) (l : List (Fin d)) :=
  l.flatMap fun i => List.replicate (m i) i

private lemma word_replicate {d : ℕ} (i : Fin d) (n : ℕ) (K : E d → ℝ) :
    wordDiff (List.replicate n i) K = (partialDeriv i)^[n] K := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, iterate_succ_apply']; exact congrArg _ ih

/-- Differentiation along the coordinate list of a multi-index gives its mixed derivative. -/
public lemma word_mixed {d : ℕ} (m : Fin d → ℕ) (K : E d → ℝ) :
    wordDiff (multiWord m (List.finRange d)) K = mixedDeriv m K := by
  unfold mixedDeriv
  induction List.finRange d with
  | nil => rfl
  | cons i l ih =>
    simp only [multiWord, List.flatMap_cons, wordDiff, List.foldr_append, List.foldr_cons] at *
    rw [ih]
    exact word_replicate ..

/-- The expanded list of coordinates has length equal to the total order of the multi-index. -/
public lemma multiWord_length {d : ℕ} (m : Fin d → ℕ) :
    (multiWord m (List.finRange d)).length = ∑ i, m i := by
  have h (l : List (Fin d)) : (multiWord m l).length = (l.map m).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [multiWord]
  rw [h, ← List.sum_ofFn, List.ofFn_eq_map]

/-- When the translated kernel is supported inside the open set, the classical derivative
of the mollification equals the mollification of the weak derivative. -/
public lemma smooth_weak_mollification {d : ℕ} {D : Set (E d)} (hD : IsOpen D)
    {m : Fin d → ℕ} {u g K : E d → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p (volume.restrict D)) (hw : IsWeakDerivOn D m u g)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (x : E d)
    (hs : tsupport (fun y => K (x - y)) ⊆ D) :
    mixedDeriv m (D.indicator u ⋆[lsmul ℝ ℝ] K) x = (D.indicator g ⋆[lsmul ℝ ℝ] K) x := by
  classical
  let l := multiWord m (List.finRange d)
  have hloc :=
    ((memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hu).locallyIntegrable hp
  rw [← word_mixed, word_convolution hloc hK hc]
  have h := hw.2.2 (fun y => K (x - y)) ⟨hK.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x), hs⟩
  rw [← word_mixed, word_reflection _ hK, multiWord_length] at h
  have hfactor (y : E d) : u y * ((-1 : ℝ) ^ (∑ i, m i) * wordDiff l K (x - y)) =
      (-1 : ℝ) ^ (∑ i, m i) * (u y * wordDiff l K (x - y)) := by ring
  simp_rw [show multiWord m (List.finRange d) = l from rfl, hfactor, integral_const_mul] at h
  have h' := mul_left_cancel₀ (pow_ne_zero (∑ i, m i) (by norm_num : (-1 : ℝ) ≠ 0)) h
  have hconv (f B : E d → ℝ) : (D.indicator f ⋆[lsmul ℝ ℝ] B) x = ∫ y in D, f y * B (x - y) := by
    rw [convolution_lsmul, ← integral_indicator hD.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ D <;> simp [hy, smul_eq_mul]
  rw [hconv, hconv]
  exact h'

/-- A ball of positive radius supports a nonnegative smooth kernel of integral one. -/
public lemma unit_mass_in_ball {d : ℕ} (a : E d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : E d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ y, 0 ≤ ψ y) ∧
      (∫ y, ψ y) = 1 ∧ tsupport ψ ⊆ ball a δ := by
  let b : ContDiffBump a := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, ?_⟩
  apply (closure_minimal (t := closedBall a (δ / 2)) _ isClosed_closedBall).trans
    (closedBall_subset_ball (half_lt_self hδ))
  rw [b.support_normed_eq]
  exact ball_subset_closedBall

/-- Reflect and dilate a kernel so that convolution samples the original function
in the directions of the kernel support. -/
@[expose] public noncomputable def inward_kernel {d : ℕ} (ψ : E d → ℝ) (t : ℝ) (z : E d) : ℝ :=
  (t ^ d)⁻¹ * ψ ((-t⁻¹) • z)

/-- At positive scale the reflected dilation of a smooth, compactly supported,
nonnegative kernel of unit mass has the same properties. -/
public lemma inward_kernel_properties {d : ℕ} {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hn : ∀ w, 0 ≤ ψ w) (hm : ∫ w, ψ w = 1) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (inward_kernel ψ t) ∧ HasCompactSupport (inward_kernel ψ t) ∧
      (∀ w, 0 ≤ inward_kernel ψ t w) ∧ (∫ z, inward_kernel ψ t z) = 1 := by
  refine ⟨contDiff_const.mul (hψ.comp (contDiff_id.const_smul _)),
    (hc.comp_smul (neg_ne_zero.mpr (inv_ne_zero ht.ne'))).mul_left,
    fun w => mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le d)) (hn _), ?_⟩
  simp only [inward_kernel, integral_const_mul, neg_smul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun w => ψ (-w)) ht.le,
    finrank_euclideanSpace_fin, integral_neg_eq_self, hm, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]

/-- A kernel supported in a ball of inward directions samples only points of the domain. -/
public lemma inward_kernel_supported {d : ℕ} {D : Set (E d)} {x a : E d} {δ t : ℝ}
    (ht : 0 < t) (hcone : ∀ w ∈ ball a δ, x + t • w ∈ D) {ψ : E d → ℝ}
    (hs : tsupport ψ ⊆ ball a δ) : tsupport (fun y => inward_kernel ψ t (x - y)) ⊆ D := by
  let T := fun y : E d => (-t⁻¹) • (x - y)
  have hT : Continuous T := by unfold T; fun_prop
  have hsub : tsupport (fun y => inward_kernel ψ t (x - y)) ⊆ T ⁻¹' tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hT)
    intro y hy
    apply subset_tsupport
    exact right_ne_zero_of_mul (show (t ^ d)⁻¹ * ψ (T y) ≠ 0 from hy)
  intro y hy
  have heq : x + t • T y = y := by simp [T, smul_smul, ht.ne']
  exact heq ▸ hcone (T y) (hs (hsub hy))

private lemma translated_norm_tendsto {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ⊤)
    {g : E d → ℝ} (hg : MemLp g p volume) :
    Tendsto (fun a => eLpNorm (fun z => g (a + z) - g z) p volume) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (p ≠ ⊤) := ⟨hfin⟩
  let G : Lp ℝ p (volume : Measure (E d)) := hg.toLp g
  have hC : Continuous (fun a : E d => DomAddAct.mk a +ᵥ G) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have he (a : E d) : edist (DomAddAct.mk a +ᵥ G) G =
      eLpNorm (fun z => g (a + z) - g z) p volume := by
    dsimp only [G]
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    rfl
  simp_rw [← he]
  simpa only [DomAddAct.mk_zero, zero_vadd, edist_self] using
    (hC.edist (continuous_const : Continuous fun _ : E d => G)).tendsto 0

/-- A probability average of translations is close in `Lᵖ` if those translations are close
 throughout the support of the averaging measure. -/
private lemma average_translate_bound {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : E d → ℝ} (hf : Measurable f) (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (b : ℝ≥0∞) (hb : ∀ᵐ y ∂ν, eLpNorm (fun x => f (x - y) - f x) p volume ≤ b) :
    eLpNorm (fun x => (∫ y, f (x - y) ∂ν) - f x) p volume ≤ b := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr := ENNReal.toReal_pos hp0 hp'
  let F (x y : E d) := f (x - y) - f x
  have hF : Measurable (fun z : E d × E d => F z.1 z.2) := by dsimp [F]; fun_prop
  have hFx (x : E d) : Measurable (F x) := by dsimp [F]; fun_prop
  have hFy (y : E d) : Measurable (fun x => F x y) := by dsimp [F]; fun_prop
  have hroot (a : ℝ≥0∞) : (a ^ (1 / p.toReal)) ^ p.toReal = a := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  have hpow (h : E d → ℝ) (μ : Measure (E d)) (hm : Measurable h) :
      (eLpNorm h p μ) ^ p.toReal = ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hm.aestronglyMeasurable, hroot]
  have hpt (x : E d) : ‖(∫ y, f (x - y) ∂ν) - f x‖ₑ ≤ eLpNorm (F x) p ν := by
    by_cases hi : Integrable (F x) ν
    · have hi' : Integrable (fun y => f (x - y)) ν := by
        have heq : (F x + fun _ : E d => f x) = fun y => f (x - y) := by
          funext y
          exact sub_add_cancel _ _
        exact heq ▸ hi.add (integrable_const (μ := ν) (f x))
      have he : (∫ y, f (x - y) ∂ν) - f x = ∫ y, F x y ∂ν := by
        simp [F, integral_sub hi' (integrable_const _)]
      rw [he]
      apply (eNorm_integral_le_lintegral_eNorm _).trans
      rw [← eLpNorm_one_eq_lintegral_eNorm (hFx x).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le hp
    · have hinf : eLpNorm (F x) p ν = ⊤ := by
        by_contra h
        exact hi ((show MemLp (F x) p ν from lt_top_iff_ne_top.mpr h).integrable hp)
      rw [hinf]; exact le_top
  have hL : Measurable (fun x : E d => (∫ y, f (x - y) ∂ν) - f x) := by
    apply Measurable.sub _ hf
    exact (show StronglyMeasurable (fun z : E d × E d => f (z.1 - z.2)) from
      (hf.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable)
        |>.integral_prod_right'.measurable
  apply (ENNReal.rpow_le_rpow_iff hr).mp
  rw [hpow _ _ hL]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ p.toReal ∂ν := lintegral_mono fun x =>
      (ENNReal.rpow_le_rpow (hpt x) hr.le).trans_eq (hpow _ _ (hFx x))
    _ = ∫⁻ y, ∫⁻ x, ‖F x y‖ₑ ^ p.toReal ∂volume ∂ν :=
      lintegral_lintegral_swap (hF.eNorm.pow_const _).aemeasurable
    _ ≤ ∫⁻ _ : E d, b ^ p.toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hb] with y hy
      rw [← hpow _ _ (hFy y)]
      exact ENNReal.rpow_le_rpow hy hr.le
    _ = _ := by simp

/-- Convolution with the inward kernels of a nonnegative, smooth, compactly supported
unit-mass profile converges in `Lᵖ` as the scale tends to zero from above, for `1 ≤ p < ∞`. -/
public lemma smooth_tendsto {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {g ψ : E d → ℝ} (hg : MemLp g p volume) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hn : ∀ w, 0 ≤ ψ w) (hm : ∫ w, ψ w = 1) {a : E d} {δ : ℝ}
    (hs : tsupport ψ ⊆ ball a δ) :
    Tendsto (fun t => eLpNorm ((g ⋆[lsmul ℝ ℝ] inward_kernel ψ t) - g) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  let f := hg.aestronglyMeasurable.mk g
  have hf : Measurable f := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[volume] f := hg.aestronglyMeasurable.ae_eq_mk
  have htr := translated_norm_tendsto hp hp' (hg.ae_eq he)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  have hnb := htr.eventually (gt_mem_nhds hb)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnb
  let R := ‖a‖ + |δ| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hr hR))] with t ht ht'
  have ht0 : 0 < t := ht
  let K := inward_kernel ψ t
  obtain ⟨hk, hkc, hkn, hkm⟩ := inward_kernel_properties hψ hc hn hm ht0
  let ν := volume.withDensity (fun y => ENNReal.ofReal (K y))
  have hKi : Integrable K := hk.continuous.integrable_of_hasCompactSupport hkc
  have hKm : Measurable (fun y => ENNReal.ofReal (K y)) := hk.continuous.measurable.ennreal_ofReal
  have : IsProbabilityMeasure ν := ⟨by
    change volume.withDensity _ univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hkn), hkm]; simp⟩
  have hconv (x : E d) : (f ⋆[lsmul ℝ ℝ] K) x = ∫ y, f (x - y) ∂ν := by
    calc
      _ = ∫ y, f (x - y) * K y := by
        rw [convolution_lsmul]
        simpa only [sub_sub_cancel, smul_eq_mul] using
          integral_sub_left_eq_self (fun y => f (x - y) * K y) volume x
      _ = _ := by
        symm
        apply (integral_withDensity_eq_integral_toReal_smul (μ := volume) hKm
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun y => f (x - y))).trans
        apply integral_congr_ae
        filter_upwards with y
        change (ENNReal.ofReal (K y)).toReal * f (x - y) = f (x - y) * K y
        rw [ENNReal.toReal_ofReal (hkn y), mul_comm]
  have hsmall : ∀ᵐ y ∂ν, eLpNorm (fun x => f (x - y) - f x) p volume ≤ b := by
    apply (ae_withDensity_iff hKm).mpr
    filter_upwards with y hy
    have hnon : ψ ((-t⁻¹) • y) ≠ 0 := by
      intro hz
      apply hy
      change ENNReal.ofReal ((t ^ d)⁻¹ * ψ ((-t⁻¹) • y)) = 0
      rw [hz, mul_zero, ENNReal.ofReal_zero]
    have hz := hs (subset_tsupport _ hnon)
    have hnorm : ‖(-t⁻¹) • y‖ < R := by
      calc _ ≤ dist ((-t⁻¹) • y) a + ‖a‖ := by
             simpa only [dist_zero_right] using dist_triangle ((-t⁻¹) • y) a 0
           _ < R := by dsimp [R]; linarith [mem_ball.mp hz, le_abs_self δ]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr ht0), ← div_eq_inv_mul,
      div_lt_iff₀ ht0] at hnorm
    have hy' : -y ∈ ball (0 : E d) r := by
      rw [mem_ball_zero_iff, norm_neg]; linarith [(lt_div_iff₀ hR).mp ht']
    have hshift : eLpNorm (fun z => f (-y + z) - f z) p volume < b := hball hy'
    simpa only [sub_eq_add_neg, add_comm (-y)] using hshift.le
  have hbd := average_translate_bound hp hp' hf ν b hsmall
  have heq : eLpNorm ((g ⋆[lsmul ℝ ℝ] K) - g) p volume =
      eLpNorm (fun x => (∫ y, f (x - y) ∂ν) - f x) p volume := by
    rw [MeasureTheory.convolution_congr (g := K) (lsmul ℝ ℝ) he EventuallyEq.rfl]
    apply eLpNorm_congr_ae
    filter_upwards [he] with x hx
    simp [Pi.sub_apply, hconv, hx]
  exact heq.le.trans hbd

/-- The positive scales `1 / (n + 2)` are at most one half and tend to zero from above. -/
public lemma scale_sequence :
    (∀ n : ℕ, ((n : ℝ) + 2)⁻¹ ∈ Ioc (0 : ℝ) (1 / 2)) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝[>] 0) := by
  constructor
  · intro n
    refine ⟨by positivity, ?_⟩
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      (C := (2 : ℝ)) tendsto_const_nhds)

end MathlibExt.Analysis.PDE.WeakMollification
