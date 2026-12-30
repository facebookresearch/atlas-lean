/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.WeakGradients
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A zero-flux identity on a smooth sublevel set

Test with smooth interior cutoffs that increase to one. The cutoff derivative is a nonnegative
weight times the negative gradient of the defining function. Near the boundary the normal
component of the given field is arbitrarily small compared with the squared norm of that
gradient. Testing the gradient itself controls the weighted boundary term without an estimate
on the volume of the transition region.
-/

open MeasureTheory Real Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n : ℕ} (M : EntropyModel n)

/-- The divergence of a coordinate field, computed using derivatives within the closure. -/
noncomputable def divField (f : Fin n → E n → ℝ) (x : E n) := ∑ i, M.dx (f i) i x

/-- The scalar product of the field with the gradient of the defining function. -/
noncomputable def normalField (f : Fin n → E n → ℝ) (x : E n) :=
  ∑ i, f i x * partialDeriv i M.ρ x

/-- A continuous function on the domain closure is integrable over the bounded domain by
`ContinuousOn.integrableOn_compact` applied on the closure. -/
lemma on_domain {f : E n → ℝ} (hf : ContinuousOn f (closure M.Ω)) : IntegrableOn f M.Ω :=
  (hf.integrableOn_compact M.domain.2.2.2.1.isCompact_closure).mono_set subset_closure

/-- The divergence of a `C¹` field is continuous on the closure. -/
lemma div_continuous {f : Fin n → E n → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω)) : ContinuousOn (M.divField f) (closure M.Ω) :=
  continuousOn_finsetSum _ fun i _ => M.dx_continuous (hf i) i

/-- The normal component of the gradient within the closure agrees with `normalDeriv`. -/
lemma normal_gradient (u : E n → ℝ) (x : E n) :
    M.normalField (M.dx u) x = normalDeriv M.Ω M.ρ u x := by
  let L := fderivWithin ℝ u (closure M.Ω) x
  let g := (InnerProductSpace.toDual ℝ (E n)).symm L
  have he (i : Fin n) : M.dx u i x = g i := by
    change L (EuclideanSpace.single i 1) = _
    rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
    simp [g]
  have hd (i : Fin n) : partialDeriv i M.ρ x = gradient M.ρ x i := by
    unfold partialDeriv
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  change (∑ i, M.dx u i x * partialDeriv i M.ρ x) = L (gradient M.ρ x)
  rw [← InnerProductSpace.toDual_symm_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [he, hd]; simp [g, mul_comm]

namespace Collar

private noncomputable def cut (r : ℝ) (x : E n) := smoothTransition (-r * M.ρ x - 1)

private noncomputable def weight (r : ℝ) (x : E n) := r * deriv smoothTransition (-r * M.ρ x - 1)

private noncomputable def normal (i : Fin n) := partialDeriv i M.ρ

private lemma smooth (i : Fin n) : ContDiff ℝ 1 (normal M i) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ M.ρ) := M.domain.1.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private lemma regular {x : E n} (hx : x ∈ frontier M.Ω) : 0 < M.normalField (normal M) x := by
  rw [M.open_domain.frontier_eq] at hx
  have hle : closure M.Ω ⊆ {x | M.ρ x ≤ 0} := by
    apply closure_minimal _ (isClosed_le M.domain.1.continuous continuous_const)
    rw [M.domain.2.1]
    exact fun x hx => le_of_lt hx
  have hz : M.ρ x = 0 := le_antisymm (hle hx.1) (not_lt.mp (by
    simpa only [M.domain.2.1, mem_ofPred_eq] using hx.2))
  have hd := M.domain.2.2.1 x hz
  have hw := (M.domain.1.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (M.domain.uniqueDiffOn_closure x hx.1)
  have he (i) : normal M i x = M.dx M.ρ i x := by rw [dx, hw]; rfl
  have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  rw [← hw, dx_norm_sq] at hn
  unfold normalField
  change 0 < ∑ i, normal M i x * normal M i x
  simp only [sq] at hn
  simp only [he]
  exact hn

private lemma test {r : ℝ} (hr : 0 < r) : IsTestFunctionOn M.Ω (cut M r) := by
  let g := fun x => -r * M.ρ x - 1
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul M.domain.1).sub contDiff_const
  have hs : tsupport (cut M r) ⊆ M.Ω := by
    have hsub : Function.support (cut M r) ⊆ {x | 0 ≤ g x} := by
      intro x hx
      exact le_of_not_gt fun h => hx (smoothTransition.zero_of_nonpos (show g x ≤ 0 from h.le))
    apply (closure_minimal hsub (isClosed_le continuous_const hg.continuous)).trans
    intro x hx
    change 0 ≤ -r * M.ρ x - 1 at hx
    rw [M.domain.2.1, mem_ofPred_eq]
    exact lt_of_not_ge fun h => by linarith only [hx, mul_nonneg hr.le h]
  exact ⟨smoothTransition.contDiff.comp hg,
    M.domain.2.2.2.1.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      (hs.trans subset_closure), hs⟩

private lemma derivative (r : ℝ) (i : Fin n) (x : E n) :
    partialDeriv i (cut M r) x = -(weight M r x * partialDeriv i M.ρ x) := by
  let g := fun y => -r * M.ρ y - 1
  have hg : HasFDerivAt g (-r • fderiv ℝ M.ρ x) x :=
    (((M.domain.1.differentiable (by simp) x).hasFDerivAt).const_mul (-r)).sub_const 1
  have hd := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (g x)).hasDerivAt.comp_hasFDerivAt x hg
  change fderiv ℝ (smoothTransition ∘ g) x (EuclideanSpace.single i 1) = _
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, partialDeriv, weight, g]
  ring

private lemma wt_continuous (r : ℝ) : Continuous (weight M r) := by
  have hd := (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact continuous_const.mul (hd.comp ((continuous_const.mul M.domain.1.continuous).sub
    continuous_const))

variable {M} {f : Fin n → E n → ℝ}

private lemma normal_continuous (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω)) :
    ContinuousOn (M.normalField f) (closure M.Ω) :=
  continuousOn_finsetSum _ fun i _ => (hf i).continuousOn.mul (smooth M i).continuous.continuousOn

private lemma test_identity (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω)) {r : ℝ} (hr : 0 < r) :
    (∫ x in M.Ω, cut M r x * M.divField f x) =
      ∫ x in M.Ω, weight M r x * M.normalField f x := by
  have ht := test M hr
  have hi (i) : IntegrableOn (fun x => cut M r x * M.dx (f i) i x) M.Ω :=
    M.on_domain (ht.1.continuous.continuousOn.mul (M.dx_continuous (hf i) i))
  have hj (i) : IntegrableOn (fun x => weight M r x * (f i x * partialDeriv i M.ρ x)) M.Ω :=
    M.on_domain ((wt_continuous M r).continuousOn.mul
      ((hf i).continuousOn.mul (smooth M i).continuous.continuousOn))
  unfold divField normalField
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i)]
  apply Finset.sum_congr rfl
  intro i _
  have he := M.smooth_partial (hf i) i _ ht
  have h₁ : (∫ x in M.Ω, cut M r x * M.dx (f i) i x) =
      (∫ x in M.Ω, M.dx (f i) i x * cut M r x) :=
    integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [h₁, ← neg_eq_iff_eq_neg.mpr he, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [derivative]; ring

private lemma interior_limit (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω)) :
    Tendsto (fun r => ∫ x in M.Ω, cut M r x * M.divField f x) atTop
      (𝓝 (∫ x in M.Ω, M.divField f x)) := by
  have hi := M.on_domain (M.div_continuous hf)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖M.divField f x‖)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (test M hr).1.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · exact Eventually.of_forall fun r => ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs, cut, abs_of_nonneg (smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)
  · exact hi.norm
  apply ae_restrict_of_forall_mem M.open_domain.measurableSet
  intro x hx
  have hx' : 0 < -M.ρ x := neg_pos.mpr (by rwa [M.domain.2.1, mem_ofPred_eq] at hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 / (-M.ρ x))] with r hr
  have he := (div_le_iff₀ hx').mp hr
  rw [cut, smoothTransition.one_of_one_le (by linarith only [he]), one_mul]

private lemma boundary_small (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω))
    (hz : ∀ x ∈ frontier M.Ω, M.normalField f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ x ∈ M.Ω, |weight M r x * M.normalField f x| ≤
      ε * (weight M r x * M.normalField (normal M) x) := by
  let K := {x | x ∈ closure M.Ω ∧ ε * M.normalField (normal M) x ≤ |M.normalField f x|}
  have hk : IsCompact K := M.domain.2.2.2.1.isCompact_closure.of_isClosed_subset
    (isClosed_closure.isClosed_le (continuousOn_const.mul
      (normal_continuous (fun i => (smooth M i).contDiffOn))) (normal_continuous hf).abs)
    (fun _ hx => hx.1)
  have hsub : K ⊆ M.Ω := by
    intro x hx
    by_contra he
    have hb : x ∈ frontier M.Ω := by rw [M.open_domain.frontier_eq]; exact ⟨hx.1, he⟩
    have h := hx.2
    rw [hz _ hb, abs_zero] at h
    exact (mul_pos hε (regular M hb)).not_ge h
  have hvanish : ∀ᶠ r in atTop, ∀ x ∈ K, weight M r x = 0 := by
    rcases K.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨y, hy, hmax⟩ := hk.exists_isMaxOn h M.domain.1.continuous.continuousOn
    have hy' := hsub hy
    rw [M.domain.2.1, mem_ofPred_eq] at hy'
    filter_upwards [eventually_gt_atTop (2 / (-M.ρ y)), eventually_gt_atTop (0 : ℝ)] with r hr hp
    intro x hx
    have he := (div_lt_iff₀ (neg_pos.mpr hy')).mp hr
    have hx' : 1 < -r * M.ρ x - 1 := by
      linarith only [he, mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hmax x hx) hp.le]
    have hh : smoothTransition =ᶠ[𝓝 (-r * M.ρ x - 1)] fun _ => 1 :=
      (eventually_gt_nhds hx').mono fun _ hz => smoothTransition.one_of_one_le hz.le
    rw [weight, hh.deriv_eq, deriv_const, mul_zero]
  filter_upwards [hvanish, eventually_gt_atTop (0 : ℝ)] with r hr hp
  intro x hx
  by_cases hk' : x ∈ K
  · simp [hr x hk']
  have hlt : |M.normalField f x| < ε * M.normalField (normal M) x :=
    lt_of_not_ge fun h => hk' ⟨subset_closure hx, h⟩
  have hw : 0 ≤ weight M r x := mul_nonneg hp.le smoothTransition.monotone.deriv_nonneg
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left hlt.le hw

private lemma estimate (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω))
    (hz : ∀ x ∈ frontier M.Ω, M.normalField f x = 0) {ε : ℝ} (hε : 0 < ε) :
    |∫ x in M.Ω, M.divField f x| ≤ ε * ∫ x in M.Ω, M.divField (normal M) x := by
  have hn := fun i => (smooth M i).contDiffOn (s := closure M.Ω)
  apply le_of_tendsto_of_tendsto (interior_limit hf).abs ((interior_limit hn).const_mul ε)
  filter_upwards [boundary_small hf hz hε, eventually_gt_atTop (0 : ℝ)] with r h hr
  rw [test_identity hf hr, test_identity hn hr, ← integral_const_mul]
  have hi (g : Fin n → E n → ℝ) (hg : ∀ i, ContDiffOn ℝ 1 (g i) (closure M.Ω)) :=
    M.on_domain ((wt_continuous M r).continuousOn.mul (normal_continuous hg))
  exact abs_integral_le_integral_abs.trans
    (setIntegral_mono_on (hi f hf).abs ((hi _ hn).const_mul ε) M.open_domain.measurableSet h)

end Collar

/-- On a smooth bounded sublevel set, a field of class `C¹` on the closure whose normal
component vanishes at each boundary point has zero integrated divergence. -/
theorem zero_flux {f : Fin n → E n → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (f i) (closure M.Ω))
    (hz : ∀ x ∈ frontier M.Ω, M.normalField f x = 0) :
    (∫ x in M.Ω, M.divField f x) = 0 := by
  have h : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => ε * ∫ x in M.Ω, M.divField (Collar.normal M) x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using h.mul_const (∫ x in M.Ω, M.divField (Collar.normal M) x)
  exact abs_nonpos_iff.mp (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono
    fun _ hε => Collar.estimate hf hz hε))

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
