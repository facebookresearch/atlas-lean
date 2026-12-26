/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Neumann
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The interaction operator for the nutrient equations

Use Young's inequality after cutting the kernel off outside the difference set. This
works for the first weak derivatives as well. The energy estimate needs the sharper
bound in terms of the row mass, obtained by symmetrizing the quadratic form.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Kernel

open MeasureTheory Set Topology Filter Neumann Metric
open scoped Convolution ContDiff RealInnerProductSpace Pointwise
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {Ω : Set (E 3)} {k l : E 3 → ℝ} {p : Params}

private def act (Ω : Set (E 3)) (k f : E 3 → ℝ) (x : E 3) := ∫ y in Ω, k (x - y) * f y

private theorem diffSet (hΩ : IsBoundedC2Domain Ω) :
    ∃ D : Set (E 3), IsCompact D ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, x - y ∈ D := by
  have hc := hΩ.2.1.isCompact_closure
  exact ⟨(fun z : E 3 × E 3 => z.1 - z.2) '' (closure Ω ×ˢ closure Ω),
    (hc.prod hc).image (continuous_fst.sub continuous_snd), fun x hx y hy =>
      ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, rfl⟩⟩

private theorem rows (hΩ : IsBoundedC2Domain Ω) (hk : LocallyIntegrable k)
    {f : E 3 → ℝ} (hf : IntegrableOn f Ω) :
    Integrable (fun z : E 3 × E 3 => k (z.1 - z.2) * f z.2)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  obtain ⟨D, hc, hd⟩ := diffSet hΩ
  have hi := (hk.integrableOn_isCompact hc).integrable_indicator hc.measurableSet
  have h := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (show Integrable f (volume.restrict Ω) from hf) hi
  have ho := (domain hΩ).1.measurableSet
  refine (h.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (ho.prod ho)] with z hz
  change f z.2 * D.indicator k (z.1 - z.2) = _
  rw [indicator_of_mem (hd z.1 hz.1 z.2 hz.2), mul_comm]

private theorem young (hΩ : IsBoundedC2Domain Ω) (hk : LocallyIntegrable k) :
    ∃ C : ℝ, ∀ f : E 3 → ℝ, ∀ hf : MemLp f 2 (volume.restrict Ω),
      ∃ h : MemLp (act Ω k f) 2 (volume.restrict Ω), ‖h.toLp _‖ ≤ C * ‖hf.toLp _‖ := by
  obtain ⟨D, hc, hd⟩ := diffSet hΩ
  have ho := (domain hΩ).1.measurableSet
  let K := D.indicator k
  have hi : MemLp K 1 volume := memLp_one_iff_integrable.2
    ((hk.integrableOn_isCompact hc).integrable_indicator hc.measurableSet)
  refine ⟨(eLpNorm K 1 volume).toReal, fun f hf => ?_⟩
  let F := Ω.indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict ho.nullMeasurableSet).2 hf
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let u := F ⋆[L, volume] K
  have he : u =ᵐ[volume.restrict Ω] act Ω k f := by
    filter_upwards [ae_restrict_mem ho] with x hx
    change (∫ y, Ω.indicator f y * K (x - y)) = ∫ y in Ω, k (x - y) * f y
    calc
      _ = ∫ y in Ω, f y * K (x - y) := by
        rw [← integral_indicator ho]
        simp only [indicator_mul_left]
      _ = _ := setIntegral_congr_fun ho fun y hy => by
        unfold K; rw [indicator_of_mem (hd x hx y hy), mul_comm]
  have hy := YoungConvolution.eLpNorm_convolution_le hF.aestronglyMeasurable
    hi.aestronglyMeasurable (p := 2) (q := 1) (r := 2) (by norm_num) le_rfl (by norm_num)
    (by norm_num)
  have hle : eLpNorm (act Ω k f) 2 (volume.restrict Ω) ≤
      eLpNorm f 2 (volume.restrict Ω) * eLpNorm K 1 volume := by
    rw [← eLpNorm_congr_ae he,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (f := f) ho.nullMeasurableSet]
    exact (eLpNorm_mono_measure u Measure.restrict_le_self).trans (by simpa only
      [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hy)
  have hfin := ENNReal.mul_lt_top hf.eLpNorm_lt_top hi.eLpNorm_lt_top
  have hm : MemLp (act Ω k f) 2 (volume.restrict Ω) := hle.trans_lt hfin
  refine ⟨hm, ?_⟩
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp,
    eLpNorm_congr_ae hf.coeFn_toLp, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin.ne hle

private theorem product (hΩ : IsBoundedC2Domain Ω) (hk : LocallyIntegrable k)
    {f g : E 3 → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    Integrable (fun z : E 3 × E 3 => k (z.1 - z.2) * f z.2 * g z.1)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  have h := rows hΩ hk (hf.integrable (by norm_num))
  obtain ⟨C, hc⟩ := young hΩ (k := fun x => |k x|) (fun x => (hk x).norm)
  obtain ⟨hi, -⟩ := hc _ hf.abs
  refine (integrable_prod_iff (h.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst)).2
    ⟨h.prod_right_ae.mono (fun x hx => hx.mul_const (g x)), ?_⟩
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, integral_mul_const]
  exact hi.integrable_mul hg.abs

private theorem operator (hΩ : IsBoundedC2Domain Ω) (hk : LocallyIntegrable k) :
    ∃ T : H Ω →L[ℝ] H Ω, ∀ f : H Ω, ⇑(T f) =ᵐ[volume.restrict Ω] act Ω k f := by
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  obtain ⟨C, h⟩ := young hΩ hk
  choose hm hn using fun u : H Ω => h u (Lp.memLp u)
  let A (u : H Ω) := (hm u).toLp (act Ω k u)
  have rep (u : H Ω) : ⇑(A u) =ᵐ[volume.restrict Ω] act Ω k u := (hm u).coeFn_toLp
  have hi (u : H Ω) := (rows hΩ hk ((Lp.memLp u).integrable (by norm_num))).prod_right_ae
  let T : H Ω →ₗ[ℝ] H Ω := {
    toFun := A
    map_add' := by
      intro u v
      apply Lp.ext
      refine (rep _).trans ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
      filter_upwards [rep u, rep v, hi u, hi v] with x hu hv hx hy
      rw [Pi.add_apply, hu, hv]
      unfold act
      rw [← integral_add hx hy]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v] with y he
      rw [he, Pi.add_apply, mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      refine (rep _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (A u)).symm)
      filter_upwards [rep u] with x hx
      rw [Pi.smul_apply, hx, smul_eq_mul]
      unfold act
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c u] with y he
      rw [he, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  refine ⟨T.mkContinuous C (fun u => ?_), rep⟩
  have hnu := hn u
  rw [Lp.toLp_coeFn] at hnu
  exact hnu

private theorem translated (i : Fin 3) (hd : IsWeakPartialDerivOn univ i k l)
    {φ : E 3 → ℝ} (ht : IsTestFunctionOn Ω φ) (y : E 3) :
    ∫ x in Ω, k (x - y) * partialDeriv i φ x = -∫ x in Ω, l (x - y) * φ x := by
  let ψ (z : E 3) := φ (z + y)
  have hψ : IsTestFunctionOn univ ψ :=
    ⟨ht.1.comp (contDiff_id.add contDiff_const), ht.2.1.comp_homeomorph (Homeomorph.addRight y),
      subset_univ _⟩
  have eq (z : E 3) : partialDeriv i ψ z = partialDeriv i φ (z + y) := by
    have e := (ht.1.differentiable (by simp) (z + y)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).add_const y)
    change fderiv ℝ (φ ∘ fun u => id u + y) z _ = _
    rw [e.fderiv]; rfl
  have h := hd ψ hψ
  simp only [Measure.restrict_univ, eq] at h
  have hz (x) (hx : x ∉ Ω) : φ =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.1 (mt (@ht.2.2 x) hx)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [partialDeriv, (hz x hx).fderiv_eq]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [(hz x hx).eq_of_nhds]),
    ← integral_add_right_eq_self (fun x => k (x - y) * partialDeriv i φ x) y,
    ← integral_add_right_eq_self (fun x => l (x - y) * φ x) y]
  simpa only [add_sub_cancel_right, ψ] using h

private theorem derivative (hΩ : IsBoundedC2Domain Ω) (hk : LocallyIntegrable k)
    (hl : LocallyIntegrable l) (i : Fin 3) (hd : IsWeakPartialDerivOn univ i k l) (f : H Ω) :
    IsWeakPartialDerivOn Ω i (act Ω k f) (act Ω l f) := by
  intro φ ht
  have swap {a b : E 3 → ℝ} (ha : LocallyIntegrable a) (hb : MemLp b 2 (volume.restrict Ω)) :
      (∫ x in Ω, act Ω a f x * b x) = ∫ y in Ω, (∫ x in Ω, a (x - y) * b x) * f y := by
    have hi := product hΩ ha (Lp.memLp f) hb
    calc
      _ = ∫ x in Ω, ∫ y in Ω, a (x - y) * f y * b x := by
        simp only [act, integral_mul_const]
      _ = ∫ y in Ω, ∫ x in Ω, a (x - y) * f y * b x := integral_integral_swap hi
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x => mul_right_comm _ _ _)
  rw [swap hk (partial_l2 ht i), swap hl (test_l2 ht)]
  simp_rw [translated i hd ht, neg_mul, integral_neg]

private theorem h1_operator (hΩ : IsBoundedC2Domain Ω) (hk : LocallyIntegrable k)
    (Dk : Fin 3 → E 3 → ℝ) (hd : ∀ i, LocallyIntegrable (Dk i) ∧
      IsWeakPartialDerivOn univ i k (Dk i)) :
    ∃ T : H Ω →L[ℝ] V Ω, ∀ f : H Ω, ⇑(value Ω (T f)) =ᵐ[volume.restrict Ω] act Ω k f ∧
      ∀ i, ⇑(grad Ω i (T f)) =ᵐ[volume.restrict Ω] act Ω (Dk i) f := by
  obtain ⟨A, ha⟩ := operator hΩ hk
  choose B hb using fun i => operator hΩ (hd i).1
  let U : H Ω →L[ℝ] Slots Ω :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin 3) => H Ω)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => Option.elim i A B)
  have hm (f : H Ω) : U f ∈ V Ω := by
    refine (mem_iff (w := U f) (ha f) (fun i => hb i f)).2 ⟨(Lp.memLp _).ae_eq (ha f), ?_⟩
    exact fun i => ⟨(Lp.memLp _).ae_eq (hb i f), derivative hΩ hk (hd i).1 i (hd i).2 f⟩
  exact ⟨U.codRestrict (V Ω).toSubmodule hm, fun f => ⟨ha f, fun i => hb i f⟩⟩

/-- Under the kernel hypotheses on a bounded connected regular `C²` domain, the kernel mass at
each point lies above the mass infimum. Its absolute value is bounded by the absolute row
integral, which is bounded by the nonnegative row supremum. -/
theorem mass (hΩ : IsBoundedC2Domain p.Ω) (hk : p.KernelHypotheses) :
    0 ≤ p.kernelAbsSup ∧ ∀ x ∈ p.Ω, p.kernelMassInf ≤ p.kernelMass x ∧
      |p.kernelMass x| ≤ ∫ y in p.Ω, |p.J (x - y)| ∧
      (∫ y in p.Ω, |p.J (x - y)|) ≤ p.kernelAbsSup := by
  obtain ⟨M, hm⟩ := hk.absMass_bdd
  have hb : BddAbove ((fun x => ∫ y in p.Ω, |p.J (x - y)|) '' p.Ω) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hm x hx).2
  have low : BddBelow (p.kernelMass '' p.Ω) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_le.1 (show |p.kernelMass x| ≤ M from
      abs_integral_le_integral_abs.trans (hm x hx).2)).1
  obtain ⟨x, hx⟩ := hΩ.1.nonempty
  exact ⟨(integral_nonneg (fun y => abs_nonneg (p.J (x - y)))).trans
    (le_csSup hb ⟨x, hx, rfl⟩), fun z hz => ⟨csInf_le low ⟨z, hz, rfl⟩,
      abs_integral_le_integral_abs, le_csSup hb ⟨z, hz, rfl⟩⟩⟩

private theorem row_square (hΩ : IsBoundedC2Domain p.Ω) (hk : p.KernelHypotheses) (u : H p.Ω) :
    ∫ z : E 3 × E 3, |p.J (z.1 - z.2)| * (u z.2) ^ 2
      ∂(volume.restrict p.Ω).prod (volume.restrict p.Ω) ≤ p.kernelAbsSup * ‖u‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have h := rows hΩ (k := fun z => |p.J z|) (fun z => (hk.locallyIntegrable z).norm) hi
  rw [integral_prod_symm _ h, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_const_mul]
  refine integral_mono_ae h.integral_prod_right ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul _) ?_
  filter_upwards [ae_restrict_mem (domain hΩ).1.measurableSet] with y hy
  have he (x) : p.J (x - y) = p.J (y - x) := by simpa using hk.symm (y - x)
  simp only [he, integral_mul_const, Real.inner_apply]
  rw [← sq]
  exact mul_le_mul_of_nonneg_right ((mass hΩ hk).2 y hy).2.2 (sq_nonneg _)

private theorem symmetry (hΩ : IsBoundedC2Domain p.Ω) (hk : p.KernelHypotheses)
    (T : H p.Ω →L[ℝ] V p.Ω) (ht : ∀ f : H p.Ω, ⇑(value p.Ω (T f)) =ᵐ[volume.restrict p.Ω]
      p.kernelConv f) :
    (∀ u v, ⟪u, value p.Ω (T v)⟫ = ⟪v, value p.Ω (T u)⟫) ∧
    ∀ u, |⟪u, value p.Ω (T u)⟫| ≤ p.kernelAbsSup * ‖u‖ ^ 2 := by
  let μ := volume.restrict p.Ω
  let F (u v : H p.Ω) (z : E 3 × E 3) := p.J (z.1 - z.2) * v z.2 * u z.1
  have rep (u v : H p.Ω) : ⟪u, value p.Ω (T v)⟫ = ∫ z, F u v z ∂μ.prod μ := by
    rw [real_inner_comm, pairing (ht v) (b := u) (v := ⇑u) EventuallyEq.rfl,
      integral_prod _ (product hΩ hk.locallyIntegrable (Lp.memLp v) (Lp.memLp u))]
    simp only [Params.kernelConv, integral_mul_const]
  have even (x y) : p.J (x - y) = p.J (y - x) := by simpa using hk.symm (y - x)
  constructor
  · intro u v
    rw [rep, rep, ← integral_prod_swap (F v u)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change p.J (z.1 - z.2) * v z.2 * u z.1 = p.J (z.2 - z.1) * u z.1 * v z.2
    rw [even z.1 z.2, mul_right_comm]
  intro u
  let A (z : E 3 × E 3) := |p.J (z.1 - z.2)| * u z.2 ^ 2
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have ha : Integrable A (μ.prod μ) :=
    rows hΩ (k := fun z => |p.J z|) (fun z => (hk.locallyIntegrable z).norm) hi
  rw [rep]
  refine abs_integral_le_integral_abs.trans ?_
  have hle : (∫ z, |F u u z| ∂μ.prod μ) ≤ ∫ z, (A z + A z.swap) / 2 ∂μ.prod μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((ha.add ha.swap).div_const _) (ae_of_all _ fun z => ?_)
    change |p.J (z.1 - z.2) * u z.2 * u z.1| ≤
      (|p.J (z.1 - z.2)| * u z.2 ^ 2 + |p.J (z.2 - z.1)| * u z.1 ^ 2) / 2
    rw [even z.2 z.1, abs_mul, abs_mul, mul_assoc, ← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith only [sq_nonneg (|u z.2| - |u z.1|), sq_abs (u z.2), sq_abs (u z.1)]
  have has : Integrable (fun z => A z.swap) (μ.prod μ) := ha.swap
  rw [integral_div, integral_add ha has, integral_prod_swap, add_self_div_two] at hle
  exact hle.trans (row_square hΩ hk u)

set_option maxHeartbeats 550000 in
-- Identifying the three differentiated convolutions in the graph exceeds the default budget.
/-- Under the kernel hypotheses on a bounded connected regular `C²` domain, convolution defines
a continuous linear map from spatial `L²` into the weak-gradient graph. Its value agrees almost
everywhere with convolution of any representative. It is symmetric in `L²`, with quadratic form
bounded in absolute value by the absolute row supremum times the squared `L²` norm. The kernel
mass belongs to the graph with essentially bounded weak derivatives. -/
theorem interaction (hΩ : IsBoundedC2Domain p.Ω) (hk : p.KernelHypotheses) :
    ∃ T : H p.Ω →L[ℝ] V p.Ω,
      (∀ (u : H p.Ω) (f : E 3 → ℝ), ⇑u =ᵐ[volume.restrict p.Ω] f →
        ⇑(value p.Ω (T u)) =ᵐ[volume.restrict p.Ω] p.kernelConv f) ∧
      (∀ u v, ⟪u, value p.Ω (T v)⟫ = ⟪v, value p.Ω (T u)⟫) ∧
      (∀ u, |⟪u, value p.Ω (T u)⟫| ≤ p.kernelAbsSup * ‖u‖ ^ 2) ∧
      ∃ a : V p.Ω, ⇑(value p.Ω a) =ᵐ[volume.restrict p.Ω] p.kernelMass ∧
        ∀ i, MemLp (⇑(grad p.Ω i a)) ⊤ (volume.restrict p.Ω) := by
  obtain ⟨D, hd⟩ := hk.weakGradient
  have hD (i : Fin 3) : LocallyIntegrable (D i) ∧ IsWeakPartialDerivOn univ i p.J (D i) :=
    ⟨(hd i).1, (hd i).2.1⟩
  obtain ⟨T, ht⟩ := h1_operator (Ω := p.Ω) (k := p.J) hΩ hk.locallyIntegrable D hD
  have hr (u : H p.Ω) (f : E 3 → ℝ) (hf : ⇑u =ᵐ[volume.restrict p.Ω] f) :
      ⇑(value p.Ω (T u)) =ᵐ[volume.restrict p.Ω] p.kernelConv f := by
    refine (ht u).1.trans ?_
    filter_upwards with x
    unfold act Params.kernelConv
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    rw [hy]
  obtain ⟨hs, hb⟩ := symmetry hΩ hk T (fun f => (ht f).1)
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain hΩ).2.1
  have hc : MemLp (fun _ : E 3 => (1 : ℝ)) 2 (volume.restrict p.Ω) := memLp_const _
  let u := hc.toLp _
  refine ⟨T, hr, hs, hb, T u, ?_, ?_⟩
  · refine (hr u _ hc.coeFn_toLp).trans (ae_of_all _ fun x => ?_)
    simp [Params.kernelConv, Params.kernelMass]
  · intro i
    obtain ⟨b, h⟩ := (hd i).2.2
    apply memLp_top_of_bound (Lp.aestronglyMeasurable (grad p.Ω i (T u))) b
    filter_upwards [(ht u).2 i, ae_restrict_mem (domain hΩ).1.measurableSet] with x hx hxΩ
    have he : act p.Ω (D i) u x = ∫ y in p.Ω, D i (x - y) := by
      apply integral_congr_ae
      filter_upwards [hc.coeFn_toLp] with y hy
      change D i (x - y) * hc.toLp _ y = _
      rw [hy, mul_one]
    rw [hx, he, Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans (h x hxΩ).2

/-! ## The pair energy -/

/-- The two-component state space over the spatial domain. -/
abbrev X (Ω : Set (E 3)) := Split.State (volume.restrict Ω)

/-- Coordinate `i` as a continuous linear map on two-component states. -/
def coord (Ω : Set (E 3)) (i : Fin 2) : X Ω →L[ℝ] H Ω :=
  (EuclideanSpace.proj i).compLpL _ _

/-- The coordinate projection agrees almost everywhere with pointwise evaluation. -/
theorem coord_ae (i : Fin 2) (z : X Ω) :
    ⇑(coord Ω i z) =ᵐ[volume.restrict Ω] fun x => z x i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL z
  exact h

/-- Assemble a state from the two scalar classes in order. -/
def pair (u v : H Ω) : X Ω :=
  (axis 0).compLpL 2 _ u + (axis 1).compLpL 2 _ v

/-- The state assembled from scalar classes has the given coordinates almost everywhere. -/
theorem pair_ae (u v : H Ω) : ∀ᵐ x ∂volume.restrict Ω,
    pair u v x 0 = u x ∧ pair u v x 1 = v x := by
  unfold pair
  filter_upwards [Lp.coeFn_add ((axis 0).compLpL 2 _ u) ((axis 1).compLpL 2 _ v),
    (axis 0).coeFn_compLpL u, (axis 1).coeFn_compLpL v] with x hx ha hb
  rw [hx, Pi.add_apply, ha, hb]
  simp [axis, EuclideanSpace.single]

/-- The inner product of states is the sum of the component pairings. -/
theorem inner_pair (u v : X Ω) : ⟪u, v⟫ =
    ⟪coord Ω 0 u, coord Ω 0 v⟫ + ⟪coord Ω 1 u, coord Ω 1 v⟫ := by
  have hi (i : Fin 2) := L2.integrable_inner (𝕜 := ℝ) (coord Ω i u) (coord Ω i v)
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add (hi 0) (hi 1)]
  apply integral_congr_ae
  filter_upwards [coord_ae 0 u, coord_ae 1 u, coord_ae 0 v, coord_ae 1 v] with x h₁ h₂ h₃ h₄
  rw [PiLp.inner_apply, Fin.sum_univ_two, h₁, h₂, h₃, h₄]

/-- The norm squared of a state is the sum of the squared coordinate norms. -/
theorem norm_pair (u : X Ω) : ‖u‖ ^ 2 = ‖coord Ω 0 u‖ ^ 2 + ‖coord Ω 1 u‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_pair u u

/-- The common spatial and constitutive data of the two estimates. No assumption about
mobilities, proliferation, or growth of the potential is included. -/
structure Model (p : Params) where
  /-- Bounded connected regular domain. -/
  dom : IsBoundedC2Domain p.Ω
  /-- Positivity of the local energy factor. -/
  posA : 0 < p.A
  /-- Positivity of the interaction factor. -/
  posB : 0 < p.B
  /-- The original kernel hypotheses. -/
  ker : p.KernelHypotheses
  /-- Uniform convexity including the kernel mass. -/
  cvx : p.ConvexityHypothesis
  /-- The uniformly supported local density. -/
  D : Split.Density
  /-- Identification at the spatial coefficient, simultaneously for every pair. -/
  local_eq : ∀ᵐ x ∂volume.restrict p.Ω, ∀ z : Split.Pair,
    D.F (p.B * p.kernelMass x) z = Split.density p (p.B * p.kernelMass x) z ∧
    D.g (p.B * p.kernelMass x) z = Split.potentials p (p.B * p.kernelMass x) z
  /-- The scalar convolution into the weak-gradient graph. -/
  T : H p.Ω →L[ℝ] V p.Ω
  /-- Identification on representatives. -/
  conv : ∀ (u : H p.Ω) (f : E 3 → ℝ), ⇑u =ᵐ[volume.restrict p.Ω] f →
    ⇑(value p.Ω (T u)) =ᵐ[volume.restrict p.Ω] p.kernelConv f
  /-- Symmetry of the scalar interaction. -/
  sym : ∀ u v, ⟪u, value p.Ω (T v)⟫ = ⟪v, value p.Ω (T u)⟫
  /-- Quadratic bound by the absolute row supremum. -/
  quad : ∀ u, |⟪u, value p.Ω (T u)⟫| ≤ p.kernelAbsSup * ‖u‖ ^ 2
  /-- The graph element for the kernel mass. -/
  a : V p.Ω
  /-- The value of the mass representative. -/
  mass_eq : ⇑(value p.Ω a) =ᵐ[volume.restrict p.Ω] p.kernelMass
  /-- Essential bounds on the three mass derivatives. -/
  mass_deriv : ∀ i, MemLp (⇑(grad p.Ω i a)) ⊤ (volume.restrict p.Ω)

/-- A bounded connected regular domain, positive energy factors, kernel hypotheses and
convexity suffice to construct the common data. -/
theorem exists_model (hΩ : IsBoundedC2Domain p.Ω) (ha : 0 < p.A) (hb : 0 < p.B)
    (hk : p.KernelHypotheses) (hc : p.ConvexityHypothesis) : Nonempty (Model p) := by
  obtain ⟨T, ht, hs, hq, a, h, hd⟩ := interaction hΩ hk
  obtain ⟨D, he⟩ := Split.model p hc (domain hΩ).2.2
  exact ⟨⟨hΩ, ha, hb, hk, hc, D, he, T, ht, hs, hq, a, h, hd⟩⟩

/-- The spatial coefficient in the local density. -/
def coeff (p : Params) (x : E 3) := p.B * p.kernelMass x

namespace Model

variable (m : Model p)

/-- Interaction on the pair space: scaled convolution in the first slot, zero in the second. -/
def L : X p.Ω →L[ℝ] X p.Ω :=
  p.B • (((axis 0).compLpL 2 (volume.restrict p.Ω)).comp
    ((value p.Ω).comp (m.T.comp (coord p.Ω 0))))

/-- Almost everywhere evaluation of both slots of the interaction on a state with first
coordinate represented by `f`. -/
theorem L_ae (z : X p.Ω) {f : E 3 → ℝ} (hf : ⇑(coord p.Ω 0 z) =ᵐ[volume.restrict p.Ω] f) :
    ∀ᵐ x ∂volume.restrict p.Ω, m.L z x 0 = p.B * p.kernelConv f x ∧ m.L z x 1 = 0 := by
  let u := value p.Ω (m.T (coord p.Ω 0 z))
  change ∀ᵐ x ∂volume.restrict p.Ω, (p.B • (axis 0).compLpL 2 _ u) x 0 = _ ∧
    (p.B • (axis 0).compLpL 2 _ u) x 1 = _
  filter_upwards [Lp.coeFn_smul p.B ((axis 0).compLpL 2 _ u), (axis 0).coeFn_compLpL u,
    m.conv _ _ hf] with x hx hy hz
  rw [hx, Pi.smul_apply, hy, show u x = _ from hz]
  simp [axis, EuclideanSpace.single]

/-- Pairing against the interaction uses only the first coordinates. -/
theorem L_inner (z w : X p.Ω) :
    ⟪z, m.L w⟫ = p.B * ⟪coord p.Ω 0 z, value p.Ω (m.T (coord p.Ω 0 w))⟫ := by
  have h₀ : coord p.Ω 0 (m.L w) = p.B • value p.Ω (m.T (coord p.Ω 0 w)) := by
    apply Lp.ext
    filter_upwards [coord_ae 0 (m.L w), m.L_ae w (coord_ae 0 w), m.conv _ _ (coord_ae 0 w),
      Lp.coeFn_smul p.B (value p.Ω (m.T (coord p.Ω 0 w)))] with x h0 h1 h2 h3
    rw [h0, h1.1, h3, Pi.smul_apply, h2, smul_eq_mul]
  have h₁ : coord p.Ω 1 (m.L w) = 0 := by
    apply Lp.ext
    filter_upwards [coord_ae 1 (m.L w), m.L_ae w (coord_ae 0 w),
      Lp.coeFn_zero ℝ 2 (volume.restrict p.Ω)] with x h0 h1 h2
    rw [h0, h1.2, h2]; rfl
  refine (inner_pair z (m.L w)).trans ?_
  refine (congrArg₂ (fun a b : H p.Ω => ⟪coord p.Ω 0 z, a⟫ + ⟪coord p.Ω 1 z, b⟫) h₀ h₁).trans ?_
  rw [inner_zero_right, add_zero, real_inner_smul_right]

/-- The pair interaction is symmetric in the state inner product. -/
theorem L_sym (z w : X p.Ω) : ⟪z, m.L w⟫ = ⟪w, m.L z⟫ := by
  rw [m.L_inner, m.L_inner, m.sym]

/-- Integrability of the local density in the state space. -/
def Finite (z : X p.Ω) := IntegrableOn (fun x => m.D.F (coeff p x) (z x)) p.Ω

/-- Local energy less half the interaction pairing. -/
def energy (z : X p.Ω) := Split.energy m.D m.L (coeff p) z

include m in
/-- For the common model data, the kernel mass is essentially bounded on the domain. -/
theorem mass_top : MemLp p.kernelMass ⊤ (volume.restrict p.Ω) := by
  have he := (Lp.aestronglyMeasurable _).congr m.mass_eq
  apply memLp_top_of_bound he p.kernelAbsSup
  filter_upwards [ae_restrict_mem (domain m.dom).1.measurableSet] with x hx
  have h := (mass m.dom m.ker).2 x hx
  exact h.2.1.trans h.2.2

include m in
/-- For the common model data, the local coefficient is almost everywhere strongly measurable. -/
theorem coeff_meas : AEStronglyMeasurable (coeff p) (volume.restrict p.Ω) :=
  (m.mass_top.const_mul p.B).aestronglyMeasurable

/-- For scalar representatives of a state, the local density is integrable exactly when
the potential of the first representative is integrable. In that case the pair energy
coincides with the model's free energy. -/
theorem energy_eq (z : X p.Ω) {f g : E 3 → ℝ}
    (hf : ⇑(coord p.Ω 0 z) =ᵐ[volume.restrict p.Ω] f)
    (hg : ⇑(coord p.Ω 1 z) =ᵐ[volume.restrict p.Ω] g) :
    (m.Finite z ↔ IntegrableOn (fun x => p.Ψ (f x)) p.Ω) ∧
    (m.Finite z → m.energy z = p.freeEnergy f g) := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  have h₀ := (coord_ae 0 z).symm.trans hf
  have h₁ := (coord_ae 1 z).symm.trans hg
  have h := (Lp.memLp _).ae_eq hf
  have k := (Lp.memLp _).ae_eq hg
  let R (x : E 3) := p.B * p.kernelMass x / 2 * f x ^ 2 + g x ^ 2 / 2 +
    p.χ * g x * (1 - f x)
  have hr : IntegrableOn R p.Ω := by
    have b : MemLp (fun x => p.B * p.kernelMass x * f x) 2 (volume.restrict p.Ω) :=
      (m.mass_top.const_mul p.B).mul h
    have hj := (b.integrable_mul h).div_const 2
    have hl := (k.const_mul p.χ).integrable_mul ((memLp_const (1 : ℝ)).sub h)
    refine ((hj.add (k.integrable_sq.div_const 2)).add hl).congr ?_
    filter_upwards with x
    simp only [R, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  constructor
  · have he : (fun x => m.D.F (coeff p x) (z x)) =ᵐ[volume.restrict p.Ω]
        fun x => p.A * p.Ψ (f x) + R x := by
      filter_upwards [m.local_eq, h₀, h₁] with x hx h0 h1
      rw [coeff, (hx _).1, Split.density, h0, h1]
      unfold R; ring
    exact (integrable_congr he).trans ((integrable_add_iff_integrable_left' hr).trans
      (integrable_const_mul_iff (isUnit_iff_ne_zero.2 m.posA.ne') _))
  · intro hz
    have hi := L2.integrable_inner (𝕜 := ℝ) z (m.L z)
    unfold energy Split.energy Split.localEnergy Params.freeEnergy
    rw [L2.inner_def, ← integral_div, ← integral_sub hz (hi.div_const 2)]
    refine integral_congr_ae ?_
    filter_upwards [m.local_eq, h₀, h₁, m.L_ae z hf] with x hx h0 h1 he
    rw [coeff, (hx _).1, Split.density, PiLp.inner_apply, Fin.sum_univ_two,
      Real.inner_apply, Real.inner_apply, h0, h1, he.1, he.2]
    ring

private theorem margin {b c χ : ℝ} (h : χ ^ 2 < 2 * c + b) :
    ∃ δ > (0 : ℝ), ∃ d : ℝ, ∀ x y : ℝ,
      δ * (x ^ 2 + y ^ 2) - d ≤ c * x ^ 2 + b / 2 * x ^ 2 + y ^ 2 / 2 + χ * y * (1 - x) := by
  let δ := min (1 / 8 : ℝ) ((2 * c + b - χ ^ 2) / (4 * (1 + 2 * χ ^ 2)))
  have hd : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr h) (by positivity))
  have hδ : δ * (4 * (1 + 2 * χ ^ 2)) ≤ 2 * c + b - χ ^ 2 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h' : 0 ≤ 1 - 8 * δ := by linarith only [show δ ≤ 1 / 8 from min_le_left _ _]
  refine ⟨δ, hd, χ ^ 2 / (4 * δ), fun x y => ?_⟩
  have hs : 0 ≤ δ * y ^ 2 + χ * y + χ ^ 2 / (4 * δ) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * δ by positivity)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    linarith only [sq_nonneg (2 * δ * y + χ)]
  linarith only [hs, mul_le_mul_of_nonneg_right hδ (sq_nonneg x),
    mul_nonneg h' (sq_nonneg (y - χ * x)), mul_nonneg hd.le (sq_nonneg (y - 2 * χ * x)),
    mul_nonneg hd.le (sq_nonneg x)]

/-- For parameters satisfying the existence assumptions, the energy controls the squared
state norm, up to an additive constant, on states of finite local energy. -/
theorem coercive {q : ℝ} (hq : p.ExistenceHypotheses q) :
    ∃ δ > (0 : ℝ), ∃ d : ℝ, ∀ z : X p.Ω, m.Finite z → δ * ‖z‖ ^ 2 - d ≤ m.energy z := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨c₁, c₂, hc, h⟩ := hq.quadratic_lower
  have hp := m.posA
  rw [div_lt_iff₀ (by positivity)] at hc
  obtain ⟨δ, hd, d, he⟩ := margin (χ := p.χ) (c := p.A * c₂)
    (b := p.B * (p.kernelMassInf - p.kernelAbsSup)) (by linarith)
  let K := p.B * p.kernelAbsSup / 2
  let b := d + p.A * c₁
  refine ⟨δ, hd, ∫ _ : E 3 in p.Ω, b, fun z hz => ?_⟩
  let u := coord p.Ω 0 z
  have hu := L2.integrable_inner (𝕜 := ℝ) u u
  have hz' := L2.integrable_inner (𝕜 := ℝ) z z
  have hle : δ * ‖z‖ ^ 2 - (∫ _ : E 3 in p.Ω, b) + K * ‖u‖ ^ 2 ≤
      Split.localEnergy m.D (coeff p) z := by
    unfold Split.localEnergy
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hz'.const_mul δ) (integrable_const b),
      ← integral_add ((hz'.const_mul δ).sub' (integrable_const b)) (hu.const_mul K)]
    apply integral_mono_ae _ hz
    · filter_upwards [m.local_eq, coord_ae 0 z, ae_restrict_mem (domain m.dom).1.measurableSet]
        with x hx hr hxΩ
      rw [coeff, (hx _).1, Split.density, Real.inner_apply, show u x = _ from hr,
        PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
      have hmass := (mass m.dom m.ker).2 x hxΩ |>.1
      have hq' := mul_le_mul_of_nonneg_left (h (z x 0)) hp.le
      have ha' := mul_le_mul_of_nonneg_left hmass (mul_nonneg m.posB.le (sq_nonneg (z x 0)))
      unfold b K
      linarith only [he (z x 0) (z x 1), hq', ha']
    · exact ((hz'.const_mul δ).sub' (integrable_const b)).add (hu.const_mul K)
  have hquad := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (m.quad u)) m.posB.le
  unfold energy Split.energy
  rw [m.L_inner]
  unfold K at hle
  change p.B * ⟪coord p.Ω 0 z, value p.Ω (m.T (coord p.Ω 0 z))⟫ ≤ _ at hquad
  linarith only [hquad, hle]

/-! ## Initial states -/

private theorem smooth_ae (hΩ : IsBoundedC2Domain Ω) (u : H Ω) :
    ∃ f : ℕ → E 3 → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
  have hd : DenseRange (value Ω) := by
    let K := LinearMap.range (value Ω).toLinearMap
    have he : K.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff]
      refine eq_bot_iff.2 fun f hf => ?_
      refine (Submodule.mem_bot ℝ).2 (separate (domain hΩ).1 f fun φ h => ?_)
      exact (K.mem_orthogonal' f).1 hf _ ⟨smooth hΩ.2.1 ⟨φ, h.1⟩, rfl⟩
    intro x
    change x ∈ K.topologicalClosure
    rw [he]; exact Submodule.mem_top
  have hs := hd.comp (Neumann.dense hΩ) (value Ω).continuous
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (hs u)
  choose g hg using hw
  obtain ⟨p, hp, h⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' w u).1 hlim)).exists_seq_tendsto_ae
  have he (n) : ⇑(w (p n)) =ᵐ[volume.restrict Ω] (g (p n)).val := by
    rw [← hg]
    exact (smooth_weak hΩ.2.1 (g (p n)).2).1.coeFn_toLp
  refine ⟨fun n => (g (p n)).val, fun n => (g (p n)).2, ?_⟩
  filter_upwards [h, ae_all_iff.2 he] with x hx hx'
  exact hx.congr hx'

private def dataSet : Set (X p.Ω × ℝ) :=
  {a | ∃ v : Fields p.Ω, m.Finite (inclusion p.Ω v) ∧
    a = (inclusion p.Ω v, m.energy (inclusion p.Ω v))}

private theorem pass {z : X p.Ω} {w : ℕ → X p.Ω} {b : E 3 → ℝ} (hb : IntegrableOn b p.Ω)
    (hd : ∀ n, ∀ᵐ x ∂volume.restrict p.Ω, ‖w n x - z x‖ ^ 2 ≤ b x ∧
      |m.D.F (coeff p x) (w n x)| ≤ b x)
    (hl : ∀ᵐ x ∂volume.restrict p.Ω, Tendsto (fun n => w n x) atTop (𝓝 (z x))) :
    (∀ n, m.Finite (w n)) ∧
      Tendsto (fun n => (w n, m.energy (w n))) atTop (𝓝 (z, m.energy z)) := by
  let F (v : X p.Ω) (x : E 3) := m.D.F (coeff p x) (v x)
  have hm (v : X p.Ω) : AEStronglyMeasurable (F v) (volume.restrict p.Ω) :=
    m.D.value.comp_aestronglyMeasurable (m.coeff_meas.prodMk (Lp.aestronglyMeasurable v))
  have hB (n) : ∀ᵐ x ∂volume.restrict p.Ω, ‖F (w n) x‖ ≤ b x := (hd n).mono fun _ h => h.2
  have ht : Tendsto (fun n => ∫ x in p.Ω, F (w n) x) atTop (𝓝 (∫ x in p.Ω, F z x)) := by
    refine tendsto_integral_of_dominated_convergence b (fun n => hm (w n)) hb hB ?_
    filter_upwards [hl] with x hx
    exact (m.D.value.tendsto (coeff p x, z x)).comp (tendsto_const_nhds.prodMk_nhds hx)
  have hw : Tendsto w atTop (𝓝 z) := by
    let G (n : ℕ) (x : E 3) := ‖w n x - z x‖ ^ 2
    have hg : Tendsto (fun n => ∫ x in p.Ω, G n x) atTop (𝓝 (∫ _ : E 3 in p.Ω, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence b (fun n => ?_) hb (fun n => ?_) ?_
      · exact (((Lp.stronglyMeasurable (w n)).measurable.sub
          (Lp.stronglyMeasurable z).measurable).norm.pow_const 2).aestronglyMeasurable
      · filter_upwards [hd n] with x hx
        rw [Real.norm_of_nonneg (show 0 ≤ G n x from sq_nonneg _)]
        exact hx.1
      · filter_upwards [hl] with x hx
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
          (hx.sub (tendsto_const_nhds (x := z x))).norm.pow 2
    have eq (n) : (∫ x in p.Ω, G n x) = ‖w n - z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (w n) z] with x hx
      rw [real_inner_self_eq_norm_sq, hx]; rfl
    simp only [eq, integral_zero] at hg
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hg.sqrt
  refine ⟨fun n => hb.mono' (hm (w n)) (hB n), hw.prodMk_nhds ?_⟩
  exact ht.sub ((hw.inner (𝕜 := ℝ) ((m.L.continuous.tendsto z).comp hw)).div_const 2)

private theorem bounded_data (z : X p.Ω) {R : ℝ} (hr : 0 < R)
    (hz : ∀ᵐ x ∂volume.restrict p.Ω, ‖z x‖ ≤ R) :
    (z, m.energy z) ∈ closure m.dataSet := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  choose f hf ht using fun i : Fin 2 => smooth_ae m.dom (coord p.Ω i z)
  let B : ContDiffBump (0 : ℝ) := ⟨R, 2 * R, hr, by linarith⟩
  let g (i : Fin 2) (n : ℕ) (x : E 3) := B (f i n x) * f i n x
  have hg (i n) : ContDiff ℝ ∞ (g i n) := (B.contDiff.comp (hf i n)).mul (hf i n)
  have hb (i n x) : |g i n x| ≤ 2 * R := by
    unfold g
    by_cases h : |f i n x| ≤ 2 * R
    · rw [abs_mul, abs_of_nonneg B.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) B.le_one).trans h
    rw [B.zero_of_le_dist (by simpa [B] using le_of_not_ge h), zero_mul, abs_zero]
    positivity
  let v (n : ℕ) : Fields p.Ω := WithLp.toLp 2 (fun i => smooth m.dom.2.1 ⟨g i n, hg i n⟩)
  let w (n) := inclusion p.Ω (v n)
  have rep (n) : ∀ᵐ x ∂volume.restrict p.Ω, ∀ i, w n x i = g i n x := by
    have e (i : Fin 2) : ⇑(value p.Ω (v n i)) =ᵐ[volume.restrict p.Ω] g i n :=
      (smooth_weak m.dom.2.1 (hg i n)).1.coeFn_toLp
    filter_upwards [inclusion_ae (v n), ae_all_iff.2 e] with x hx h i using (hx i).trans (h i)
  have hl : ∀ᵐ x ∂volume.restrict p.Ω, Tendsto (fun n => w n x) atTop (𝓝 (z x)) := by
    filter_upwards [hz, ae_all_iff.2 (fun i => coord_ae i z), ae_all_iff.2 ht, ae_all_iff.2 rep]
      with x hz' hc hx hrep
    have e : Tendsto (fun n => (w n x).ofLp) atTop (𝓝 (z x).ofLp) := by
      apply tendsto_pi_nhds.2
      intro i
      have hi := hx i
      rw [hc i] at hi
      have eq : B (z x i) = 1 := B.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right]; exact (PiLp.norm_apply_le (z x) i).trans hz')
      have hh := ((B.continuous.tendsto _).comp hi).mul hi
      rw [eq, one_mul] at hh
      exact hh.congr (fun n => (hrep n i).symm)
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp e
  let A := p.B * p.kernelAbsSup
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) A).prod
    (isCompact_closedBall (0 : Split.Pair) (4 * R))).exists_bound_of_continuousOn
      m.D.value.continuousOn
  have hd (n) : ∀ᵐ x ∂volume.restrict p.Ω, ‖w n x - z x‖ ^ 2 ≤ (5 * R) ^ 2 + |C| ∧
      |m.D.F (coeff p x) (w n x)| ≤ (5 * R) ^ 2 + |C| := by
    filter_upwards [rep n, hz, ae_restrict_mem (domain m.dom).1.measurableSet] with x hx h hxΩ
    have hh : ‖w n x‖ ≤ 4 * R := by
      have e := EuclideanSpace.real_norm_sq_eq (w n x)
      rw [Fin.sum_univ_two, hx, hx] at e
      have j (i) := pow_le_pow_left₀ (abs_nonneg _) (hb i n x) 2
      simp only [sq_abs] at j
      nlinarith [j 0, j 1]
    have hd : ‖coeff p x‖ ≤ A := by
      rw [coeff, norm_mul, Real.norm_of_nonneg m.posB.le, Real.norm_eq_abs]
      have ha := (mass m.dom m.ker).2 x hxΩ
      exact mul_le_mul_of_nonneg_left (ha.2.1.trans ha.2.2) m.posB.le
    have hs := hC (coeff p x, w n x) ⟨by simpa [mem_closedBall] using hd,
      by simpa [mem_closedBall] using hh⟩
    exact ⟨(pow_le_pow_left₀ (norm_nonneg _) (show ‖w n x - z x‖ ≤ 5 * R by
      linarith [norm_sub_le (w n x) (z x)]) 2).trans (le_add_of_nonneg_right (abs_nonneg _)),
      hs.trans ((le_abs_self _).trans (le_add_of_nonneg_left (sq_nonneg _)))⟩
  obtain ⟨hi, hlim⟩ := m.pass (w := w) (b := fun _ => (5 * R) ^ 2 + |C|) (integrable_const _) hd hl
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨v n, hi n, rfl⟩)

/-- Every state of finite local energy on the bounded regular domain can be approximated
in the state norm and in total energy to any prescribed positive tolerance by pairs from
the weak-gradient graph with finite local energy. -/
theorem approximate (z : X p.Ω) (hz : m.Finite z) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Fields p.Ω, m.Finite (inclusion p.Ω v) ∧ ‖inclusion p.Ω v - z‖ < ε ∧
      |m.energy (inclusion p.Ω v) - m.energy z| < ε := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  let S (n : ℕ) := {x | ‖z x‖ ≤ (n : ℝ) + 1}
  have hm (n) : MeasurableSet (S n) := measurableSet_le (Lp.stronglyMeasurable z).measurable.norm
    measurable_const
  have hi (n) := (Lp.memLp z).indicator (hm n).nullMeasurableSet
  let w (n : ℕ) := (hi n).toLp _
  let b (x : E 3) := ‖z x‖ ^ 2 + |m.D.F (coeff p x) (z x)| + |m.D.F 0 0|
  have hb : IntegrableOn b p.Ω :=
    (((Lp.memLp z).norm.integrable_sq.add (show Integrable _ _ from hz).abs).add
      (integrable_const _))
  have hd (n) : ∀ᵐ x ∂volume.restrict p.Ω, ‖w n x - z x‖ ^ 2 ≤ b x ∧
      |m.D.F (coeff p x) (w n x)| ≤ b x := by
    filter_upwards [(hi n).coeFn_toLp] with x hx
    change w n x = _ at hx
    rw [hx]; unfold b
    by_cases h : x ∈ S n
    · rw [indicator_of_mem h, sub_self, norm_zero]
      constructor <;> linarith [abs_nonneg (m.D.F 0 0), abs_nonneg (m.D.F (coeff p x) (z x)),
        sq_nonneg ‖z x‖]
    · rw [indicator_of_notMem h, zero_sub, norm_neg, m.D.zero (coeff p x)]
      constructor <;> linarith [abs_nonneg (m.D.F 0 0), abs_nonneg (m.D.F (coeff p x) (z x)),
        sq_nonneg ‖z x‖]
  have hl : ∀ᵐ x ∂volume.restrict p.Ω, Tendsto (fun n => w n x) atTop (𝓝 (z x)) := by
    filter_upwards [ae_all_iff.2 (fun n => (hi n).coeFn_toLp)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z x‖)] with n hn
    exact (indicator_of_mem (show x ∈ S n from hn.trans (le_add_of_nonneg_right zero_le_one))
      (⇑z)).symm.trans (hx n).symm
  have hlim := (m.pass (w := w) hb hd hl).2
  have hc : (z, m.energy z) ∈ closure m.dataSet := by
    refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    refine m.bounded_data (w n) (R := (n : ℝ) + 1) (by positivity) ?_
    filter_upwards [(hi n).coeFn_toLp] with x hx
    change w n x = _ at hx
    rw [hx]
    by_cases h : x ∈ S n
    · rw [indicator_of_mem h]; exact h
    · rw [indicator_of_notMem h, norm_zero]; positivity
  obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hc ε he
  rw [dist_comm, Prod.dist_eq, max_lt_iff] at hd
  exact ⟨v, hv, by simpa [dist_eq_norm] using hd.1, by simpa [Real.dist_eq] using hd.2⟩

end Model

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Kernel
