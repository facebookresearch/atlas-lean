/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HartogsExtension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The weak Cauchy–Riemann equation across an identified boundary

Integrals use the native area measure in each half-plane. A test consists of two compactly
supported functions whose real traces agree under the given increasing change of coordinates.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.ConformalWelding

open _root_.Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate ContDiff
open MathlibExt.Analysis.Complex.HartogsWanted

/-- Two functions on the plane, to be used on the upper and lower half-planes respectively. -/
abbrev Pair := (ℂ → ℂ) × (ℂ → ℂ)

/-- Use the first function above the real axis and the second on and below it. -/
def join (f : Pair) (z : ℂ) : ℂ := if 0 < z.im then f.1 z else f.2 z

/-- Global real `C¹` extensions of a pair with equal traces at `x` and `φ x`. -/
def Matched (φ : ℝ → ℝ) (f : Pair) : Prop :=
  ContDiff ℝ 1 f.1 ∧ ContDiff ℝ 1 f.2 ∧ ∀ x : ℝ, f.1 x = f.2 (φ x)

/-- Compactly supported, twice continuously differentiable test functions with matching traces. -/
def Test (φ : ℝ → ℝ) (f : Pair) : Prop :=
  ContDiff ℝ 2 f.1 ∧ ContDiff ℝ 2 f.2 ∧ HasCompactSupport f.1 ∧ HasCompactSupport f.2 ∧
    ∀ x : ℝ, f.1 x = f.2 (φ x)

/-- The two Wirtinger operators, with `s = I` for `∂̄` and `s = -I` for `∂`. -/
def partialD (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + s * fderiv ℝ f z I)

/-- Apply the indicated operator on each half-plane before joining the results. -/
def D (s : ℂ) (f : Pair) := join (partialD s f.1, partialD s f.2)

/-- Annihilation of the antiholomorphic derivatives of all matched tests. -/
def WeaklyHolomorphic (φ : ℝ → ℝ) (q : ℂ → ℂ) : Prop :=
  ∀ ψ : Pair, Test φ ψ → (∫ z, q z * D I ψ z) = 0

variable {φ : ℝ → ℝ}

private def dir (v : ℂ) (g : ℂ → ℂ) (z : ℂ) := fderiv ℝ g z v

private lemma dir_int {g : ℂ → ℂ} (h : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : ℂ) :
    Integrable (dir v g) volume :=
  ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun l : ℂ →L[ℝ] ℂ => l v) (by simp))

private lemma vanishes {g : ℂ → ℂ} (hc : HasCompactSupport g) {p : ℝ → ℂ} {l : Filter ℝ}
    (h : ∀ t, |t| ≤ ‖p t‖) (hl : Tendsto abs l atTop) : Tendsto (g ∘ p) l (𝓝 0) := by
  have hp := tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono h hl)
  rw [Metric.cobounded_eq_cocompact] at hp
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hc
  exact tendsto_const_nhds.congr' (hc.comp_tendsto hp).symm

private lemma along_real (t : ℝ) : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := by
  have h := (ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  rw [ofRealCLM_apply, ofReal_one] at h
  exact h

private lemma int_horizontal {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (y : ℝ) (hi : Integrable (fun x : ℝ => dir 1 g ⟨x, y⟩) volume) :
    (∫ x : ℝ, dir 1 g ⟨x, y⟩) = 0 := by
  let p (x : ℝ) : ℂ := ⟨x, y⟩
  have h (x : ℝ) : |x| ≤ ‖p x‖ := abs_re_le_norm (p x)
  have hp (x : ℝ) : HasDerivAt p 1 x := by
    simpa only [p, mk_eq_add_mul_I] using (along_real x).add_const ((y : ℂ) * I)
  have hd (x : ℝ) := ((hg.differentiable one_ne_zero (p x)).hasFDerivAt.comp_hasDerivAt x (hp x))
  exact (integral_of_hasDerivAt_of_tendsto hd hi (vanishes hc h tendsto_abs_atBot_atTop)
    (vanishes hc h tendsto_abs_atTop_atTop)).trans (sub_zero _)

private lemma vertical_deriv {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => g ⟨x, t⟩) (dir I g ⟨x, y⟩) y := by
  have hp : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) I y := by
    simpa only [mk_eq_add_mul_I, one_mul] using
      ((along_real y).mul_const I).const_add (x : ℂ)
  exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hp

private lemma upper_measurable : MeasurableSet {z : ℂ | 0 < z.im} :=
  measurableSet_lt measurable_const continuous_im.measurable

private lemma join_int {f g : ℂ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (join (f, g)) volume :=
  Integrable.piecewise upper_measurable.nullMeasurableSet hf.integrableOn hg.integrableOn

private lemma horizontal {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z, join (dir 1 f, dir 1 g) z) = 0 := by
  have mp := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  have hi := mp.integrable_comp_of_integrable (dir_int hf hfc 1)
  have hj := mp.integrable_comp_of_integrable (dir_int hg hgc 1)
  refine (mp.integral_comp' _).symm.trans ?_
  refine (integral_prod_symm _ (mp.integrable_comp_of_integrable
    (join_int (dir_int hf hfc 1) (dir_int hg hgc 1)))).trans ?_
  refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_) (by simp)
  filter_upwards [hi.prod_left_ae, hj.prod_left_ae] with y hy hy'
  change (∫ x : ℝ, if 0 < y then dir 1 f ⟨x, y⟩ else dir 1 g ⟨x, y⟩) = 0
  by_cases h : 0 < y
  · simp only [ite_eq_left h]
    exact int_horizontal hf hfc y hy
  · simp only [ite_eq_right h]
    exact int_horizontal hg hgc y hy'

private lemma vertical {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    (∫ z, join (dir I f, dir I g) z) = (∫ x : ℝ, g x) - ∫ x : ℝ, f x := by
  have mp := volume_preserving_equiv_real_prod.symm measurableEquivRealProd
  have hi := mp.integrable_comp_of_integrable (dir_int hf hfc I)
  have hj := mp.integrable_comp_of_integrable (dir_int hg hgc I)
  have ht {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
      Integrable (fun x : ℝ => u x) volume :=
    (hu.continuous.comp continuous_ofReal).integrable_of_hasCompactSupport
      (hc.comp_isClosedEmbedding isUniformEmbedding_ofReal.isClosedEmbedding)
  refine (mp.integral_comp' _).symm.trans ?_
  refine (integral_prod _ (mp.integrable_comp_of_integrable
    (join_int (dir_int hf hfc I) (dir_int hg hgc I)))).trans ?_
  rw [← integral_sub (ht hg hgc) (ht hf hfc)]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae, hj.prod_right_ae] with x hx hx'
  have h (y : ℝ) : |y| ≤ ‖(⟨x, y⟩ : ℂ)‖ := abs_im_le_norm (⟨x, y⟩ : ℂ)
  have h₁ := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun y _ => vertical_deriv hf x y) hx.integrableOn (vanishes hfc h tendsto_abs_atTop_atTop)
  have h₂ := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0)
    (fun y _ => vertical_deriv hg x y) hx'.integrableOn (vanishes hgc h tendsto_abs_atBot_atTop)
  let a := fun y : ℝ => dir I f ⟨x, y⟩
  let b := fun y : ℝ => dir I g ⟨x, y⟩
  change (∫ y, (Ioi (0 : ℝ)).piecewise a b y) = g x - f x
  rw [integral_piecewise measurableSet_Ioi (show IntegrableOn a _ volume from hx.integrableOn)
    (show IntegrableOn b _ volume from hx'.integrableOn), compl_Ioi]
  change (∫ y in Ioi (0 : ℝ), dir I f ⟨x, y⟩) + (∫ y in Iic (0 : ℝ), dir I g ⟨x, y⟩) = _
  rw [h₁, h₂, zero_sub, sub_zero, add_comm, sub_eq_add_neg]
  rfl

private theorem represent {X E : Type} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : X →ₗ[ℂ] E) (h : ∀ x, ‖A x‖ = ‖B x‖) (b : E) :
    ∃ a : E, ∀ x, inner ℂ a (A x) = inner ℂ b (B x) := by
  obtain ⟨r, hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have ha (s : LinearMap.range A) : A (r s) = s.val :=
    congrArg Subtype.val (DFunLike.congr_fun hr s)
  have hb (x : X) : B (r (A.rangeRestrict x)) = B x := by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← h, map_sub, ha]
    change ‖A x - A x‖ = 0
    simp
  let L := (B.comp r).mkContinuous 1 (by
    intro s
    rw [LinearMap.comp_apply, ← h, ha, one_mul]
    exact le_rfl)
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range A) ((innerSL ℂ b).comp L)
  refine ⟨(InnerProductSpace.toDual ℂ E).symm g, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change g (A.rangeRestrict x).val = _
  rw [hg]
  change inner ℂ b (B (r (A.rangeRestrict x))) = _
  rw [hb]

private def tests (φ : ℝ → ℝ) : Submodule ℂ Pair where
  carrier := {ψ | Test φ ψ}
  zero_mem' := ⟨contDiff_const, contDiff_const, HasCompactSupport.zero, HasCompactSupport.zero,
    fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, hb, hc, hd, he⟩ ⟨ha', hb', hc', hd', he'⟩
    exact ⟨ha.add ha', hb.add hb', hc.add hc', hd.add hd',
      fun x => congrArg₂ (· + ·) (he x) (he' x)⟩
  smul_mem' := by
    rintro c a ⟨ha, hb, hc, hd, he⟩
    exact ⟨ha.const_smul c, hb.const_smul c,
      hc.comp_left (g := fun z => c • z) (smul_zero _),
      hd.comp_left (g := fun z => c • z) (smul_zero _),
      fun x => congrArg (c • ·) (he x)⟩

private lemma partialD_cont {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (s : ℂ) :
    Continuous (partialD s f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact continuous_const.mul ((h.clm_apply continuous_const).add
    (continuous_const.mul (h.clm_apply continuous_const)))

private lemma partialD_compact {f : ℂ → ℂ} (hf : HasCompactSupport f) (s : ℂ) :
    HasCompactSupport (partialD s f) := by
  apply (hf.fderiv ℝ).comp_left (g := fun l => (2 : ℂ)⁻¹ * (l 1 + s * l I))
  simp

private lemma Test.mem {ψ : Pair} (h : Test φ ψ) (s : ℂ) : MemLp (D s ψ) 2 volume := by
  have h₁ : MemLp (partialD s ψ.1) 2 volume :=
    (partialD_cont (h.1.of_le (by decide)) s).memLp_of_hasCompactSupport
      (partialD_compact h.2.2.1 s)
  have h₂ : MemLp (partialD s ψ.2) 2 volume :=
    (partialD_cont (h.2.1.of_le (by decide)) s).memLp_of_hasCompactSupport
      (partialD_compact h.2.2.2.1 s)
  exact MemLp.piecewise upper_measurable.nullMeasurableSet (h₁.restrict _) (h₂.restrict _)

private def testMap (φ : ℝ → ℝ) (s : ℂ) : tests φ →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun f := (Test.mem (φ := φ) (ψ := f.val) f.property s).toLp _
  map_add' := by
    intro f g
    have hf : Test φ f.val := f.property
    have hg : Test φ g.val := g.property
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    apply ae_of_all
    intro z
    change D s (f.val + g.val) z = D s f.val z + D s g.val z
    simp only [D, join, Prod.fst_add, Prod.snd_add, partialD]
    split
    · rw [fderiv_add (hf.1.differentiable (by decide) z) (hg.1.differentiable (by decide) z)]
      simp only [add_apply]
      ring
    · rw [fderiv_add (hf.2.1.differentiable (by decide) z) (hg.2.1.differentiable (by decide) z)]
      simp only [add_apply]
      ring
  map_smul' := by
    intro c f
    have hf : Test φ f.val := f.property
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    apply ae_of_all
    intro z
    change D s (c • f.val) z = c • D s f.val z
    simp only [D, join, Prod.smul_fst, Prod.smul_snd, partialD]
    split
    · rw [fderiv_const_smul (hf.1.differentiable (by decide) z)]
      simp only [smul_apply, smul_eq_mul]
      ring
    · rw [fderiv_const_smul (hf.2.1.differentiable (by decide) z)]
      simp only [smul_apply, smul_eq_mul]
      ring

private lemma testMap_ae (s : ℂ) (f : tests φ) : ⇑(testMap φ s f) =ᵐ[volume] D s f.val :=
  (Test.mem (φ := φ) (ψ := f.val) f.property s).coeFn_toLp

private lemma inner_test (s : ℂ) (f : tests φ) (a : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℂ a (testMap φ s f) = ∫ z, conj (a z) * D s f.val z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testMap_ae s f] with z hz
  rw [RCLike.inner_apply, hz, mul_comm]

private lemma D_mul_integrable {f ψ : Pair} (hf : Matched φ f) (hψ : Test φ ψ) (s t : ℂ) :
    Integrable (fun z => D s f z * D t ψ z) volume := by
  have h₁ : Integrable (partialD s f.1 * partialD t ψ.1) volume :=
    ((partialD_cont hf.1 s).mul (partialD_cont (hψ.1.of_le (by decide)) t))
      |>.integrable_of_hasCompactSupport (partialD_compact hψ.2.2.1 t).mul_left
  have h₂ : Integrable (partialD s f.2 * partialD t ψ.2) volume :=
    ((partialD_cont hf.2.1 s).mul (partialD_cont (hψ.2.1.of_le (by decide)) t))
      |>.integrable_of_hasCompactSupport (partialD_compact hψ.2.2.2.1 t).mul_left
  refine (join_int h₁ h₂).congr ?_
  apply ae_of_all
  intro z
  simp only [D, join, Pi.mul_apply]
  split <;> rfl

private lemma flux {f ψ : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (v : ℂ) :
    ContDiff ℝ 1 (f * dir v ψ) ∧ HasCompactSupport (f * dir v ψ) :=
  ⟨hf.mul ((hψ.fderiv_right (by decide : 1 + 1 ≤ (2 : ℕ∞ω))).clm_apply contDiff_const),
    ((hc.fderiv ℝ).comp_left (g := fun l : ℂ →L[ℝ] ℂ => l v) (by simp)).mul_left⟩

private lemma determinant {f ψ : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 2 ψ) (z : ℂ) :
    partialD (-I) f z * partialD I ψ z - partialD I f z * partialD (-I) ψ z =
      I / 2 * (dir 1 (f * dir I ψ) z - dir I (f * dir 1 ψ) z) := by
  have hd := (hψ.fderiv_right (by decide : 1 + 1 ≤ (2 : ℕ∞ω))).differentiable one_ne_zero z
  have he (u v : ℂ) : dir u (f * dir v ψ) z =
      f z * fderiv ℝ (fderiv ℝ ψ) z u v + fderiv ℝ ψ z v * fderiv ℝ f z u := by
    have hv : DifferentiableAt ℝ (dir v ψ) z := hd.clm_apply (differentiableAt_const _)
    unfold dir at *
    rw [fderiv_mul (hf.differentiable one_ne_zero z) hv,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he, (hψ.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)).eq 1 I]
  unfold partialD
  ring

private lemma trace_flux (hd : Differentiable ℝ φ) (hm : Monotone φ) (ho : Function.Surjective φ)
    {f ψ : Pair} (hf : Matched φ f) (hψ : Test φ ψ) :
    (∫ x : ℝ, (f.2 * dir 1 ψ.2) x) = ∫ x : ℝ, (f.1 * dir 1 ψ.1) x := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) (hm.monotoneOn univ)
    (fun x : ℝ => (f.2 * dir 1 ψ.2) x)
  rw [image_univ, ho.range_eq, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have ht {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
      HasDerivAt (fun r : ℝ => u r) (dir 1 u t) t :=
    (hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (along_real t)
  have e : (fun r : ℝ => ψ.1 r) = (fun r : ℝ => ψ.2 r) ∘ φ := funext hψ.2.2.2.2
  have h₁ := ht hψ.1 x
  rw [e] at h₁
  have h₂ := (ht hψ.2.1 (φ x)).scomp x (hd x).hasDerivAt
  simp only [Pi.mul_apply, hf.2.2 x, h₁.unique h₂, mul_smul_comm]

private theorem green (hd : Differentiable ℝ φ) (hm : Monotone φ) (ho : Function.Surjective φ)
    {f ψ : Pair} (hf : Matched φ f) (hψ : Test φ ψ) :
    (∫ z, D (-I) f z * D I ψ z) = ∫ z, D I f z * D (-I) ψ z := by
  have h₁ := flux hf.1 hψ.1 hψ.2.2.1
  have h₂ := flux hf.2.1 hψ.2.1 hψ.2.2.2.1
  let G (u v : ℂ) := join (dir u (f.1 * dir v ψ.1), dir u (f.2 * dir v ψ.2))
  have gi (u v : ℂ) : Integrable (G u v) volume :=
    join_int (dir_int (h₁ v).1 (h₁ v).2 u) (dir_int (h₂ v).1 (h₂ v).2 u)
  have gx : (∫ z, G 1 I z) = 0 := horizontal (h₁ I).1 (h₁ I).2 (h₂ I).1 (h₂ I).2
  have gy : (∫ z, G I 1 z) = 0 := (vertical (h₁ 1).1 (h₁ 1).2 (h₂ 1).1 (h₂ 1).2).trans
    (sub_eq_zero.mpr (trace_flux hd hm ho hf hψ))
  rw [← sub_eq_zero, ← integral_sub (D_mul_integrable hf hψ (-I) I)
    (D_mul_integrable hf hψ I (-I))]
  have h : (∫ z, I / 2 * (G 1 I z - G I 1 z)) = 0 := by
    rw [integral_const_mul, integral_sub (gi 1 I) (gi I 1), gx, gy, sub_zero, mul_zero]
  refine Eq.trans (integral_congr_ae ?_) h
  apply ae_of_all
  intro z
  simp only [D, G, join]
  split
  · exact determinant hf.1 hψ.1 z
  · exact determinant hf.2.1 hψ.2.1 z

private lemma testMap_norm (hd : Differentiable ℝ φ) (hm : Monotone φ)
    (ho : Function.Surjective φ) (f : tests φ) : ‖testMap φ I f‖ = ‖testMap φ (-I) f‖ := by
  have hf : Test φ f.val := f.property
  have hc : Matched φ (conjCLE ∘ f.val.1, conjCLE ∘ f.val.2) :=
    ⟨conjCLE.contDiff.comp (hf.1.of_le (by decide)),
      conjCLE.contDiff.comp (hf.2.1.of_le (by decide)),
      fun x => congrArg conjCLE (hf.2.2.2.2 x)⟩
  have hconj (s : ℂ) (z : ℂ) :
      D s (conjCLE ∘ f.val.1, conjCLE ∘ f.val.2) z = conj (D (conj s) f.val z) := by
    have aux (u : ℂ → ℂ) (hu : DifferentiableAt ℝ u z) :
        partialD s (conjCLE ∘ u) z = conj (partialD (conj s) u z) := by
      have he := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
      unfold partialD
      rw [show fderiv ℝ (conjCLE ∘ u) z = _ from he]
      simp [map_ofNat]
    simp only [D, join]
    split
    · exact aux _ (hf.1.differentiable (by decide) z)
    · exact aux _ (hf.2.1.differentiable (by decide) z)
  have hi : inner ℂ (testMap φ I f) (testMap φ I f) =
      inner ℂ (testMap φ (-I) f) (testMap φ (-I) f) := by
    rw [inner_test, inner_test]
    refine Eq.trans ?_ ((green hd hm ho hc hf).trans ?_)
    · apply integral_congr_ae
      filter_upwards [testMap_ae I f] with z hz
      simp only [hz, hconj, map_neg, conj_I, neg_neg]
    · apply integral_congr_ae
      filter_upwards [testMap_ae (-I) f] with z hz
      simp only [hz, hconj, conj_I]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [← RCLike.ofReal_pow, RCLike.ofReal_inj] using hi

/-- For a differentiable monotone surjection and a matched `C¹` pair with `∂̄` in `L²`,
there is a weakly holomorphic coefficient differing from the pair's `∂` by an `L²` function. -/
theorem weakCorrection (hd : Differentiable ℝ φ) (hm : Monotone φ) (ho : Function.Surjective φ)
    {f : Pair} (hf : Matched φ f) (he : MemLp (D I f) 2 volume) :
    ∃ q : ℂ → ℂ, WeaklyHolomorphic φ q ∧ MemLp (q - D (-I) f) 2 volume := by
  obtain ⟨a, ha⟩ := represent (testMap φ I) (testMap φ (-I)) (testMap_norm hd hm ho)
    (he.star.toLp _)
  have hac : MemLp (fun z => conj (a z)) 2 volume := (Lp.memLp a).star
  refine ⟨D (-I) f - (fun z => conj (a z)), ?_, ?_⟩
  · intro ψ hψ
    have hinner := ha ⟨ψ, hψ⟩
    rw [inner_test, inner_test] at hinner
    simp only [Pi.sub_apply, sub_mul]
    have hint : Integrable (fun z => conj (a z) * D I ψ z) volume :=
      hac.integrable_mul (hψ.mem I)
    rw [integral_sub (D_mul_integrable hf hψ (-I) I) hint,
      green hd hm ho hf hψ, sub_eq_zero]
    refine Eq.trans ?_ hinner.symm
    apply integral_congr_ae
    filter_upwards [he.star.coeFn_toLp] with z hz
    rw [hz]
    change D I f z * D (-I) ψ z = conj (conj (D I f z)) * D (-I) ψ z
    rw [starRingEnd_self_apply]
  · rw [sub_right_comm, sub_self, zero_sub]
    exact hac.neg

end MathlibExt.Analysis.ConformalWelding
