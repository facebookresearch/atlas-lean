/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.Resolver
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangential derivatives in a flat patch

Localize once, before translating the equation. A tangential translation preserves the flat
side. The translated difference therefore has zero trace on a slightly larger patch, and the
backward difference can be used as a test there. The scalar load is only paired with translated
values, while the variation of the matrix and the vector load occurs in the gradient pairing.
-/

open Filter Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology ENNReal
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted
open MathlibExt.Analysis.PDE.DirichletRegularity.Frozen
open MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet
open MathlibExt.Analysis.PDE.DirichletRegularity.Regularity
open MathlibExt.Analysis.PDE.DirichletRegularity.Excess
open MathlibExt.Analysis.PDE.DirichletRegularity.Scalar

noncomputable section
namespace MathlibExt.Analysis.PDE.DirichletRegularity.Tangential

private abbrev Fields (d : ℕ) (V : Type) [NormedAddCommGroup V] :=
  Lp V 2 (volume : Measure (E d))

variable {d : ℕ} {n v y : E d} {r s : ℝ} {U : Set (E d)} {u w z : Jet d}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def move (y : E d) : Fields d V →ₗᵢ[ℝ] Fields d V :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume y)

private lemma move_ae (y : E d) (f : Fields d V) :
    ⇑(move y f) =ᵐ[volume] fun x => f (x + y) := Lp.coeFn_compMeasurePreserving _ _

private lemma move_pair (y : E d) (f g : Fields d V) :
    ⟪move y f, g⟫ = ⟪f, move (-y) g⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_add_right_eq_self
    (fun x => ⟪f x, move (-y) g x⟫) y]
  apply integral_congr_ae
  filter_upwards [move_ae y f,
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (move_ae (-y) g)]
    with x h1 h2
  rw [h1, h2, add_neg_cancel_right]

private def slide (y : E d) (u : Jet d) : Jet d :=
  WithLp.toLp 2 (move y u.fst, move y u.snd)

private lemma slide_continuous (y : E d) : Continuous (slide y) :=
  (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk
    ((move y).continuous.comp (WithLp.continuous_fst _ _ _))
    ((move y).continuous.comp (WithLp.continuous_snd _ _ _)))

private lemma relocate {W : Set (E d)} (h : ∀ x, x + y ∈ U → x ∈ W)
    (hu : u ∈ zeroTrace U) : slide y u ∈ zeroTrace W := by
  apply closure_minimal (s := (testGraph U : Set (Jet d))) _
    ((testGraph W).isClosed_topologicalClosure.preimage (slide_continuous y)) hu
  rintro w ⟨φ, hφ, he, hg⟩
  let t : E d → E d := (· + y)
  have hm := (measurePreserving_add_right volume y).quasiMeasurePreserving
  have hs : tsupport (φ ∘ t) ⊆ t ⁻¹' tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))
    intro a ha
    exact subset_closure ha
  apply (testGraph W).le_topologicalClosure
  refine ⟨φ ∘ t, ⟨hφ.1.comp (contDiff_id.add contDiff_const),
    hφ.2.1.comp_homeomorph (Homeomorph.addRight y), fun a ha => h a (hφ.2.2 (hs ha))⟩,
    (move_ae y w.fst).trans (hm.ae he), (move_ae y w.snd).trans ?_⟩
  filter_upwards [hm.ae hg] with x hx
  have hd : fderiv ℝ (φ ∘ t) x = fderiv ℝ φ (x + y) := by
    exact ((hφ.1.differentiable (by simp) (x + y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const y)).fderiv
  rw [hx, gradient, gradient, hd]

private lemma slide_patch (hy : ⟪n, y⟫ = 0) (hs : r + ‖y‖ ≤ s)
    (hu : u ∈ zeroTrace (patch n r)) : slide y u ∈ zeroTrace (patch n s) := by
  refine relocate (fun x hx => ⟨?_, ?_⟩) hu
  · have h := norm_sub_le (x + y) y
    rw [add_sub_cancel_right] at h
    linarith [hx.1]
  · simpa only [inner_add_right, hy, add_zero] using hx.2

private lemma shift_derivative {f ψ : E d → ℝ} (hf : Integrable f)
    (hψ : IsTestFunctionOn univ ψ) (v : E d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, f x * ψ (x - s • v))
      (-(∫ x, f x * fderiv ℝ ψ (x - t • v) v)) t := by
  have hd := hψ.1.continuous_fderiv (by simp)
  obtain ⟨A, hA⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  obtain ⟨B, hB⟩ := (hψ.2.1.fderiv ℝ).exists_bound_of_continuous hd
  let F := fun (s : ℝ) (x : E d) => f x * ψ (x - s • v)
  let G := fun (s : ℝ) (x : E d) => -(f x * fderiv ℝ ψ (x - s • v) v)
  have hc (s : ℝ) : Continuous fun x => ψ (x - s • v) :=
    hψ.1.continuous.comp (continuous_id.sub continuous_const)
  have hi : Integrable (F t) := by
    apply (hf.norm.mul_const A).mono' (hf.aestronglyMeasurable.mul (hc t).aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun x => ‖f x‖ * (B * ‖v‖)) univ_mem
    (Eventually.of_forall fun s => hf.aestronglyMeasurable.mul (hc s).aestronglyMeasurable)
    hi ?_ ?_ (hf.norm.mul_const _) ?_).2
  · have h : Continuous (fun x => fderiv ℝ ψ (x - t • v) v) :=
      (hd.comp (continuous_id.sub continuous_const)).clm_apply continuous_const
    exact (hf.aestronglyMeasurable.mul h.aestronglyMeasurable).neg
  · filter_upwards with x s _
    unfold G
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))) (norm_nonneg _)
  · filter_upwards with x s _
    have hsub : HasDerivAt (fun a : ℝ => x - a • v) (-v) s := by
      simpa using! (hasDerivAt_const s x).sub ((hasDerivAt_id' s).smul_const v)
    have h := ((hψ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hsub).const_mul (f x)
    simpa only [Function.comp_def, map_neg, mul_neg, F, G] using h

private lemma integrable_fst (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U)) :
    Integrable ⇑u.fst := by
  have hi := ((Lp.memLp u.fst).locallyIntegrable (by norm_num)).integrableOn_isCompact hc
  refine (hi.integrable_indicator hc.measurableSet).congr ?_
  filter_upwards [zero_outside hu] with x hx
  by_cases h : x ∈ closure U
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h, (hx (fun h' => h (subset_closure h'))).1]

private lemma pairing_derivative (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U))
    {ψ : E d → ℝ} (hψ : IsTestFunctionOn univ ψ) {g : Fields d ℝ}
    (hg : ⇑g =ᵐ[volume] ψ) (v : E d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪move (s • v) u.fst, g⟫)
      ⟪move (t • v) ((innerSL ℝ v).compLpL 2 volume u.snd), g⟫ t := by
  let φ := fun t : ℝ => fun x : E d => ψ (x - t • v)
  have eq (a : Fields d ℝ) (s : ℝ) : ⟪move (s • v) a, g⟫ = ∫ x, a x * φ s x := by
    rw [move_pair, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [move_ae (-(s • v)) g,
      (measurePreserving_add_right volume (-(s • v))).quasiMeasurePreserving.ae hg] with x hx hy
    rw [Real.inner_apply, hx, hy, ← sub_eq_add_neg]
  have ht : IsTestFunctionOn univ (φ t) :=
    ⟨hψ.1.comp (contDiff_id.sub contDiff_const),
      hψ.2.1.comp_homeomorph (Homeomorph.subRight _), subset_univ _⟩
  have hD (x : E d) : fderiv ℝ (φ t) x = fderiv ℝ ψ (x - t • v) :=
    ((hψ.1.differentiable (by simp) (x - t • v)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (t • v))).fderiv
  have hw := weak_gradient hu _ ht v
  simp_rw [hD] at hw
  simp_rw [eq]
  have h := shift_derivative (integrable_fst hu hc) hψ v t
  rw [← hw] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [(innerSL ℝ v).coeFn_compLpL u.snd] with x hx
  rw [hx]; rfl

private lemma value_pair_bound (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U))
    (y : E d) {W : Set (E d)} (hw : w ∈ zeroTrace W) :
    |⟪move y u.fst - u.fst, w.fst⟫| ≤ ‖y‖ * ‖u.snd‖ * ‖w.fst‖ := by
  have hcl : IsClosed {z : Jet d | |⟪move y u.fst - u.fst, z.fst⟫| ≤ ‖y‖ * ‖u.snd‖ * ‖z.fst‖} :=
    isClosed_le (continuous_const.inner (𝕜 := ℝ) (WithLp.continuous_fst _ _ _)).abs
      (continuous_const.mul (WithLp.continuous_fst _ _ _).norm)
  apply closure_minimal (s := (testGraph W : Set (Jet d))) _ hcl hw
  rintro z ⟨ψ, hψ, hv, _⟩
  have h := pairing_derivative hu hc ⟨hψ.1, hψ.2.1, subset_univ _⟩ hv y
  let A := (innerSL ℝ y).compLpL 2 (volume : Measure (E d)) u.snd
  have hA : ‖A‖ ≤ ‖y‖ * ‖u.snd‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(innerSL ℝ y).coeFn_compLpL u.snd] with x hx
    exact (congrArg norm hx).le.trans (norm_inner_le_norm y (u.snd x))
  have hb (t : ℝ) : ‖⟪move (t • y) A, z.fst⟫‖ ≤ ‖y‖ * ‖u.snd‖ * ‖z.fst‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (h t).differentiableAt) (fun t _ => (h t).deriv ▸ hb t)
    (mem_univ 0) (mem_univ 1)
  have hz : move 0 u.fst = u.fst := by
    apply Lp.ext
    apply (move_ae 0 _).trans
    filter_upwards with x; rw [add_zero]
  change |⟪move y u.fst - u.fst, z.fst⟫| ≤ _
  rw [inner_sub_left]
  simpa only [one_smul, zero_smul, hz, sub_zero, Real.norm_eq_abs, abs_one, mul_one] using hm

private lemma value_shift (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U)) (y : E d) :
    ‖move y u.fst - u.fst‖ ≤ ‖y‖ * ‖u.snd‖ := by
  have h0 : u ∈ zeroTrace univ := closure_mono (s := (testGraph U : Set (Jet d)))
    (t := (testGraph (univ : Set (E d)) : Set (Jet d))) (by
      rintro z ⟨φ, hφ, hv, hg⟩
      exact ⟨φ, ⟨hφ.1, hφ.2.1, subset_univ _⟩, hv, hg⟩) hu
  have h1 : slide y u ∈ zeroTrace univ := relocate (fun _ _ => mem_univ _) hu
  have h := value_pair_bound hu hc y ((zeroTrace univ).sub_mem h1 h0)
  change |⟪move y u.fst - u.fst, move y u.fst - u.fst⟫| ≤
    ‖y‖ * ‖u.snd‖ * ‖move y u.fst - u.fst‖ at h
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h
  rcases (norm_nonneg (move y u.fst - u.fst)).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  exact le_of_mul_le_mul_right h hp

private lemma patch_sub {r s : ℝ} (hrs : r ≤ s) (hu : u ∈ zeroTrace (patch n r)) :
    u ∈ zeroTrace (patch n s) :=
  graph_mono (fun _ (h : _ ∈ patch n r) => ⟨h.1.trans_le hrs, h.2⟩) hu

private lemma compact_patch (n : E d) (r : ℝ) : IsCompact (closure (patch n r)) :=
  (isCompact_closedBall 0 r).closure_of_subset (fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le)

private lemma move_zero (f : Fields d V) : move 0 f = f := by
  apply Lp.ext
  apply (move_ae 0 _).trans
  filter_upwards with x; rw [add_zero]

private def diff (y : E d) (w : Jet d) := slide y w - w

private lemma diff_mem (hy : ⟪n, y⟫ = 0) (hs : r + ‖y‖ ≤ s)
    (hw : w ∈ zeroTrace (patch n r)) : diff y w ∈ zeroTrace (patch n s) :=
  (zeroTrace _).sub_mem (slide_patch hy hs hw)
    (patch_sub ((le_add_of_nonneg_right (norm_nonneg _)).trans hs) hw)

variable {A : Fields d (E d) →L[ℝ] Fields d (E d)} {α K : ℝ}
  {f : Fields d ℝ} {F : Fields d (E d)}

private lemma difference_identity (hy : ⟪n, y⟫ = 0) (hs : ‖y‖ ≤ r)
    (hw : w ∈ zeroTrace (patch n r))
    (he : ∀ z ∈ zeroTrace (patch n (3 * r)), ⟪A w.snd, z.snd⟫ = ⟪f, z.fst⟫ + ⟪F, z.snd⟫) :
    let z := diff y w
    ⟪A z.snd, z.snd⟫ = ⟪f, move (-y) z.fst - z.fst⟫ + ⟪move y F - F, z.snd⟫ +
      ⟪A (move y w.snd) - move y (A w.snd), z.snd⟫ := by
  intro z
  have hz : z ∈ zeroTrace (patch n (2 * r)) := diff_mem hy (by linarith) hw
  have ht : diff (-y) z ∈ zeroTrace (patch n (3 * r)) :=
    diff_mem (by rw [inner_neg_right, hy, neg_zero]) (by rw [norm_neg]; linarith) hz
  have h := he _ ht
  change ⟪A w.snd, move (-y) z.snd - z.snd⟫ = ⟪f, move (-y) z.fst - z.fst⟫ +
    ⟪F, move (-y) z.snd - z.snd⟫ at h
  have he' : A z.snd = A (move y w.snd) - A w.snd := map_sub A _ _
  rw [he', inner_sub_left, inner_sub_left, inner_sub_left, move_pair, move_pair]
  rw [inner_sub_right, inner_sub_right F] at h
  linarith

private lemma difference_bound (hα : 0 < α) (hy : ⟪n, y⟫ = 0) (hs : ‖y‖ ≤ r)
    (hw : w ∈ zeroTrace (patch n r))
    (hell : ∀ z ∈ zeroTrace (patch n (2 * r)), α * ‖z.snd‖ ^ 2 ≤ ⟪A z.snd, z.snd⟫)
    (he : ∀ z ∈ zeroTrace (patch n (3 * r)), ⟪A w.snd, z.snd⟫ = ⟪f, z.fst⟫ + ⟪F, z.snd⟫)
    (hK : 0 ≤ K) (hF : ‖move y F - F‖ ≤ K * ‖y‖)
    (hA : ‖A (move y w.snd) - move y (A w.snd)‖ ≤ K * ‖y‖) :
    ‖(diff y w).snd‖ ≤ ((‖f‖ + 2 * K) / α) * ‖y‖ := by
  let z := diff y w
  have hz : z ∈ zeroTrace (patch n (2 * r)) := diff_mem hy (by linarith) hw
  have h := hell z hz
  have heq := difference_identity hy hs hw he
  change ⟪A z.snd, z.snd⟫ = _ at heq
  rw [heq] at h
  have h1 := value_shift hz (compact_patch _ _) (-y)
  rw [norm_neg] at h1
  have hp := (le_abs_self _).trans ((abs_real_inner_le_norm f (move (-y) z.fst - z.fst)).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
  have hq := (le_abs_self _).trans ((abs_real_inner_le_norm (move y F - F) z.snd).trans
    (mul_le_mul_of_nonneg_right hF (norm_nonneg _)))
  have ht := (le_abs_self _).trans ((abs_real_inner_le_norm (A (move y w.snd) -
    move y (A w.snd)) z.snd).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  have hh := h.trans (add_le_add (add_le_add hp hq) ht)
  change ‖z.snd‖ ≤ _
  rcases (norm_nonneg z.snd).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith only [hh]

private lemma dq_identify {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U)) (v : E d) (z : Jet d)
    (h : ∀ g : Fields d ℝ,
      Tendsto (fun i => ⟪(t i)⁻¹ • (move (t i • v) u.fst - u.fst), g⟫) atTop (𝓝 ⟪z.fst, g⟫)) :
    ⇑z.fst =ᵐ[volume] fun x => ⟪v, u.snd x⟫ := by
  let G := (innerSL ℝ v).compLpL 2 volume u.snd
  have hG : ⇑G =ᵐ[volume] fun x => ⟪v, u.snd x⟫ := (innerSL ℝ v).coeFn_compLpL u.snd
  refine EventuallyEq.trans ?_ hG
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp z.fst).locallyIntegrable (by norm_num))
    ((Lp.memLp G).locallyIntegrable (by norm_num))
  intro ψ hψ hcψ
  have hp : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
  let g := hp.toLp ψ
  have h' := (pairing_derivative hu hc ⟨hψ, hcψ, subset_univ _⟩ hp.coeFn_toLp v 0)
    |>.tendsto_slope_zero_right.comp ht
  have hs : ⟪z.fst, g⟫ = ⟪G, g⟫ := by
    apply tendsto_nhds_unique (h g)
    simpa only [Function.comp_def, zero_add, zero_smul, move_zero, real_inner_smul_left,
      inner_sub_left, smul_eq_mul, G, g] using h'
  have eq (a : Fields d ℝ) : (∫ x, ψ x • a x) = ⟪a, g⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [Real.inner_apply, smul_eq_mul, mul_comm, show g x = ψ x from hx]
  rw [eq, eq, hs]

private lemma dq_subsequence {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U)) (v : E d) {W : Set (E d)}
    {M : ℝ} (hw : ∀ i, diff (t i • v) u ∈ zeroTrace W)
    (hb : ∀ i, ‖(t i)⁻¹ • diff (t i • v) u‖ ≤ M) :
    ∃ z ∈ zeroTrace W, ⇑z.fst =ᵐ[volume] fun x => ⟪v, u.snd x⟫ := by
  have : CompleteSpace (zeroTrace W) := (testGraph W).isClosed_topologicalClosure.completeSpace_coe
  let w (i : ℕ) : zeroTrace W := ⟨(t i)⁻¹ • diff (t i • v) u,
    (zeroTrace W).smul_mem _ (hw i)⟩
  obtain ⟨p, hmono, z, hz⟩ := exists_subseq_tendsto_real_dual_of_norm_le
    (x := w) (M := M) (fun i => hb i)
  refine ⟨z.val, z.property, dq_identify (ht.comp hmono.tendsto_atTop) hu hc v z.val ?_⟩
  intro g
  let π := (WithLp.fstL 2 ℝ _ _).comp (zeroTrace W).subtypeL
  have he : Tendsto (fun i => ⟪g, (w (p i)).val.fst⟫) atTop (𝓝 ⟪g, z.val.fst⟫) :=
    hz ((innerSL ℝ g).comp π)
  simp_rw [real_inner_comm _ g] at he
  exact he

private lemma tangent_from_bound (hr : 0 < r) (hv : ⟪n, v⟫ = 0)
    (hw : w ∈ zeroTrace (patch n r)) {M : ℝ}
    (hb : ∀ y : E d, ⟪n, y⟫ = 0 → ‖y‖ ≤ r → ‖(diff y w).snd‖ ≤ M * ‖y‖) :
    ∃ z ∈ zeroTrace (patch n (2 * r)), ⇑z.fst =ᵐ[volume] fun x => ⟪v, w.snd x⟫ := by
  obtain ⟨t, _, hpos, ht⟩ := exists_seq_strictAnti_tendsto'
    (by positivity : 0 < r / (‖v‖ + 1))
  have h1 (i : ℕ) : 0 < t i := (hpos i).1
  have h2 (i : ℕ) : ‖t i • v‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg (h1 i).le]
    linarith [(lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp (hpos i).2, h1 i]
  have h3 (i : ℕ) : ⟪n, t i • v⟫ = 0 := by rw [real_inner_smul_right, hv, mul_zero]
  have h4 (i : ℕ) : diff (t i • v) w ∈ zeroTrace (patch n (2 * r)) :=
    diff_mem (h3 i) (by linarith [h2 i]) hw
  have ht' : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall h1⟩
  refine dq_subsequence (M := (‖w.snd‖ + M) * ‖v‖) ht' hw (compact_patch _ _) v h4 ?_
  intro i
  let z := diff (t i • v) w
  have he : ‖z.fst‖ ≤ ‖t i • v‖ * ‖w.snd‖ := value_shift hw (compact_patch _ _) _
  have hs : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd)]
  have hm : ‖z.snd‖ ≤ M * ‖t i • v‖ := hb _ (h3 i) (h2 i)
  have hi := h1 i
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hi]
  rw [norm_smul, Real.norm_of_nonneg hi.le] at hm he
  change ‖z‖ ≤ _
  linarith only [hs, he, hm]

private def act {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume) :
    Fields d (E d) →L[ℝ] Fields d (E d) :=
  (ContinuousLinearMap.apply ℝ (E d)).flip.holderL volume ∞ 2 2 (hB.toLp B)

private lemma act_ae {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    (g : Fields d (E d)) : ⇑(act hB g) =ᵐ[volume] fun x => B x (g x) := by
  apply ((ContinuousLinearMap.apply ℝ (E d)).flip.coeFn_holder (r := 2) (hB.toLp B) g).trans
  filter_upwards [hB.coeFn_toLp] with x hx
  rw [hx]; rfl

private def mult (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : E d → ℝ} (hχ : MemLp χ ∞ volume) : Fields d V →L[ℝ] Fields d V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 (hχ.toLp χ)

private lemma mult_ae {χ : E d → ℝ} (hχ : MemLp χ ∞ volume)
    (g : Fields d V) : ⇑(mult V hχ g) =ᵐ[volume] fun x => χ x • g x := by
  apply ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hχ.toLp χ) g).trans
  filter_upwards [hχ.coeFn_toLp] with x hx
  rw [hx]; rfl

private def times {G : E d → E d} (hG : MemLp G ∞ volume) :
    Fields d ℝ →L[ℝ] Fields d (E d) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.holderL volume ∞ 2 2 (hG.toLp G)

private lemma times_ae {G : E d → E d} (hG : MemLp G ∞ volume)
    (g : Fields d ℝ) : ⇑(times hG g) =ᵐ[volume] fun x => g x • G x := by
  apply ((ContinuousLinearMap.lsmul ℝ ℝ).flip.coeFn_holder (r := 2) (hG.toLp G) g).trans
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx]; rfl

variable {χ : E d → ℝ}

private def cutoff (hχ : MemLp χ ∞ volume) (hG : MemLp (gradient χ) ∞ volume) (w : Jet d) :
    Jet d := WithLp.toLp 2 (mult ℝ hχ w.fst, mult (E d) hχ w.snd + times hG w.fst)

private lemma cutoff_ae (hχ : MemLp χ ∞ volume) (hG : MemLp (gradient χ) ∞ volume)
    (w : Jet d) : ⇑(cutoff hχ hG w).snd =ᵐ[volume]
      fun x => χ x • w.snd x + w.fst x • gradient χ x := by
  apply (Lp.coeFn_add (mult (E d) hχ w.snd) (times hG w.fst)).trans
  exact (mult_ae hχ w.snd).add (times_ae hG w.fst)

private lemma cutoff_mem (hχ : MemLp χ ∞ volume) (hG : MemLp (gradient χ) ∞ volume)
    (hs : ContDiff ℝ ∞ χ) {W : Set (E d)} (hsupp : tsupport χ ∩ U ⊆ W)
    (hu : u ∈ zeroTrace U) : cutoff hχ hG u ∈ zeroTrace W := by
  have hc : Continuous (cutoff hχ hG) := (WithLp.prod_continuous_toLp 2 _ _).comp
    (Continuous.prodMk ((mult ℝ hχ).continuous.comp (WithLp.continuous_fst _ _ _))
      (((mult (E d) hχ).continuous.comp (WithLp.continuous_snd _ _ _)).add
        ((times hG).continuous.comp (WithLp.continuous_fst _ _ _))))
  apply closure_minimal (s := (testGraph U : Set (Jet d))) _
    ((testGraph W).isClosed_topologicalClosure.preimage hc) hu
  rintro w ⟨φ, hφ, hv, hg⟩
  apply (testGraph W).le_topologicalClosure
  refine ⟨χ * φ, ⟨hs.mul hφ.1, hφ.2.1.mul_left, fun x hx =>
    hsupp ⟨tsupport_mul_subset_left hx, hφ.2.2 (tsupport_mul_subset_right hx)⟩⟩,
    (mult_ae hχ w.fst).trans ?_, (cutoff_ae hχ hG w).trans ?_⟩
  · filter_upwards [hv] with x hx
    rw [hx, Pi.mul_apply, smul_eq_mul]
  · filter_upwards [hv, hg] with x hx hy
    apply ext_inner_right ℝ
    intro v
    rw [hx, hy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_gradient_left, inner_gradient_left, inner_gradient_left,
      fderiv_mul (hs.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
    simp

private lemma mult_pair {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    (hχ : MemLp χ ∞ volume) (u z : Jet d) :
    ⟪act hB (mult (E d) hχ u.snd), z.snd⟫ =
      ⟪act hB u.snd, mult (E d) hχ z.snd⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [act_ae hB (mult (E d) hχ u.snd), mult_ae hχ u.snd,
    act_ae hB u.snd, mult_ae hχ z.snd] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul, real_inner_smul_left, real_inner_smul_right]

set_option maxHeartbeats 800000 in
-- The two adjoints in the scalar load involve distinct nested real and vector L² spaces.
private lemma local_equation {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    (hχ : MemLp χ ∞ volume) (hG : MemLp (gradient χ) ∞ volume)
    (hs : ContDiff ℝ ∞ χ)
    (he : ∀ z ∈ zeroTrace U, ⟪act hB u.snd, z.snd⟫ = ⟪f, z.fst⟫) :
    ∃ b : Fields d ℝ, ∀ z ∈ zeroTrace U,
      ⟪act hB (cutoff hχ hG u).snd, z.snd⟫ = ⟪b, z.fst⟫ + ⟪act hB (times hG u.fst), z.snd⟫ := by
  refine ⟨ContinuousLinearMap.adjoint (mult ℝ hχ) f -
    ContinuousLinearMap.adjoint (times hG) (act hB u.snd), ?_⟩
  intro z hz
  have h := he _ (cutoff_mem hχ hG hs inter_subset_right hz)
  change ⟪act hB u.snd, mult (E d) hχ z.snd + times hG z.fst⟫ =
    ⟪f, mult ℝ hχ z.fst⟫ at h
  have heq := mult_pair hB hχ u z
  rw [inner_add_right] at h
  rw [show (cutoff hχ hG u).snd = mult (E d) hχ u.snd + times hG u.fst from rfl,
    map_add, inner_add_left, heq, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ← h, add_sub_cancel_right]

private lemma op_error {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    {L : NNReal} (hL : LipschitzOnWith L B (patch n (3 * r))) (hy : ⟪n, y⟫ = 0)
    (hr : 0 < r) (hs : ‖y‖ ≤ r) (g : Fields d (E d)) (hg : ∀ᵐ x, x ∉ patch n r → g x = 0) :
    ‖act hB (move y g) - move y (act hB g)‖ ≤ L * ‖g‖ * ‖y‖ := by
  have hm := (measurePreserving_add_right volume y).quasiMeasurePreserving
  calc
    _ ≤ (L * ‖y‖) * ‖move y g‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (act hB (move y g)) (move y (act hB g)),
        act_ae hB (move y g), move_ae y g, move_ae y (act hB g), hm.ae (act_ae hB g),
        hm.ae hg] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, h3, h4, h5]
      by_cases h : x + y ∈ patch n r
      · have hx : x ∈ patch n (3 * r) := by
          have hnorm := norm_sub_le (x + y) y
          rw [add_sub_cancel_right] at hnorm
          exact ⟨by linarith [h.1], by simpa only [inner_add_right, hy, add_zero] using h.2⟩
        have hxy : x + y ∈ patch n (3 * r) := ⟨by linarith [h.1], h.2⟩
        have hm' := hL.dist_le_mul x hx _ hxy
        rw [dist_eq_norm, dist_self_add_right] at hm'
        rw [← sub_apply]
        exact ((B x - B (x + y)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))
      · simp [h6 h]
    _ = _ := by rw [LinearIsometry.norm_map]; ring

private lemma times_shift {G : E d → E d} (hG : MemLp G ∞ volume) {L : NNReal}
    (hL : LipschitzWith L G) (g : Fields d ℝ) (y : E d) :
    ‖move y (times hG g) - times hG (move y g)‖ ≤ L * ‖g‖ * ‖y‖ := by
  have hm := (measurePreserving_add_right volume y).quasiMeasurePreserving
  calc
    _ ≤ (L * ‖y‖) * ‖move y g‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (move y (times hG g)) (times hG (move y g)),
        times_ae hG (move y g), move_ae y g, move_ae y (times hG g), hm.ae (times_ae hG g)]
        with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, ← smul_sub, norm_smul, mul_comm]
      have h := hL.dist_le_mul (x + y) x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by rw [LinearIsometry.norm_map]; ring

private lemma vector_shift {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    {L : NNReal} (hL : LipschitzOnWith L B (patch n (3 * r))) (hr : 0 < r)
    {G : E d → E d} (hG : MemLp G ∞ volume) {K : NNReal} (hK : LipschitzWith K G)
    (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U))
    (hsupp : ∀ᵐ x, x ∉ patch n r → times hG u.fst x = 0) :
    ∃ C ≥ (0 : ℝ), ∀ y : E d, ⟪n, y⟫ = 0 → ‖y‖ ≤ r →
      ‖move y (act hB (times hG u.fst)) - act hB (times hG u.fst)‖ ≤ C * ‖y‖ := by
  let T := times hG
  let H := act hB
  let g := T u.fst
  refine ⟨L * ‖g‖ + ‖H‖ * (K * ‖u.fst‖ + ‖T‖ * ‖u.snd‖), by positivity, ?_⟩
  intro y hy hs
  have ht := value_shift hu hc y
  have hg : ‖move y g - g‖ ≤ (K * ‖u.fst‖ + ‖T‖ * ‖u.snd‖) * ‖y‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (move y g) (T (move y u.fst)) g
    apply h.trans
    rw [add_mul]
    apply add_le_add (times_shift hG hK u.fst y)
    change ‖T _ - T _‖ ≤ _
    rw [← map_sub]
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg T)).trans_eq
      (by ring))
  change ‖move y (H g) - H g‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (H (move y g)) _).trans
  rw [add_mul]
  apply add_le_add
  · rw [norm_sub_rev]; exact op_error hB hL hy hr hs g hsupp
  · rw [← map_sub]
    exact (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hg (norm_nonneg H)).trans_eq
      (by ring))

private lemma local_derivative {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    {L : NNReal} (hL : LipschitzOnWith L B (patch n (3 * r))) (hα : 0 < α) (hr : 0 < r)
    (hell : ∀ z ∈ zeroTrace (patch n (2 * r)), α * ‖z.snd‖ ^ 2 ≤ ⟪act hB z.snd, z.snd⟫)
    (hw : w ∈ zeroTrace (patch n r))
    (he : ∀ z ∈ zeroTrace (patch n (3 * r)), ⟪act hB w.snd, z.snd⟫ = ⟪f, z.fst⟫ + ⟪F, z.snd⟫)
    (hF : ∃ C ≥ (0 : ℝ), ∀ y : E d, ⟪n, y⟫ = 0 → ‖y‖ ≤ r → ‖move y F - F‖ ≤ C * ‖y‖)
    (hv : ⟪n, v⟫ = 0) :
    ∃ z ∈ zeroTrace (patch n (2 * r)), ⇑z.fst =ᵐ[volume] fun x => ⟪v, w.snd x⟫ := by
  obtain ⟨C, hC, h⟩ := hF
  let K := max C (L * ‖w.snd‖)
  apply tangent_from_bound (M := (‖f‖ + 2 * K) / α) hr hv hw
  intro y hy hs
  apply difference_bound hα hy hs hw hell he (hC.trans (le_max_left _ _))
  · exact (h y hy hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h0 : ∀ᵐ x, x ∉ patch n r → w.snd x = 0 :=
      (zero_outside hw).mono fun _ h hx => (h hx).2
    exact (op_error hB hL hy hr hs w.snd h0).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma localized {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    {L : NNReal} (hL : LipschitzOnWith L B (patch n (3 * r))) (hα : 0 < α) (hr : 0 < r)
    (hell : ∀ z ∈ zeroTrace (patch n (2 * r)), α * ‖z.snd‖ ^ 2 ≤ ⟪act hB z.snd, z.snd⟫)
    (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U))
    (hU : ∀ x, ‖x‖ < 3 * r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫))
    (he : ∀ z ∈ zeroTrace (patch n (3 * r)), ⟪act hB u.snd, z.snd⟫ = ⟪f, z.fst⟫)
    (hv : ⟪n, v⟫ = 0) : ∃ z ∈ zeroTrace (patch n (2 * r)),
      ∀ᵐ x, ‖x‖ < r / 4 → z.fst x = ⟪v, u.snd x⟫ := by
  let φ : ContDiffBump (0 : E d) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hs : ContDiff ℝ ∞ (⇑φ) := φ.contDiff
  have hχ : MemLp (⇑φ) ∞ volume :=
    φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport volume
  have hgc : HasCompactSupport (gradient (⇑φ)) := by
    refine HasCompactSupport.intro φ.hasCompactSupport fun x hx => ?_
    rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hgs : ContDiff ℝ 1 (gradient (⇑φ)) := by
    exact (InnerProductSpace.toDual ℝ (E d)).symm.toContinuousLinearEquiv.contDiff.comp
      (hs.fderiv_right (by simp))
  have hg : MemLp (gradient (⇑φ)) ∞ volume :=
    hgs.continuous.memLp_top_of_hasCompactSupport hgc volume
  obtain ⟨K, hK⟩ := hgs.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  have hsub : tsupport (⇑φ) ∩ U ⊆ patch n r := by
    rintro x ⟨hx, hxU⟩
    rw [φ.tsupport_eq, mem_closedBall_zero_iff] at hx
    change ‖x‖ ≤ r / 2 at hx
    exact ⟨by linarith, (hU _ (by linarith)).mp hxU⟩
  have hzero : ∀ᵐ x, x ∉ patch n r → times hg u.fst x = 0 := by
    filter_upwards [times_ae hg u.fst, zero_outside hu] with x hx hz hnot
    rw [hx]
    by_cases hu' : x ∈ U
    · have hn : x ∉ tsupport (⇑φ) := fun h => hnot (hsub ⟨h, hu'⟩)
      rw [gradient, fderiv_of_notMem_tsupport ℝ hn, map_zero, smul_zero]
    rw [(hz hu').1, zero_smul]
  have hlocal : ∃ b : Fields d ℝ, ∀ z ∈ zeroTrace (patch n (3 * r)),
      ⟪act hB (cutoff hχ hg u).snd, z.snd⟫ = ⟪b, z.fst⟫ + ⟪act hB (times hg u.fst), z.snd⟫ :=
    local_equation hB hχ hg hs he
  obtain ⟨b, hb⟩ := hlocal
  obtain ⟨z, hz, hze⟩ := local_derivative hB hL hα hr hell (cutoff_mem hχ hg hs hsub hu) hb
    (vector_shift hB hL hr hg hK hu hc hzero) hv
  refine ⟨z, hz, ?_⟩
  filter_upwards [hze, cutoff_ae hχ hg u] with x hx hx' hxr
  have h1 := φ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hxr)
  rw [hx, hx', h1.eq_of_nhds, h1.gradient_eq]
  simp [gradient]

private lemma positive_form {B : E d → E d →L[ℝ] E d} (hB : MemLp B ∞ volume)
    (hell : ∀ x ∈ U, ∀ v, α * ‖v‖ ^ 2 ≤ ⟪B x v, v⟫) (hz : z ∈ zeroTrace U) :
    α * ‖z.snd‖ ^ 2 ≤ ⟪act hB z.snd, z.snd⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _)
  filter_upwards [act_ae hB z.snd, zero_outside hz] with x hx h
  rw [hx, real_inner_self_eq_norm_sq]
  by_cases hy : x ∈ U
  · exact hell _ hy _
  simp [(h hy).2]

private lemma truncated_eq {A B : E d → E d →L[ℝ] E d} {b : E d → ℝ}
    (hA : MemLp A ∞ volume) (hB : EqOn A B U) (hf : ∀ᵐ x, x ∈ U → f x = b x)
    (hz : z ∈ zeroTrace U)
    (he : (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x) :
    ⟪act hA u.snd, z.snd⟫ = ⟪f, z.fst⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (he.trans (integral_congr_ae ?_))
  · filter_upwards [act_ae hA u.snd, zero_outside hz] with x hx h
    by_cases hmem : x ∈ U
    · rw [hx, hB hmem]
    simp [(h hmem).2]
  · filter_upwards [hf, zero_outside hz] with x hx h
    rw [Real.inner_apply]
    by_cases hmem : x ∈ U
    · rw [hx hmem]
    simp [(h hmem).1]

/-- In a domain agreeing with the flat side (or full ball when `n = 0`) up to radius `3r`,
let a zero-trace jet solve the weak diffusion equation there with square-integrable scalar
load and a Lipschitz matrix field of ellipticity `α > 0`. If `r > 0` and the domain has compact
closure, each tangential component of the weak gradient is the value of a zero-trace jet on
the `2r` patch, almost everywhere inside the `r/4` ball. -/
public theorem tangent_jet {B : E d → E d →L[ℝ] E d} {b : E d → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L B (patch n (3 * r))) (hα : 0 < α) (hr : 0 < r)
    (hell : ∀ x ∈ patch n (3 * r), ∀ w, α * ‖w‖ ^ 2 ≤ ⟪B x w, w⟫)
    (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U))
    (hU : ∀ x, ‖x‖ < 3 * r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫))
    (hb : MemLp b 2 (volume.restrict (patch n (3 * r))))
    (he : ∀ z ∈ zeroTrace (patch n (3 * r)),
      (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x)
    (hv : ⟪n, v⟫ = 0) : ∃ z ∈ zeroTrace (patch n (2 * r)),
      ∀ᵐ x, ‖x‖ < r / 4 → z.fst x = ⟪v, u.snd x⟫ := by
  let S := patch n (3 * r)
  have hs := (open_patch n (3 * r)).measurableSet
  let A := S.indicator B
  have hAB : EqOn A B S := fun _ h => indicator_of_mem h _
  have hm : MemLp A ∞ volume := by
    have hn : S.Nonempty := by
      by_contra h
      have hp := scale_pos n (by positivity : 0 < 3 * r)
      have h0 := not_nonempty_iff_eq_empty.mp h
      change 0 < scale S at hp
      simp [scale, h0] at hp
    obtain ⟨p, hp⟩ := hn
    have hm' : MemLp B ∞ (volume.restrict S) := by
      apply memLp_top_of_bound (hL.continuousOn.aestronglyMeasurable hs)
        (L * (6 * r) + ‖B p‖)
      filter_upwards [ae_restrict_mem hs] with x hx
      have h := hL.dist_le_mul x hx p hp
      rw [dist_eq_norm, dist_eq_norm] at h
      have hd : ‖x - p‖ ≤ 6 * r := by linarith [hx.1, hp.1, norm_sub_le x p]
      linarith [norm_sub_norm_le (B x) (B p), mul_le_mul_of_nonneg_left hd L.coe_nonneg]
    exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hm'
  have hLip : LipschitzOnWith L A S := by
    intro x hx y hy
    rw [hAB hx, hAB hy]
    exact hL hx hy
  have hbp : MemLp (S.indicator b) 2 volume :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hb
  have hbe : ∀ᵐ x, x ∈ S → hbp.toLp _ x = b x := by
    filter_upwards [hbp.coeFn_toLp] with x hx hxS
    rw [hx, indicator_of_mem hxS]
  refine localized (u := u) (f := hbp.toLp _) hm hLip hα hr ?_ hu hc ?_ ?_ hv
  · intro z hz
    apply positive_form hm _ hz
    intro x hx
    have hx' : x ∈ S := ⟨by linarith [hx.1], hx.2⟩
    rw [hAB hx']
    exact hell _ hx'
  · exact hU
  · exact fun z hz => truncated_eq hm hAB hbe hz (he z hz)

section Differentiate

variable {W O : Set (E d)} {B : E d → E d →L[ℝ] E d} {ψ : E d → ℝ}

private def dirTest (v : E d) (ψ : E d → ℝ) := fun x => fderiv ℝ ψ x v

private lemma tested_dirTest (hψ : IsTestFunctionOn O ψ) (v : E d) :
    IsTestFunctionOn O (dirTest v ψ) :=
  ⟨(hψ.1.fderiv_right (by simp)).clm_apply contDiff_const, hψ.2.1.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ _).trans hψ.2.2⟩

private lemma dirTest_deriv (hψ : ContDiff ℝ 2 ψ) (x v w : E d) :
    fderiv ℝ (dirTest v ψ) x w = fderiv ℝ (fderiv ℝ ψ) x w v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  unfold dirTest
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const v)]
  simp

private lemma mixed (hu : u ∈ zeroTrace U) (hw : w ∈ zeroTrace W)
    (hv : ∀ᵐ x, x ∈ O → w.fst x = ⟪v, u.snd x⟫)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) (a : E d) :
    (∫ x, ⟪a, w.snd x⟫ * χ x) = -∫ x, ⟪a, u.snd x⟫ * fderiv ℝ χ x v := by
  have hd (z : E d) : ContDiff ℝ 1 (dirTest z χ) :=
    (hχ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have HP := weak_c1 hu (dirTest a χ) (hd a) (hc.fderiv_apply ℝ _) v
  have HQ := weak_c1 hu (dirTest v χ) (hd v) (hc.fderiv_apply ℝ _) a
  have he (x : E d) : fderiv ℝ (dirTest a χ) x v = fderiv ℝ (dirTest v χ) x a := by
    rw [dirTest_deriv hχ, dirTest_deriv hχ, (hχ.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  simp_rw [he] at HP
  rw [weak_c1 hw χ (hχ.of_le (by norm_num)) hc a]
  apply congrArg Neg.neg
  refine Eq.trans (integral_congr_ae ?_) (HP.trans HQ.symm)
  filter_upwards [hv] with x hx
  by_cases h : x ∈ tsupport χ
  · rw [hx (hs h)]; rfl
  · simp [dirTest, fderiv_of_notMem_tsupport ℝ h]

private def fluxTest (B : E d → E d →L[ℝ] E d) (ψ : E d → ℝ) (a x : E d) :=
  fderiv ℝ ψ x (B x a)

private lemma fluxTest_supp (B : E d → E d →L[ℝ] E d) (a : E d) :
    tsupport (fluxTest B ψ a) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by rw [fluxTest, fderiv_of_notMem_tsupport ℝ hn]; rfl)

private lemma fluxTest_smooth (ho : IsOpen O) (hB : ContDiffOn ℝ 2 B O)
    (hψ : IsTestFunctionOn O ψ) (a : E d) : ContDiff ℝ 2 (fluxTest B ψ a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ψ
  · have hb := hB.contDiffAt (ho.mem_nhds (hψ.2.2 hx))
    have hd : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ.1.fderiv_right (by simp)
    exact hd.contDiffAt.clm_apply (hb.clm_apply contDiffAt_const)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (fluxTest_supp B a ht)))

private lemma fluxTest_deriv (ho : IsOpen O) (hB : ContDiffOn ℝ 2 B O)
    (hψ : IsTestFunctionOn O ψ) (a v x : E d) :
    fderiv ℝ (fluxTest B ψ a) x v = fderiv ℝ (dirTest v ψ) x (B x a) +
      fderiv ℝ ψ x (fderiv ℝ B x v a) := by
  by_cases hx : x ∈ tsupport ψ
  · have hb := (hB.contDiffAt (ho.mem_nhds (hψ.2.2 hx))).differentiableAt (by norm_num)
    have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.1.fderiv_right (by simp)
    have he := (hψ.1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    unfold fluxTest
    rw [fderiv_clm_apply (hd.differentiable (by simp) x)
      (hb.clm_apply (differentiableAt_const a)), fderiv_clm_apply hb (differentiableAt_const a),
      dirTest_deriv (hψ.1.of_le (by simp)), he.eq (B x a) v]
    simp [add_comm]
  · have ht : x ∉ tsupport (fluxTest B ψ a) := fun h => hx (fluxTest_supp B a h)
    have ht' : x ∉ tsupport (dirTest v ψ) :=
      fun h => hx (tsupport_fderiv_apply_subset (f := ψ) ℝ v h)
    simp [fderiv_of_notMem_tsupport ℝ ht, fderiv_of_notMem_tsupport ℝ ht',
      fderiv_of_notMem_tsupport ℝ hx]

private lemma mixed_flux (hu : u ∈ zeroTrace U) (hw : w ∈ zeroTrace W)
    (hv : ∀ᵐ x, x ∈ O → w.fst x = ⟪v, u.snd x⟫)
    (ho : IsOpen O) (hB : ContDiffOn ℝ 2 B O) (hψ : IsTestFunctionOn O ψ) :
    (∫ x, fderiv ℝ ψ x (B x (w.snd x))) =
      -∫ x, fderiv ℝ (dirTest v ψ) x (B x (u.snd x)) +
        fderiv ℝ ψ x (fderiv ℝ B x v (u.snd x)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let φ := fun i => fluxTest B ψ (b i)
  have hs (i) : ContDiff ℝ 2 (φ i) := fluxTest_smooth ho hB hψ _
  have hc (i) : HasCompactSupport (φ i) := hψ.2.1.of_isClosed_subset
    (isClosed_tsupport _) (fluxTest_supp _ _)
  have hi (i) := mixed hu hw hv (hs i) (hc i) ((fluxTest_supp B (b i)).trans hψ.2.2) (b i)
  have h1 (i) : Integrable (fun x => ⟪b i, w.snd x⟫ * φ i x) :=
    ((innerSL ℝ (b i)).comp_memLp w.snd).integrable_mul
      ((hs i).continuous.memLp_of_hasCompactSupport (p := 2) (hc i))
  have h2 (i) : Integrable (fun x => ⟪b i, u.snd x⟫ * fderiv ℝ (φ i) x v) :=
    ((innerSL ℝ (b i)).comp_memLp u.snd).integrable_mul
      (Continuous.memLp_of_hasCompactSupport (p := 2)
        (((hs i).continuous_fderiv (by norm_num)).clm_apply continuous_const)
        ((hc i).fderiv_apply ℝ v))
  have hsum (a : E d) (T : E d →L[ℝ] ℝ) : ∑ i, ⟪b i, a⟫ * T (b i) = T a := by
    simpa only [map_sum, OrthonormalBasis.repr_apply_apply, map_smul, smul_eq_mul]
      using congrArg T (b.sum_repr a)
  have hsum' (x : E d) : fderiv ℝ ψ x (B x (w.snd x)) =
      ∑ i, ⟪b i, w.snd x⟫ * φ i x := (hsum (w.snd x) ((fderiv ℝ ψ x).comp (B x))).symm
  simp_rw [hsum']
  rw [integral_finsetSum _ fun i _ => h1 i]
  simp_rw [hi]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => h2 i]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with x
  simp only [φ, fluxTest_deriv ho hB hψ, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (hsum (u.snd x) ((fderiv ℝ (dirTest v ψ) x).comp (B x)))
    (hsum (u.snd x) ((fderiv ℝ ψ x).comp (fderiv ℝ B x v)))

private lemma compact_pair {P : E d → E d} (hp : MemLp P 2 (volume.restrict O))
    (hψ : IsTestFunctionOn O ψ) : Integrable fun x => fderiv ℝ ψ x (P x) := by
  have hD := (hψ.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (p := 2) (μ := volume.restrict O) (hψ.2.1.fderiv ℝ)
  have h : IntegrableOn (fun x => fderiv ℝ ψ x (P x)) O := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).memLp_of_bilin 1 hp hD)
  refine h.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from fun hs => hx (hψ.2.2 hs))]
  rfl

private lemma smooth_equation {b : E d → ℝ}
    (h : ∀ z ∈ zeroTrace O, (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x)
    (hψ : IsTestFunctionOn O ψ) :
    (∫ x, fderiv ℝ ψ x (B x (u.snd x))) = ∫ x, b x * ψ x := by
  obtain ⟨z, hz, he, hg⟩ := test_mem hψ
  refine Eq.trans (integral_congr_ae ?_) ((h z hz).trans (integral_congr_ae ?_))
  · filter_upwards [hg] with x hx
    rw [hx, real_inner_comm, inner_gradient_left]
  · filter_upwards [he] with x hx; rw [hx]

private lemma extend_test {P : E d → E d} (ho : IsOpen O)
    (hp : MemLp P 2 (volume.restrict O))
    (he : ∀ ψ, IsTestFunctionOn O ψ → (∫ x, fderiv ℝ ψ x (P x)) = 0) :
    ∀ z ∈ zeroTrace O, (∫ x, ⟪P x, z.snd x⟫) = 0 := by
  have hm : MemLp (O.indicator P) 2 volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hp
  let p := hm.toLp _
  have h1 (z : Jet d) (hz : z ∈ zeroTrace O) : (∫ x, ⟪P x, z.snd x⟫) = ⟪p, z.snd⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [zero_outside hz, hm.coeFn_toLp] with x hx he'
    by_cases h : x ∈ O
    · rw [show p x = _ from he', indicator_of_mem h]
    simp [(hx h).2]
  intro z hz
  rw [h1 z hz]
  apply closure_minimal (s := (testGraph O : Set (Jet d)))
    (t := {z | ⟪p, z.snd⟫ = 0}) _ (isClosed_eq (continuous_const.inner (𝕜 := ℝ)
      (WithLp.continuous_snd _ _ _)) continuous_const) hz
  intro y hy
  have h' := h1 y ((testGraph O).le_topologicalClosure hy)
  obtain ⟨φ, hφ, _, hg⟩ := hy
  refine h'.symm.trans (Eq.trans (integral_congr_ae ?_) (he _ hφ))
  filter_upwards [hg] with x hx
  rw [hx, real_inner_comm, inner_gradient_left]

private lemma bounded_product {G : E d → E d}
    (hB : MemLp B ⊤ (volume.restrict O)) (hg : MemLp G 2 (volume.restrict O)) :
    MemLp (fun x => B x (G x)) 2 (volume.restrict O) :=
  (ContinuousLinearMap.apply ℝ (E d)).memLp_of_bilin 2 hg hB

/-- Differentiate the weak equation along `v` on an open patch `O`. Suppose `u` and `w` are
zero-trace jets, with the value of `w` equal almost everywhere on `O` to the `v` component
of the gradient of `u`. Taking `-b v - (Dᵥ B) ∇u` as the vector load `P` almost everywhere on
`O` gives the differentiated identity for every zero-trace test on `O`. Here `B` is `C²` and
essentially bounded on `O`, its derivative in direction `v` is essentially bounded there, and
`b` is square integrable there. -/
public theorem differentiate {b : E d → ℝ} {P : E d → E d}
    (hu : u ∈ zeroTrace U) (hw : w ∈ zeroTrace W) (ho : IsOpen O)
    (hv : ∀ᵐ x, x ∈ O → w.fst x = ⟪v, u.snd x⟫)
    (hB : ContDiffOn ℝ 2 B O) (hm : MemLp B ⊤ (volume.restrict O))
    (hd : MemLp (fun x => fderiv ℝ B x v) ⊤ (volume.restrict O))
    (hb : MemLp b 2 (volume.restrict O))
    (hP : ∀ᵐ x, x ∈ O → P x = -(b x • v) - (fderiv ℝ B x v) (u.snd x))
    (he : ∀ z ∈ zeroTrace O, (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x) :
    ∀ z ∈ zeroTrace O, (∫ x, ⟪B x (w.snd x) - P x, z.snd x⟫) = 0 := by
  have hu' := (Lp.memLp u.snd).mono_measure (Measure.restrict_le_self (s := O))
  have hw' := (Lp.memLp w.snd).mono_measure (Measure.restrict_le_self (s := O))
  have h1 := bounded_product hm hu'
  have h2 := bounded_product hd hu'
  have h3 := bounded_product hm hw'
  have h4 : MemLp (fun x => b x • v) 2 (volume.restrict O) :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hb
  have hp : MemLp P 2 (volume.restrict O) := by
    apply (h4.neg.sub h2).ae_eq
    filter_upwards [ae_restrict_of_ae hP, ae_restrict_mem ho.measurableSet] with x hx hx'
    exact (hx hx').symm
  apply extend_test ho (h3.sub hp)
  intro φ hφ
  have hvφ := tested_dirTest hφ v
  have hmix := mixed_flux hu hw hv ho hB hφ
  have hi := compact_pair h2 hφ
  have hj := compact_pair h4 hφ
  have heq := smooth_equation he hvφ
  rw [integral_add (compact_pair h1 hvφ) hi, heq] at hmix
  have hc : (∫ x, fderiv ℝ φ x (P x)) =
      -∫ x, fderiv ℝ φ x (b x • v) + fderiv ℝ φ x (fderiv ℝ B x v (u.snd x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hP] with x hx
    by_cases h : x ∈ O
    · rw [hx h, map_sub, map_neg]; ring
    simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h' => h (hφ.2.2 h'))]
  rw [integral_add hj hi] at hc
  simp only [map_smul, smul_eq_mul] at hc
  simp only [Pi.sub_apply, map_sub]
  rw [integral_sub (compact_pair h3 hφ) (compact_pair hp hφ), hmix, hc]
  simp [dirTest]

end Differentiate

section Higher

variable {B : E d → E d →L[ℝ] E d} {b : E d → ℝ} {g : E d → E d}

/-- The open patch lies in the closed cap with the same radius and normal. -/
public lemma patch_cap (n : E d) (r : ℝ) : patch n r ⊆ cap n r := fun _ h =>
  ⟨h.1.le, h.2.elim (fun he => by simp [he]) (fun he => he.le)⟩

/-- Within derivatives are unique on a positive-radius closed cap. -/
public lemma unique_cap (n : E d) (hr : 0 < r) : UniqueDiffOn ℝ (cap n r) := by
  apply uniqueDiffOn_convex (cap_convex n r)
  have hp : 0 < volume.real (patch n r) := Real.sqrt_pos.mp (scale_pos n hr)
  have hn : volume (patch n r) ≠ 0 := by intro h; simp [measureReal_def, h] at hp
  exact (nonempty_of_measure_ne_zero hn).mono
    ((open_patch n r).subset_interior_iff.mpr (patch_cap n r))

private lemma cap_mem {V : Type} [NormedAddCommGroup V] {G : E d → V}
    (hc : ContinuousOn G (cap n r)) (hs : s ≤ r) (p : ENNReal) :
    MemLp G p (volume.restrict (patch n s)) := by
  have : IsFiniteMeasure (volume.restrict (patch n s)) := by
    have hh : patch n s ⊆ ball 0 s := fun _ h => mem_ball_zero_iff.mpr h.1
    exact ⟨by rw [Measure.restrict_apply_univ]
              exact (measure_mono hh).trans_lt measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := (cap_compact _ _).exists_bound_of_continuousOn hc
  have hsub := (patch_cap n s).trans (cap_mono hs n)
  exact MemLp.of_bound ((hc.mono hsub).aestronglyMeasurable (open_patch n s).measurableSet)
    C ((ae_restrict_mem (open_patch n s).measurableSet).mono fun x hx => hC x (hsub hx))

private def coeffD (B : E d → E d →L[ℝ] E d) (n : E d) (r : ℝ) (v x : E d) :=
  fderivWithin ℝ B (cap n r) x v

private lemma coeffD_smooth (hr : 0 < r) (hB : ContDiffOn ℝ 2 B (cap n r)) (v : E d) :
    ContDiffOn ℝ 1 (coeffD B n r v) (cap n r) :=
  (hB.fderivWithin (unique_cap n hr) (by norm_num)).clm_apply contDiffOn_const

private lemma coeffD_eq (v : E d) {x : E d} (hx : x ∈ patch n r) :
    coeffD B n r v x = fderiv ℝ B x v := by
  rw [coeffD, fderivWithin_of_mem_nhds (mem_of_superset ((open_patch n r).mem_nhds hx)
    (patch_cap _ _))]

private def vectorLoad (b : E d → ℝ) (g : E d → E d) (T : E d → E d →L[ℝ] E d) (v x : E d) :=
  -(b x • v) - T x (g x)

private lemma load_modulus {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb : ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖b x - b y‖ ≤ M * √(dist x y))
    (hg : ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖g x - g y‖ ≤ N * √(dist x y))
    {T : E d → E d →L[ℝ] E d} (hT : ContDiffOn ℝ 1 T (cap n r)) (v : E d) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ cap n r, ∀ y ∈ cap n r,
      ‖vectorLoad b g T v y - vectorLoad b g T v x‖ ≤ K * √(dist y x) := by
  obtain ⟨H, hH, hh⟩ := modulus hT
  obtain ⟨P, hP⟩ := (cap_compact n r).exists_bound_of_continuousOn hT.continuousOn
  obtain ⟨Q, hQ⟩ := (cap_compact n r).exists_bound_of_continuousOn (continuous_of_modulus hg)
  refine ⟨M * ‖v‖ + (|P| * N + H * |Q|), by positivity, ?_⟩
  intro x hx y hy
  have h1 : ‖(b x - b y) • v‖ ≤ M * √(dist y x) * ‖v‖ := by
    rw [norm_smul, dist_comm]; gcongr; exact hb x hx y hy
  have h2 : ‖T x (g x - g y)‖ ≤ |P| * (N * √(dist y x)) := by
    apply ((T x).le_opNorm _).trans
    rw [dist_comm]
    exact mul_le_mul ((hP x hx).trans (le_abs_self _)) (hg x hx y hy) (norm_nonneg _) (abs_nonneg _)
  have h3 : ‖(T x - T y) (g y)‖ ≤ H * √(dist y x) * |Q| :=
    ((T x - T y).le_opNorm _).trans (mul_le_mul (hh x hx y hy) ((hQ y hy).trans (le_abs_self _))
      (norm_nonneg _) (by positivity))
  rw [show vectorLoad b g T v y - vectorLoad b g T v x =
      (b x - b y) • v + (T x (g x - g y) + (T x - T y) (g y)) by
    simp only [vectorLoad, sub_smul, map_sub, sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add h1 ((norm_add_le _ _).trans
    (add_le_add h2 h3))).trans_eq (by ring))

private lemma load_equation {W : Set (E d)} (hr : 0 < r) (hs : s ≤ r)
    (hu : u ∈ zeroTrace U) (hw : w ∈ zeroTrace W)
    (hv : ∀ᵐ x, ‖x‖ < s → w.fst x = ⟪v, u.snd x⟫)
    (hB : ContDiffOn ℝ 2 B (cap n r)) (hb : ContinuousOn b (cap n r))
    (hg : ∀ᵐ x, x ∈ cap n r → u.snd x = g x)
    (he : ∀ z ∈ zeroTrace (patch n s), (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x) :
    ∀ z ∈ zeroTrace (patch n s),
      (∫ x, ⟪B x (w.snd x) - vectorLoad b g (coeffD B n r v) v x, z.snd x⟫) = 0 := by
  have hsub := (patch_cap n s).trans (cap_mono hs n)
  have hD := (coeffD_smooth hr hB v).continuousOn
  have heq (x : E d) (hx : x ∈ patch n s) : coeffD B n r v x = fderiv ℝ B x v :=
    coeffD_eq v ⟨hx.1.trans_le hs, hx.2⟩
  apply differentiate hu hw (open_patch n s) (hv.mono fun _ h hx => h hx.1)
    (hB.mono hsub) (cap_mem hB.continuousOn hs ⊤) _ (cap_mem hb hs 2) _ he
  · apply (cap_mem hD hs ⊤).ae_eq
    filter_upwards [ae_restrict_mem (open_patch n s).measurableSet] with x hx using heq x hx
  · filter_upwards [hg] with x hx hxs
    rw [vectorLoad, heq _ hxs, hx (hsub hxs)]

private lemma c1_of_estimate {H : ℝ} {p : E d → ℝ} {G : E d → E d}
    (hs : 0 < s) (hl : s ≤ r) (hw : w ∈ zeroTrace (patch n r))
    (hH : 0 ≤ H) (hp : ContinuousOn p (cap n s))
    (hp' : ∀ᵐ x, x ∈ patch n s → w.fst x = p x)
    (hG : ∀ᵐ x, x ∈ cap n s → w.snd x = G x)
    (h1 : ∀ x ∈ cap n s, ‖G x‖ ≤ H)
    (h2 : ∀ x ∈ cap n s, ∀ y ∈ cap n s, ‖G x - G y‖ ≤ H * √(dist x y)) :
    ContDiffOn ℝ 1 p (closure (patch n (s / 4))) := by
  have hU : ∀ x, ‖x‖ < s → (x ∈ patch n r ↔ n = 0 ∨ 0 < ⟪n, x⟫) := fun x hx =>
    ⟨fun h => h.2, fun h => ⟨hx.trans_le hl, h⟩⟩
  obtain ⟨f, hf, _, _, hc, _⟩ := value_on_patch hs hH hw hU (continuous_of_modulus h2) h1 hG
  have hsub : patch n (s / 4) ⊆ patch n s := fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hcl := closure_minimal (hsub.trans (patch_cap _ _)) (cap_compact _ _).isClosed
  have he : EqOn p f (patch n (s / 4)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (open_patch _ _)
      (hp.mono (hsub.trans (patch_cap _ _))) (hc.continuousOn.mono subset_closure)
    filter_upwards [ae_restrict_mem (open_patch n (s / 4)).measurableSet,
      ae_restrict_of_ae hp', ae_restrict_of_ae hf] with x hx h h'
    exact (h (hsub hx)).symm.trans h'
  exact hc.congr (he.of_subset_closure (hp.mono hcl) hc.continuousOn subset_closure Subset.rfl)

private lemma tangent_load {M N : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hB : ContDiffOn ℝ 2 B (cap n r)) (hbc : ContinuousOn b (cap n r))
    (hb : ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖b x - b y‖ ≤ M * √(dist x y))
    (hg : ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖g x - g y‖ ≤ N * √(dist x y))
    (hu : u ∈ zeroTrace U) (hw : w ∈ zeroTrace (patch n (2 * (r / 4))))
    (hv : ∀ᵐ x, ‖x‖ < r / 4 / 4 → w.fst x = ⟪v, u.snd x⟫)
    (hgu : ∀ᵐ x, x ∈ cap n r → u.snd x = g x)
    (he : ∀ z ∈ zeroTrace (patch n r), (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x)
    {t : ℝ} (ht' : 2 * t ≤ r / 4 / 4) :
    ∃ (P : E d → E d) (K : ℝ), 0 ≤ K ∧ ContinuousOn P (cap n (2 * t)) ∧
      (∀ x ∈ cap n (2 * t), ∀ y ∈ cap n (2 * t), ‖P y - P x‖ ≤ K * √(dist y x)) ∧
      ∀ z ∈ zeroTrace (patch n (2 * t)),
        (∫ x, ⟪B x (w.snd x) - P x, z.snd x⟫) = 0 := by
  have hle : 2 * t ≤ r := by linarith
  have hsub := cap_mono hle n
  have hT := coeffD_smooth hr hB v
  have hgc := continuous_of_modulus hg
  obtain ⟨H, hH, hm⟩ := load_modulus hM hN hb hg hT v
  refine ⟨vectorLoad b g (coeffD B n r v) v, H, hH, ?_,
    fun x hx y hy => hm x (hsub hx) y (hsub hy), ?_⟩
  · exact ((hbc.smul continuousOn_const).neg.sub (hT.continuousOn.clm_apply hgc)).mono hsub
  · exact load_equation hr hle hu hw (hv.mono fun _ h hx => h (hx.trans_le ht')) hB hbc hgu
      (fun z hz => he z (patch_sub hle hz))

/-- On a ball or flat half-ball of radius `r > 0` in positive dimension, suppose the scalar
load and a representative of the weak gradient have square-root moduli on the closed cap.
The `C²` matrix there has ellipticity `α > 0` and the form `S S†` with the norms of `S` and
`S⁻¹` bounded by `L > 0`.
For a zero-trace jet on a domain with compact closure agreeing with the specified side there
and solving the equation on the patch, every tangential component of the representative
is `C¹` on the closure of one smaller patch. The normal is zero or unit. -/
public theorem tangent_c1 (hd : 0 < d) (hn : n = 0 ∨ ‖n‖ = 1) (hr : 0 < r)
    {L M N : ℝ} (hL : 0 < L) (hα : 0 < α) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hB : ContDiffOn ℝ 2 B (cap n r))
    (hS : ∀ x ∈ cap n r, ∃ S : E d ≃L[ℝ] E d, ‖(S : E d →L[ℝ] E d)‖ ≤ L ∧
      ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L ∧ B x = (S : E d →L[ℝ] E d).comp
        (ContinuousLinearMap.adjoint (S : E d →L[ℝ] E d)))
    (hell : ∀ x ∈ cap n r, ∀ v, α * ‖v‖ ^ 2 ≤ ⟪B x v, v⟫)
    (hbc : ContinuousOn b (cap n r))
    (hb : ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖b x - b y‖ ≤ M * √(dist x y))
    (hg : ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖g x - g y‖ ≤ N * √(dist x y))
    (hu : u ∈ zeroTrace U) (hc : IsCompact (closure U))
    (hU : ∀ x, ‖x‖ < r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫))
    (hgu : ∀ᵐ x, x ∈ cap n r → u.snd x = g x)
    (he : ∀ z ∈ zeroTrace (patch n r), (∫ x, ⟪B x (u.snd x), z.snd x⟫) = ∫ x, b x * z.fst x) :
    ∃ s ∈ Ioo 0 r, ∀ v : E d, ⟪n, v⟫ = 0 →
      ContDiffOn ℝ 1 (fun x => ⟪v, g x⟫) (closure (patch n s)) := by
  obtain ⟨K, hK, hm⟩ := modulus (hB.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  obtain ⟨R, hR, hest⟩ := gradient_estimate hd n hn hL hα hK
  let t := min R (r / 64)
  have ht : 0 < t := lt_min hR (by positivity)
  have htr : t ≤ r / 64 := min_le_right _ _
  have htr' : 2 * t ≤ r / 4 / 4 := by linarith
  have hsmall : 3 * (r / 4) ≤ r := by linarith
  have hsub := (patch_cap n _).trans (cap_mono hsmall n)
  obtain ⟨C, hC, hlocal⟩ := hest t ⟨ht, min_le_left _ _⟩
  obtain ⟨D, hD⟩ := hB.exists_lipschitzOnWith (by norm_num) (cap_convex n r) (cap_compact n r)
  refine ⟨t / 8 / 4, ⟨by positivity, by linarith⟩, ?_⟩
  intro v hv
  obtain ⟨w, hw, hwe⟩ := tangent_jet (r := r / 4) (hD.mono hsub) hα (by positivity)
    (fun x hx => hell _ (hsub hx)) hu hc (fun x hx => hU x (hx.trans_le hsmall))
    (cap_mem hbc hsmall 2) (fun z hz => he z (patch_sub hsmall hz)) hv
  obtain ⟨P, A, hA, hP, hP', heq⟩ := tangent_load hr hM hN hB hbc hb hg hu hw hwe hgu he htr'
  have hcap := cap_mono (by linarith : 2 * t ≤ r) n
  have hU' : ∀ y, ‖y‖ < 2 * t → (y ∈ patch n (2 * (r / 4)) ↔ n = 0 ∨ 0 < ⟪n, y⟫) :=
    fun _ hy => ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  obtain ⟨G, hGe, hGn, hGh⟩ := hlocal _ w B (fun _ => 0) P A (open_patch _ _)
    (compact_patch _ _) hw hA hU' (fun x hx => hS _ (hcap hx)) (fun x hx => hell _ (hcap hx))
    (hB.continuousOn.mono hcap) (fun x hx y hy => hm _ (hcap hx) _ (hcap hy))
    aestronglyMeasurable_const (Eventually.of_forall fun _ => by simpa using hA)
    hP hP' (by intro z hz; simpa using heq z hz)
  have hsub' := cap_mono (by linarith : t / 8 ≤ r) n
  apply c1_of_estimate (by positivity) (by linarith) hw (by positivity)
    ((innerSL ℝ v).continuous.comp_continuousOn ((continuous_of_modulus hg).mono hsub'))
    _ hGe (fun x hx => (hGn x hx).1) hGh
  filter_upwards [hwe, hgu] with x h1 h2 hx
  rw [h1 (by linarith [hx.1]), h2 (hsub' (patch_cap _ _ hx))]
  rfl

end Higher

end MathlibExt.Analysis.PDE.DirichletRegularity.Tangential
