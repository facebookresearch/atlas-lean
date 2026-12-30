/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Time
public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Product
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear evolution for the weak Fisher–KPP problem

Pair the equation against terminal primitives. The same energy estimate that gives
uniqueness bounds the functional on the image of the backward operator. Hahn–Banach
and Riesz representation then give an energy path. The time triangle identity identifies
the adjoint of the terminal integral, and the energy trace recovers the initial value.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {i : E →L[ℝ] F} {A : E →L[ℝ] E} {T K : ℝ}

/-- A symmetric nonnegative diffusion operator on a real Hilbert space. The squared
norm of the image under the continuous linear map `i` into a second real Hilbert space
plus `K` times the form controls the squared norm in the first space, with `K ≥ 0`. -/
public structure Diffusion (i : E →L[ℝ] F) (A : E →L[ℝ] E) (K : ℝ) : Prop where
  /-- Nonnegative comparison constant. -/
  nonneg : 0 ≤ K
  /-- The form is symmetric. -/
  symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫
  /-- The form is nonnegative. -/
  positive : ∀ x, 0 ≤ ⟪x, A x⟫
  /-- The form controls the part of the energy norm beyond the spatial `L²` norm. -/
  estimate : ∀ x, ‖x‖ ^ 2 ≤ ‖i x‖ ^ 2 + K * ⟪x, A x⟫

/-- A square-integrable path `u` in a real Hilbert space with a continuous trace `y` in
a second real Hilbert space on `[0,T]`. The trace agrees with `i u` almost everywhere,
starts at `x`, and its image under the adjoint of `i` has increments given by
integrating `f - A u`. -/
public structure Evolution (i : E →L[ℝ] F) (A : E →L[ℝ] E) (T : ℝ) (x : F)
    (f u : Lp E 2 (times T)) (y : ℝ → F) : Prop where
  /-- The trace is continuous including both endpoints. -/
  cont : ContinuousOn y (Icc 0 T)
  /-- The trace represents the values of the energy path almost everywhere. -/
  val : ∀ᵐ t ∂times T, y t = i (u t)
  /-- The initial value is attained. -/
  initial : y 0 = x
  /-- The integrated equation in the energy dual. -/
  equation : Primitive T (fun t => i.adjoint (y t)) (fun t => f t - A (u t))

variable {x x' : F} {f u f' u' : Lp E 2 (times T)} {y y' : ℝ → F}

/-- Subtraction of paths and data preserves the integrated linear equation. -/
public theorem Evolution.sub (h : Evolution i A T x f u y) (h' : Evolution i A T x' f' u' y') :
    Evolution i A T (x - x') (f - f') (u - u') (y - y') := by
  refine ⟨h.cont.sub h'.cont, ?_, by simp [h.initial, h'.initial], ?_⟩
  · filter_upwards [h.val, h'.val, Lp.coeFn_sub u u'] with t ht ht' hu
    simp only [Pi.sub_apply, ht, ht', hu, map_sub]
  intro a b ha hab hb
  have hm : volume.restrict (Ioc a b) ≤ times T := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
  have hi (f u : Lp E 2 (times T)) : IntegrableOn (fun t => f t - A (u t)) (Ioc a b) :=
    (((Lp.memLp f).sub (A.comp_memLp u)).integrable one_le_two).mono_measure hm
  simp only [Pi.sub_apply, map_sub]
  rw [sub_sub_sub_comm, h.equation a b ha hab hb, h'.equation a b ha hab hb,
    ← integral_sub (hi f u) (hi f' u')]
  apply integral_congr_ae
  filter_upwards [ae_mono hm (Lp.coeFn_sub u u'), ae_mono hm (Lp.coeFn_sub f f')]
    with t hu hf
  simp only [hu, hf, Pi.sub_apply, map_sub]
  abel

private lemma square_identity (hT : 0 < T) (hc : ContinuousOn y (Icc 0 T))
    (hy : ∀ᵐ t ∂times T, y t = i (u t)) {g : ℝ → E} (hg : MemLp g 2 (times T))
    (hp : Primitive T (fun t => i.adjoint (y t)) g) :
    Primitive T (fun t => ‖y t‖ ^ 2 / 2) (fun t => ⟪u t, g t⟫) := by
  refine convex_chain hT hg hp (Lp.memLp u) ((hc.norm.pow 2).div_const _) ?_
  filter_upwards [hy] with t ht
  intro r _
  rw [inner_sub_right, adjoint_inner_right, adjoint_inner_right, ← ht,
    real_inner_self_eq_norm_sq]
  nlinarith only [norm_sub_sq_real (y t) (y r), sq_nonneg ‖y t - y r‖]

omit [CompleteSpace E] in
private lemma dual_bound (u f : Lp E 2 (times T)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    (∫ t in Ioc a b, ⟪u t, f t⟫) ≤ ‖u‖ * ‖f‖ := by
  have hs : volume.restrict (Ioc a b) ≤ times T := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
  let U := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  let F := (Lp.memLp f).norm.toLp (fun t => ‖f t‖)
  have hi := (Lp.memLp u).norm.integrable_mul (Lp.memLp f).norm
  have he : (∫ t, ‖u t‖ * ‖f t‖ ∂times T) = ⟪U, F⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with t hu hf
    simp [U, F, hu, hf, RCLike.inner_apply, mul_comm]
  have hb' : (∫ t, ‖u t‖ * ‖f t‖ ∂times T) ≤ ‖u‖ * ‖f‖ := by
    rw [he]
    have h := real_inner_le_norm U F
    unfold U F at h
    rwa [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u),
      eLpNorm_norm _ (Lp.aestronglyMeasurable f)] at h
  refine le_trans ?_ hb'
  refine le_trans ?_ (integral_mono_measure hs (f := fun t => ‖u t‖ * ‖f t‖)
    (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi)
  exact integral_mono ((L2.integrable_inner (𝕜 := ℝ) u f).mono_measure hs) (hi.mono_measure hs)
    (fun _ => real_inner_le_norm _ _)

private lemma scalar_estimate {U M G X R K : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U) (hX : 0 ≤ X)
    (hR : 0 ≤ R) (hm : M ^ 2 ≤ X ^ 2 + 2 * U * R) (hg : G ≤ X ^ 2 / 2 + U * R)
    (hu : U ^ 2 ≤ X ^ 2 + 2 * U * R + K * G) :
    U ≤ (4 + 2 * K) * (X + R) ∧ M ≤ (4 + 2 * K) * (X + R) := by
  let C := 2 + K
  have hC : 2 ≤ C := by unfold C; linarith
  have h1 : U ^ 2 ≤ C * (X ^ 2 + U * R) := by
    dsimp [C]
    nlinarith only [hu, mul_le_mul_of_nonneg_left hg hK, sq_nonneg X,
      mul_nonneg hK (sq_nonneg X)]
  have h2 : U ≤ C * (X + R) := by
    by_contra! h
    have hh : X ≤ U := by nlinarith
    nlinarith only [h1, mul_lt_mul_of_pos_right h (show 0 < U by nlinarith),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hX) (show 0 ≤ C by linarith)]
  change U ≤ (4 + 2 * K) * _ ∧ M ≤ (4 + 2 * K) * _
  rw [show 4 + 2 * K = 2 * C by unfold C; ring]
  have hp : 0 ≤ C := by linarith
  have h3 : R ≤ C * (X + R) := by nlinarith
  have h4 : X ≤ C * (X + R) := by nlinarith
  constructor
  · linarith
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hm, pow_le_pow_left₀ hX h4 2,
      mul_le_mul h2 h3 hR (by positivity), sq_nonneg (C * (X + R))]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma path_estimate (hD : Diffusion i A K) (hT : T ∈ Ioc 0 1)
    (hy : ∀ᵐ t ∂times T, y t = i (u t))
    (he : (y 0 = x ∧ Primitive T (fun t => ‖y t‖ ^ 2 / 2)
      (fun t => ⟪u t, f t - A (u t)⟫)) ∨ (y T = x ∧ Primitive T (fun t => ‖y t‖ ^ 2 / 2)
      (fun t => ⟪u t, -(f t - A (u t))⟫))) :
    ‖u‖ ≤ (4 + 2 * K) * (‖x‖ + ‖f‖) ∧
      ∀ t ∈ Icc 0 T, ‖y t‖ ≤ (4 + 2 * K) * (‖x‖ + ‖f‖) := by
  let G := fun t => ⟪u t, A (u t)⟫
  have hi : Integrable G (times T) := by
    refine (L2.integrable_inner (𝕜 := ℝ) u (A.compLp u)).congr ?_
    filter_upwards [A.coeFn_compLp u] with t ht
    rw [ht]
  have hK := hD.nonneg
  have hpos (t) : 0 ≤ G t := hD.positive _
  have eq (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) :
      (∫ t in Ioc a b, ⟪u t, f t - A (u t)⟫) + (∫ t in Ioc a b, G t) ≤ ‖u‖ * ‖f‖ := by
    have hsub : volume.restrict (Ioc a b) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
    simp_rw [inner_sub_right]
    rw [integral_sub ((L2.integrable_inner (𝕜 := ℝ) u f).mono_measure hsub) (hi.mono_measure hsub),
      sub_add_cancel]
    exact dual_bound _ _ ha hb
  have hp (a b : ℝ) : 0 ≤ ∫ t in Ioc a b, G t := integral_nonneg hpos
  have htot : (∫ t, G t ∂times T) ≤ ‖x‖ ^ 2 / 2 + ‖u‖ * ‖f‖ := by
    have h := eq 0 T le_rfl le_rfl
    rw [← integral_Ioc_eq_integral_Ioo]
    rcases he with ⟨h0, hh⟩ | ⟨h0, hh⟩
    · have h1 := hh 0 T le_rfl hT.1.le le_rfl
      simp only [h0] at h1
      linarith [sq_nonneg ‖y T‖]
    · have h1 := hh 0 T le_rfl hT.1.le le_rfl
      simp only [inner_neg_right, integral_neg, h0] at h1
      linarith [sq_nonneg ‖y 0‖]
  let B := ‖x‖ ^ 2 + 2 * ‖u‖ * ‖f‖
  have ht (t) (ht : t ∈ Icc 0 T) : ‖y t‖ ^ 2 ≤ B := by
    unfold B
    rcases he with ⟨h0, hh⟩ | ⟨h0, hh⟩
    · have h1 := hh 0 t le_rfl ht.1 ht.2
      simp only [h0] at h1
      linarith [eq 0 t le_rfl ht.2, hp 0 t]
    · have h1 := hh t T ht.1 ht.2 le_rfl
      simp only [inner_neg_right, integral_neg, h0] at h1
      linarith [eq t T ht.1 le_rfl, hp t T]
  have hu : ‖u‖ ^ 2 ≤ B + K * ∫ t, G t ∂times T := by
    have hsq : ‖u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂times T := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hsq]
    have hni := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    refine le_trans (b := ∫ t, B + K * G t ∂times T) ?_ ?_
    · refine integral_mono_ae hni ((integrable_const _).add (hi.const_mul _)) ?_
      filter_upwards [hy, ae_restrict_mem measurableSet_Ioo] with t hyt hmem
      exact (hD.estimate _).trans (add_le_add (hyt ▸ ht t (Ioo_subset_Icc_self hmem)) le_rfl)
    · rw [integral_add (integrable_const _) (hi.const_mul K), integral_const_mul,
        integral_const, smul_eq_mul]
      have hv : (times T).real univ = T := by
        simp [times, measureReal_def, hT.1.le]
      rw [hv]
      exact add_le_add (mul_le_of_le_one_left (by dsimp [B]; positivity) hT.2) le_rfl
  have result (t) (h : t ∈ Icc 0 T) := scalar_estimate hK (norm_nonneg u) (norm_nonneg x)
    (norm_nonneg f) (ht t h) htot hu
  exact ⟨(result 0 ⟨le_rfl, hT.1.le⟩).1, fun t h => (result t h).2⟩

/-- For `0 < T ≤ 1`, the spatial trace at every time and the time `L²` norm of the energy
path are bounded by `4 + 2K` times the sum of the norms of the initial value and forcing.
Here `K` is the nonnegative comparison constant of the symmetric diffusion form. -/
public theorem Evolution.bound (h : Evolution i A T x f u y) (hD : Diffusion i A K)
    (hT : T ∈ Ioc 0 1) : ‖u‖ ≤ (4 + 2 * K) * (‖x‖ + ‖f‖) ∧
      ∀ t ∈ Icc 0 T, ‖y t‖ ≤ (4 + 2 * K) * (‖x‖ + ‖f‖) := by
  have hm : MemLp (fun t => f t - A (u t)) 2 (times T) :=
    (Lp.memLp f).sub (A.comp_memLp u)
  exact path_estimate hD hT h.val
    (.inl ⟨h.initial, square_identity hT.1 h.cont h.val hm h.equation⟩)

/-! ### The terminal equation as a test operator -/

private def tailPath (z : Lp E 2 (times T)) (t : ℝ) := ∫ s in Ioc t T, z s

omit [CompleteSpace E] in
private lemma tail_cont (z : Lp E 2 (times T)) : ContinuousOn (tailPath z) (Icc 0 T) := by
  obtain ⟨hp, hc⟩ := primitive_integral ((Lp.memLp z).integrable one_le_two)
  have h : ContinuousOn (fun t => (∫ s in Ioc 0 T, z s) - ∫ s in Ioc 0 t, z s) (Icc 0 T) :=
    continuousOn_const.sub hc
  exact h.congr fun t ht => (hp t T ht.1 ht.2 le_rfl).symm

omit [CompleteSpace E] in
private lemma tail_mem (z : Lp E 2 (times T)) : MemLp (tailPath z) 2 (times T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (tail_cont z)
  exact MemLp.of_bound (((tail_cont z).mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo) C ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
      hC t (Ioo_subset_Icc_self ht))

private def tailMap (T : ℝ) : Lp E 2 (times T) →ₗ[ℝ] Lp E 2 (times T) where
  toFun z := (tail_mem z).toLp (tailPath z)
  map_add' := by
    intro u v
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs : volume.restrict (Ioc t T) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc_left ht.1.le) le_rfl
    have H (w : Lp E 2 (times T)) := ((Lp.memLp w).integrable one_le_two).mono_measure hs
    rw [Pi.add_apply, tailPath, tailPath, tailPath, ← integral_add' (H u) (H v)]
    exact integral_congr_ae (ae_mono hs (Lp.coeFn_add _ _))
  map_smul' := by
    intro c u
    change _ = c • (tail_mem u).toLp (tailPath u)
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs : volume.restrict (Ioc t T) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc_left ht.1.le) le_rfl
    rw [Pi.smul_apply, tailPath, tailPath, ← integral_smul]
    exact integral_congr_ae (ae_mono hs (Lp.coeFn_smul _ _))

omit [CompleteSpace E] in
private lemma tail_value (z : Lp E 2 (times T)) : tailMap T z =ᵐ[times T] tailPath z :=
  (tail_mem z).coeFn_toLp

private def backward (i : E →L[ℝ] F) (A : E →L[ℝ] E) (T : ℝ) :
    Lp E 2 (times T) →ₗ[ℝ] Lp E 2 (times T) :=
  (i.adjoint ∘L i).compLpₗ 2 (times T) + (A.compLpₗ 2 (times T)).comp (tailMap T)

private lemma backward_bound (hD : Diffusion i A K) (hT : T ∈ Ioc 0 1) (z : Lp E 2 (times T)) :
    ‖tailMap T z‖ ≤ (4 + 2 * K) * ‖backward i A T z‖ ∧
      ‖i (tailPath z 0)‖ ≤ (4 + 2 * K) * ‖backward i A T z‖ := by
  let J := i.adjoint ∘L i
  let v := tailMap T z
  let p := fun t => i (tailPath z t)
  let q := backward i A T z
  have hy : ∀ᵐ t ∂times T, p t = i (v t) :=
    (tail_value z).mono fun _ ht => congrArg i ht.symm
  have hp : Primitive T (fun t => i.adjoint (p t)) (fun t => -(q t - A (v t))) := by
    intro a b ha hab hb
    have hm : volume.restrict (Ioc a b) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
    have he : (fun t => -(q t - A (v t))) =ᵐ[volume.restrict (Ioc a b)] fun t => -J (z t) := by
      apply ae_mono hm
      change ∀ᵐ t ∂times T, -((J.compLp z + A.compLp v) t - A (v t)) = -J (z t)
      filter_upwards [Lp.coeFn_add (J.compLp z) (A.compLp v), J.coeFn_compLp z,
        A.coeFn_compLp v] with t ht hz hv
      rw [ht, Pi.add_apply, hz, hv, add_sub_cancel_right]
    have hi := (Lp.memLp z).integrable one_le_two
    have H := (primitive_integral hi).1
    have ht : tailPath z b - tailPath z a = -(∫ t in Ioc a b, z t) := by
      unfold tailPath
      rw [← H b T (ha.trans hab) hb le_rfl, ← H a T ha (hab.trans hb) le_rfl, ← H a b ha hab hb]
      abel
    change J (tailPath z b) - J (tailPath z a) = _
    rw [← map_sub, ht, map_neg, integral_congr_ae he, integral_neg,
      J.integral_comp_comm (hi.mono_measure hm)]
  have hmem : MemLp (fun t => -(q t - A (v t))) 2 (times T) :=
    ((Lp.memLp q).sub (A.comp_memLp v)).neg
  have hsq := square_identity hT.1 (i.continuous.comp_continuousOn (tail_cont z)) hy hmem hp
  have h := path_estimate (x := 0) (u := v) (f := q) (y := p) hD hT hy
    (.inr ⟨by simp [p, tailPath], hsq⟩)
  simpa only [norm_zero, zero_add] using And.intro h.1 (h.2 0 ⟨le_rfl, hT.1.le⟩)

private def rhs (i : E →L[ℝ] F) (x : F) (f : Lp E 2 (times T)) : Lp E 2 (times T) →ₗ[ℝ] ℝ :=
  (innerSL ℝ (Lp.const 2 (times T) (i.adjoint x))).toLinearMap +
    (innerSL ℝ f).toLinearMap.comp (tailMap T)

private lemma rhs_bound (hD : Diffusion i A K) (hT : T ∈ Ioc 0 1) (x : F)
    (f z : Lp E 2 (times T)) :
    ‖rhs i x f z‖ ≤ ((4 + 2 * K) * (‖x‖ + ‖f‖)) * ‖backward i A T z‖ := by
  have h₀ : ⟪Lp.const 2 (times T) (i.adjoint x), z⟫ = ⟪x, i (tailPath z 0)⟫ := by
    rw [L2.inner_def, ← adjoint_inner_left, tailPath, integral_Ioc_eq_integral_Ioo,
      ← integral_inner ((Lp.memLp z).integrable one_le_two)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 (times T) (i.adjoint x)] with t ht
    rw [ht]; rfl
  change ‖⟪Lp.const 2 (times T) (i.adjoint x), z⟫ + ⟪f, tailMap T z⟫‖ ≤ _
  rw [h₀]
  obtain ⟨hv, hw⟩ := backward_bound hD hT z
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg x)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg f)))).trans_eq ?_)
  ring

private lemma represent (B : E →ₗ[ℝ] E) (l : E →ₗ[ℝ] ℝ) {C : ℝ}
    (h : ∀ z, ‖l z‖ ≤ C * ‖B z‖) : ∃ u : E, ∀ z, ⟪u, B z⟫ = l z := by
  have hk : B.ker ≤ l.ker := by
    intro z hz
    have hs := h z
    rw [LinearMap.mem_ker.mp hz, norm_zero, mul_zero, norm_le_zero_iff] at hs
    exact LinearMap.mem_ker.mpr hs
  let m := (B.ker.liftQ l hk).comp B.quotKerEquivRange.symm.toLinearMap
  have he (z) : m (B.rangeRestrict z) = l z := by
    change B.ker.liftQ l hk (B.quotKerEquivRange.symm (B.quotKerEquivRange (B.ker.mkQ z))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hm : ∀ q : B.range, ‖m q‖ ≤ C * ‖q‖ := by
    rintro ⟨_, z, rfl⟩
    change ‖m (B.rangeRestrict z)‖ ≤ C * ‖B z‖
    rw [he]; exact h z
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq B.range (m.mkContinuous C hm)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L, fun z => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hL (B.rangeRestrict z)).trans (he z)

private lemma transfer (hD : Diffusion i A K) (h : ∀ z, ⟪u, backward i A T z⟫ = rhs i x f z) :
    ∀ᵐ t ∂times T, i.adjoint x + (∫ s in Ioc 0 t, f s - A (u s)) = i.adjoint (i (u t)) := by
  let J := i.adjoint ∘L i
  let g := fun s => f s - A (u s)
  let P := fun t => ∫ s in Ioc 0 t, g s
  have hg : MemLp g 2 (times T) := (Lp.memLp f).sub (A.comp_memLp u)
  have hc : ContinuousOn P (Icc 0 T) := (primitive_integral (hg.integrable one_le_two)).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : MemLp P 2 (times T) := MemLp.of_bound
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC t (Ioo_subset_Icc_self ht))
  let v := hm.toLp P
  let k := Lp.const 2 (times T) (i.adjoint x)
  have hadj (z : Lp E 2 (times T)) : ⟪v, z⟫ = ⟪f - A.compLp u, tailMap T z⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine (integral_congr_ae ?_).trans ((triangle_integral (hg.integrable one_le_two)
      ((Lp.memLp z).integrable one_le_two)).trans (integral_congr_ae ?_))
    · filter_upwards [hm.coeFn_toLp] with t ht
      exact congrArg (fun y => ⟪y, z t⟫) ht
    · filter_upwards [Lp.coeFn_sub f (A.compLp u), A.coeFn_compLp u, tail_value z] with t h1 h2 h3
      simp only [h1, Pi.sub_apply, h2, h3, tailPath, g]
  have hsym (B : E →L[ℝ] E) (hs : ∀ a b, ⟪B a, b⟫ = ⟪a, B b⟫) (z : Lp E 2 (times T)) :
      ⟪u, B.compLp z⟫ = ⟪B.compLp u, z⟫ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [B.coeFn_compLp z, B.coeFn_compLp u] with t ht ht'
    rw [ht, ht', hs]
  have hJ (a b : E) : ⟪J a, b⟫ = ⟪a, J b⟫ := by
    change ⟪i.adjoint (i a), b⟫ = ⟪a, i.adjoint (i b)⟫
    rw [adjoint_inner_left, adjoint_inner_right]
  have he : k + v = J.compLp u := by
    apply ext_inner_right ℝ
    intro z
    have hz : ⟪u, J.compLp z + A.compLp (tailMap T z)⟫ = ⟪k, z⟫ + ⟪f, tailMap T z⟫ := h z
    rw [inner_add_right, hsym J hJ, hsym A hD.symm] at hz
    rw [inner_add_left, hadj, inner_sub_left]
    linarith
  have hh := Lp.coeFn_add k v
  rw [he] at hh
  filter_upwards [hh, J.coeFn_compLp u, Lp.coeFn_const 2 (times T) (i.adjoint x),
    hm.coeFn_toLp] with t ht hj hk hv
  change k t = i.adjoint x at hk
  change v t = P t at hv
  rw [hj, Pi.add_apply, hk, hv] at ht
  exact ht.symm

/-- For an injective continuous linear map with dense range between real Hilbert spaces,
a symmetric diffusion satisfying the energy comparison with constant `K`, any initial
value in the second space and any square-integrable forcing in the first, the linear
evolution admits a path with continuous trace on `[0,T]` for `0 < T ≤ 1`. -/
public theorem exists_evolution (hi : Injective i) (hd : DenseRange i) (hD : Diffusion i A K)
    (hT : T ∈ Ioc 0 1) (x : F) (f : Lp E 2 (times T)) :
    ∃ u y, Evolution i A T x f u y := by
  obtain ⟨u, hu⟩ := represent (backward i A T) (rhs i x f) (rhs_bound hD hT x f)
  let g := fun t => f t - A (u t)
  let w := fun t => i.adjoint x + ∫ s in Ioc 0 t, g s
  have hg : MemLp g 2 (times T) := (Lp.memLp f).sub (A.comp_memLp u)
  have hw : Primitive T w g := by
    intro a b ha hab hb
    simp only [w, add_sub_add_left_eq_sub]
    exact (primitive_integral (hg.integrable one_le_two)).1 a b ha hab hb
  obtain ⟨y, hy, hv, he⟩ := energy_trace hi hT.1 (Lp.memLp u) hg hw (transfer hD hu)
  have hxy : ∀ t ∈ Icc 0 T, i.adjoint (y t) = w t := fun t ht => (he t ht).1
  refine ⟨u, y, hy, hv, ?_, ?_⟩
  · have h0 := hxy 0 ⟨le_rfl, hT.1.le⟩
    simp only [w, Ioc_self, setIntegral_empty, add_zero] at h0
    apply ext_inner_right ℝ
    have heq : (fun z => ⟪y 0, z⟫) = (fun z => ⟪x, z⟫) := by
      apply hd.equalizer (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
      funext v
      simp only [comp_apply, id_eq, ← adjoint_inner_left, h0]
    exact congrFun heq
  · intro a b ha hab hb
    dsimp only
    rw [hxy a ⟨ha, hab.trans hb⟩, hxy b ⟨ha.trans hab, hb⟩]
    exact hw a b ha hab hb

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
