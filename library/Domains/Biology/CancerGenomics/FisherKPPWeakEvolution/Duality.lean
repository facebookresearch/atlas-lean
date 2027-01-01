/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duality between forward and backward weak evolutions

Polarization of the trace energy identity and reversal of the second time variable
cancel the two diffusion terms. No time derivative of either spatial trace is needed.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Set Filter Function Topology ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {T : ℝ}

section Trace

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {i : X →L[ℝ] Y} {v w g h : ℝ → X} {y z : ℝ → Y}

omit [CompleteSpace X] in
private lemma reverse_primitive (he : Primitive T v g) :
    Primitive T (fun t => v (T - t)) (fun t => -g (T - t)) := by
  intro a b ha hab hb
  have h := he (T - b) (T - a) (sub_nonneg.mpr hb) (sub_le_sub_left hab T) (sub_le_self _ ha)
  have hi := intervalIntegral.integral_comp_sub_left g T (a := a) (b := b)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le
    (sub_le_sub_left hab T)] at hi
  rw [integral_neg, hi, ← h, neg_sub]

private lemma integrated_square (hT : 0 < T) (hc : ContinuousOn y (Icc 0 T))
    (hm : MemLp v 2 (times T)) (hg : MemLp g 2 (times T))
    (hv : ∀ᵐ t ∂times T, y t = i (v t)) (hp : Primitive T (fun t => i.adjoint (y t)) g) :
    ‖y T‖ ^ 2 / 2 - ‖y 0‖ ^ 2 / 2 = ∫ t, ⟪v t, g t⟫ ∂times T := by
  have h : Primitive T (fun t => ‖y t‖ ^ 2 / 2) (fun t => ⟪v t, g t⟫) := by
    refine convex_chain hT hg hp hm ((hc.norm.pow 2).div_const _) ?_
    filter_upwards [hv] with t ht
    intro r _
    rw [inner_sub_right, adjoint_inner_right, adjoint_inner_right, ← ht, real_inner_self_eq_norm_sq]
    nlinarith only [norm_sub_sq_real (y t) (y r), sq_nonneg ‖y t - y r‖]
  exact (h 0 T le_rfl hT.le le_rfl).trans integral_Ioc_eq_integral_Ioo

omit [CompleteSpace X] in
private lemma path_pair {a b : ℝ → X} (ha : MemLp a 2 (times T)) (hb : MemLp b 2 (times T)) :
    Integrable (fun t => ⟪a t, b t⟫) (times T) := by
  refine (ha.norm.integrable_mul hb.norm).mono'
    (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable) ?_
  filter_upwards with t using norm_inner_le_norm _ _

private lemma product_trace (hT : 0 < T) (hc : ContinuousOn y (Icc 0 T))
    (hc' : ContinuousOn z (Icc 0 T)) (h0 : y 0 = 0) (h1 : z T = 0)
    (hm : MemLp v 2 (times T)) (hm' : MemLp w 2 (times T))
    (hg : MemLp g 2 (times T)) (hh : MemLp h 2 (times T))
    (hv : ∀ᵐ t ∂times T, y t = i (v t)) (hw : ∀ᵐ t ∂times T, z t = i (w t))
    (hp : Primitive T (fun t => i.adjoint (y t)) g)
    (hp' : Primitive T (fun t => i.adjoint (z t)) h) :
    (∫ t, ⟪w t, g t⟫ + ⟪v t, h t⟫ ∂times T) = 0 := by
  have hs : Primitive T (fun t => i.adjoint (y t + z t)) (g + h) := by
    intro a b ha hab hb
    have hsub : volume.restrict (Ioc a b) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
    simp only [Pi.add_apply, map_add]
    rw [integral_add ((hg.integrable one_le_two).mono_measure hsub)
      ((hh.integrable one_le_two).mono_measure hsub), ← hp a b ha hab hb, ← hp' a b ha hab hb]
    abel
  have hsum : ∀ᵐ t ∂times T, y t + z t = i ((v + w) t) := by
    filter_upwards [hv, hw] with t ht ht'
    rw [Pi.add_apply, map_add, ht, ht']
  have H := integrated_square hT (hc.add hc') (hm.add hm') (hg.add hh) hsum hs
  have H1 := integrated_square hT hc hm hg hv hp
  have H2 := integrated_square hT hc' hm' hh hw hp'
  simp only [Pi.add_apply, h0, h1, zero_add, add_zero, norm_zero, inner_add_left,
    inner_add_right] at H H1 H2
  have hvg := path_pair hm hg
  have hwh := path_pair hm' hh
  have hwg := path_pair hm' hg
  have hvh := path_pair hm hh
  have hi : Integrable (fun t => ⟪v t, g t⟫ + ⟪w t, g t⟫) (times T) := hvg.add hwg
  have hj : Integrable (fun t => ⟪v t, h t⟫ + ⟪w t, h t⟫) (times T) := hvh.add hwh
  rw [integral_add hi hj, integral_add hvg hwg, integral_add hvh hwh] at H
  rw [integral_add hwg hvh]
  linarith only [H, H1, H2]

private lemma pair_paths {A : X →L[ℝ] X} {x x' : Y} {v w f q : Lp X 2 (times T)}
    (hT : 0 < T) (hs : ∀ a b, ⟪A a, b⟫ = ⟪a, A b⟫)
    (he : Evolution i A T x f v y) (he' : Evolution i A T x' q w z) (h0 : x = 0) (h1 : x' = 0) :
    (∫ t, ⟪f t, w (T - t)⟫ ∂times T) = ∫ t, ⟪q (T - t), v t⟫ ∂times T := by
  let g := fun t => f t - A (v t)
  let h := fun t => q t - A (w t)
  have hg : MemLp g 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  have hh : MemLp h 2 (times T) := (Lp.memLp q).sub (A.comp_memLp w)
  have hw := (Lp.memLp w).comp_measurePreserving (reverse_time T)
  have hq := (Lp.memLp q).comp_measurePreserving (reverse_time T)
  have hz : ContinuousOn (fun t => z (T - t)) (Icc 0 T) :=
    he'.cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
  have H := product_trace hT he.cont hz (he.initial.trans h0) (by simp [he'.initial, h1])
    (Lp.memLp v) hw hg (hh.comp_measurePreserving (reverse_time T)).neg he.val
    ((reverse_time T).quasiMeasurePreserving.ae he'.val) he.equation
    (reverse_primitive he'.equation)
  apply sub_eq_zero.mp
  refine (integral_sub (path_pair (Lp.memLp f) hw) (path_pair hq (Lp.memLp v))).symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) H
  filter_upwards with t
  simp only [g, h, Function.comp_apply, Pi.neg_apply, inner_sub_right, inner_neg_right]
  rw [real_inner_comm (w (T - t)) (f t), real_inner_comm (v t) (q (T - t)),
    ← hs, real_inner_comm (A (w (T - t))) (v t)]
  ring

end Trace

variable {d : ℕ} {Ω : Set (E d)} {A : V Ω →L[ℝ] V Ω} {u₀ : E d → ℝ}
    {u Φ Q R : ℝ → E d → ℝ} {K : ℝ}

/-- On a positive interval, the integral of the source of a forward evolution against
a backward solution equals the integral of the backward source against the forward
solution, provided both products are integrable. The diffusion is symmetric with an
energy estimate, the initial data vanish almost everywhere, and the terminal data
are zero. The second evolution and its source are specified in reversed time. -/
public theorem Carries.pair (hT : 0 < T) (hD : Diffusion (coord Ω none) A K)
    (hu : Carries A T u₀ u Q) (hΦ : Carries A T 0 (fun t => Φ (T - t)) (fun t => R (T - t)))
    (h0 : u₀ =ᵐ[volume.restrict Ω] 0)
    (hi : Integrable (fun p => Q p.1 p.2 * Φ p.1 p.2) (cylinder Ω T))
    (hi' : Integrable (fun p => R p.1 p.2 * u p.1 p.2) (cylinder Ω T)) :
    (∫ p, Q p.1 p.2 * Φ p.1 p.2 ∂cylinder Ω T) =
      ∫ p, R p.1 p.2 * u p.1 p.2 ∂cylinder Ω T := by
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  obtain ⟨x', w, q, z, he', hx', hz, hq⟩ := hΦ
  have hx0 : x = 0 := Lp.ext ((hx.symm.trans h0).trans (Lp.coeFn_zero _ _ _).symm)
  have hx1 : x' = 0 := Lp.ext (hx'.symm.trans (Lp.coeFn_zero _ _ _).symm)
  rw [integral_prod _ hi, integral_prod _ hi']
  refine Eq.trans ?_ ((pair_paths hT hD.symm he he' hx0 hx1).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hf, (reverse_time T).quasiMeasurePreserving.ae he'.val,
      ae_restrict_mem measurableSet_Ioo] with t ht ht' hm
    have hs := hz (T - t) ⟨sub_nonneg.mpr hm.2.le, sub_le_self _ hm.1.le⟩
    simp only [ht', sub_sub_cancel] at hs
    rw [ht.2]
    exact integral_congr_ae ((EventuallyEq.rfl (f := Q t)).mul hs)
  · apply integral_congr_ae
    filter_upwards [(reverse_time T).quasiMeasurePreserving.ae hq, he.val,
      ae_restrict_mem measurableSet_Ioo] with t ht ht' hm
    have hs := hy t (Ioo_subset_Icc_self hm)
    rw [ht'] at hs
    rw [ht.2]
    simp only [sub_sub_cancel]
    exact integral_congr_ae ((EventuallyEq.rfl (f := R t)).mul hs.symm)

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
