/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Comparison
import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuation of variational evolutions

Joining continuous traces at an endpoint does not create an additional term in the
dual derivative. We use this to extend short solutions under a uniform trace bound.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {T S : ℝ}

private abbrev segment (T S : ℝ) := volume.restrict (Ioo T (T + S))

private lemma shift_time (T S : ℝ) :
    MeasurePreserving (fun t => T + t) (times S) (segment T S) := by
  have h := (measurePreserving_add_left volume T).restrict_preimage
    (measurableSet_Ioo (a := T) (b := T + S))
  simpa [segment, times, Set.preimage, Ioo] using h

private lemma unshift_time (T S : ℝ) :
    MeasurePreserving (fun t => t - T) (segment T S) (times S) := by
  have h := (measurePreserving_sub_right volume T).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := S))
  have he : (fun t => t - T) ⁻¹' Ioo 0 S = Ioo T (T + S) := by
    ext x
    simp [add_comm]
  rw [he] at h
  exact h

private lemma split_time (hT : 0 < T) (hS : 0 < S) :
    times (T + S) = times T + segment T S := by
  unfold times segment
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc hT.le (le_add_of_nonneg_right hS.le),
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

private def joinAt {X : Type*} (T : ℝ) (v w : ℝ → X) (t : ℝ) := if t ≤ T then v t else w (t - T)

private lemma join_mem {X : Type*} [NormedAddCommGroup X] {v w : ℝ → X}
    (hT : 0 < T) (hS : 0 < S) (hv : MemLp v 2 (times T)) (hw : MemLp w 2 (times S)) :
    MemLp (joinAt T v w) 2 (times (T + S)) := by
  rw [split_time hT hS]
  refine MemLp.add_measure (hv.ae_eq ?_) ((hw.comp_measurePreserving (unshift_time T S)).ae_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [joinAt, ht.2.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [joinAt, not_le.mpr ht.1]

private lemma join_cont {X : Type*} [TopologicalSpace X] {v w : ℝ → X}
    (hT : 0 < T) (hS : 0 < S) (hv : ContinuousOn v (Icc 0 T)) (hw : ContinuousOn w (Icc 0 S))
    (he : v T = w 0) : ContinuousOn (joinAt T v w) (Icc 0 (T + S)) := by
  rw [← Icc_union_Icc_eq_Icc hT.le (le_add_of_nonneg_right hS.le)]
  refine ContinuousOn.union_of_isClosed (hv.congr ?_) ?_ isClosed_Icc isClosed_Icc
  · intro t ht
    simp [joinAt, ht.2]
  · have hc := hw.comp (continuous_id.sub continuous_const).continuousOn
      (show MapsTo (fun t => t - T) (Icc T (T + S)) (Icc 0 S) from fun t ht =>
        ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩)
    refine hc.congr ?_
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · simp [joinAt, he]
    · simp [joinAt, not_le.mpr h]

private lemma join_primitive {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {v w f g r : ℝ → X} (hT : 0 < T) (hS : 0 < S) (hv : Primitive T v f) (hw : Primitive S w g)
    (he : v T = w 0) (hi : Integrable r (times (T + S))) (hr : r =ᵐ[times (T + S)] joinAt T f g) :
    Primitive (T + S) (joinAt T v w) r := by
  have hTS := le_add_of_nonneg_right (a := T) hS.le
  have sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T + S) :
      volume.restrict (Ioc a b) ≤ times (T + S) := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
  have left (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) : v t - v 0 = ∫ s in Ioc 0 t, r s := by
    rw [hv 0 t le_rfl ht ht']
    refine (setIntegral_congr_fun measurableSet_Ioc (g := joinAt T f g) ?_).trans
      (integral_congr_ae (hr.symm.filter_mono (ae_mono (sub le_rfl (ht'.trans hTS)))))
    intro s hs
    simp [joinAt, hs.2.trans ht']
  have right (t : ℝ) (ht : T < t) (ht' : t ≤ T + S) : w (t - T) - w 0 = ∫ s in Ioc T t, r s := by
    have h := sub_nonneg.mpr ht.le
    rw [hw 0 _ le_rfl h (by linarith), ← intervalIntegral.integral_of_le h]
    have hshift := intervalIntegral.integral_comp_sub_right g T (a := T) (b := t)
    rw [sub_self, intervalIntegral.integral_of_le ht.le] at hshift
    rw [← hshift]
    refine (setIntegral_congr_fun measurableSet_Ioc (g := joinAt T f g) ?_).trans
      (integral_congr_ae (hr.symm.filter_mono (ae_mono (sub hT.le ht'))))
    intro s hs
    simp [joinAt, not_le.mpr hs.1]
  have inc (t) (ht : t ∈ Icc 0 (T + S)) : joinAt T v w t - v 0 = ∫ s in Ioc 0 t, r s := by
    rcases le_or_gt t T with h | h
    · simpa [joinAt, h] using left t ht.1 h
    · rw [← Ioc_union_Ioc_eq_Ioc hT.le h.le,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi.mono_measure (sub le_rfl hTS)) (hi.mono_measure (sub hT.le ht.2)),
        ← left T hT.le le_rfl, ← right t h ht.2, he]
      simp only [joinAt, not_le.mpr h, ↓reduceIte]
      abel
  intro a b ha hab hb
  rw [← (primitive_integral hi).1 a b ha hab hb]
  dsimp only
  rw [← inc b ⟨ha.trans hab, hb⟩, ← inc a ⟨ha, hab.trans hb⟩]
  abel

private lemma join_ae {X : Type*} {P : ℝ → X → Prop} {v w : ℝ → X}
    (hT : 0 < T) (hS : 0 < S) (hv : ∀ᵐ t ∂times T, P t (v t))
    (hw : ∀ᵐ t ∂times S, P (T + t) (w t)) :
    ∀ᵐ t ∂times (T + S), P t (joinAt T v w t) := by
  rw [split_time hT hS, ae_add_measure_iff]
  constructor
  · filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa [joinAt, hm.2.le] using ht
  · filter_upwards [(unshift_time T S).quasiMeasurePreserving.ae hw,
      ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa [joinAt, not_le.mpr hm.1, add_sub_cancel] using ht

variable {A : V Ω →L[ℝ] V Ω} {u₀ : E d → ℝ} {u w a : ℝ → E d → ℝ}
    {F : ℝ → E d → ℝ → ℝ}

/-- Variational solutions on two consecutive positive time intervals can be joined
when the second starts from the final trace of the first and its reaction is the
corresponding time translation. -/
public theorem Carries.join (hT : 0 < T) (hS : 0 < S)
    (hu : Carries A T u₀ u (fun t r => F t r (u t r)))
    (hw : Carries A S (u T) w (fun t r => F (T + t) r (w t r))) :
    ∃ z, Carries A (T + S) u₀ z (fun t r => F t r (z t r)) := by
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  obtain ⟨x', v', f', y', he', hx', hy', hf'⟩ := hw
  have hend : y T = y' 0 := by
    rw [he'.initial]
    exact Lp.ext ((hy T ⟨hT.le, le_rfl⟩).symm.trans hx')
  have hv := join_mem hT hS (Lp.memLp v) (Lp.memLp v')
  have hg := join_mem hT hS (Lp.memLp f) (Lp.memLp f')
  let V₀ := hv.toLp _
  let G := hg.toLp _
  let Y := joinAt T y y'
  let z := joinAt T u w
  let P (t : ℝ) (p : V Ω × V Ω × H Ω × (E d → ℝ)) :=
    p.2.2.1 = coord Ω none p.1 ∧ MemLp (fun r => F t r (p.2.2.2 r)) 2 (volume.restrict Ω) ∧
      ∀ b, ⟪p.2.1, b⟫ = ∫ r in Ω, F t r (p.2.2.2 r) * coord Ω none b r
  have hp := join_ae (P := P) (v := fun t => (v t, f t, y t, u t))
    (w := fun t => (v' t, f' t, y' t, w t)) hT hS (he.val.and hf) (he'.val.and hf')
  have hp' : ∀ᵐ t ∂times (T + S), P t (V₀ t, G t, Y t, z t) := by
    filter_upwards [hp, hv.coeFn_toLp, hg.coeFn_toLp] with t ht h1 h2
    unfold V₀ G
    rw [h1, h2]
    by_cases h : t ≤ T <;> simpa only [Y, z, joinAt, h, ↓reduceIte] using ht
  refine ⟨z, x, V₀, G, Y, ?_, hx, ?_, hp'.mono fun _ h => h.2⟩
  · refine ⟨join_cont hT hS he.cont he'.cont hend, hp'.mono fun _ h => h.1,
      by simp [Y, joinAt, hT.le, he.initial], ?_⟩
    have hi := ((Lp.memLp G).sub (A.comp_memLp V₀)).integrable one_le_two
    have hh := join_primitive hT hS he.equation he'.equation
      (congrArg (coord Ω none).adjoint hend) hi
    have hr : (fun t => G t - A (V₀ t)) =ᵐ[times (T + S)]
        joinAt T (fun t => f t - A (v t)) (fun t => f' t - A (v' t)) := by
      filter_upwards [hv.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
      unfold V₀ G
      rw [h1, h2]
      by_cases h : t ≤ T <;> simp [joinAt, h]
    convert! hh hr using 1
    funext t
    by_cases h : t ≤ T <;> simp [Y, joinAt, h]
  · intro t ht
    by_cases h : t ≤ T
    · simpa [z, Y, joinAt, h] using hy t ⟨ht.1, h⟩
    · have hm : t - T ∈ Icc 0 S := ⟨by linarith, by linarith [ht.2]⟩
      simpa [z, Y, joinAt, h] using hy' _ hm

/-! ### Uniform continuation -/

/-- On a positive interval, one can continue a variational solution up to `T` when a
single positive step size works for all start times and all data satisfying `P`, the
initial data satisfy `P`, and every solution from the original data ends in `P`. -/
public theorem continue_paths (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) {P : (E d → ℝ) → Prop}
    (h0 : P u₀) (hstep : ∀ b ≥ 0, ∀ s ∈ Ioc 0 δ, b + s ≤ T → ∀ x, P x →
      ∃ w, Carries A s x w (fun t r => F (b + t) r (w t r)))
    (hbound : ∀ s ∈ Ioc 0 T, ∀ u, Carries A s u₀ u (fun t r => F t r (u t r)) → P (u s)) :
    ∃ u, Carries A T u₀ u (fun t r => F t r (u t r)) := by
  have H (n : ℕ) : ∀ s ∈ Ioc 0 T, s ≤ n * δ → ∃ u, Carries A s u₀ u
      (fun t r => F t r (u t r)) := by
    induction n with
    | zero =>
      intro s hs hl
      simp only [Nat.cast_zero, zero_mul] at hl
      exact (not_lt.mpr hl hs.1).elim
    | succ n ih =>
      intro s hs hl
      rw [Nat.cast_succ, add_mul, one_mul] at hl
      rcases le_or_gt s δ with h | h
      · simpa only [zero_add] using hstep 0 le_rfl s ⟨hs.1, h⟩ (by simpa using hs.2) u₀ h0
      have hm : s - δ ∈ Ioc 0 T := ⟨sub_pos.mpr h, (sub_le_self _ hδ.le).trans hs.2⟩
      obtain ⟨u, hu⟩ := ih (s - δ) hm (by linarith)
      obtain ⟨w, hw⟩ := hstep (s - δ) hm.1.le δ ⟨hδ, le_rfl⟩ (by simpa using hs.2) _
        (hbound _ hm u hu)
      simpa only [sub_add_cancel] using Carries.join (F := F) hm.1 hδ hu hw
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  exact H n T ⟨hT, le_rfl⟩ ((div_lt_iff₀ hδ).mp hn).le

/-- Cylinder measures increase with terminal time by `Measure.prod_mono` and
`Measure.restrict_mono`. -/
public theorem cylinder_mono (Ω : Set (E d)) (h : S ≤ T) : cylinder Ω S ≤ cylinder Ω T :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl h) le_rfl) le_rfl

/-- Translating the time argument by a nonnegative `b` restricts a coefficient on
`(0,T) × Ω` to `(0,S) × Ω`, preserving both membership in `L^∞` and any a.e. pointwise
bound `P`, as long as `b + S ≤ T`. -/
public theorem shift_coefficient {b : ℝ} (hb : 0 ≤ b) (h : b + S ≤ T)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) {P : ℝ → Prop}
    (hp : ∀ᵐ p ∂cylinder Ω T, P (a p.1 p.2)) :
    MemLp (uncurry (fun t => a (b + t))) ⊤ (cylinder Ω S) ∧
      ∀ᵐ p ∂cylinder Ω S, P (a (b + p.1) p.2) := by
  have hs : (segment b S).prod (volume.restrict Ω) ≤ cylinder Ω T :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo hb h) le_rfl) le_rfl
  have hm := (shift_time b S).prod (MeasurePreserving.id (volume.restrict Ω))
  exact ⟨(ha.mono_measure hs).comp_measurePreserving hm,
    hm.quasiMeasurePreserving.ae (hp.filter_mono (ae_mono hs))⟩

variable {D : E d → ℝ} {B K d₀ : ℝ}

/-- The trace norm squared of a variational evolution, divided by two, has derivative the
pairing of the energy path with the forcing less the diffusion term on a positive
interval. The derivative identity is in integrated form. -/
public theorem Evolution.energy {x : H Ω} {v f : Lp (V Ω) 2 (times T)} {y : ℝ → H Ω}
    (he : Evolution (coord Ω none) A T x f v y) (hT : 0 < T) :
    Primitive T (fun t => ‖y t‖ ^ 2 / 2) (fun t => ⟪v t, f t - A (v t)⟫) := by
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  refine convex_chain hT hg he.equation (Lp.memLp v) ((he.cont.norm.pow 2).div_const 2) ?_
  filter_upwards [he.val] with t ht
  intro r _
  rw [inner_sub_right, adjoint_inner_right, adjoint_inner_right, ← ht,
    real_inner_self_eq_norm_sq]
  nlinarith only [norm_sub_sq_real (y t) (y r), sq_nonneg ‖y t - y r‖]

private lemma trace_control {x : H Ω} {v f : Lp (V Ω) 2 (times T)} {y : ℝ → H Ω}
    (he : Evolution (coord Ω none) A T x f v y) (hT : 0 < T) (hB : 0 ≤ B)
    (hD : Diffusion (coord Ω none) A K)
    (hb : ∀ᵐ t ∂times T, ⟪f t, v t⟫ ≤ B * ‖y t‖ ^ 2) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ^ 2 ≤ ‖x‖ ^ 2 * Real.exp (2 * B * t) := by
  let J := fun t => ‖y t‖ ^ 2 / 2
  have hj : IntegrableOn J (Icc 0 T) := ((he.cont.norm.pow 2).div_const 2).integrableOn_compact
    isCompact_Icc
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  have hi : Integrable (fun t => ⟪v t, f t - A (v t)⟫) (times T) := by
    refine ((Lp.memLp v).norm.integrable_mul hg.norm).mono'
      ((Lp.aestronglyMeasurable v).inner hg.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  have H (t) (ht : t ∈ Icc 0 T) : J t ≤ ‖x‖ ^ 2 / 2 + (2 * B) * ∫ s in (0 : ℝ)..t, J s := by
    have hsub : volume.restrict (Ioc 0 t) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have h := he.energy hT 0 t le_rfl ht.1 ht.2
    dsimp only at h
    rw [he.initial] at h
    rw [add_comm, ← sub_le_iff_le_add]
    change ‖y t‖ ^ 2 / 2 - _ ≤ _
    rw [h, intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    have hm := hj.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    refine integral_mono_ae (hi.mono_measure hsub) (hm.const_mul _) ?_
    filter_upwards [hb.filter_mono (ae_mono hsub)] with s hs
    rw [inner_sub_right, real_inner_comm (f s) (v s)]
    unfold J
    linarith [hD.positive (v s)]
  intro t ht
  have h := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (by positivity : 0 ≤ 2 * B)
    hj (fun _ _ => div_nonneg (sq_nonneg _) zero_le_two) H t ht
  unfold J at h
  linarith

private lemma fisher_pair {x : H Ω} {v f : Lp (V Ω) 2 (times T)} {y : ℝ → H Ω}
    (he : Evolution (coord Ω none) A T x f v y) (hB : 0 ≤ B)
    (ha : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B)
    (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t)
    (hf : ∀ᵐ t ∂times T, MemLp (fun r => a t r * u t r * (1 - u t r)) 2 (volume.restrict Ω) ∧
      ∀ z, ⟪f t, z⟫ = ∫ r in Ω, a t r * u t r * (1 - u t r) * coord Ω none z r)
    (hu : ∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict Ω] u t)
    (hs : 0 ≤ᵐ[cylinder Ω T] uncurry a ∨
      ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ≤ 1) :
    ∀ᵐ t ∂times T, ⟪f t, v t⟫ ≤ B * ‖y t‖ ^ 2 := by
  have hor : ∀ᵐ t ∂times T, ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ a t r ∨ u t r ≤ 1 := by
    rcases hs with h | h
    · exact (Measure.ae_ae_of_ae_prod h).mono fun _ ht => ht.mono fun _ hr => Or.inl hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (h _ (Ioo_subset_Icc_self ht)).mono fun _ hr => Or.inr hr
  filter_upwards [he.val, hf, Measure.ae_ae_of_ae_prod ha, hor, ae_restrict_mem measurableSet_Ioo]
    with t hv ht hb ho hm
  have hmem := Ioo_subset_Icc_self hm
  have hn : ‖y t‖ ^ 2 = ∫ r in Ω, y t r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  rw [ht.2, hn, ← integral_const_mul]
  refine integral_mono_ae (ht.1.integrable_mul (Lp.memLp (coord Ω none (v t))))
    ((Lp.memLp (y t)).integrable_sq.const_mul B) ?_
  filter_upwards [hy t hmem, hu t hmem, hb, ho] with r hr h0 h1 h2
  change a t r * u t r * (1 - u t r) * coord Ω none (v t) r ≤ B * y t r ^ 2
  rw [← hv, ← hr]
  change 0 ≤ u t r at h0
  change |a t r| ≤ B at h1
  have hle : a t r * (1 - u t r) ≤ B := by
    rcases le_total 0 (a t r) with hp | hn
    · nlinarith [(le_abs_self _).trans h1]
    rcases h2 with hp | hp
    · nlinarith
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hp)).trans hB
  nlinarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (u t r))]

private lemma fisher_bound (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (ha : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B) (h0 : 0 ≤ᵐ[volume.restrict Ω] u₀)
    (hs : 0 ≤ᵐ[cylinder Ω T] uncurry a ∨ ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ 1)
    (hu : FisherPath A T a u₀ u) : MemLp (u T) 2 (volume.restrict Ω) ∧
      lpNorm (u T) 2 (volume.restrict Ω) ^ 2 ≤
        lpNorm u₀ 2 (volume.restrict Ω) ^ 2 * Real.exp (2 * B * T) := by
  have hn := hu.nonneg hΩ hd hT hD hA hB ha h0
  have hs' : 0 ≤ᵐ[cylinder Ω T] uncurry a ∨
      ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ≤ 1 := by
    refine hs.imp_right fun h => ?_
    simpa only [mul_zero, add_zero] using hu.affine hΩ hd hT hD hA hB ha (m := 0) h
      (Eventually.of_forall fun p => by simp)
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  have ht : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  refine ⟨(Lp.memLp _).ae_eq (hy T ht).symm, ?_⟩
  have hb := trace_control he hT hB hD (fisher_pair he hB ha hy hf hn hs') T ht
  simp only [lpNorm, eLpNorm_congr_ae hx, eLpNorm_congr_ae (hy T ht)]
  exact hb

private lemma fisher_realize (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (hu : FisherPath A T a u₀ u) :
    ∃ w, IsFisherKPPWeakSolution Ω D a u₀ T w := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  obtain ⟨w, Dw, hw, hv, hwy⟩ := path_gradient hΩ he.val
  refine ⟨w, Dw, weak_of_evolution hΩ hT hD hA hx he hw hv ?_ (fun t _ => hwy t)⟩
  have hm : MemLp (uncurry w) 2 (cylinder Ω T) := by rw [cylinder_eq]; exact hw.memLp
  have hmul : MemLp (uncurry a * uncurry w) 2 (cylinder Ω T) := ha.mul hm
  refine ⟨hmul.integrable_mul ((memLp_const (1 : ℝ)).sub hm), ?_⟩
  filter_upwards [hf, ae_restrict_mem measurableSet_Ioo] with t ht hm'
  intro z
  refine (ht.2 z).trans (integral_congr_ae ?_)
  filter_upwards [hy t (Ioo_subset_Icc_self hm'), hwy t] with r hr hr'
  rw [hr, hr']

/-- On a smooth bounded domain of dimension at most three, with positive time horizon,
admissible diffusivity, bounded growth rate, and nonnegative `L²` initial data, a global
Fisher–KPP weak solution exists if the growth rate is nonnegative almost everywhere
or the initial values do not exceed one almost everywhere. -/
public theorem global_fisher (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : IsAdmissibleDiffusivity Ω D d₀) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (hinit : MemLp u₀ 2 (volume.restrict Ω)) (h0 : 0 ≤ᵐ[volume.restrict Ω] u₀)
    (hs : 0 ≤ᵐ[cylinder Ω T] uncurry a ∨ ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ 1) :
    ∃ w, IsFisherKPPWeakSolution Ω D a u₀ T w := by
  let μ := volume.restrict Ω
  let B := lpNorm (uncurry a) ⊤ (cylinder Ω T)
  have hB : 0 ≤ B := lpNorm_nonneg
  have hb : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B := ae_le_lpNorm_exponent_top ha
  let R := lpNorm u₀ 2 μ
  let M := R ^ 2 * Real.exp (2 * B * T)
  have hR : 0 ≤ R := lpNorm_nonneg
  let P := fun x : E d → ℝ => MemLp x 2 μ ∧ lpNorm x 2 μ ≤ R + M + 1
  have hp : P u₀ := ⟨hinit, le_trans (le_add_of_nonneg_right (by unfold M; positivity))
    (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists hD
  obtain ⟨δ, hδ, H⟩ := local_existence hΩ hd hD.pos (R + M + 1) hB
  have hstep (b : ℝ) (hb' : 0 ≤ b) (s : ℝ) (hs' : s ∈ Ioc 0 δ) (hlt : b + s ≤ T) (x) (hx : P x) :
      ∃ w, FisherPath A s (fun t => a (b + t)) x w := by
    obtain ⟨hm, hle⟩ := shift_coefficient hb' hlt ha (P := fun r => |r| ≤ B) hb
    have he : eLpNorm x 2 μ ≤ ENNReal.ofReal (R + M + 1) := by
      rw [← ofReal_lpNorm hx.1]
      exact ENNReal.ofReal_le_ofReal hx.2
    obtain ⟨w, hw⟩ := H s hs' D _ x hD hm hle hx.1 he
    exact ⟨w, carries_fisher hΩ hd hs'.1 hD.memLp_top hA hm hx.1 hw⟩
  have hbound (s) (hst : s ∈ Ioc 0 T) (w) (hw : FisherPath A s a u₀ w) : P (w s) := by
    have hsub := ae_mono (cylinder_mono Ω hst.2)
    obtain ⟨hm, he⟩ := fisher_bound hΩ hd hst.1 hdiff hA hB (hb.filter_mono hsub) h0
      (hs.imp_left fun h => h.filter_mono hsub) hw
    have hle : lpNorm (w s) 2 μ ^ 2 ≤ M := he.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst.2 (by positivity))) (sq_nonneg _))
    exact ⟨hm, by nlinarith [sq_nonneg (lpNorm (w s) 2 μ - 1)]⟩
  obtain ⟨u, hu⟩ := continue_paths (F := fun t r c => a t r * c * (1 - c)) hT hδ hp hstep hbound
  exact fisher_realize hΩ hT hD.memLp_top hA ha hu

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
