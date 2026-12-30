/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Local
import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for the weak Fisher–KPP equation

To test differences with their positive parts, first pass a spatial chain rule from
smooth restrictions to the full energy graph. The finite-test estimate allows the
form to absorb the quadratic part of the reaction.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {T : ℝ}

private lemma dominated_path {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} (hv : Tendsto v atTop (𝓝 w))
    {g : ℕ → Lp ℝ 2 μ} {G : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ∀ᵐ x ∂μ, |g n x| ≤ C * |v n x|) (hG : MemLp G 2 μ)
    (he : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    Tendsto g atTop (𝓝 (hG.toLp G)) := by
  have hcv : Tendsto (fun n => C • v n) atTop (𝓝 (C • w)) := hv.const_smul C
  have hu := unifIntegrable_of_tendsto_Lp one_le_two (by norm_num)
    (fun n => Lp.memLp (C • v n)) (Lp.memLp (C • w))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hcv)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  refine tendsto_Lp_finite_of_tendsto_ae one_le_two (by norm_num)
    (fun n => (Lp.memLp (g n)).aestronglyMeasurable) hG (hu.ae_mono
      (fun n => (Lp.memLp (g n)).aestronglyMeasurable) ?_) he
  intro n
  filter_upwards [h n, Lp.coeFn_smul C (v n)] with x hx he'
  simp only [he', Pi.smul_apply, smul_eq_mul, ← ofReal_norm, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hC]
  exact ENNReal.ofReal_le_ofReal hx

private def JetLimit (Ω : Set (E d)) (f : Option (Fin d) → E d → ℝ) : Prop :=
  ∃ w : V Ω, ∀ j, coord Ω j w =ᵐ[volume.restrict Ω] f j

private lemma jet_limit (hb : Bornology.IsBounded Ω) {u : ℕ → V Ω} {w : V Ω}
    (hu : Tendsto u atTop (𝓝 w)) {v : ℕ → V Ω} {f : Option (Fin d) → E d → ℝ}
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict Ω)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n j, ∀ᵐ x ∂(volume.restrict Ω), |coord Ω j (v n) x| ≤ C * |coord Ω j (u n) x|)
    (he : ∀ j, ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n => coord Ω j (v n) x) atTop (𝓝 (f j x))) : JetLimit Ω f := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let a := fun j => (hf j).toLp (f j)
  have ha : Tendsto (fun n => (v n).val.ofLp) atTop (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    exact dominated_path (g := fun n => coord Ω j (v n))
      (((coord Ω j).continuous.tendsto w).comp hu) hC (fun n => h n j) (hf j) (he j)
  have hi : Tendsto (fun n => (v n).val) atTop (𝓝 (WithLp.toLp 2 a : Jet Ω)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Option (Fin d) => H Ω)).tendsto a).comp ha
  exact ⟨⟨_, (closed_energyGraph Ω).mem_of_tendsto hi
    (Eventually.of_forall fun n => (v n).property)⟩, fun j => (hf j).coeFn_toLp⟩

private def transform (w : V Ω) (F G : ℝ → ℝ) (j : Option (Fin d)) (x : E d) :=
  j.elim (F (coord Ω none w x)) (fun i => G (coord Ω none w x) * coord Ω (some i) w x)

private lemma transform_bound {F G : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, |F x| ≤ C * |x|) (hg : ∀ x, |G x| ≤ C) (w : V Ω) (j : Option (Fin d))
    (x : E d) : |transform w F G j x| ≤ C * |coord Ω j w x| := by
  cases j with
  | none => exact hf _
  | some i =>
    change |G _ * _| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)

private lemma transform_mem {F G : ℝ → ℝ} (hm : Measurable F) (hn : Measurable G)
    {C : ℝ} (hf : ∀ x, |F x| ≤ C * |x|) (hg : ∀ x, |G x| ≤ C)
    (w : V Ω) (j : Option (Fin d)) : MemLp (transform w F G j) 2 (volume.restrict Ω) := by
  have hv (i) := (Lp.stronglyMeasurable (coord Ω i w)).measurable
  refine (Lp.memLp (coord Ω j w)).of_le_mul (c := C) ?_
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using transform_bound hf hg w j x)
  cases j with
  | none => exact (hm.comp (hv none)).aestronglyMeasurable
  | some i => exact ((hn.comp (hv none)).mul (hv (some i))).aestronglyMeasurable

private lemma chain_smooth {F G : ℝ → ℝ} (hd : ∀ r, HasDerivAt F (G r) r)
    (hc : Continuous G) {w : V Ω} {φ : E d → ℝ} (hw : Represents w φ)
    (hm : ∀ j, MemLp (transform w F G j) 2 (volume.restrict Ω)) :
    JetLimit Ω (transform w F G) := by
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hd r).differentiableAt, by rwa [show deriv F = G from funext fun r => (hd r).deriv]⟩
  have hφ := hw.1.differentiable (by simp)
  have hv : transform w F G none =ᵐ[volume.restrict Ω] F ∘ φ := by
    filter_upwards [hw.2.1] with x hx
    simp [transform, hx]
  have hg (i) : transform w F G (some i) =ᵐ[volume.restrict Ω] partialDeriv i (F ∘ φ) := by
    filter_upwards [hw.2.1, hw.2.2 i] with x hx he
    have hh := ((hd (φ x)).comp_hasFDerivAt x (hφ x).hasFDerivAt).fderiv
    simp [transform, hx, he, partialDeriv, hh]
  obtain ⟨v, hv', hg'⟩ := exists_energy ((hm none).ae_eq hv)
    (fun i => (hm (some i)).ae_eq (hg i))
    (smooth_weak _ (hF.comp (hw.1.of_le (by simp))) Ω)
  refine ⟨v, ?_⟩
  rintro (_ | i)
  · exact hv'.trans hv.symm
  · exact (hg' i).trans (hg i).symm

private lemma ae_coordinates {u : ℕ → V Ω} {w : V Ω} (hu : Tendsto u atTop (𝓝 w))
    (s : Finset (Option (Fin d))) : ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ j ∈ s,
      ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun k => coord Ω j (u (n k)) x) atTop
        (𝓝 (coord Ω j w x)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨n, hn, hl⟩ := ih
    have he := ((coord Ω j).continuous.tendsto w).comp (hu.comp hn.tendsto_atTop)
    obtain ⟨m, hm, he'⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
    refine ⟨n ∘ m, hn.comp hm, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hs
    · exact he'
    · exact (hl i hs).mono fun _ ht => ht.comp hm.tendsto_atTop

private lemma chain_differentiable (hΩ : IsSmoothBoundedDomain Ω) {F G : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt F (G r) r) (hc : Continuous G) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |F x| ≤ C * |x|) (hg : ∀ x, |G x| ≤ C) (w : V Ω) :
    JetLimit Ω (transform w F G) := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hM := transform_mem hF.measurable hc.measurable hf hg (Ω := Ω)
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.mp (dense_smooth hΩ w)
  obtain ⟨n, hn, hl⟩ := ae_coordinates hul Finset.univ
  have h (k) : JetLimit Ω (transform (u (n k)) F G) := by
    obtain ⟨φ, hφ, -⟩ := hu (n k)
    exact chain_smooth hd hc hφ (hM _)
  choose v hv using h
  refine jet_limit hΩ.isBounded (v := v) (hul.comp hn.tendsto_atTop) (hM w) hC ?_ ?_
  · intro k j
    filter_upwards [hv k j] with x hx
    rw [hx]; exact transform_bound hf hg _ _ _
  · intro j
    filter_upwards [ae_all_iff.mpr (fun k => hv k j), hl none (Finset.mem_univ _),
      hl j (Finset.mem_univ _)] with x hx h0 hj
    simp_rw [hx]
    cases j with
    | none => exact (hF.tendsto _).comp h0
    | some i => exact ((hc.tendsto _).comp h0).mul hj

private lemma chain_limit (hΩ : IsSmoothBoundedDomain Ω) {F G : ℝ → ℝ}
    (hm : Measurable F) (hn : Measurable G) {f g : ℕ → ℝ → ℝ}
    (hd : ∀ n r, HasDerivAt (f n) (g n r) r) (hc : ∀ n, Continuous (g n))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n x, |f n x| ≤ C * |x|) (hg : ∀ n x, |g n x| ≤ C)
    (hfl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hgl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x))) (w : V Ω) :
    JetLimit Ω (transform w F G) := by
  choose v hv using fun n => chain_differentiable hΩ (hd n) (hc n) hC (hf n) (hg n) w
  have Hf (x) := le_of_tendsto ((hfl x).abs) (Eventually.of_forall fun n => hf n x)
  have Hg (x) := le_of_tendsto ((hgl x).abs) (Eventually.of_forall fun n => hg n x)
  refine jet_limit hΩ.isBounded (u := fun _ => w) (v := v) tendsto_const_nhds
    (transform_mem hm hn Hf Hg w) hC ?_ ?_
  · intro n j
    filter_upwards [hv n j] with x hx
    rw [hx]; exact transform_bound (hf n) (hg n) _ _ _
  · intro j
    filter_upwards [ae_all_iff.mpr (fun n => hv n j)] with x hx
    simp_rw [hx]
    cases j with
    | none => exact hfl _
    | some i => exact (hgl _).mul_const _

/-! ### Nonlinear energy tests -/

private lemma positive_jet (hΩ : IsSmoothBoundedDomain Ω) (w : V Ω) :
    JetLimit Ω (transform w (fun x => max x 0) (fun x => if 0 < x then 1 else 0)) := by
  let G := fun x : ℝ => if 0 < x then (1 : ℝ) else 0
  let g := fun (n : ℕ) (x : ℝ) => Real.smoothTransition (n * x)
  let f := fun n (x : ℝ) => ∫ y in (0 : ℝ)..x, g n y
  have hc (n) : Continuous (g n) := Real.smoothTransition.continuous.comp
    (continuous_const.mul continuous_id)
  have hb (n y) : ‖g n y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hl (x) : Tendsto (fun n => g n x) atTop (𝓝 (G x)) := by
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < x
    · have ht : Tendsto (fun n : ℕ => (n : ℝ) * x) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const h
      filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
      simp [g, G, h, Real.smoothTransition.one_of_one_le hn]
    · filter_upwards with n
      have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (not_lt.mp h)
      simp [g, G, h, Real.smoothTransition.zero_of_nonpos hn]
  refine chain_limit hΩ (measurable_id.max measurable_const)
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    (f := f) (g := g) ?_ hc (C := 1) zero_le_one ?_ (fun n y => hb n y) ?_ hl w
  · intro n x
    exact intervalIntegral.integral_hasDerivAt_right ((hc n).intervalIntegrable _ _)
      (hc n).stronglyMeasurable.stronglyMeasurableAtFilter (hc n).continuousAt
  · intro n x
    simpa only [Real.norm_eq_abs, sub_zero] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := g n)
        fun y _ => hb n y)
  · intro x
    have he : (∫ y in (0 : ℝ)..x, G y) = max x 0 := by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, intervalIntegral.integral_of_le h]
        refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ))
          (fun y hy => ite_eq_left hy.1)).trans ?_
        simp [Real.volume_real_Ioc, h]
      · rw [max_eq_right h, intervalIntegral.integral_symm, intervalIntegral.integral_of_le h]
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
          (fun y hy => ite_eq_right (not_lt.mpr hy.2))]
        simp
    rw [id_eq, ← he]
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := g)
      (fun _ => 1) (Eventually.of_forall fun n => (hc n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun y _ => hb n y)
      intervalIntegrable_const (Eventually.of_forall fun y _ => hl y)

private lemma positive_test (hΩ : IsSmoothBoundedDomain Ω) (w : V Ω) :
    ∃ z : V Ω, coord Ω none z = Lp.posPart (coord Ω none w) ∧ ‖z‖ ≤ ‖w‖ ∧
      ∀ D A, HasForm Ω D A → ⟪A w, z⟫ = ⟪A z, z⟫ := by
  obtain ⟨z, hz⟩ := positive_jet hΩ w
  have he (i) : ∀ᵐ x ∂(volume.restrict Ω), coord Ω (some i) z x = 0 ∨
      coord Ω (some i) z x = coord Ω (some i) w x := by
    filter_upwards [hz (some i)] with x hx
    by_cases h : 0 < coord Ω none w x <;> simp [hx, transform, h]
  have hn (j) : ‖coord Ω j z‖ ≤ ‖coord Ω j w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    cases j with
    | none =>
      filter_upwards [hz none] with x hx
      simp only [hx, transform, Option.elim_none, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right (coord Ω none w x) 0)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    | some i =>
      filter_upwards [he i] with x hx
      rcases hx with hx | hx <;> simp [hx]
  refine ⟨z, Lp.ext ((hz none).trans (Lp.coeFn_posPart _).symm), ?_, ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_energy, norm_sq_energy]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hn _) _)
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hn _) _)
  · intro D A hA
    rw [hA, hA]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [he i] with x hx
    rcases hx with hx | hx <;> simp [hx]

/-- A transform of energy vectors that is bounded in the energy norm by a constant
multiple and whose values vary continuously in spatial `L²` preserves square-integrable
paths on smooth bounded domains. -/
public theorem transform_path (hΩ : IsSmoothBoundedDomain Ω) (P : V Ω → V Ω)
    {L : ℝ} (hb : ∀ w, ‖P w‖ ≤ L * ‖w‖) {p : H Ω → H Ω} (hc : Continuous p)
    (he : ∀ w, coord Ω none (P w) = p (coord Ω none w)) (v : Lp (V Ω) 2 (times T)) :
    MemLp (fun t => P (v t)) 2 (times T) := by
  borelize ↥(H Ω) (V Ω)
  have hme := (coord Ω none).continuous.measurableEmbedding
    (coord_injective hΩ.hasSmoothBoundary.isOpen)
  refine (Lp.memLp v).of_le_mul (c := L) ?_ (Eventually.of_forall fun t => hb _)
  apply AEMeasurable.aestronglyMeasurable
  apply hme.aemeasurable_comp_iff.mp
  simp only [comp_def, he]
  exact (hc.comp (coord Ω none).continuous).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable v) |>.aemeasurable

private lemma positive_support (a b : H Ω) :
    ⟪Lp.posPart a, b - a⟫ ≤ ‖Lp.posPart b‖ ^ 2 / 2 - ‖Lp.posPart a‖ ^ 2 / 2 := by
  have hi (w : H Ω) : ‖w‖ ^ 2 = ∫ x in Ω, w x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  rw [hi, hi, L2.inner_def, ← integral_div, ← integral_div,
    ← integral_sub ((Lp.memLp _).integrable_sq.div_const 2)
      ((Lp.memLp _).integrable_sq.div_const 2)]
  refine integral_mono_ae (L2.integrable_inner _ _) (((Lp.memLp _).integrable_sq.div_const 2).sub
    ((Lp.memLp _).integrable_sq.div_const 2)) ?_
  filter_upwards [Lp.coeFn_posPart a, Lp.coeFn_posPart b, Lp.coeFn_sub b a] with x ha hb he
  simp only [ha, hb, he, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
  rcases le_total (a x) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (max (b x) 0)]
  rw [max_eq_left h]
  nlinarith [sq_nonneg (a x - max (b x) 0), mul_le_mul_of_nonneg_left (le_max_left (b x) 0) h]

variable {A : V Ω →L[ℝ] V Ω} {D : E d → ℝ} {x : H Ω} {v f : Lp (V Ω) 2 (times T)}
    {y : ℝ → H Ω}

/-- On a smooth bounded domain for a diffusion operator with the specified gradient
form, the squared spatial `L²` norm of the positive part of the trace, divided by two,
has derivative given by testing the forcing against the positive part and subtracting
its diffusion energy. There is a square-integrable energy path representing the positive
part at every time of the energy path. The identity holds as a primitive on `[0,T]`
when `T > 0`. -/
public theorem positive_chain (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hA : HasForm Ω D A) (he : Evolution (coord Ω none) A T x f v y) :
    ∃ z : ℝ → V Ω, MemLp z 2 (times T) ∧ (∀ t, coord Ω none (z t) = Lp.posPart
      (coord Ω none (v t))) ∧ Primitive T (fun t => ‖Lp.posPart (y t)‖ ^ 2 / 2)
        (fun t => ⟪z t, f t⟫ - ⟪z t, A (z t)⟫) := by
  choose P hp hn ha using positive_test hΩ
  have hm := transform_path hΩ P (L := 1) (fun w => by simpa using hn w)
    Lp.continuous_posPart hp v
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  have hc := ((Lp.continuous_posPart.comp_continuousOn he.cont).norm.pow 2).div_const 2
  have H := convex_chain hT hg he.equation hm hc
  refine ⟨_, hm, fun t => hp (v t), ?_⟩
  have H' : Primitive T (fun t => ‖Lp.posPart (y t)‖ ^ 2 / 2)
      (fun t => ⟪P (v t), f t - A (v t)⟫) := by
    apply H
    filter_upwards [he.val] with t ht
    intro r _
    rw [← map_sub, adjoint_inner_right, hp, ← ht]
    exact positive_support _ _
  intro a b ha' hab hb
  refine (H' a b ha' hab hb).trans (integral_congr_ae ?_)
  filter_upwards with t
  rw [inner_sub_right, real_inner_comm (A (v t)) (P (v t)), ha _ D A hA,
    real_inner_comm (P (v t)) (A (P (v t)))]

/-! ### Absorption and comparison -/

local instance four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private lemma fourth_bound (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V Ω, ∃ q : Lp ℝ 4 (volume.restrict Ω),
      q =ᵐ[volume.restrict Ω] coord Ω none w ∧ ‖q‖ ≤ ε * ‖w‖ + C * ‖coord Ω none w‖ := by
  let M := volume.real Ω ^ (1 / 20 : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ι, hi, z, hz⟩ := finite_test_bound hΩ hd hδ
  let C := ∑ j, ‖coord Ω none (z j)‖
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨M * C, by positivity, fun w => ?_⟩
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (4 : ℝ≥0∞) ≤ 5 by norm_num)
    (Lp.aestronglyMeasurable (coord Ω none w))
  norm_num at hh
  have hn := hh.trans (mul_le_mul_left (hz w) _)
  have hv : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have ht := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := δ * ‖w‖ +
    ∑ j, |⟪coord Ω none (z j), coord Ω none w⟫|))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hv)
  have hm : MemLp (coord Ω none w) 4 (volume.restrict Ω) := hn.trans_lt (lt_top_iff_ne_top.mpr ht)
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hb := ENNReal.toReal_mono ht hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at hb
  have hs : (∑ j, |⟪coord Ω none (z j), coord Ω none w⟫|) ≤ C * ‖coord Ω none w‖ := by
    unfold C
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => abs_real_inner_le_norm _ _
  have he : δ * M ≤ ε := by
    calc
      _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  refine hb.trans ?_
  change (_ + _) * M ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right he (norm_nonneg w),
    mul_le_mul_of_nonneg_right hs hM]

private lemma scalar_absorb {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ ε > 0, ∀ C : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ a b c : ℝ, 0 ≤ c → a ^ 2 ≤ b ^ 2 + K * c →
      B * (ε * a + C * b) ^ 2 - c ≤ L * (b ^ 2 / 2) := by
  let ε := (Real.sqrt (2 * B * K + 1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have he : 2 * B * ε ^ 2 * K ≤ 1 := by
    rw [show 2 * B * ε ^ 2 * K = 2 * B * K * ε ^ 2 by ring]
    unfold ε
    rw [inv_pow, Real.sq_sqrt (by positivity), ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨ε, hε, fun C => ⟨4 * B * (ε ^ 2 + C ^ 2), by positivity, fun a b c hc hab => ?_⟩⟩
  have hs : (ε * a + C * b) ^ 2 ≤ 2 * (ε ^ 2 * a ^ 2 + C ^ 2 * b ^ 2) := by
    nlinarith only [sq_nonneg (ε * a - C * b)]
  nlinarith only [mul_le_mul_of_nonneg_left hs hB, mul_le_mul_of_nonneg_right he hc,
    mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2 * B * ε ^ 2)]

private lemma absorb {K B : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    (hD : Diffusion (coord Ω none) A K) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : V Ω) (c : H Ω), ‖c‖ ≤ B →
      (∫ r in Ω, c r * (coord Ω none w r) ^ 2) - ⟪w, A w⟫ ≤ L * (‖coord Ω none w‖ ^ 2 / 2) := by
  obtain ⟨ε, hε, hScalar⟩ := scalar_absorb hB hD.nonneg
  obtain ⟨C, -, hC⟩ := fourth_bound hΩ hd hε
  obtain ⟨L, hL, h⟩ := hScalar C
  refine ⟨L, hL, fun w c hc => ?_⟩
  obtain ⟨q, hq, hq'⟩ := hC w
  have he : (∫ r in Ω, c r * (coord Ω none w r) ^ 2) = ⟪c, (q • q : H Ω)⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) q q, hq] with x hx hx'
    simp only [RCLike.inner_apply, conj_trivial, hx, smul_eq_mul, Pi.mul_apply, hx']
    ring
  rw [he]
  refine le_trans (sub_le_sub ?_ le_rfl) (h _ _ _ (hD.positive w) (hD.estimate w))
  exact (real_inner_le_norm _ _).trans (mul_le_mul hc ((Lp.norm_smul_le q q).trans
    (by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) hq')) (norm_nonneg _) hB)

private lemma primitive_nonpos {J g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hJ : ContinuousOn J (Icc 0 T))
    (hp : ∀ t, 0 ≤ J t) (h0 : J 0 = 0) (he : Primitive T J g) (hi : Integrable g (times T))
    (hle : ∀ᵐ t ∂times T, g t ≤ L * J t) : ∀ t ∈ Icc 0 T, J t = 0 := by
  have hu : IntegrableOn J (Icc 0 T) := hJ.integrableOn_compact isCompact_Icc
  have hh (t) (ht : t ∈ Icc 0 T) : J t ≤ 0 + L * ∫ s in (0 : ℝ)..t, J s := by
    have hm : volume.restrict (Ioc 0 t) ≤ times T := by
      rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have hj : IntegrableOn J (Ioc 0 t) := hu.mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    have h := he 0 t le_rfl ht.1 ht.2
    rw [h0, sub_zero] at h
    rw [h, zero_add, intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    exact integral_mono_ae (hi.mono_measure hm) (hj.const_mul L) (hle.filter_mono (ae_mono hm))
  intro t ht
  have h := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hL hu (fun t _ => hp t) hh t ht
  rw [zero_mul] at h
  exact le_antisymm h (hp t)

/-- For `T > 0` and a smooth bounded domain in dimension at most three, an evolution
with almost everywhere nonpositive initial data stays nonpositive almost everywhere
in space at every time. Assume the diffusion has the specified gradient form and energy
estimate. At almost every time there must be a potential of spatial `L²` norm at most
`B ≥ 0` for which the forcing paired with any energy vector representing the positive
part is bounded by the integral of the potential times its squared value. -/
public theorem nonpos_of_evolution (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    {K B : ℝ} (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A)
    (he : Evolution (coord Ω none) A T x f v y) (hx : ∀ᵐ r ∂(volume.restrict Ω), x r ≤ 0)
    (hB : 0 ≤ B) (hf : ∀ᵐ t ∂times T, ∃ c : H Ω, ‖c‖ ≤ B ∧ ∀ w : V Ω,
      coord Ω none w = Lp.posPart (coord Ω none (v t)) →
      ⟪f t, w⟫ ≤ ∫ r in Ω, c r * (coord Ω none w r) ^ 2) :
    ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), y t r ≤ 0 := by
  obtain ⟨z, hz, hz', hchain⟩ := positive_chain hΩ hT hA he
  obtain ⟨L, hL, h⟩ := absorb hΩ hd hD hB
  have hc := ((Lp.continuous_posPart.comp_continuousOn he.cont).norm.pow 2).div_const 2
  have h0 : Lp.posPart (y 0) = 0 := by
    rw [he.initial]
    apply Lp.ext
    filter_upwards [hx, Lp.coeFn_posPart x, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with r hr hp h0
    rw [hp, max_eq_right hr, h0]; rfl
  have hi {g : ℝ → V Ω} (hg : MemLp g 2 (times T)) :
      Integrable (fun t => ⟪z t, g t⟫) (times T) := by
    refine (hz.norm.integrable_mul hg.norm).mono'
      (hz.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  have hl : ∀ᵐ t ∂times T, ⟪z t, f t⟫ - ⟪z t, A (z t)⟫ ≤ L * (‖Lp.posPart (y t)‖ ^ 2 / 2) := by
    filter_upwards [hf, he.val] with t ht hval
    obtain ⟨c, hb, hw⟩ := ht
    rw [hval, ← hz', real_inner_comm (f t) (z t)]
    exact le_trans (sub_le_sub (hw _ (hz' t)) le_rfl) (h (z t) c hb)
  intro t ht
  have hh := primitive_nonpos (J := fun t => ‖Lp.posPart (y t)‖ ^ 2 / 2)
    hL hc (fun _ => div_nonneg (sq_nonneg _) zero_le_two) (by simp [h0]) hchain
    ((hi (Lp.memLp f)).sub (hi (hz.continuousLinearMap_comp A))) hl t ht
  have hzero : Lp.posPart (y t) = 0 := by simpa using hh
  have hpos := Lp.coeFn_posPart (y t)
  rw [hzero] at hpos
  filter_upwards [hpos, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with r hr hr'
  exact (le_max_left _ _).trans (hr.symm.trans hr').le

/-! ### Comparison of two forced evolutions -/

/-- A variational solution with prescribed initial and trace representatives. The field
`Q` represents the forcing by spatial `L²` pairings for almost every time, without
requiring a square-integrable `L²` norm in time. -/
@[expose] public def Carries (A : V Ω →L[ℝ] V Ω) (T : ℝ) (u₀ : E d → ℝ)
    (u Q : ℝ → E d → ℝ) : Prop :=
  ∃ (x : H Ω) (v f : Lp (V Ω) 2 (times T)) (y : ℝ → H Ω),
    Evolution (coord Ω none) A T x f v y ∧ u₀ =ᵐ[volume.restrict Ω] x ∧
    (∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t) ∧
    ∀ᵐ t ∂times T, MemLp (Q t) 2 (volume.restrict Ω) ∧
      ∀ z, ⟪f t, z⟫ = ∫ r in Ω, Q t r * coord Ω none z r

variable {u₀ u₁ : E d → ℝ} {u u' Q Q' a : ℝ → E d → ℝ} {d₀ B : ℝ}

/-- A spatial energy vector on a smooth bounded domain in dimension at most three
has an `L⁴` value. -/
public theorem value_four (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (w : V Ω) :
    MemLp (coord Ω none w) 4 (volume.restrict Ω) := by
  obtain ⟨_, -, h⟩ := fourth_bound hΩ hd zero_lt_one
  obtain ⟨q, hq, -⟩ := h w
  exact (Lp.memLp q).ae_eq hq

/-- For a bounded growth rate, any Fisher–KPP weak solution on a smooth bounded domain
in dimension at most three, with spatial `L²` initial data, positive horizon and
bounded diffusivity represented by `A`, carries the Fisher–KPP reaction. -/
public theorem carries_fisher (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (h0 : MemLp u₀ 2 (volume.restrict Ω))
    (hu : IsFisherKPPWeakSolution Ω D a u₀ T u) :
    Carries A T u₀ u (fun t r => a t r * u t r * (1 - u t r)) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨v, f, y, he, hy, hf⟩ := lift_fisher hΩ hd hT hD hA ha h0 hu
  refine ⟨_, v, f, y, he, h0.coeFn_toLp.symm, hy, ?_⟩
  filter_upwards [he.val, hf.2, ha.aestronglyMeasurable.prodMk_left,
    Measure.ae_ae_of_ae_prod (ae_le_lpNorm_exponent_top ha), ae_restrict_mem measurableSet_Ioo]
    with t ht ht' hm hb hmem
  have hmt : MemLp (a t) ⊤ (volume.restrict Ω) := memLp_top_of_bound hm _ hb
  have hs := hy t (Ioo_subset_Icc_self hmem)
  rw [ht] at hs
  have h4 := (value_four hΩ hd (v t)).ae_eq hs.symm
  have h4' : MemLp (a t * u t) 4 (volume.restrict Ω) := hmt.mul h4
  exact ⟨h4'.mul ((memLp_const (1 : ℝ)).sub h4), ht'⟩

private lemma affine_increment {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (e : X) (l r b m : ℝ) :
    L ((b + r * m) • e) - L ((b + l * m) • e) = (r - l) • L (m • e) := by
  rw [map_smul, map_smul, map_smul, ← sub_smul, smul_smul,
    show b + r * m - (b + l * m) = (r - l) * m by ring]

set_option maxHeartbeats 500000 in
-- The affine path uses the nested `Lp` representatives of the time and spatial constants.
/-- A spatially constant affine function carries its slope on a smooth bounded domain
for any operator representing a diffusion form. -/
public theorem carries_affine (hΩ : IsSmoothBoundedDomain Ω) (hA : HasForm Ω D A)
    (b m : ℝ) : Carries A T (fun _ => b) (fun t _ => b + t * m) (fun _ _ => m) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨k, hk⟩ := smooth_energy hΩ.isBounded (contDiff_const (c := (1 : ℝ)))
  let i := coord Ω none
  let e := i k
  have he : e =ᵐ[volume.restrict Ω] fun _ => (1 : ℝ) := hk.2.1
  have hA0 : A k = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left, hA]
    apply Finset.sum_eq_zero
    intro j _
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hk.2.2 j] with r hr
    simp [hr, partialDeriv]
  let p := fun t : ℝ => b + t * m
  have hp : Continuous p := continuous_const.add (continuous_id.mul continuous_const)
  let z := fun t : ℝ => p t • k
  have hm : MemLp z 2 (times T) := by
    have hc : Continuous z := hp.smul continuous_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc 0 T))
    apply MemLp.mono_exponent _ (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
    exact memLp_top_of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hC _ (Ioo_subset_Icc_self ht))
  let q := i.adjoint (m • e)
  let f := Lp.const 2 (times T) q
  have hq : f =ᵐ[times T] fun _ => q := Lp.coeFn_const _ _ _
  have hs (c : ℝ) : (fun _ => c) =ᵐ[volume.restrict Ω] (c • e : H Ω) := by
    filter_upwards [he, Lp.coeFn_smul c e] with r hr hr'
    simp only [hr', Pi.smul_apply, hr, smul_eq_mul, mul_one]
  refine ⟨b • e, hm.toLp z, f, fun t => p t • e, ?_, hs _, fun t _ => hs _, ?_⟩
  · refine ⟨(hp.smul continuous_const).continuousOn, ?_, by simp [p], ?_⟩
    · filter_upwards [hm.coeFn_toLp] with t ht
      rw [ht, show z t = p t • k from rfl, map_smul]
    · intro l r hl hlr hr
      have hsub : volume.restrict (Ioc l r) ≤ times T := by
        rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact Measure.restrict_mono (Ioc_subset_Ioc hl hr) le_rfl
      have hh : (fun t => f t - A (hm.toLp z t)) =ᵐ[times T] fun _ => q := by
        filter_upwards [hm.coeFn_toLp, hq] with t ht ht'
        simp only [ht, ht', z, map_smul, hA0, smul_zero, sub_zero]
      rw [integral_congr_ae (hh.filter_mono (ae_mono hsub)), setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hlr)]
      exact affine_increment i.adjoint e l r b m
  · filter_upwards [hq] with t ht
    refine ⟨memLp_const _, fun w => ?_⟩
    rw [ht, show q = i.adjoint (m • e) from rfl, adjoint_inner_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs m] with r hr
    simp [RCLike.inner_apply, ← hr, i, mul_comm]

private lemma potential (hΩ : IsSmoothBoundedDomain Ω) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : H Ω, ∃ c : H Ω, ‖c‖ ≤ B * (M + ‖x‖ + ‖y‖) ∧
      ∀ᵐ r ∂(volume.restrict Ω), c r = B * (1 + |x r| + |y r|) := by
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let e := Lp.const 2 μ (1 : ℝ)
  let l := fun x : H Ω => (Lp.memLp x).norm.toLp _
  have hl (x) : ‖l x‖ = ‖x‖ := by
    unfold l
    rw [Lp.norm_toLp, Lp.norm_def, toReal_eLpNorm, toReal_eLpNorm,
      lpNorm_norm (Lp.aestronglyMeasurable x)]
  refine ⟨‖e‖, norm_nonneg _, fun x y => ⟨B • (e + l x + l y), ?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB, ← hl x, ← hl y]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) hB
  · filter_upwards [Lp.coeFn_smul B (e + l x + l y), Lp.coeFn_add (e + l x) (l y),
      Lp.coeFn_add e (l x), Lp.coeFn_const 2 μ (1 : ℝ), (Lp.memLp x).norm.coeFn_toLp,
      (Lp.memLp y).norm.coeFn_toLp] with r h1 h2 h3 h4 h5 h6
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.add_apply]
    change B * (e r + l x r + l y r) = _
    unfold e l
    rw [h4, h5, h6, Real.norm_eq_abs, Real.norm_eq_abs]; rfl

private lemma potential_pair (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    {q q' : E d → ℝ} (hq : MemLp q 2 (volume.restrict Ω)) (hq' : MemLp q' 2 (volume.restrict Ω))
    (x y c : H Ω) (w : V Ω) (hw : coord Ω none w = Lp.posPart (x - y))
    (h : ∀ᵐ r ∂(volume.restrict Ω), y r < x r → q r - q' r ≤ c r * (x r - y r)) :
    (∫ r in Ω, q r * coord Ω none w r) - (∫ r in Ω, q' r * coord Ω none w r) ≤
      ∫ r in Ω, c r * (coord Ω none w r) ^ 2 := by
  have hv := Lp.memLp (coord Ω none w)
  have h4 := value_four hΩ hd w
  have hs : MemLp (fun r => coord Ω none w r ^ 2) 2 (volume.restrict Ω) := by
    simp only [sq]; exact h4.mul h4
  refine (integral_sub (hq.integrable_mul hv) (hq'.integrable_mul hv)).symm.le.trans ?_
  refine integral_mono_ae ((hq.integrable_mul hv).sub (hq'.integrable_mul hv))
    ((Lp.memLp c).integrable_mul hs) ?_
  have he := Lp.coeFn_posPart (x - y)
  rw [← hw] at he
  filter_upwards [he, Lp.coeFn_sub x y, h] with r hr heq hh
  simp only [hr, heq, Pi.sub_apply, Pi.mul_apply]
  rcases lt_or_ge (y r) (x r) with hlt | hle
  · rw [max_eq_left (sub_nonneg.mpr hlt.le), ← sub_mul, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh hlt) (sub_nonneg.mpr hlt.le)
  · simp [max_eq_right (sub_nonpos.mpr hle)]

/-- For variational solutions on a smooth bounded domain in dimension at most three
with positive time horizon, the same gradient diffusion and the energy estimate,
initial order almost everywhere persists almost everywhere in space at every time.
Where `u > u'`, the source difference must be bounded above by
`B (1 + |u| + |u'|) (u - u')` almost everywhere for some nonnegative `B`. -/
public theorem Carries.compare (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    {K : ℝ} (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (hu : Carries A T u₀ u Q) (hu' : Carries A T u₁ u' Q') (h0 : u₀ ≤ᵐ[volume.restrict Ω] u₁)
    (h : ∀ᵐ p ∂cylinder Ω T, u' p.1 p.2 < u p.1 p.2 → Q p.1 p.2 - Q' p.1 p.2 ≤
      B * (1 + |u p.1 p.2| + |u' p.1 p.2|) * (u p.1 p.2 - u' p.1 p.2)) :
    ∀ t ∈ Icc 0 T, u t ≤ᵐ[volume.restrict Ω] u' t := by
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  obtain ⟨x', v', f', y', he', hx', hy', hf'⟩ := hu'
  obtain ⟨M, hM, hp⟩ := potential hΩ hB
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn he.cont
  obtain ⟨R', hR'⟩ := isCompact_Icc.exists_bound_of_continuousOn he'.cont
  have hr := (norm_nonneg _).trans (hR 0 ⟨le_rfl, hT.le⟩)
  have hr' := (norm_nonneg _).trans (hR' 0 ⟨le_rfl, hT.le⟩)
  have hinit : ∀ᵐ r ∂(volume.restrict Ω), (x - x') r ≤ 0 := by
    filter_upwards [h0, hx, hx', Lp.coeFn_sub x x'] with r hle ha hb heq
    rw [heq, Pi.sub_apply, ← ha, ← hb]; exact sub_nonpos.mpr hle
  have hdif := nonpos_of_evolution hΩ hd hT hD hA (he.sub he') hinit
    (show 0 ≤ B * (M + R + R') by positivity)
  have hpair : ∀ᵐ t ∂times T, ∃ c : H Ω, ‖c‖ ≤ B * (M + R + R') ∧ ∀ w : V Ω,
      coord Ω none w = Lp.posPart (coord Ω none ((v - v') t)) →
      ⟪(f - f') t, w⟫ ≤ ∫ r in Ω, c r * (coord Ω none w r) ^ 2 := by
    filter_upwards [hf, hf', he.val, he'.val, Lp.coeFn_sub v v', Lp.coeFn_sub f f',
      Measure.ae_ae_of_ae_prod h, ae_restrict_mem measurableSet_Ioo]
      with t ht ht' hv hv' hvs hfs hl hm
    have hm' := Ioo_subset_Icc_self hm
    obtain ⟨c, hc, hc'⟩ := hp (y t) (y' t)
    refine ⟨c, hc.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (hR _ hm')) (hR' _ hm')) hB), fun w hw => ?_⟩
    rw [hvs, Pi.sub_apply, map_sub, ← hv, ← hv'] at hw
    rw [hfs, Pi.sub_apply, inner_sub_left, ht.2, ht'.2]
    refine potential_pair hΩ hd ht.1 ht'.1 _ _ _ _ hw ?_
    filter_upwards [hy _ hm', hy' _ hm', hc', hl] with r ha hb hc hr
    rw [hc, ← ha, ← hb]
    exact hr
  intro t ht
  filter_upwards [hdif hpair t ht, hy t ht, hy' t ht, Lp.coeFn_sub (y t) (y' t)]
    with r hr hr₁ hr₂ heq
  rw [Pi.sub_apply, heq, Pi.sub_apply] at hr
  rw [hr₁, hr₂]; exact sub_nonpos.mp hr

/-! ### Fisher–KPP order and affine supersolutions -/

/-- The initial and time-dependent representatives form a variational solution with
the Fisher–KPP reaction at growth rate `a`. -/
@[expose] public def FisherPath (A : V Ω →L[ℝ] V Ω) (T : ℝ) (a : ℝ → E d → ℝ)
    (u₀ : E d → ℝ) (u : ℝ → E d → ℝ) : Prop :=
  Carries A T u₀ u (fun t r => a t r * u t r * (1 - u t r))

private lemma fisher_growth {a B r s : ℝ} (ha : |a| ≤ B) (h : s < r) :
    a * r * (1 - r) - a * s * (1 - s) ≤ B * (1 + |r| + |s|) * (r - s) := by
  have hh : |1 - r - s| ≤ 1 + |r| + |s| := by
    have hr := abs_le.mp (le_refl |r|)
    have hs := abs_le.mp (le_refl |s|)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := (abs_nonneg a).trans ha
  calc
    _ = a * (1 - r - s) * (r - s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul ha hh (abs_nonneg _) hb)) (sub_nonneg.mpr h.le)

variable {K : ℝ}

/-- On a smooth bounded domain in dimension at most three, with positive horizon,
common gradient diffusion with the energy estimate, and a common growth rate bounded
in magnitude by `B ≥ 0` almost everywhere, Fisher–KPP paths preserve almost everywhere
initial order at every time in `[0,T]`. -/
public theorem FisherPath.compare (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (ha : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B)
    (hu : FisherPath A T a u₀ u) (hu' : FisherPath A T a u₁ u') (h0 : u₀ ≤ᵐ[volume.restrict Ω] u₁) :
    ∀ t ∈ Icc 0 T, u t ≤ᵐ[volume.restrict Ω] u' t := by
  exact Carries.compare hΩ hd hT hD hA hB hu hu' h0 (ha.mono fun _ ht => fisher_growth ht)

/-- On a smooth bounded domain of dimension at most three and a positive interval,
a Fisher–KPP path with gradient diffusion and the energy estimate preserves almost
everywhere nonnegativity of the initial data at every time when the growth rate
has magnitude at most `B ≥ 0` almost everywhere. -/
public theorem FisherPath.nonneg (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (ha : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B)
    (hu : FisherPath A T a u₀ u) (h0 : 0 ≤ᵐ[volume.restrict Ω] u₀) :
    ∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict Ω] u t := by
  have hz : FisherPath A T a 0 (fun _ _ => 0) := by
    simpa [FisherPath, Pi.zero_def] using (carries_affine (T := T) hΩ hA 0 0)
  exact hz.compare hΩ hd hT hD hA hB ha hu h0

/-- On a smooth bounded domain of dimension at most three for positive horizon, a
Fisher–KPP path with gradient diffusion and the energy estimate is at most `b + t * m`
almost everywhere in space at each time if this holds initially almost everywhere,
the growth rate has magnitude at most `B ≥ 0` almost everywhere, and the reaction
evaluated on the affine function is at most `m` almost everywhere. -/
public theorem FisherPath.affine (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (ha : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B)
    (hu : FisherPath A T a u₀ u) {b m : ℝ} (h0 : ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ b)
    (hs : ∀ᵐ p ∂cylinder Ω T, a p.1 p.2 * (b + p.1 * m) * (1 - (b + p.1 * m)) ≤ m) :
    ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ≤ b + t * m := by
  refine Carries.compare hΩ hd hT hD hA hB hu (carries_affine hΩ hA b m) h0 ?_
  filter_upwards [ha, hs] with p hp hp'
  intro hlt
  exact (sub_le_sub le_rfl hp').trans (fisher_growth hp hlt)

/-- For a smooth bounded domain in dimension at most three, positive horizon,
admissible diffusivity, bounded growth rate and square-integrable initial data,
any two Fisher–KPP weak solutions agree in spatial `L²` at every time. -/
public theorem fisher_unique (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : IsAdmissibleDiffusivity Ω D d₀) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (h0 : MemLp u₀ 2 (volume.restrict Ω)) {u u' : ℝ → E d → ℝ}
    (hu : IsFisherKPPWeakSolution Ω D a u₀ T u) (hu' : IsFisherKPPWeakSolution Ω D a u₀ T u') :
    ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] u' t := by
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists hD
  have hc := fun {v} (hv : IsFisherKPPWeakSolution Ω D a u₀ T v) =>
    carries_fisher hΩ hd hT hD.memLp_top hA ha h0 hv
  have hle {v w : ℝ → E d → ℝ} (hv : FisherPath A T a u₀ v) (hw : FisherPath A T a u₀ w) :=
    FisherPath.compare hΩ hd hT hdiff hA (lpNorm_nonneg (f := uncurry a)
      (p := ⊤) (μ := cylinder Ω T)) ((ae_le_lpNorm_exponent_top ha).mono
        (fun _ h => by rwa [Real.norm_eq_abs] at h)) hv hw EventuallyLE.rfl
  exact fun t ht => (hle (hc hu) (hc hu') t ht).antisymm (hle (hc hu') (hc hu) t ht)

/-- A property of an a.e. measurable real cylinder field that holds for almost every
spatial point at almost every time holds almost everywhere on the cylinder when the
property defines a measurable subset of the real line. -/
public theorem ae_cylinder {p : ℝ → Prop} (hp : MeasurableSet {x | p x})
    (hu : AEStronglyMeasurable (uncurry u) (cylinder Ω T))
    (h : ∀ᵐ t ∂times T, ∀ᵐ r ∂(volume.restrict Ω), p (u t r)) :
    ∀ᵐ z ∂cylinder Ω T, p (u z.1 z.2) := by
  have hm : ∀ᵐ z ∂cylinder Ω T, p (hu.mk (uncurry u) z) := by
    apply (Measure.ae_prod_iff_ae_ae (μ := times T) (ν := volume.restrict Ω)
      (p := fun z => p (hu.mk (uncurry u) z)) (hu.stronglyMeasurable_mk.measurable hp)).mpr
    filter_upwards [h, Measure.ae_ae_of_ae_prod hu.ae_eq_mk] with t ht he
    filter_upwards [ht, he] with r hr he'
    rwa [← he']
  filter_upwards [hm, hu.ae_eq_mk] with z hz he
  rwa [← he] at hz

private lemma transform_norm {p w : V Ω} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ∀ᵐ x ∂(volume.restrict Ω), |coord Ω j p x| ≤ C * |coord Ω j w x|) :
    ‖p‖ ≤ C * ‖w‖ := by
  have hh (j) : ‖coord Ω j p‖ ^ 2 ≤ C ^ 2 * ‖coord Ω j w‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Lp.norm_le_mul_norm_of_ae_le_mul (by simpa only [Real.norm_eq_abs] using h j)) _
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [norm_sq_energy, mul_pow, norm_sq_energy, mul_add, Finset.mul_sum]
  exact add_le_add (hh _) (Finset.sum_le_sum fun i _ => hh _)

/-- For a continuous bounded real function `g`, its primitive vanishing at zero is
Lipschitz, with constant any nonnegative uniform bound on `|g|`. -/
public theorem primitive_lipschitz {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ≥0}
    (hC : ∀ r, |g r| ≤ C) : LipschitzWith C (fun x => ∫ r in (0 : ℝ)..x, g r) := by
  let F := fun x => ∫ r in (0 : ℝ)..x, g r
  have hd (x) : HasDerivAt F (g x) x := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  apply lipschitzWith_of_nnNorm_deriv_le (f := F) (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact NNReal.coe_le_coe.mp (hC x)

/-- For a continuous bounded real `g` on the line, composing the values of a spatial
energy path on a smooth bounded domain with its primitive from zero gives another
square-integrable energy path. Its weak gradient is the old gradient multiplied by
`g` evaluated at the values of the original path. -/
public theorem primitive_path (hΩ : IsSmoothBoundedDomain Ω) {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ≥0} (hC : ∀ r, |g r| ≤ C) (v : Lp (V Ω) 2 (times T)) :
    ∃ z : ℝ → V Ω, MemLp z 2 (times T) ∧ ∀ t,
      (coord Ω none (z t) =ᵐ[volume.restrict Ω]
        fun x => ∫ r in (0 : ℝ)..coord Ω none (v t) x, g r) ∧
      ∀ i, coord Ω (some i) (z t) =ᵐ[volume.restrict Ω]
        fun x => g (coord Ω none (v t) x) * coord Ω (some i) (v t) x := by
  let F := fun x => ∫ r in (0 : ℝ)..x, g r
  have hF : LipschitzWith C F := primitive_lipschitz hg hC
  have h0 : F 0 = 0 := by simp [F]
  have hd (x) : HasDerivAt F (g x) x := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hb (x) : |F x| ≤ C * |x| := by
    simpa [h0, Real.dist_eq] using hF.dist_le_mul x 0
  choose P hp using chain_differentiable hΩ hd hg C.coe_nonneg hb hC
  have hn (w) : ‖P w‖ ≤ C * ‖w‖ := by
    apply transform_norm C.coe_nonneg
    intro j
    filter_upwards [hp w j] with x hx
    rw [hx]; exact transform_bound hb hC _ _ _
  have hc : Continuous (hF.compLp h0 : H Ω → H Ω) := (hF.lipschitzWith_compLp h0).continuous
  have he (w) : coord Ω none (P w) = hF.compLp h0 (coord Ω none w) :=
    Lp.ext ((hp w none).trans (hF.coeFn_compLp h0 _).symm)
  exact ⟨_, transform_path hΩ P hn hc he v, fun t => ⟨hp _ none, fun i => hp _ (some i)⟩⟩

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
