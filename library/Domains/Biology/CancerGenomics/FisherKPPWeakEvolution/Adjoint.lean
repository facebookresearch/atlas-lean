/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Entropy
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear equations for the adjoint

We first treat the forward equation with bounded potential and source one. In the
short-time fixed point the second factor of the reaction product is constant, so
the time step is independent of the initial value.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {T B K : ℝ} {A : V Ω →L[ℝ] V Ω}
    {D u₀ : E d → ℝ} {u a Q : ℝ → E d → ℝ} {F : ℝ → E d → ℝ → ℝ}

private lemma field_force (hΩ : IsSmoothBoundedDomain Ω) (hQ : MemLp (uncurry Q) 2 (cylinder Ω T)) :
    ∃ f : Lp (V Ω) 2 (times T), ∀ᵐ t ∂times T, MemLp (Q t) 2 (volume.restrict Ω) ∧
      ∀ z, ⟪f t, z⟫ = ∫ r in Ω, Q t r * coord Ω none z r := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨J, hJ⟩ := cylinder_equiv (μ := volume.restrict Ω) (times T)
  let g := J (hQ.toLp _)
  let i := coord Ω none
  refine ⟨i.adjoint.compLp g, ?_⟩
  filter_upwards [hJ (hQ.toLp _), Measure.ae_ae_of_ae_prod hQ.coeFn_toLp,
    i.adjoint.coeFn_compLp g] with t ht he ht'
  have h : g t =ᵐ[volume.restrict Ω] Q t := ht.trans he
  refine ⟨(Lp.memLp (g t)).ae_eq h, fun z => ?_⟩
  rw [ht', adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with r hr
  simp only [RCLike.inner_apply, conj_trivial, hr, i, mul_comm]

/-- On a smooth bounded domain for positive time and a bounded diffusivity represented
by `A`, a weak Neumann solution with `L²` initial data and `L²` cylinder source has a
variational lift carrying that source. -/
public theorem carries_of_square_source (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (h0 : MemLp u₀ 2 (volume.restrict Ω)) (hu : IsNeumannWeakSolution Ω D F u₀ T u)
    (hQ : MemLp (fun p => F p.1 p.2 (u p.1 p.2)) 2 (cylinder Ω T)) :
    Carries A T u₀ u (fun t r => F t r (u t r)) := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨Du, h⟩ := hu
  obtain ⟨v, hv⟩ := gradient_path hΩ h.spatialWeakGradient
  obtain ⟨f, hf⟩ := field_force (Q := fun t r => F t r (u t r)) hΩ hQ
  let y := fun t => if ht : t ∈ Icc 0 T then (h.memLp_slice t ht).toLp (u t) else 0
  have hy (t) (ht : t ∈ Icc 0 T) : u t =ᵐ[volume.restrict Ω] y t := by
    simp only [y, ht, ↓reduceDIte]
    exact (h.memLp_slice t ht).coeFn_toLp.symm
  have he : Forcing F u f := ⟨hQ.integrable one_le_two, hf.mono fun _ ht => ht.2⟩
  exact ⟨_, v, f, y, evolution_of_weak hΩ hT hD hA h hv he hy h0.coeFn_toLp.symm,
    h0.coeFn_toLp.symm, hy, hf⟩

private lemma linear_source (hΩ : IsSmoothBoundedDomain Ω)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (hu : MemLp (uncurry u) 2 (cylinder Ω T)) :
    MemLp (fun p => a p.1 p.2 * u p.1 p.2 + 1) 2 (cylinder Ω T) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hh : MemLp (uncurry a * uncurry u) 2 (cylinder Ω T) := ha.mul hu
  exact hh.add (memLp_const (1 : ℝ))

private lemma linear_realize (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (hu : Carries A T u₀ u (fun t r => a t r * u t r + 1)) :
    ∃ w, IsNeumannWeakSolution Ω D (fun t r x => a t r * x + 1) u₀ T w := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  obtain ⟨w, Dw, hw, hv, hwy⟩ := path_gradient hΩ he.val
  refine ⟨w, Dw, weak_of_evolution hΩ hT hD hA hx he hw hv ?_ (fun t _ => hwy t)⟩
  have hm : MemLp (uncurry w) 2 (cylinder Ω T) := by rw [cylinder_eq]; exact hw.memLp
  refine ⟨(linear_source hΩ ha hm).integrable one_le_two, ?_⟩
  filter_upwards [hf, ae_restrict_mem measurableSet_Ioo] with t ht hm'
  intro z
  refine (ht.2 z).trans (integral_congr_ae ?_)
  filter_upwards [hy t (Ioo_subset_Icc_self hm'), hwy t] with r hr hr'
  rw [hr, hr']

private lemma step_size (C D : ℝ) :
    ∃ δ > 0, ∀ t ∈ Ioc (0 : ℝ) δ, t ≤ 1 ∧ C * t ^ (1 / 6 : ℝ) * D ≤ 1 / 2 := by
  let p := fun t : ℝ => C * t ^ (1 / 6 : ℝ) * D
  have hc : Continuous p := (continuous_const.mul
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6))).mul continuous_const
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 ∧ p t < 1 / 2 :=
    (gt_mem_nhds zero_lt_one).and (hc.continuousAt.eventually
      (gt_mem_nhds (show p 0 < 1 / 2 by norm_num [p, Real.zero_rpow])))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
  have hi : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  exact ⟨(h hi).1.le, (h hi).2.le⟩

private lemma contract_point {X : Type} [NormedAddCommGroup X] [CompleteSpace X] (R : X → X)
    (h : ∀ f g, ‖R f - R g‖ ≤ 1 / 2 * ‖f - g‖) : ∃ f, R f = f := by
  have hc : ContractingWith (1 / 2) R := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact h f g
  exact ⟨hc.fixedPoint R, hc.fixedPoint_isFixedPt (f := R)⟩

set_option maxHeartbeats 1200000 in
-- The difference estimate passes between three path representatives in the contraction.
private lemma linear_fixed (hΩ : IsSmoothBoundedDomain Ω) (hT : T ∈ Ioc 0 1)
    (hD : Diffusion (coord Ω none) A K) (x : H Ω) (k : V Ω)
    (P : ℝ → V Ω →L[ℝ] V Ω →L[ℝ] V Ω) {C : ℝ} (hl : C * (4 + 2 * K) * ‖k‖ ≤ 1 / 2)
    (h : ∀ (u w : Lp (V Ω) 2 (times T)) (U W : ℝ), EnergyBound (coord Ω none) u U →
      EnergyBound (coord Ω none) w W → ∃ b : Lp (V Ω) 2 (times T),
        (∀ᵐ t ∂times T, b t = P t (u t) (w t)) ∧ ‖b‖ ≤ C * U * W) :
    ∃ f v y, Evolution (coord Ω none) A T x f v y ∧
      ∀ᵐ t ∂times T, f t = P t (v t) k + (coord Ω none).adjoint (coord Ω none k) := by
  let i := coord Ω none
  choose S Y hS using exists_evolution (coord_injective hΩ.hasSmoothBoundary.isOpen)
    (dense_coord hΩ.isBounded hΩ.hasSmoothBoundary.isOpen) hD hT x
  let b := Lp.const 2 (times T) k
  let q := Lp.const 2 (times T) (i.adjoint (i k))
  have hk : EnergyBound i b ‖k‖ := by
    have ht : (times T).real univ ≤ 1 := by simpa [times, measureReal_def, hT.1.le] using hT.2
    refine ⟨(Lp.norm_const_le 2 (times T) k).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one measureReal_nonneg ht
        (by positivity))), ?_⟩
    filter_upwards [Lp.coeFn_const 2 (times T) k] with t he
    unfold b
    rw [he]; exact norm_coord_le k none
  have hb (f : Lp (V Ω) 2 (times T)) : EnergyBound i (S f) ((4 + 2 * K) * (‖x‖ + ‖f‖)) := by
    have hh := (hS f).bound hD hT
    refine ⟨hh.1, ?_⟩
    filter_upwards [(hS f).val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht ▸ hh.2 t (Ioo_subset_Icc_self hmem)
  choose G hG _ using fun f => h (S f) b _ _ (hb f) hk
  let R := fun f => G f + q
  have hc (f g : Lp (V Ω) 2 (times T)) : ‖R f - R g‖ ≤ 1 / 2 * ‖f - g‖ := by
    have hd := (hS f).sub (hS g)
    have he : EnergyBound i (S f - S g) ((4 + 2 * K) * ‖f - g‖) := by
      have hh := hd.bound hD hT
      simp only [sub_self, norm_zero, zero_add] at hh
      refine ⟨hh.1, ?_⟩
      filter_upwards [hd.val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [← ht]; exact hh.2 t (Ioo_subset_Icc_self hmem)
    obtain ⟨w, hw, hn⟩ := h _ _ _ _ he hk
    have heq : R f - R g = w := by
      unfold R
      rw [add_sub_add_right_eq_sub]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (G f) (G g), hG f, hG g, hw, Lp.coeFn_sub (S f) (S g)]
        with t hg h1 h2 h3 h4
      rw [hg, Pi.sub_apply, h1, h2, h3, h4, Pi.sub_apply]
      exact (congrArg (fun L : V Ω →L[ℝ] V Ω => L (b t)) (map_sub (P t) (S f t) (S g t))).symm
    rw [heq]
    refine hn.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hl (norm_nonneg (f - g))))
    exact le_of_eq (by ring)
  obtain ⟨f, hfix⟩ := contract_point (X := ↥(Lp (V Ω) 2 (times T))) R hc
  refine ⟨f, S f, Y f, hS f, ?_⟩
  have hf : f =ᵐ[times T] fun t => G f t + q t := by
    exact (congrArg (fun z : Lp (V Ω) 2 (times T) => (z : ℝ → V Ω)) hfix.symm).eventuallyEq.trans
      (Lp.coeFn_add _ _)
  filter_upwards [hf, hG f, Lp.coeFn_const 2 (times T) k,
    Lp.coeFn_const 2 (times T) (i.adjoint (i k))] with t h1 h2 h3 h4
  rw [h1, h2]
  unfold b q
  rw [h3, h4]; rfl

private lemma linear_step (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    (hD : Diffusion (coord Ω none) A K) (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ T ∈ Ioc 0 δ, ∀ (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
      MemLp (uncurry a) ⊤ (cylinder Ω T) → (∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B) →
      MemLp u₀ 2 (volume.restrict Ω) → ∃ u, Carries A T u₀ u (fun t r => a t r * u t r + 1) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨s, hs⟩ := exists_fifth hΩ hd
  obtain ⟨k, hk⟩ := smooth_energy hΩ.isBounded (contDiff_const (c := (1 : ℝ)))
  obtain ⟨C, -, h⟩ := exists_reaction_product hs hB
  obtain ⟨δ, hδ, hsmall⟩ := step_size C ((4 + 2 * K) * ‖k‖)
  refine ⟨δ, hδ, fun T ht a u₀ ha hb h0 => ?_⟩
  obtain ⟨h1, hl⟩ := hsmall T ht
  obtain ⟨P, hp, H⟩ := h (times T) (uncurry a) ha.aestronglyMeasurable hb
  have ht' : (times T).real univ = T := by simp [times, measureReal_def, ht.1.le]
  rw [ht'] at H
  rw [← mul_assoc] at hl
  obtain ⟨f, v, y, he, hf⟩ := linear_fixed hΩ ⟨ht.1, h1⟩ hD (h0.toLp _) k P hl H
  obtain ⟨u, Du, hu, hv, hy⟩ := path_gradient hΩ he.val
  have hm : MemLp (uncurry u) 2 (cylinder Ω T) := by rw [cylinder_eq]; exact hu.memLp
  obtain ⟨_, hq⟩ := field_force (Q := fun t r => a t r * u t r + 1) hΩ (linear_source hΩ ha hm)
  refine ⟨u, _, v, f, y, he, h0.coeFn_toLp.symm, fun t _ => hy t, ?_⟩
  filter_upwards [hf, hp, hv, hq] with t ht hp' hv' hq'
  refine ⟨hq'.1, fun z => ?_⟩
  have hi := L2.integrable_inner (𝕜 := ℝ) (coord Ω none k) (coord Ω none z)
  have hj := hq'.1.integrable_mul (Lp.memLp (coord Ω none z))
  rw [ht, inner_add_left, adjoint_inner_left, L2.inner_def, hp', ← eq_sub_iff_add_eq]
  refine Eq.trans ?_ (integral_sub hj hi)
  refine integral_congr_ae ?_
  filter_upwards [hv'.1, hk.2.1] with r hr hk'
  simp only [RCLike.inner_apply, conj_trivial, hr, hk', uncurry]
  ring

/-- For a smooth bounded domain of dimension at most three, positive horizon,
bounded diffusivity with the stated gradient form and energy estimate, bounded
potential `a` and `L²` initial data, the forward linear Neumann equation with
reaction `a u + 1` has a weak solution. -/
public theorem linear_source_solution (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hdiff : Diffusion (coord Ω none) A K) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (h0 : MemLp u₀ 2 (volume.restrict Ω)) :
    ∃ u, IsNeumannWeakSolution Ω D (fun t r x => a t r * x + 1) u₀ T u := by
  let B := lpNorm (uncurry a) ⊤ (cylinder Ω T)
  have hb : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B := ae_le_lpNorm_exponent_top ha
  obtain ⟨δ, hδ, H⟩ := linear_step hΩ hd hdiff (show 0 ≤ B from lpNorm_nonneg)
  suffices ∃ u, Carries A T u₀ u (fun t r => a t r * u t r + 1) by
    obtain ⟨u, hu⟩ := this
    exact linear_realize hΩ hT hD hA ha hu
  refine continue_paths (P := fun x => MemLp x 2 (volume.restrict Ω))
    (F := fun t r x => a t r * x + 1) hT hδ h0 ?_ ?_
  · intro b hb' s hs hbs x hx
    obtain ⟨hm, hle⟩ := shift_coefficient hb' hbs ha (P := fun r => |r| ≤ B) hb
    exact H s hs _ _ hm hle hx
  · rintro s hs u ⟨x, v, f, y, -, -, hy, -⟩
    exact (Lp.memLp (y s)).ae_eq (hy s ⟨hs.1.le, le_rfl⟩).symm

/-! ### Exponential barriers -/

private def envelope (B m t : ℝ) := m * Real.exp ((B + 1) * t)

private lemma carries_envelope (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A) (m B : ℝ) :
    Carries A T (fun _ => m) (fun t _ => envelope B m t)
      (fun t _ => (B + 1) * envelope B m t) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let p := envelope B m
  let q := fun t => (B + 1) * p t
  have hp (t) : HasDerivAt p (q t) t := by
    have hh : HasDerivAt (fun t => (B + 1) * t) (B + 1) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (B + 1)
    convert! hh.exp.const_mul m using 1
    unfold q p envelope
    ring
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hq : Continuous q := continuous_const.mul hc
  have h := isNeumannWeakSolution_of_spaceHomogeneous hΩ.hasSmoothBoundary.isOpen.measurableSet
    hΩ.isBounded.measure_lt_top.ne (D := D) (F := fun t _ _ => q t) (u₀ := fun _ => m) hT hp hq
    (fun _ _ _ _ => rfl) (fun _ _ => by simp [p, envelope])
  refine carries_of_square_source (F := fun t _ _ => q t) hΩ hT hD hA (memLp_const _) h ?_
  have hm : MemLp q 2 (times T) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq.continuousOn (s := Icc 0 T))
    apply MemLp.mono_exponent _ (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
    exact memLp_top_of_bound hq.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hC _ (Ioo_subset_Icc_self ht))
  exact hm.comp_fst _

/-- On a smooth bounded domain in dimension at most three for positive horizon and
bounded diffusivity with the gradient form and energy estimate, a variational solution
starting at most `m ≥ 0` almost everywhere is at most `m exp ((B+1) T)` almost everywhere
in space at every time if its source is at most `B u + m` wherever the solution is positive,
almost everywhere, with `B ≥ 0`. -/
public theorem Carries.upper (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hdiff : Diffusion (coord Ω none) A K) (hB : 0 ≤ B) (hu : Carries A T u₀ u Q)
    {m : ℝ} (hm : 0 ≤ m) (h0 : ∀ᵐ r ∂(volume.restrict Ω), u₀ r ≤ m)
    (hq : ∀ᵐ p ∂cylinder Ω T, 0 < u p.1 p.2 → Q p.1 p.2 ≤ B * u p.1 p.2 + m) :
    ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ≤ m * Real.exp ((B + 1) * T) := by
  have h := carries_envelope hΩ hT hD hA m B
  have hh : ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ≤ envelope B m t := by
    refine hu.compare hΩ hd hT hdiff hA hB h h0 ?_
    filter_upwards [hq, Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T)))] with p hp ht
    intro hlt
    have hle : m ≤ envelope B m p.1 := le_mul_of_one_le_right hm
      (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht.1.le))
    have hQ := hp ((hm.trans hle).trans_lt hlt)
    have hl : B ≤ B * (1 + |u p.1 p.2| + |envelope B m p.1|) :=
      le_mul_of_one_le_right hB (by
        linarith [abs_nonneg (u p.1 p.2), abs_nonneg (envelope B m p.1)])
    nlinarith only [hQ, hle, mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hlt.le)]
  intro t ht
  exact (hh t ht).mono fun _ hr => hr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) hm)

/-- On a smooth bounded domain in dimension at most three, with positive horizon and
bounded diffusivity with the gradient form and energy estimate, the absolute value of
a variational solution starting at zero almost everywhere is at most `m exp ((B+1) T)`
almost everywhere in space at every time if its source satisfies `|Q| ≤ B |u| + m`
almost everywhere for `B,m ≥ 0`. -/
public theorem Carries.absolute (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hdiff : Diffusion (coord Ω none) A K) (hB : 0 ≤ B) (hu : Carries A T u₀ u Q)
    {m : ℝ} (hm : 0 ≤ m) (h0 : u₀ =ᵐ[volume.restrict Ω] 0)
    (hq : ∀ᵐ p ∂cylinder Ω T, |Q p.1 p.2| ≤ B * |u p.1 p.2| + m) :
    ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), |u t r| ≤ m * Real.exp ((B + 1) * T) := by
  have hz : Carries A T 0 0 0 := by
    simpa [Pi.zero_def] using (carries_affine (T := T) hΩ hA 0 0)
  have hn : Carries A T (-u₀) (-u) (-Q) := by simpa using hz.sub hu
  have h1 := hu.upper hΩ hd hT hD hA hdiff hB hm
    (h0.mono fun _ h => h.le.trans hm) (hq.mono fun p hp h => by
      rw [abs_of_pos h] at hp
      exact (le_abs_self _).trans hp)
  have h2 := hn.upper hΩ hd hT hD hA hdiff hB hm (h0.mono fun r h => by
    rw [Pi.neg_apply, h, Pi.zero_apply, neg_zero]; exact hm) (hq.mono fun p hp h => by
      simp only [Pi.neg_apply] at h ⊢
      rw [abs_of_neg (neg_pos.mp h)] at hp
      exact (neg_le_abs _).trans hp)
  intro t ht
  filter_upwards [h1 t ht, h2 t ht] with r hr hr'
  exact abs_le.mpr ⟨neg_le.mp hr', hr⟩

/-- By `Measure.measurePreserving_sub_left` and `MeasurePreserving.restrict_preimage`,
time reversal preserves Lebesgue measure on `(0,T)`. -/
public theorem reverse_time (T : ℝ) : MeasurePreserving (fun t => T - t) (times T) (times T) := by
  simpa [times, preimage_const_sub_Ioo] using
    (Measure.measurePreserving_sub_left volume T).restrict_preimage
      (measurableSet_Ioo (a := 0) (b := T))

/-- By `MeasurePreserving.prod` and `reverse_time`, time reversal preserves the cylinder measure. -/
public theorem reverse_cylinder (Ω : Set (E d)) (T : ℝ) :
    MeasurePreserving (fun p : ℝ × E d => (T - p.1, p.2)) (cylinder Ω T) (cylinder Ω T) :=
  (reverse_time T).prod (MeasurePreserving.id _)

/-- A backward weak linear solution with coefficient `a`, unit source and terminal value
zero is a forward Neumann solution after reversing both the state and the coefficient. -/
@[expose] public def Backward (Ω : Set (E d)) (D : E d → ℝ) (T : ℝ) (a Φ : ℝ → E d → ℝ) : Prop :=
  IsNeumannWeakSolution Ω D (fun t r x => a (T - t) r * x + 1) 0 T (fun t => Φ (T - t))

variable {Φ : ℝ → E d → ℝ}

/-- For positive horizon, a smooth bounded domain of dimension at most three, bounded
potential and bounded diffusivity with the gradient form and energy estimate, the
backward problem with unit source and zero terminal data has a weak solution. -/
public theorem exists_backward (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hdiff : Diffusion (coord Ω none) A K) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) :
    ∃ Φ, Backward Ω D T a Φ := by
  have hm : MemLp (uncurry (fun t => a (T - t))) ⊤ (cylinder Ω T) :=
    ha.comp_measurePreserving (reverse_cylinder Ω T)
  obtain ⟨w, hw⟩ := linear_source_solution hΩ hd hT hD hA hdiff hm
    (show MemLp (0 : E d → ℝ) 2 (volume.restrict Ω) from MemLp.zero)
  refine ⟨fun t => w (T - t), ?_⟩
  simpa only [Backward, sub_sub_cancel] using hw

/-- For the backward problem on a smooth bounded domain in dimension at most three,
with positive horizon, bounded diffusivity with the gradient form and energy estimate,
and potential bounded in magnitude by `B ≥ 0`, every weak solution has a variational
lift after reversal. It is nonnegative and bounded by `exp ((B+1) T)` on the cylinder
almost everywhere, and its cylinder field is square-integrable. -/
public theorem Backward.bounds (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hdiff : Diffusion (coord Ω none) A K) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (hB : 0 ≤ B) (hb : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B) (h : Backward Ω D T a Φ) :
    Carries A T 0 (fun t => Φ (T - t)) (fun t r => a (T - t) r * Φ (T - t) r + 1) ∧
    MemLp (uncurry Φ) 2 (cylinder Ω T) ∧
    ∀ᵐ p ∂cylinder Ω T, 0 ≤ Φ p.1 p.2 ∧ |Φ p.1 p.2| ≤ Real.exp ((B + 1) * T) := by
  let w := fun t => Φ (T - t)
  let b := fun t => a (T - t)
  have hm : MemLp (uncurry b) ⊤ (cylinder Ω T) := ha.comp_measurePreserving (reverse_cylinder Ω T)
  have hw : MemLp (uncurry w) 2 (cylinder Ω T) := by
    obtain ⟨_, h'⟩ := h
    rw [cylinder_eq]; exact h'.spatialWeakGradient.memLp
  have he := carries_of_square_source hΩ hT hD hA
    (show MemLp (0 : E d → ℝ) 2 (volume.restrict Ω) from MemLp.zero) h (linear_source hΩ hm hw)
  have hbr : ∀ᵐ p ∂cylinder Ω T, |b p.1 p.2| ≤ B :=
    (reverse_cylinder Ω T).quasiMeasurePreserving.ae hb
  have hq : ∀ᵐ p ∂cylinder Ω T, |b p.1 p.2 * w p.1 p.2 + 1| ≤ B * |w p.1 p.2| + 1 := by
    filter_upwards [hbr] with p hp
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_one]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) le_rfl
  have hab := he.absolute hΩ hd hT hD hA hdiff hB zero_le_one EventuallyEq.rfl hq
  have hn : ∀ t ∈ Icc 0 T, 0 ≤ᵐ[volume.restrict Ω] w t := by
    have hz : Carries A T 0 (fun _ _ => 0) (fun _ _ => 0) := by
      simpa [Pi.zero_def] using (carries_affine (T := T) hΩ hA 0 0)
    refine hz.compare hΩ hd hT hdiff hA hB he EventuallyLE.rfl ?_
    filter_upwards [hbr] with ⟨t, r⟩ hp
    change |b t r| ≤ B at hp
    change w t r < 0 → 0 - (b t r * w t r + 1) ≤ B * (1 + |0| + |w t r|) * (0 - w t r)
    intro ht
    have h1 : b t r ≤ B * (1 + |0| + |w t r|) := (le_abs_self _).trans (hp.trans
      (le_mul_of_one_le_right hB (by simp [abs_nonneg])))
    nlinarith [mul_le_mul_of_nonpos_right h1 ht.le]
  have hbound : ∀ᵐ p ∂cylinder Ω T, 0 ≤ w p.1 p.2 ∧ |w p.1 p.2| ≤ Real.exp ((B + 1) * T) := by
    refine ae_cylinder (p := fun x => 0 ≤ x ∧ |x| ≤ Real.exp ((B + 1) * T))
      (measurableSet_Ici.inter (continuous_abs.measurable measurableSet_Iic))
      hw.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    filter_upwards [hn t ht', hab t ht'] with r hr hr'
    exact ⟨hr, by simpa [w] using hr'⟩
  refine ⟨he, ?_, ?_⟩
  · have hr := hw.comp_measurePreserving (reverse_cylinder Ω T)
    simp only [comp_def, uncurry, w, sub_sub_cancel] at hr
    exact hr
  · simpa only [w, sub_sub_cancel] using (reverse_cylinder Ω T).quasiMeasurePreserving.ae hbound

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
