/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Triangular
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Topology

/-!
# Uniform separation of competing phases

Before the first exit from a fixed neighborhood of the reference phase, the nonlinear system for
the differences has bounded coefficients. Its phase equation then gives a bound that precludes
exit. No bound on the competing chemical potential or nutrient enters the constant.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
noncomputable section

local notation "Q[" M "]" => volume.restrict (Model.Q M)
local notation "Q[" M "," s "]" => volume.restrict (cylinder (Model.Ω M) s)

variable {M : Model} {ū u k : Control} {μb φb σb μ φ σ x y z : SpaceTime → ℝ}

/-- The sum of the two component `L²` norms on the tissue cylinder. -/
@[expose] public def size (M : Model) (k : Control) := lpNorm k.1 2 Q[M] + lpNorm k.2 2 Q[M]

/-- Smoothness through order three on the potential interval, with bounds on the function
and its first three derivatives on `I`. -/
@[expose] public def RegularOn (M : Model) (I : Set ℝ) (B : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 f M.interval ∧ ∀ q ∈ I, |f q| ≤ B ∧ |deriv f q| ≤ B ∧
    |iteratedDeriv 2 f q| ≤ B ∧ |iteratedDeriv 3 f q| ≤ B

/-- A compact convex set `I` inside the potential interval containing the closed `r`-neighborhood
of every reference phase value on the closed cylinder for some `r > 0`. The bound `B ≥ 1`
controls the chemotactic coefficient and, almost everywhere, the first control component and
reference coupling. Proliferation, the drug coefficient, and the potential derivative are
`C³` on the potential interval with values and first three derivatives bounded by `B` on `I`. -/
public structure Tube (M : Model) (ū : Control) (μb φb σb : SpaceTime → ℝ) where
  /-- Set of phase values. -/
  I : Set ℝ
  /-- Margin around the reference phase. -/
  r : ℝ
  /-- Common coefficient bound. -/
  B : ℝ
  /-- The margin is positive. -/
  pos : 0 < r
  /-- The bound is at least one. -/
  one : 1 ≤ B
  /-- The phase set is compact. -/
  compact : IsCompact I
  /-- Segments between phase values stay in the set. -/
  convex : Convex ℝ I
  /-- All phase values in the set are regular. -/
  inside : I ⊆ M.interval
  /-- The reference phase has margin `r` on the closed cylinder. -/
  near : ∀ w ∈ closure M.Q, ∀ q, |q - φb w| ≤ r → q ∈ I
  /-- Bound on the chemotactic coefficient. -/
  chi : |M.χ| ≤ B
  /-- Pointwise bounds almost everywhere at the reference control and state. -/
  base : ∀ᵐ w ∂Q[M], |ū.1 w| ≤ B ∧ |M.coupling (μb w) (φb w) (σb w)| ≤ B
  /-- Bounds for proliferation. -/
  prolif : M.RegularOn I B M.P
  /-- Bounds for the drug term. -/
  drug : M.RegularOn I B M.h
  /-- Bounds for the potential derivative. -/
  potential : M.RegularOn I B (deriv M.F)

/-- The tissue cylinder of a model satisfying the standing assumptions is open. -/
public theorem cylinder_open (hM : M.Assumptions) : IsOpen M.Q := by
  obtain ⟨ρ, hρ, he, _⟩ := hM.domain.exists_definingFunction
  have ho : IsOpen M.Ω := he.symm ▸ isOpen_lt hρ.continuous continuous_const
  exact ho.prod isOpen_Ioo

/-- For a model satisfying the standing assumptions, continuity on the closed cylinder implies
essential boundedness on the cylinder. -/
public theorem phase_bounded (hM : M.Assumptions) (hc : ContinuousOn φ (closure M.Q)) :
    MemLp φ ⊤ Q[M] := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  have hk : IsCompact (closure M.Q) :=
    (hM.domain.isBounded.prod (Metric.isBounded_Ioo 0 M.T)).isCompact_closure
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc
  have hm := (cylinder_open hM).measurableSet
  apply MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable hm) C
  filter_upwards [ae_restrict_mem hm] with w hw using hC w (subset_closure hw)

/-- The potential interval is open by `IsOpen.preimage` applied to `isOpen_Ioo` and the
continuous coercion `EReal.isOpenEmbedding_coe.continuous`. -/
public theorem interval_open (M : Model) : IsOpen M.interval := by
  exact isOpen_Ioo.preimage EReal.isOpenEmbedding_coe.continuous

private theorem compact_tube (hM : M.Assumptions) (hy : M.IsStateSolution ū μb φb σb) :
    ∃ (I : Set ℝ) (r : ℝ), 0 < r ∧ IsCompact I ∧ Convex ℝ I ∧ I ⊆ M.interval ∧
      ∀ w ∈ closure M.Q, ∀ q, |q - φb w| ≤ r → q ∈ I := by
  have hk : IsCompact (closure M.Q) :=
    (hM.domain.isBounded.prod (Metric.isBounded_Ioo 0 M.T)).isCompact_closure
  have hne : (closure M.Q).Nonempty := (hM.domain.isConnected.nonempty.prod
    (nonempty_Ioo.mpr hM.T_pos)).mono subset_closure
  have hc := hy.2.2.2.1
  have hi := hy.2.2.2.2
  obtain ⟨a, ha, hlo⟩ := hk.exists_isMinOn hne hc
  obtain ⟨b, hb, hhi⟩ := hk.exists_isMaxOn hne hc
  have hsub : Icc (φb a) (φb b) ⊆ M.interval := by
    intro t ht
    exact ⟨(hi a ha).1.trans_le (EReal.coe_le_coe_iff.mpr ht.1),
      (EReal.coe_le_coe_iff.mpr ht.2).trans_lt (hi b hb).2⟩
  obtain ⟨r, hr, hs⟩ := isCompact_Icc.exists_cthickening_subset_open M.interval_open hsub
  refine ⟨_, r, hr, isCompact_Icc.cthickening (r := r), (convex_Icc _ _).cthickening _, hs, ?_⟩
  intro w hw q hq
  exact mem_cthickening_of_dist_le q (φb w) r _ ⟨hlo hw, hhi hw⟩ (by rwa [Real.dist_eq])

private theorem regular_bound {I : Set ℝ} (hi : IsCompact I) (hs : I ⊆ M.interval)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f M.interval) :
    ∃ B : ℝ, ∀ C ≥ B, M.RegularOn I C f := by
  have h₁ : ContDiffOn ℝ 2 (deriv f) M.interval := hf.deriv_of_isOpen M.interval_open le_rfl
  have h₂ : ContDiffOn ℝ 1 (iteratedDeriv 2 f) M.interval := by
    rw [show 2 = 1 + (1 : ℕ) by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact h₁.deriv_of_isOpen M.interval_open le_rfl
  have h₃ : ContDiffOn ℝ 0 (iteratedDeriv 3 f) M.interval := by
    rw [show 3 = 2 + (1 : ℕ) by decide, iteratedDeriv_succ]
    exact h₂.deriv_of_isOpen M.interval_open le_rfl
  obtain ⟨B₀, h0⟩ := hi.exists_bound_of_continuousOn (hf.continuousOn.mono hs)
  obtain ⟨B₁, h1⟩ := hi.exists_bound_of_continuousOn (h₁.continuousOn.mono hs)
  obtain ⟨B₂, h2⟩ := hi.exists_bound_of_continuousOn (h₂.continuousOn.mono hs)
  obtain ⟨B₃, h3⟩ := hi.exists_bound_of_continuousOn (h₃.continuousOn.mono hs)
  refine ⟨max (max B₀ B₁) (max B₂ B₃), fun C hC => ⟨hf, ?_⟩⟩
  simp only [max_le_iff] at hC
  intro x hx
  exact ⟨(h0 x hx).trans hC.1.1, (h1 x hx).trans hC.1.2,
    (h2 x hx).trans hC.2.1, (h3 x hx).trans hC.2.2⟩

/-- On the reference phase of a state solution for an essentially bounded first control
component, a model satisfying the standing assumptions admits a tube with positive margin. -/
public theorem exists_tube (hM : M.Assumptions) (hū : MemLp ū.1 ⊤ Q[M])
    (hy : M.IsStateSolution ū μb φb σb) : Nonempty (M.Tube ū μb φb σb) := by
  have hF : ContDiffOn ℝ 5 M.F M.interval := hM.F₁_contDiffOn.add hM.F₂_contDiff.contDiffOn
  have hf : ContDiffOn ℝ 3 (deriv M.F) M.interval :=
    hF.deriv_of_isOpen M.interval_open (by norm_num)
  obtain ⟨I, r, hr, hc, hv, hs, hn⟩ := compact_tube hM hy
  obtain ⟨P, hp⟩ := regular_bound hc hs hM.P_contDiff.contDiffOn
  obtain ⟨D, hd⟩ := regular_bound hc hs hM.h_contDiff.contDiffOn
  obtain ⟨W, hw⟩ := regular_bound hc hs hf
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  let C := fun z => M.coupling (μb z) (φb z) (σb z)
  have hC : MemLp C ⊤ Q[M] := (hy.2.2.1.add (((memLp_const (1 : ℝ)).sub
    (phase_bounded hM hy.2.2.2.1)).const_mul M.χ)).sub hy.2.1
  let B := max (max (max P D) W) (max (max 1 |M.χ|) (max (lpNorm ū.1 ⊤ Q[M]) (lpNorm C ⊤ Q[M])))
  have hB : max (max (max P D) W) (max (max 1 |M.χ|)
      (max (lpNorm ū.1 ⊤ Q[M]) (lpNorm C ⊤ Q[M]))) ≤ B := le_rfl
  simp only [max_le_iff] at hB
  refine ⟨⟨I, r, B, hr, hB.2.1.1, hc, hv, hs, hn, hB.2.1.2, ?_, hp B hB.1.1.1,
    hd B hB.1.1.2, hw B hB.1.2⟩⟩
  filter_upwards [ae_le_lpNorm_exponent_top hū, ae_le_lpNorm_exponent_top hC]
    with w h₁ h₂ using ⟨h₁.trans hB.2.2.1, h₂.trans hB.2.2.2⟩

/-- On a tube, a coefficient regular with the same bound is Lipschitz with constant `B`,
by `Convex.norm_image_sub_le_of_norm_deriv_le`. -/
public theorem Tube.lip (A : M.Tube ū μb φb σb) {f : ℝ → ℝ} (hf : M.RegularOn A.I A.B f)
    {a b : ℝ} (ha : a ∈ A.I) (hb : b ∈ A.I) : |f b - f a| ≤ A.B * |b - a| := by
  exact A.convex.norm_image_sub_le_of_norm_deriv_le
    (fun q hq => (hf.1.differentiableOn (by decide) q (A.inside hq)).differentiableAt
      (M.interval_open.mem_nhds (A.inside hq))) (fun q hq => (hf.2 q hq).2.1) ha hb

private theorem vanish_initial (hM : M.Assumptions) {g : SpaceTime → ℝ}
    (ht : HasWeakTimeDerivInitial M.Ω M.T y g 0) (hc : ContinuousOn y (closure M.Q)) :
    ∀ x ∈ closure M.Ω, y (x, 0) = 0 := by
  have ho : IsOpen M.Ω := by
    obtain ⟨ρ, hρ, eq, _⟩ := hM.domain.exists_definingFunction
    rw [eq]; exact isOpen_lt hρ.continuous continuous_const
  have he : closure M.Q = closure M.Ω ×ˢ Icc 0 M.T := by
    rw [Q, cylinder, closure_prod_eq, closure_Ioo hM.T_pos.ne]
  rw [he] at hc
  have hg : MemLp g 2 ((volume.restrict M.Ω).prod (volume.restrict (Ioo 0 M.T))) := by
    rw [Measure.prod_restrict]; exact ht.2.1
  have hzero : (fun x => y (x, 0)) =ᵐ[volume.restrict M.Ω] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem ho.measurableSet, initial_primitive hM.domain.isBounded
      hM.T_pos ht, hg.aestronglyMeasurable.prodMk_left, hg.integrable_sq.prod_right_ae]
      with x hx h h1 h2
    have hi : IntervalIntegrable (fun t => g (x, t)) volume 0 M.T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hM.T_pos.le).mpr
        (((memLp_two_iff_integrable_sq h1).mpr h2).integrable (by norm_num))
    have hP := (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
    rw [uIcc_of_le hM.T_pos.le] at hP
    have hY : ContinuousOn (fun t => y (x, t)) (Icc 0 M.T) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
        ⟨subset_closure hx, ht⟩
    have hh := Measure.eqOn_open_of_ae_eq (f := fun t => y (x, t))
      (g := fun t => ∫ r in (0 : ℝ)..t, g (x, r)) h isOpen_Ioo
      (hY.mono Ioo_subset_Icc_self) (hP.mono Ioo_subset_Icc_self)
    have hall := hh.of_subset_closure hY hP Ioo_subset_Icc_self (by rw [closure_Ioo hM.T_pos.ne])
    simpa using hall (show (0 : ℝ) ∈ Icc 0 M.T from ⟨le_rfl, hM.T_pos.le⟩)
  have hy : ContinuousOn (fun x => y (x, 0)) (closure M.Ω) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
      ⟨hx, le_rfl, hM.T_pos.le⟩
  exact (Measure.eqOn_open_of_ae_eq hzero ho (hy.mono subset_closure) continuousOn_const
    ).of_subset_closure hy continuousOn_const subset_closure Subset.rfl

private theorem first_exit (hM : M.Assumptions) {r b : ℝ} (hb : b < r)
    (hc : ContinuousOn y (closure M.Q)) (h₀ : ∀ x ∈ closure M.Ω, y (x, 0) = 0) (hr : 0 < r)
    (h : ∀ s : ℝ, 0 < s → s ≤ M.T → (∀ w ∈ cylinder M.Ω s, |y w| < r) →
      ∀ᵐ w ∂Q[M,s], |y w| ≤ b) : ∀ w ∈ closure M.Q, |y w| < r := by
  have ho : IsOpen M.Ω := by
    obtain ⟨ρ, hρ, eq, _⟩ := hM.domain.exists_definingFunction
    rw [eq]; exact isOpen_lt hρ.continuous continuous_const
  have hQ : IsCompact (closure M.Q) :=
    (hM.domain.isBounded.prod (Metric.isBounded_Ioo 0 M.T)).isCompact_closure
  let K := {w | w ∈ closure M.Q ∧ r ≤ |y w|}
  have hK : IsCompact K := hQ.of_isClosed_subset
    (isClosed_closure.isClosed_le continuousOn_const hc.abs) (fun _ h => h.1)
  intro z hz
  by_contra! hbad
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn ⟨z, hz, hbad⟩ continuous_snd.continuousOn
  have hp' := hp.1
  rw [Q, cylinder, closure_prod_eq, closure_Ioo hM.T_pos.ne] at hp'
  have hs : 0 < p.2 := by
    refine lt_of_le_of_ne hp'.2.1 ?_
    intro he
    have hh : y p = 0 := by simpa only [he] using h₀ p.1 hp'.1
    exact (not_lt.mpr hp.2) (by simpa [hh] using hr)
  have hsub : cylinder M.Ω p.2 ⊆ M.Q := prod_mono Subset.rfl (Ioo_subset_Ioo_right hp'.2.2)
  have ha := h p.2 hs hp'.2.2 (by
    intro w hw
    by_contra! hn
    exact hw.2.2.not_ge (hmin (show w ∈ K from ⟨subset_closure (hsub hw), hn⟩)))
  have hc' : ContinuousOn (fun w => |y w|) (closure (cylinder M.Ω p.2)) :=
    hc.abs.mono (closure_mono hsub)
  have heq : (fun w => max (|y w|) b) =ᵐ[Q[M,p.2]] (fun _ => b) :=
    ha.mono fun _ h => max_eq_right h
  have hh := Measure.eqOn_open_of_ae_eq heq (ho.prod isOpen_Ioo)
    ((hc'.mono subset_closure).sup continuousOn_const) continuousOn_const
  have hm : p ∈ closure (cylinder M.Ω p.2) := by
    rw [cylinder, closure_prod_eq, closure_Ioo hs.ne]
    exact ⟨hp'.1, hs.le, le_rfl⟩
  have hl : |y p| ≤ b := le_on_closure (fun w hw => (le_max_left _ _).trans_eq (hh hw))
    hc' continuousOn_const hm
  exact hb.not_ge (hp.2.trans hl)

/-- On the model cylinder with the standing assumptions, the sum of the component `L²` norms
is at most a fixed positive constant times any positive real bound for the control sup norm. -/
public theorem size_bound (hM : M.Assumptions) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Control) (r : ℝ), 0 < r → M.supNorm k ≤ ENNReal.ofReal r →
      M.size k ≤ C * r := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  let B := lpNorm (fun _ : SpaceTime => (1 : ℝ)) 2 Q[M]
  have hB : 0 ≤ B := lpNorm_nonneg
  refine ⟨1 + 2 * B, by positivity, ?_⟩
  intro k r hr hk
  have hs (x : SpaceTime → ℝ) (hx : eLpNorm x ⊤ Q[M] ≤ ENNReal.ofReal r) :
      lpNorm x 2 Q[M] ≤ r * B := by
    have hm : MemLp x ⊤ Q[M] := hx.trans_lt ENNReal.ofReal_lt_top
    have hle : lpNorm x ⊤ Q[M] ≤ r := by
      rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hr.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    have he : ∀ᵐ w ∂Q[M], ‖x w‖ ≤ r * ‖(1 : ℝ)‖ := by
      simpa only [norm_one, mul_one] using (ae_le_lpNorm_exponent_top hm).mono
        (fun w hw => hw.trans hle)
    have hu := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun _ => (1 : ℝ))
      hm.aestronglyMeasurable he 2
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (memLp_const (μ := Q[M]) (p := 2) (1 : ℝ)).eLpNorm_ne_top) hu
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, toReal_eLpNorm, toReal_eLpNorm] at hreal
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hk
  exact (add_le_add (hs _ h₁) (hs _ h₂)).trans (by linarith)

private abbrev Field := SpaceTime → ℝ

/-- The first variation of the proliferation coupling `P(φ) (σ + χ(1-φ) - μ)` at the
reference state in the state increment `(x,y,z)`. -/
@[expose] public def prodLin (M : Model) (μb φb σb x y z : SpaceTime → ℝ) (w : SpaceTime) : ℝ :=
  M.P (φb w) * (z w - M.χ * y w - x w) +
    deriv M.P (φb w) * M.coupling (μb w) (φb w) (σb w) * y w

/-- First variation of the drug term `h(φ) u₁` for phase increment `y` and control increment `k`. -/
@[expose] public def drugLin (M : Model) (ū : Control) (φb y : SpaceTime → ℝ)
    (k : Control) (w : SpaceTime) : ℝ :=
  deriv M.h (φb w) * ū.1 w * y w + M.h (φb w) * k.1 w

/-- The zero-initial equations for increments `(x,y,z)` with changes in proliferation `P`,
drug action `H`, and potential derivative `W`, and nutrient input `k₂`. -/
@[expose] public def Driven (M : Model) (k : Control) (x y z P H W : SpaceTime → ℝ) : Prop :=
  M.Principal 0 (P - H) (fun w => x w + M.χ * z w - W w) (k.2 - P) x y z

/-- Linearized solutions are exactly the driven solutions for the first variations of all
three reaction terms. -/
public theorem linearized_iff : M.IsLinearizedSolution ū μb φb σb k x y z ↔
    M.Driven k x y z (M.prodLin μb φb σb x y z) (M.drugLin ū φb y k)
      (fun w => iteratedDeriv 2 M.F (φb w) * y w) := by
  constructor
  · rintro ⟨xt, yt, zt, Lx, Ly, Lz, Dx, Dy, Dz, h1, h2, h3, h4, h5, h6, he⟩
    refine ⟨xt, yt, zt, Lx, Ly, Lz, ⟨h1, Dx, h4⟩, ⟨h2, Dy, h5⟩, ⟨h3, Dz, h6⟩, ?_⟩
    filter_upwards [he] with w hw
    obtain ⟨a,b,c⟩ := hw
    simp only [prodLin, drugLin, Pi.zero_apply, Pi.sub_apply, zero_mul, add_zero] at *
    exact ⟨by linarith only [a], by linarith only [b], by linarith only [c]⟩
  · rintro ⟨xt, yt, zt, Lx, Ly, Lz, ⟨h1, Dx, h4⟩, ⟨h2, Dy, h5⟩, ⟨h3, Dz, h6⟩, he⟩
    refine ⟨xt, yt, zt, Lx, Ly, Lz, Dx, Dy, Dz, h1, h2, h3, h4, h5, h6, ?_⟩
    filter_upwards [he] with w hw
    obtain ⟨a,b,c⟩ := hw
    simp only [prodLin, drugLin, Pi.zero_apply, Pi.sub_apply, zero_mul, add_zero] at *
    exact ⟨by linarith only [a], by linarith only [b], by linarith only [c]⟩

/-- The difference of two state solutions solves the zero-initial system driven by the
actual differences of the three reaction terms. -/
public theorem state_driven (hy : M.IsStateSolution ū μb φb σb) (hu : M.IsStateSolution u μ φ σ) :
    M.Driven (u - ū) (μ - μb) (φ - φb) (σ - σb)
      (fun w => M.P (φ w) * M.coupling (μ w) (φ w) (σ w) -
        M.P (φb w) * M.coupling (μb w) (φb w) (σb w))
      (fun w => M.h (φ w) * u.1 w - M.h (φb w) * ū.1 w)
      (fun w => deriv M.F (φ w) - deriv M.F (φb w)) := by
  obtain ⟨⟨xt, yt, zt, Lx, Ly, Lz, Dx, Dy, Dz, h1, h2, h3, h4, h5, h6, he⟩, _⟩ := hu
  obtain ⟨⟨xt', yt', zt', Lx', Ly', Lz', Dx', Dy', Dz', h1', h2', h3', h4', h5', h6', he'⟩,
    _⟩ := hy
  refine ⟨_, _, _, _, _, _, zeroField_sub h1 h4 h1' h4', zeroField_sub h2 h5 h2' h5',
    zeroField_sub h3 h6 h3' h6', ?_⟩
  filter_upwards [he, he'] with w hw hw'
  simp only [Pi.sub_apply, Prod.snd_sub, zero_mul, add_zero]
  exact ⟨by linarith only [hw.1, hw'.1], by linarith only [hw.2.1, hw'.2.1],
    by linarith only [hw.2.2, hw'.2.2]⟩

/-- A driven system gives square integrable fields, the zero-initial phase equation almost
everywhere on the full cylinder, and square integrability of the three principal sources. -/
public theorem Driven.fields {P H W : SpaceTime → ℝ} (h : M.Driven k x y z P H W) :
    MemLp x 2 Q[M] ∧ MemLp y 2 Q[M] ∧ MemLp z 2 Q[M] ∧ MemLp (P - H) 2 Q[M] ∧
    MemLp (fun w => x w + M.χ * z w - W w) 2 Q[M] ∧ MemLp (k.2 - P) 2 Q[M] ∧
    ∃ v L, M.ZeroField y v L ∧ ∀ᵐ w ∂Q[M], M.β * v w - L w = x w + M.χ * z w - W w := by
  obtain ⟨xt, yt, zt, Lx, Ly, Lz, h1, h2, h3, he⟩ := h
  simp only [zero_mul, add_zero] at he
  have hL {y v L} (hy : M.ZeroField y v L) : MemLp L 2 Q[M] := hy.2.choose_spec.2.1
  have hx : MemLp (fun w => M.α * xt w + yt w - Lx w) 2 Q[M] :=
    ((h1.1.2.1.const_mul _).add h2.1.2.1).sub (hL h1)
  have hy : MemLp (fun w => M.β * yt w - Ly w) 2 Q[M] := (h2.1.2.1.const_mul _).sub (hL h2)
  have hz : MemLp (fun w => zt w - Lz w + M.χ * Ly w) 2 Q[M] :=
    (h3.1.2.1.sub (hL h3)).add ((hL h2).const_mul _)
  exact ⟨h1.1.1, h2.1.1, h3.1.1, hx.ae_eq (he.mono fun _ h => h.1),
    hy.ae_eq (he.mono fun _ h => h.2.1), hz.ae_eq (he.mono fun _ h => h.2.2),
    yt, Ly, h2, he.mono fun _ h => h.2.1⟩

/-- The three fields on the initial cylinder up to `s` have `L²` norms summing to at most `e`,
and the absolute phase is at most `e` almost everywhere on that cylinder. -/
@[expose] public def Response (M : Model) (s : ℝ) (x y z : SpaceTime → ℝ) (e : ℝ) : Prop :=
  MemLp x 2 Q[M,s] ∧ MemLp y 2 Q[M,s] ∧ MemLp z 2 Q[M,s] ∧
    lpNorm x 2 Q[M,s] + lpNorm y 2 Q[M,s] + lpNorm z 2 Q[M,s] ≤ e ∧
    ∀ᵐ w ∂Q[M,s], |y w| ≤ e

private theorem phase_source {s R : ℝ} (hR : 0 ≤ R) {f : Field}
    (hx : MemLp x 4 Q[M,s]) (hy : MemLp y 4 Q[M,s]) (hz : MemLp z 4 Q[M,s])
    (hf : MemLp f 2 Q[M,s])
    (hle : ∀ᵐ w ∂Q[M,s], |f w| ≤ R * (|x w| + |y w| + |z w|)) :
    MemLp f 4 Q[M,s] ∧ lpNorm f 4 Q[M,s] ≤
      R * (lpNorm x 4 Q[M,s] + lpNorm y 4 Q[M,s] + lpNorm z 4 Q[M,s]) := by
  let q := |x| + |y| + |z|
  have hq : MemLp q 4 Q[M,s] := (hx.abs.add hy.abs).add hz.abs
  have hh : ∀ᵐ w ∂Q[M,s], ‖f w‖ ≤ R * ‖q w‖ := by
    filter_upwards [hle] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_left (le_abs_self (q w)) hR)
  refine ⟨hq.of_le_mul hf.aestronglyMeasurable hh, ?_⟩
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable hh 4
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR, toReal_eLpNorm, toReal_eLpNorm] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ hR)
  refine (lpNorm_add_le (hx.abs.add hy.abs) (by norm_num)).trans ?_
  refine (add_le_add_left (lpNorm_add_le hx.abs (g := |y|) (by norm_num)) _).trans_eq ?_
  rw [lpNorm_abs hx.aestronglyMeasurable, lpNorm_abs hy.aestronglyMeasurable,
    lpNorm_abs hz.aestronglyMeasurable]

private theorem response_bound (hM : M.Assumptions) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ M.T → ∀ (k : Control) (x y z P H W : Field),
      M.Driven k x y z P H W → MemLp k.1 2 Q[M] → MemLp k.2 2 Q[M] →
      (∀ᵐ w ∂Q[M,s], |P w| ≤ R * (|x w| + |y w| + |z w|) ∧
        |H w| ≤ R * (|y w| + |k.1 w|) ∧ |W w| ≤ R * |y w|) →
      M.Response s x y z (C * M.size k) := by
  let D := 4 * R + |M.χ| + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  obtain ⟨B, hB, hsol⟩ := principal_stability hM (zero_le_one.trans hD)
  obtain ⟨S, hS, hSob⟩ := spatial_estimate hM.domain
  obtain ⟨C, hC, hsup⟩ := phase_sup_bound hM.domain.isBounded hM.β_pos hS hSob
    (truncation_energy hM.domain hM.β_pos M.T)
  refine ⟨1 + B * R + C * D * (B * R), (le_add_of_nonneg_right (by positivity : 0 ≤ B * R)
    ).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro s hs hsT k x y z P H W hsys hk₁ hk₂ hpoint
  have hr : Q[M,s] ≤ Q[M] := Measure.restrict_mono (prod_mono Subset.rfl
    (Ioo_subset_Ioo_right hsT)) le_rfl
  obtain ⟨h1, h2, h3, hf, hg, hh, v, L, hY, hphase⟩ := hsys.fields
  let f := fun w => x w + M.χ * z w - W w
  let l := fun w => R * (|k.1 w| + |k.2 w|)
  have hl : MemLp l 2 Q[M] := (hk₁.abs.add hk₂.abs).const_mul R
  have hl' : lpNorm l 2 Q[M,s] ≤ R * M.size k := by
    have hnorm : lpNorm l 2 Q[M,s] ≤ lpNorm l 2 Q[M] := ENNReal.toReal_mono hl.eLpNorm_ne_top
      (eLpNorm_mono_measure _ hr)
    refine hnorm.trans ?_
    change lpNorm (R • (|k.1| + |k.2|)) 2 Q[M] ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (zero_le_one.trans hR)]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hR)
    refine (lpNorm_add_le hk₁.abs (by norm_num)).trans_eq ?_
    rw [lpNorm_abs hk₁.aestronglyMeasurable, lpNorm_abs hk₂.aestronglyMeasurable]; rfl
  have hpt : ∀ᵐ w ∂Q[M,s], |f w| ≤ D * (|x w| + |y w| + |z w|) ∧
      |(P - H) w| + |f w| + |(k.2 - P) w| ≤ D * (|x w| + |y w| + |z w|) + |l w| := by
    filter_upwards [hpoint] with w hw
    have hfl : |f w| ≤ |x w| + |M.χ| * |z w| + R * |y w| := by
      unfold f
      rw [← abs_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) hw.2.2)
    have hH := (abs_sub (P w) (H w)).trans (add_le_add hw.1 hw.2.1)
    have hP := (abs_sub (k.2 w) (P w)).trans (add_le_add le_rfl hw.1)
    have hk := le_mul_of_one_le_left (abs_nonneg (k.2 w)) hR
    have hL := le_abs_self (l w)
    unfold l at hL
    simp only [D, Pi.sub_apply]
    constructor <;> nlinarith only [hfl, hH, hP, hk, hL, abs_nonneg (y w), abs_nonneg (z w),
      mul_nonneg (abs_nonneg M.χ) (abs_nonneg (x w)),
      mul_nonneg (abs_nonneg M.χ) (abs_nonneg (y w)),
      mul_nonneg (zero_le_one.trans hR) (abs_nonneg (x w)),
      mul_nonneg (zero_le_one.trans hR) (abs_nonneg (y w)),
      mul_nonneg (zero_le_one.trans hR) (abs_nonneg (z w))]
  obtain ⟨hx, hy, hz, hsum⟩ := hsol s hs hsT _ _ _ _ _ _ l hsys (hf.mono_measure hr)
    (hg.mono_measure hr) (hh.mono_measure hr) (hl.mono_measure hr) (hpt.mono fun _ h => h.2)
  obtain ⟨h₄, hf₄⟩ := phase_source (zero_le_one.trans hD) hx hy hz (hg.mono_measure hr)
    (hpt.mono fun _ h => h.1)
  have hbound := hsum.trans (mul_le_mul_of_nonneg_left hl' (zero_le_one.trans hB))
  have hn : 0 ≤ M.size k := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have h₂ := (le_add_of_nonneg_right (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
    lpNorm_nonneg)).trans hbound
  have h₄' := (le_add_of_nonneg_left (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
    lpNorm_nonneg)).trans hbound
  refine ⟨h1.mono_measure hr, h2.mono_measure hr, h3.mono_measure hr, h₂.trans ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (by positivity))) hn
  · filter_upwards [hsup s hs hsT _ _ _ _ _ hY.1 hY.2.choose_spec h₄
      (ae_mono hr hphase)] with w hw
    have hm := hw.trans (mul_le_mul_of_nonneg_left (hf₄.trans
      (mul_le_mul_of_nonneg_left h₄' (zero_le_one.trans hD))) hC.le)
    have hlower := mul_nonneg (show 0 ≤ 1 + B * R by positivity) hn
    linarith only [hm, hlower]

private theorem reaction_bounds (hM : M.Assumptions) (A : M.Tube ū μb φb σb) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᵐ w ∂Q[M], ∀ a ∈ A.I, ∀ X Y Z k : ℝ, Y = a - φb w →
      |M.P a * M.coupling (μb w + X) a (σb w + Z) -
        M.P (φb w) * M.coupling (μb w) (φb w) (σb w)| ≤ R * (|X| + |Y| + |Z|) ∧
      |M.h a * (ū.1 w + k) - M.h (φb w) * ū.1 w| ≤ R * (|Y| + |k|) ∧
      |deriv M.F a - deriv M.F (φb w)| ≤ R * |Y| := by
  have hb := A.one
  have hp := zero_lt_one.trans_le hb
  let R := 2 * A.B ^ 2
  have hR : A.B ≤ R := by unfold R; nlinarith
  refine ⟨R, hb.trans hR, ?_⟩
  filter_upwards [A.base, ae_restrict_mem (cylinder_open hM).measurableSet] with w hw hq
  intro a ha X Y Z k he
  have hφ := A.near w (subset_closure hq) (φb w) (by simpa using A.pos.le)
  have hlp := A.lip A.prolif hφ ha
  have hlh := A.lip A.drug hφ ha
  have hlf := A.lip A.potential hφ ha
  rw [← he] at hlp hlh hlf
  let C := M.coupling (μb w) (φb w) (σb w)
  have heq : M.P a * M.coupling (μb w + X) a (σb w + Z) - M.P (φb w) * C =
      M.P a * (Z - M.χ * Y - X) + (M.P a - M.P (φb w)) * C := by
    unfold C coupling; rw [he]; ring
  have hc : |Z - M.χ * Y - X| ≤ A.B * (|X| + |Y| + |Z|) := by
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right A.chi (abs_nonneg Y),
      le_mul_of_one_le_left (abs_nonneg X) hb, le_mul_of_one_le_left (abs_nonneg Z) hb]
  have hb₀ := mul_nonneg (sq_nonneg A.B) (abs_nonneg X)
  have hb₁ := mul_nonneg (sq_nonneg A.B) (abs_nonneg Z)
  have hb₂ := mul_nonneg (sq_nonneg A.B) (abs_nonneg Y)
  refine ⟨?_, ?_, hlf.trans (mul_le_mul_of_nonneg_right hR (abs_nonneg Y))⟩
  · rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    apply le_trans (add_le_add (mul_le_mul (A.prolif.2 a ha).1 hc (abs_nonneg _) hp.le)
      (mul_le_mul hlp hw.2 (abs_nonneg _) (mul_nonneg hp.le (abs_nonneg _))))
    unfold R
    linarith only [hb₀, hb₁]
  · rw [show M.h a * (ū.1 w + k) - M.h (φb w) * ū.1 w =
        M.h a * k + (M.h a - M.h (φb w)) * ū.1 w by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (A.drug.2 a ha).1 (abs_nonneg _))
      (mul_le_mul hlh hw.1 (abs_nonneg _) (mul_nonneg hp.le (abs_nonneg _))))
    have hkr := mul_le_mul_of_nonneg_right hR (abs_nonneg k)
    unfold R at *
    linarith only [hb₂, hkr]

/-- For a model satisfying its standing assumptions, fix a reference state and a tube.
There are `C ≥ 1` and `ε > 0` such that, for every competing state with square integrable
control increment of sup norm at most `ε`, its phase stays in the tube on the closed cylinder.
The response of the state difference on the full cylinder is bounded by `C` times the sum of
the component `L²` norms of the control increment. -/
public theorem separated_response (hM : M.Assumptions) (hy : M.IsStateSolution ū μb φb σb)
    (A : M.Tube ū μb φb σb) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ (u : Control) (μ φ σ : SpaceTime → ℝ),
      M.IsStateSolution u μ φ σ → MemLp (u - ū).1 2 Q[M] → MemLp (u - ū).2 2 Q[M] →
      M.supNorm (u - ū) ≤ ENNReal.ofReal ε → (∀ w ∈ closure M.Q, φ w ∈ A.I) ∧
        M.Response M.T (μ - μb) (φ - φb) (σ - σb) (C * M.size (u - ū)) := by
  obtain ⟨R, hR, hcoeff⟩ := reaction_bounds hM A
  obtain ⟨C, hC, hest⟩ := response_bound hM hR
  obtain ⟨D, hD, hsize⟩ := size_bound hM
  have hr := A.pos
  let ε := A.r / (2 * (C * D))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨C, ε, hC, hε, ?_⟩
  intro u μ φ σ hu hk₁ hk₂ hk
  let k := u - ū
  have hb : C * M.size k < A.r := by
    refine (mul_le_mul_of_nonneg_left (hsize k ε hε hk) (zero_le_one.trans hC)).trans_lt ?_
    have he : C * (D * ε) = A.r / 2 := by unfold ε; field_simp
    rw [he]; exact half_lt_self hr
  have hsys := state_driven hy hu
  obtain ⟨_, _, _, _, _, _, _, _, hY, _⟩ := hsys.fields
  have hc := hu.2.2.2.1.sub hy.2.2.2.1
  have h₀ := vanish_initial hM hY.1 hc
  have sub (s : ℝ) (hs : 0 < s) (hsT : s ≤ M.T)
      (hpre : ∀ w ∈ cylinder M.Ω s, |(φ - φb) w| < A.r) :
      M.Response s (μ - μb) (φ - φb) (σ - σb) (C * M.size k) := by
    have hi : cylinder M.Ω s ⊆ M.Q := prod_mono Subset.rfl (Ioo_subset_Ioo_right hsT)
    have ho : IsOpen M.Ω := by
      obtain ⟨ρ, hρ, eq, _⟩ := hM.domain.exists_definingFunction
      rw [eq]; exact isOpen_lt hρ.continuous continuous_const
    have hm : MeasurableSet (cylinder M.Ω s) := (ho.prod isOpen_Ioo).measurableSet
    refine hest s hs hsT _ _ _ _ _ _ _ hsys hk₁ hk₂ ?_
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae_restrict_of_subset hi hcoeff] with w hw h
    have he := h (φ w) (A.near _ (subset_closure (hi hw)) _ (hpre w hw).le)
      (μ w - μb w) (φ w - φb w) (σ w - σb w) (u.1 w - ū.1 w) rfl
    simpa only [k, Pi.sub_apply, Prod.fst_sub, add_sub_cancel] using he
  have hall := first_exit hM hb hc h₀ hr (fun s hs hsT h => (sub s hs hsT h).2.2.2.2)
  exact ⟨fun w hw => A.near w hw _ (hall w hw).le, sub M.T hM.T_pos le_rfl
    (fun w hw => hall w (subset_closure hw))⟩

/-- Given a tube and the standing model assumptions, there is a common bound `R ≥ 1` for
`|χ|` and the linearized terms. Almost everywhere, simultaneously for all fields and control
increments, `R` times `|x| + |y| + |z|`, `|y| + |k₁|`, and `|y|` bounds respectively the
absolute proliferation, drug, and potential terms. -/
public theorem Tube.linear_bounds (A : M.Tube ū μb φb σb) (hM : M.Assumptions) :
    ∃ R : ℝ, 1 ≤ R ∧ |M.χ| ≤ R ∧ ∀ᵐ w ∂Q[M], ∀ (x y z : SpaceTime → ℝ) (k : Control),
      |M.prodLin μb φb σb x y z w| ≤ R * (|x w| + |y w| + |z w|) ∧
      |M.drugLin ū φb y k w| ≤ R * (|y w| + |k.1 w|) ∧
      |iteratedDeriv 2 M.F (φb w) * y w| ≤ R * |y w| := by
  let R := 2 * A.B ^ 2
  have hb := A.one
  have hp := zero_lt_one.trans_le hb
  have hr : A.B ≤ R := by unfold R; nlinarith
  refine ⟨R, hb.trans hr, A.chi.trans hr, ?_⟩
  filter_upwards [A.base, ae_restrict_mem (cylinder_open hM).measurableSet] with w hw hq x y z k
  have hφ := A.near w (subset_closure hq) (φb w) (by simpa using A.pos.le)
  have hprod := A.prolif.2 _ hφ
  have hdrug := A.drug.2 _ hφ
  have hpot : |iteratedDeriv 2 M.F (φb w)| ≤ R := by
    rw [show 2 = 1 + (1 : ℕ) by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact (A.potential.2 _ hφ).2.1.trans hr
  have hc : |z w - M.χ * y w - x w| ≤ A.B * (|x w| + |y w| + |z w|) := by
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right A.chi (abs_nonneg (y w)),
      le_mul_of_one_le_left (abs_nonneg (x w)) hb, le_mul_of_one_le_left (abs_nonneg (z w)) hb]
  refine ⟨?_, ?_, (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hpot (abs_nonneg _))⟩
  · unfold prodLin
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hprod.1 hc (abs_nonneg _) hp.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul hprod.2.1 hw.2 (abs_nonneg _) hp.le)
        (abs_nonneg _))).trans ?_
    unfold R
    linarith only [mul_nonneg (sq_nonneg A.B) (abs_nonneg (x w)),
      mul_nonneg (sq_nonneg A.B) (abs_nonneg (z w))]
  · unfold drugLin
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, mul_add]
    have hb' : A.B * A.B ≤ R := by unfold R; nlinarith
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((mul_le_mul hdrug.2.1 hw.1 (abs_nonneg _) hp.le).trans hb') (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hdrug.1.trans hr) (abs_nonneg _))

/-- Under the standing model assumptions, the first two derivatives of the potential derivative
are continuous on the potential interval. -/
public theorem potential_continuous (hM : M.Assumptions) :
    ContinuousOn (iteratedDeriv 2 M.F) M.interval ∧
    ContinuousOn (iteratedDeriv 3 M.F) M.interval := by
  have hF : ContDiffOn ℝ 5 M.F M.interval := hM.F₁_contDiffOn.add hM.F₂_contDiff.contDiffOn
  have h₁ : ContDiffOn ℝ 4 (deriv M.F) M.interval := hF.deriv_of_isOpen M.interval_open le_rfl
  have h₂ : ContDiffOn ℝ 3 (deriv (deriv M.F)) M.interval :=
    h₁.deriv_of_isOpen M.interval_open le_rfl
  have h₃ : ContDiffOn ℝ 2 (deriv (deriv (deriv M.F))) M.interval :=
    h₂.deriv_of_isOpen M.interval_open le_rfl
  have he : iteratedDeriv 2 M.F = deriv (deriv M.F) := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [iteratedDeriv_succ (n := 2), he]
  exact ⟨h₂.continuousOn, h₃.continuousOn⟩

private theorem linear_sources (hM : M.Assumptions) (hy : M.IsStateSolution ū μb φb σb)
    (hū : MemLp ū.1 ⊤ Q[M]) (A : M.Tube ū μb φb σb) (hk₁ : MemLp k.1 2 Q[M])
    (hk₂ : MemLp k.2 2 Q[M]) : ∃ R : ℝ, 0 ≤ R ∧
    M.IsLoad R (fun x y z => M.prodLin μb φb σb x y z - M.drugLin ū φb y k) ∧
    M.IsLoad R (fun x y z w => x w + M.χ * z w - iteratedDeriv 2 M.F (φb w) * y w) ∧
    M.IsLoad R (fun x y z => k.2 - M.prodLin μb φb σb x y z) := by
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  obtain ⟨R, hR, hχ, hpt⟩ := A.linear_bounds hM
  have hc := hy.2.2.2.1
  have hP := phase_bounded hM (hM.P_contDiff.continuous.comp_continuousOn hc)
  have hdP := phase_bounded hM ((hM.P_contDiff.continuous_deriv
    (by norm_num)).comp_continuousOn hc)
  have hh := phase_bounded hM (hM.h_contDiff.continuous.comp_continuousOn hc)
  have hdh := phase_bounded hM ((hM.h_contDiff.continuous_deriv
    (by norm_num)).comp_continuousOn hc)
  have hF := phase_bounded hM ((potential_continuous hM).1.comp hc hy.2.2.2.2)
  have hC : MemLp (fun w => M.coupling (μb w) (φb w) (σb w)) ⊤ Q[M] :=
    (hy.2.2.1.add (((memLp_const (1 : ℝ)).sub (phase_bounded hM hc)).const_mul M.χ)).sub hy.2.1
  have hprod {x y z : Field} (hx : MemLp x 2 Q[M]) (hy : MemLp y 2 Q[M])
      (hz : MemLp z 2 Q[M]) : MemLp (M.prodLin μb φb σb x y z) 2 Q[M] :=
    (hP.mul (r := 2) ((hz.sub (hy.const_mul M.χ)).sub hx)).add
      ((hdP.mul (r := ⊤) hC).mul (r := 2) hy)
  have hdrug {y : Field} (hy : MemLp y 2 Q[M]) : MemLp (M.drugLin ū φb y k) 2 Q[M] :=
    ((hdh.mul (r := ⊤) hū).mul (r := 2) hy).add (hh.mul (r := 2) hk₁)
  have hr := zero_le_one.trans hR
  have hdiff (x y z x' y' z' : Field) : ∀ᵐ w ∂Q[M],
      let d := |x w - x' w| + |y w - y' w| + |z w - z' w|
      |M.prodLin μb φb σb x y z w - M.prodLin μb φb σb x' y' z' w| ≤ R * d ∧
      |M.drugLin ū φb y k w - M.drugLin ū φb y' k w| ≤ R * d ∧
      |x w + M.χ * z w - iteratedDeriv 2 M.F (φb w) * y w -
        (x' w + M.χ * z' w - iteratedDeriv 2 M.F (φb w) * y' w)| ≤ R * d := by
    filter_upwards [hpt] with w hw
    obtain ⟨hp, hh, hf⟩ := hw (x - x') (y - y') (z - z') 0
    simp only [Pi.sub_apply, Prod.fst_zero, Pi.zero_apply, abs_zero, add_zero] at hf hh hp
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rwa [show M.prodLin μb φb σb x y z w - M.prodLin μb φb σb x' y' z' w =
        M.prodLin μb φb σb (x - x') (y - y') (z - z') w by
          simp only [prodLin, Pi.sub_apply]; ring]
    · rw [show M.drugLin ū φb y k w - M.drugLin ū φb y' k w = M.drugLin ū φb (y - y') 0 w by
        simp [drugLin]; ring]
      exact hh.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))) hr)
    · rw [show x w + M.χ * z w - iteratedDeriv 2 M.F (φb w) * y w -
          (x' w + M.χ * z' w - iteratedDeriv 2 M.F (φb w) * y' w) =
          (x w - x' w) + M.χ * (z w - z' w) - iteratedDeriv 2 M.F (φb w) * (y w - y' w) by ring]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) hf).trans ?_)
      rw [abs_mul]
      linarith only [le_mul_of_one_le_left (abs_nonneg (x w - x' w)) hR,
        mul_le_mul_of_nonneg_right hχ (abs_nonneg (z w - z' w))]
  refine ⟨2 * R, by positivity, ⟨fun x y z hx hy hz => (hprod hx hy hz).sub (hdrug hy), ?_⟩,
    ⟨fun x y z hx hy hz => (hx.add (hz.const_mul _)).sub (hF.mul (r := 2) hy), ?_⟩,
    ⟨fun x y z hx hy hz => hk₂.sub (hprod hx hy hz), ?_⟩⟩
  · intro x y z x' y' z' _ _ _ _ _ _
    filter_upwards [hdiff x y z x' y' z'] with w hw
    simp only [Pi.sub_apply, sub_sub_sub_comm (M.prodLin _ _ _ _ _ _ w)
      (M.drugLin _ _ _ _ w) (M.prodLin _ _ _ _ _ _ w) (M.drugLin _ _ _ _ w)]
    exact (abs_sub _ _).trans ((add_le_add hw.1 hw.2.1).trans_eq (by ring))
  · intro x y z x' y' z' _ _ _ _ _ _
    filter_upwards [hdiff x y z x' y' z'] with w hw
    exact hw.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro x y z x' y' z' _ _ _ _ _ _
    filter_upwards [hdiff x y z x' y' z'] with w hw
    simp only [Pi.sub_apply, sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    exact hw.1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- For a state solution with an essentially bounded first control component and the model
assumptions, every square integrable direction has a linearized solution. For a common
constant `C ≥ 1`, the sum of its three `L²` norms and separately the absolute phase almost
everywhere are each bounded by `C` times the sum of the component `L²` norms of the direction. -/
public theorem linear_response (hM : M.Assumptions) (hy : M.IsStateSolution ū μb φb σb)
    (hū : MemLp ū.1 ⊤ Q[M]) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k : Control,
      MemLp k.1 2 Q[M] → MemLp k.2 2 Q[M] → ∃ x y z : SpaceTime → ℝ,
        M.IsLinearizedSolution ū μb φb σb k x y z ∧ M.Response M.T x y z (C * M.size k) := by
  obtain ⟨A⟩ := exists_tube hM hū hy
  obtain ⟨R, hR, -, hbound⟩ := A.linear_bounds hM
  obtain ⟨C, hC, hest⟩ := response_bound hM hR
  refine ⟨C, hC, ?_⟩
  intro k hk₁ hk₂
  obtain ⟨B, hB, h1, h2, h3⟩ := linear_sources hM hy hū A hk₁ hk₂
  obtain ⟨x, y, z, h⟩ := principal_solution hM hB h1 h2 h3
  have hl := (linearized_iff (M := M) (ū := ū) (μb := μb) (φb := φb) (σb := σb)
    (k := k) (x := x) (y := y) (z := z)).mpr h
  exact ⟨x, y, z, hl, hest M.T hM.T_pos le_rfl _ _ _ _ _ _ _ (linearized_iff.mp hl)
    hk₁ hk₂ (hbound.mono fun _ hw => hw x y z k)⟩

end
end Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model
