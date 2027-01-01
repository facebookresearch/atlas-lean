/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Weight
public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Cylinder
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operators for the backward form

The coefficient of the gradient acts on vector fields. Its derivative, which need only
be in spatial `L⁶`, instead acts on the values in `L³`. Both estimates are uniform in time.
-/

open MeasureTheory Filter Set Topology Function
open scoped RealInnerProductSpace ENNReal InnerProductSpace
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

section SpaceTime

variable {α β E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private lemma apply_measurable (A : α → E →L[ℝ] F)
    (hm : ∀ v, AEStronglyMeasurable (fun t => A t v) μ) (z : Lp E 2 μ) :
    AEStronglyMeasurable (fun t => A t (z t)) μ := by
  classical
  have hs (f : SimpleFunc α E) : AEStronglyMeasurable (fun t => A t (f t)) μ := by
    induction f using SimpleFunc.induction' with
    | const v => exact hm v
    | @pcw f g s h h₁ h₂ =>
      refine (AEStronglyMeasurable.piecewise h.nullMeasurableSet
        (h₁.mono_measure Measure.restrict_le_self)
        (h₂.mono_measure Measure.restrict_le_self)).congr ?_
      filter_upwards with t
      by_cases ht : t ∈ s <;> simp [Set.piecewise, ht]
  have hz := Lp.stronglyMeasurable z
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => hs (hz.approx n)) ?_
  filter_upwards with t
  exact ((A t).continuous.tendsto _).comp (hz.tendsto_approx t)

private lemma lift_family (A : α → E →L[ℝ] F)
    (hm : ∀ v, AEStronglyMeasurable (fun t => A t v) μ) {C : ℝ}
    (hb : ∀ᵐ t ∂μ, ∀ v, ‖A t v‖ ≤ C * ‖v‖) :
    ∃ L : Lp E 2 μ →L[ℝ] Lp F 2 μ, ∀ z, ∀ᵐ t ∂μ, L z t = A t (z t) := by
  have ha (z : Lp E 2 μ) : MemLp (fun t => A t (z t)) 2 μ :=
    (Lp.memLp z).of_le_mul (c := C) (apply_measurable A hm z) (hb.mono fun t ht => ht _)
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun z => (ha z).toLp _
      map_add' := by
        intro z w
        apply Lp.ext
        filter_upwards [(ha (z + w)).coeFn_toLp, Lp.coeFn_add ((ha z).toLp _) ((ha w).toLp _),
          Lp.coeFn_add z w, (ha z).coeFn_toLp, (ha w).coeFn_toLp] with t h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, Pi.add_apply, map_add, h₄, h₅]
      map_smul' := by
        intro c z
        apply Lp.ext
        filter_upwards [(ha (c • z)).coeFn_toLp, Lp.coeFn_smul c ((ha z).toLp _),
          Lp.coeFn_smul c z, (ha z).coeFn_toLp] with t h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, h₁, h₂, h₃, Pi.smul_apply, map_smul, h₄] }
  have he (z) : (L z : α → F) =ᵐ[μ] fun t => A t (z t) := (ha z).coeFn_toLp
  refine ⟨L.mkContinuous C ?_, he⟩
  intro z
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he z, hb] with t ht ht'
  rw [ht]
  exact ht' _

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SecondCountableTopology (Lp G 2 ν)]

private lemma measurable_slices {f : α × β → G} {p : α → Lp G 2 ν}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hp : ∀ᵐ t ∂μ, (p t : β → G) =ᵐ[ν] fun x => f (t, x))
    {C : ℝ} (hb : ∀ᵐ t ∂μ, ‖p t‖ ≤ C) : AEStronglyMeasurable p μ := by
  have hi : Integrable (fun z => ‖f z‖ ^ 2) (μ.prod ν) := by
    refine (integrable_prod_iff (hf.norm.pow 2)).mpr ⟨?_, ?_⟩
    · filter_upwards [hp] with t ht
      have hm := (Lp.memLp _).ae_eq ht
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    · refine (integrable_const (C ^ 2)).mono' (hf.norm.pow 2).norm.integral_prod_right' ?_
      filter_upwards [hp, hb] with t ht ht'
      change ‖∫ x, ‖‖f (t, x)‖ ^ 2‖ ∂ν‖ ≤ _
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      have he : (∫ x, ‖f (t, x)‖ ^ 2 ∂ν) = ‖p t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ht] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [he, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ht' _
  obtain ⟨q, hq⟩ := slice_path ((memLp_two_iff_integrable_sq_norm hf).mpr hi)
  refine (Lp.memLp q).aestronglyMeasurable.congr ?_
  filter_upwards [hp, hq] with t ht ht'
  exact Lp.ext (ht'.trans ht.symm)

private lemma lift_product {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 2] (B : E →L[ℝ] F →L[ℝ] G) {a : α → β → F}
    (ha : AEStronglyMeasurable (uncurry a) (μ.prod ν)) {C : ℝ}
    (hc : ∀ᵐ t ∂μ, MemLp (a t) q ν ∧ lpNorm (a t) q ν ≤ C) :
    ∃ L : Lp (Lp E p ν) 2 μ →L[ℝ] Lp (Lp G 2 ν) 2 μ, ∀ z,
      ∀ᵐ t ∂μ, (L z t : β → G) =ᵐ[ν] fun x => B (z t x) (a t x) := by
  classical
  let b (t : α) : Lp F q ν := if h : MemLp (a t) q ν then h.toLp _ else 0
  let A (t : α) := (B.holderL ν p q 2).flip (b t)
  have he : ∀ᵐ t ∂μ, (b t : β → F) =ᵐ[ν] a t ∧ ‖b t‖ ≤ C := by
    filter_upwards [hc] with t ht
    simp only [b, dite_eq_left ht.1, Lp.norm_toLp]
    exact ⟨ht.1.coeFn_toLp, ht.2⟩
  have hv (t : α) (v : Lp E p ν) : (A t v : β → G) =ᵐ[ν] fun x => B (v x) (b t x) :=
    B.coeFn_holder v (b t)
  have hb : ∀ᵐ t ∂μ, ∀ v, ‖A t v‖ ≤ (‖B‖ * C) * ‖v‖ := by
    filter_upwards [he] with t ht
    intro v
    refine (B.norm_holder_apply_apply_le v (b t)).trans ?_
    rw [mul_right_comm]
    gcongr
    exact ht.2
  have hm (v : Lp E p ν) : AEStronglyMeasurable (fun t => A t v) μ := by
    have hh : AEStronglyMeasurable (fun z : α × β => B (v z.2) (a z.1 z.2)) (μ.prod ν) :=
      B.continuous₂.comp_aestronglyMeasurable₂ ((Lp.memLp v).comp_snd μ).aestronglyMeasurable ha
    refine measurable_slices hh ?_ (hb.mono fun t ht => ht v)
    filter_upwards [he] with t ht
    filter_upwards [hv t v, ht.1] with x hx hx'
    rw [hx, hx']
  obtain ⟨L, hL⟩ := lift_family A hm hb
  refine ⟨L, fun z => ?_⟩
  filter_upwards [he, hL z] with t ht ht'
  rw [ht']
  filter_upwards [hv t (z t), ht.1] with x hx hx'
  rw [hx, hx']

end SpaceTime

local instance instThreeFact : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

section Operators

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma bounded_product [SecondCountableTopology (Lp E 2 ν)]
    {a : α → β → ℝ} (ha : MemLp (uncurry a) ⊤ (μ.prod ν)) :
    ∃ L : Lp (Lp E 2 ν) 2 μ →L[ℝ] Lp (Lp E 2 ν) 2 μ, ∀ z,
      ∀ᵐ t ∂μ, (L z t : β → E) =ᵐ[ν] fun x => a t x • z t x := by
  let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  let C := lpNorm (uncurry a) ⊤ (μ.prod ν)
  have hn : 0 ≤ C := lpNorm_nonneg
  refine lift_product (p := 2) (q := ⊤) B ha.aestronglyMeasurable (C := C) ?_
  filter_upwards [ha.aestronglyMeasurable.prodMk_left,
    Measure.ae_ae_of_ae_prod (ae_le_lpNorm_exponent_top ha)] with t ht ht'
  have hm : MemLp (a t) ⊤ ν := memLp_top_of_bound ht C ht'
  refine ⟨hm, ?_⟩
  have he : eLpNorm (a t) ⊤ ν ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound ht'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hn)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private lemma positive_product {a : α → β → ℝ} {c : ℝ}
    (ha : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, c ≤ a t x) {z y : Lp (Lp E 2 ν) 2 μ}
    (he : ∀ᵐ t ∂μ, (y t : β → E) =ᵐ[ν] fun x => a t x • z t x) :
    c * ‖z‖ ^ 2 ≤ ⟪z, y⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner z z).const_mul _) (L2.integrable_inner z y)
  filter_upwards [ha, he] with t ht ht'
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _)
  filter_upwards [ht, ht'] with x hx hx'
  rw [hx', real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

omit [IsFiniteMeasure μ] [InnerProductSpace ℝ E] in
private lemma path_estimate {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {x : Lp E 2 μ} {y : Lp F 2 μ} {z : Lp G 2 μ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ t ∂μ, ‖x t‖ ≤ a * ‖y t‖ + b * ‖z t‖) : ‖x‖ ≤ a * ‖y‖ + b * ‖z‖ := by
  let u := (Lp.memLp y).norm.toLp _
  let v := (Lp.memLp z).norm.toLp _
  have hu : ‖u‖ = ‖y‖ := by
    unfold u
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp y).aestronglyMeasurable, Lp.norm_def]
  have hv : ‖v‖ = ‖z‖ := by
    unfold v
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp z).aestronglyMeasurable, Lp.norm_def]
  refine le_trans (b := ‖a • u + b • v‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [h, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v,
      (Lp.memLp y).norm.coeFn_toLp, (Lp.memLp z).norm.coeFn_toLp] with t ht he h₁ h₂ h₃ h₄
    rw [he, Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold u v
    rw [h₃, h₄, Real.norm_eq_abs]
    exact ht.trans (le_abs_self _)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hu, hv, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma sixth_product [SecondCountableTopology (Lp E 2 ν)]
    {a : α → β → E} (ha : AEStronglyMeasurable (uncurry a) (μ.prod ν))
    {C : ℝ} (hc : ∀ᵐ t ∂μ, MemLp (a t) 6 ν ∧ lpNorm (a t) 6 ν ≤ C) :
    ∃ L : Lp (Lp ℝ 3 ν) 2 μ →L[ℝ] Lp (Lp E 2 ν) 2 μ, ∀ z,
      ∀ᵐ t ∂μ, (L z t : β → E) =ᵐ[ν] fun x => z t x • a t x := by
  have : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have : ENNReal.HolderTriple 3 6 2 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  exact lift_product (p := 3) (q := 6) (ContinuousLinearMap.lsmul ℝ ℝ) ha hc

end Operators

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "ν" => volume.restrict Ω
local notation "μ" => volume.restrict (Ioo 0 T)
local notation "H" => Lp ℝ 2 ν
local notation "G" => Lp X 2 ν
local notation "V" => energySpace Ω
local notation "Q" => cylinder Ω T
variable [IsFiniteMeasure (volume.restrict Ω)]

private lemma kernel_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : X → E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : LocallyIntegrable K) : ∃ L : H →L[ℝ] Lp E 2 ν, ∀ (v : H) (u : X → ℝ),
      (v : X → ℝ) =ᵐ[ν] u → (L v : X → E) =ᵐ[ν] fun x => ∫ y in Ω, u y • K (x - y) := by
  obtain ⟨C, _, hC⟩ := kernel_bound ho hb hk
  let F (v : H) (x : X) := ∫ y in Ω, v y • K (x - y)
  have hm (v : H) : MemLp (F v) 2 ν := (hC _ (Lp.memLp v)).1
  let A (v : H) := (hm v).toLp _
  have he (v : H) : (A v : X → E) =ᵐ[ν] F v := (hm v).coeFn_toLp
  have hi (v : H) := (kernel_integrable ho hb hk
    ((Lp.memLp v).integrable (by norm_num))).prod_right_ae
  let L : H →ₗ[ℝ] Lp E 2 ν :=
    { toFun := A
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [he (v + w), Lp.coeFn_add (A v) (A w), he v, he w, hi v, hi w]
          with x h₁ h₂ h₃ h₄ hv hw
        rw [h₁, h₂, Pi.add_apply, h₃, h₄]
        unfold F
        rw [← integral_add hv hw]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add v w] with y hy
        rw [hy, Pi.add_apply, add_smul]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [he (c • v), Lp.coeFn_smul c (A v), he v] with x h₁ h₂ h₃
        rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃]
        unfold F
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c v] with y hy
        rw [hy, Pi.smul_apply, smul_assoc] }
  have hb' (v : H) : ‖L v‖ ≤ C * ‖v‖ := by
    change ‖(hm v).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact (hC _ (Lp.memLp v)).2
  refine ⟨L.mkContinuous C hb', fun v u hu => (he v).trans ?_⟩
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  rw [hy]

set_option maxHeartbeats 800000 in
-- Comparing the projections at different integrability exponents requires extra reductions.
private lemma cubic_embedding {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ) (hN : N ≤ 3) :
    ∃ L : V →L[ℝ] Lp ℝ 3 ν, ∀ v : V, (L v : X → ℝ) =ᵐ[ν] value Ω v := by
  obtain ⟨C, hc, h⟩ := energy_interpolation hΩ hN zero_lt_one
  have hm (v : V) := (h v).1
  let A (v : V) := (hm v).toLp _
  have he (v : V) : (A v : X → ℝ) =ᵐ[ν] value Ω v := (hm v).coeFn_toLp
  let L : V →ₗ[ℝ] Lp ℝ 3 ν :=
    { toFun := A
      map_add' := by
        intro v w
        apply Lp.ext
        refine (he _).trans ?_
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans (((he v).symm.add (he w).symm).trans
          (Lp.coeFn_add _ _).symm)
      map_smul' := by
        intro c v
        apply Lp.ext
        refine (he _).trans ?_
        rw [map_smul, RingHom.id_apply]
        filter_upwards [Lp.coeFn_smul c (value Ω v), Lp.coeFn_smul c (A v), he v] with x hx hy hz
        rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hz] }
  refine ⟨L.mkContinuous (‖slope Ω‖ + C * ‖value Ω‖) ?_, he⟩
  intro v
  change ‖(hm v).toLp _‖ ≤ _
  rw [Lp.norm_toLp, add_mul, mul_assoc]
  exact (h v).2.trans (by rw [one_mul]; gcongr <;> apply ContinuousLinearMap.le_opNorm)

set_option maxHeartbeats 1700000 in
-- The three projected paths have different nested Lᵖ types.
private lemma path_interpolation {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ) (hN : N ≤ 3)
    {L : V →L[ℝ] Lp ℝ 3 ν} (hL : ∀ v : V, (L v : X → ℝ) =ᵐ[ν] value Ω v)
    {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Lp V 2 μ,
      ‖L.compLp z‖ ≤ ε * ‖(slope Ω).compLp z‖ + C * ‖(value Ω).compLp z‖ := by
  obtain ⟨C, hc, h⟩ := energy_interpolation hΩ hN he
  refine ⟨C, hc, fun z => path_estimate (x := L.compLp z) (y := (slope Ω).compLp z)
    (z := (value Ω).compLp z) he.le hc ?_⟩
  filter_upwards [L.coeFn_compLp z, (slope Ω).coeFn_compLp z, (value Ω).coeFn_compLp z]
    with t ht ht' hv
  have h₁ : ‖L.compLp z t‖ = lpNorm (value Ω (z t)) 3 ν := by
    rw [ht, Lp.norm_def, eLpNorm_congr_ae (hL (z t))]
    rfl
  exact h₁.trans_le ((h (z t)).2.trans_eq (congrArg₂ (· + ·)
    (congrArg (fun x : G => ε * ‖x‖) ht'.symm) (congrArg (fun x : H => C * ‖x‖) hv.symm)))

section Data

omit [IsFiniteMeasure (volume.restrict Ω)] in
private lemma joint_bound {Y : Type*} [NormedAddCommGroup Y]
    {a : ℝ → X → Y} (ha : AEStronglyMeasurable (uncurry a) Q)
    {B : ℝ} (hb : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, ‖a t x‖ ≤ B) : MemLp (uncurry a) ⊤ Q := by
  have he := ha.ae_eq_mk
  have he₀ : uncurry a =ᵐ[(μ).prod ν] ha.mk _ := he
  have he' := Measure.ae_ae_of_ae_prod he₀
  have hm : ∀ᵐ z ∂(μ).prod ν, ‖ha.mk _ z‖ ≤ B := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_le ha.stronglyMeasurable_mk.norm.measurable measurable_const)).mpr
    filter_upwards [he', hb] with t ht h
    filter_upwards [ht, h] with x hx hx'
    rw [← hx]
    exact hx'
  apply memLp_top_of_bound ha B
  filter_upwards [he, hm] with z hz hz'
  rwa [hz]

omit [IsFiniteMeasure (volume.restrict Ω)] in
private lemma bounded_state {f : SpaceTimeField N} (hb : Bornology.IsBounded Ω)
    (hf : IsStrongClass Ω T 6 f) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂ν, ‖f.val t x‖ ≤ B := by
  obtain ⟨g, hg, he⟩ := hf.2.2.2.2.2.2.2.2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_bound_of_continuousOn hg
  refine ⟨B, fun t ht => ?_⟩
  have hx : ∀ᵐ x ∂ν, x ∈ closure Ω :=
    (ae_restrict_mem isClosed_closure.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono_set volume subset_closure))
  filter_upwards [he t ht, hx] with x hx hx'
  rw [hx]
  exact hB (t, x) ⟨ht, hx'⟩

omit [IsFiniteMeasure (volume.restrict Ω)] in
private lemma uniform_slope {f : SpaceTimeField N} (hf : IsStrongClass Ω T 6 f) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, lpNorm (f.grad t) 6 ν ≤ C := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) := (hf.2.2.2.2.2.2.1 t ht).2.2
  let p (t : ℝ) : Lp X 6 ν := if h : t ∈ Icc 0 T then (hm t h).toLp _ else 0
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : (p t : X → X) =ᵐ[ν] f.grad t := by
    simp only [p, dite_eq_left ht]
    exact (hm t ht).coeFn_toLp
  have hc : ContinuousOn p (Icc 0 T) := by
    intro t ht
    rw [ContinuousWithinAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hl := hf.2.2.2.2.2.2.2.1 t ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [eLpNorm_congr_ae ((he s hs).sub (he t ht))]
    exact le_add_self
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, fun t ht => ?_⟩
  have h := hC t ht
  rw [Lp.norm_def, eLpNorm_congr_ae (he t ht)] at h
  exact h

private lemma bounded_composition {α : Type*} [MeasurableSpace α] {σ : Measure α}
    {f : α → ℝ} (hf : MemLp f ⊤ σ) {g : ℝ → ℝ} (hg : Continuous g) : MemLp (g ∘ f) ⊤ σ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) (lpNorm f ⊤ σ)).exists_bound_of_continuousOn
    hg.continuousOn
  apply memLp_top_of_bound (hg.comp_aestronglyMeasurable hf.aestronglyMeasurable) C
  filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
  exact hC _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)

private lemma mass_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : X → E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hk : LocallyIntegrable K) {B : ℝ} (hB : ∀ x ∈ Ω, ∫ y in Ω, ‖K (x - y)‖ ≤ B) :
    MemLp (fun x => ∫ y in Ω, K (x - y)) ⊤ ν := by
  have hi := kernel_integrable ho hb hk (integrable_const (1 : ℝ))
  simp only [one_smul] at hi
  apply memLp_top_of_bound hi.integral_prod_left.aestronglyMeasurable B
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact (norm_integral_le_integral_norm _).trans (hB x hx)

private lemma gradient_multiplier {a : ℝ → X → ℝ} {b : X → X} {f : SpaceTimeField N}
    (ha : MemLp (uncurry a) ⊤ Q) (hb : MemLp b ⊤ ν) (hf : IsStrongClass Ω T 6 f) (A B : ℝ) :
    let R := fun t x => A • (a t x • f.grad t x) + B • b x
    AEStronglyMeasurable (uncurry R) Q ∧
      ∃ C : ℝ, ∀ᵐ t ∂μ, MemLp (R t) 6 ν ∧ lpNorm (R t) 6 ν ≤ C := by
  intro R
  have hg := hf.2.2.2.1.aestronglyMeasurable
  have hb' := (hb.comp_snd μ).aestronglyMeasurable
  refine ⟨((ha.aestronglyMeasurable.smul hg).const_smul A).add (hb'.const_smul B), ?_⟩
  obtain ⟨C, hC⟩ := uniform_slope hf
  have h₀ := hb.mono_exponent (show (6 : ℝ≥0∞) ≤ ⊤ from le_top)
  let M := lpNorm (uncurry a) ⊤ Q
  have hm : 0 ≤ M := lpNorm_nonneg
  refine ⟨‖A‖ * (M * C) + ‖B‖ * lpNorm b 6 ν, ?_⟩
  have hmeas : AEStronglyMeasurable (uncurry a) ((μ).prod ν) := ha.aestronglyMeasurable
  have hae : ∀ᵐ z ∂(μ).prod ν, ‖a z.1 z.2‖ ≤ M := ae_le_lpNorm_exponent_top ha
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hmeas.prodMk_left,
    Measure.ae_ae_of_ae_prod hae] with t ht ht' hat
  have ht₁ := Ioo_subset_Icc_self ht
  have hgrad := (hf.2.2.2.2.2.2.1 t ht₁).2.2
  have h₁ : MemLp (a t) ⊤ ν := memLp_top_of_bound ht' M hat
  have h₂ : MemLp (a t • f.grad t) 6 ν := h₁.smul hgrad
  have hle : lpNorm (a t • f.grad t) 6 ν ≤ M * C := by
    have h : eLpNorm (a t • f.grad t) 6 ν ≤ ENNReal.ofReal M * eLpNorm (f.grad t) 6 ν := by
      refine (eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 6) (r := 6)
        h₁.aestronglyMeasurable hgrad.aestronglyMeasurable).trans (mul_le_mul_left ?_ _)
      rw [eLpNorm_exponent_top h₁.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hat
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgrad.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (hC t ht₁) hm)
  refine ⟨(h₂.const_smul A).add (h₀.const_smul B), ?_⟩
  refine (lpNorm_add_le (g := B • b) (h₂.const_smul A) (by norm_num)).trans ?_
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnNorm, coe_nnNorm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) _

end Data

section Pair

variable {Y L : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
local notation "Pair" Y:max => WithLp 2 (Y × Y)

/-- Apply the same continuous linear map to both coordinates of a Hilbert sum. -/
@[expose] public def both (i : Y →L[ℝ] L) : Pair Y →L[ℝ] Pair L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L L).symm.toContinuousLinearMap.comp
    ((i.comp (WithLp.fstL 2 ℝ Y Y)).prod (i.comp (WithLp.sndL 2 ℝ Y Y)))

/-- By `Function.Injective.prodMap`, an injective continuous linear map stays
injective on the Hilbert sum of two copies. -/
public theorem both_injective {i : Y →L[ℝ] L} (hi : Injective i) : Injective (both i) := by
  exact (WithLp.toLp_injective 2).comp ((hi.prodMap hi).comp (WithLp.ofLp_injective 2))

/-- By `DenseRange.prodMap`, a continuous linear map of dense range has dense
range on the Hilbert sum of two copies. -/
public theorem both_dense {i : Y →L[ℝ] L} (hi : DenseRange i) : DenseRange (both i) := by
  exact (WithLp.toLp_surjective 2).denseRange.comp
    ((hi.prodMap hi).comp (WithLp.ofLp_surjective 2).denseRange (i.continuous.prodMap i.continuous))
    (WithLp.prod_continuous_toLp 2 L L)

/-- Along paths in a Hilbert sum, the first projection commutes with applying a
continuous linear map to both components. -/
public theorem first_both (i : Y →L[ℝ] L) (x : Lp (Pair Y) 2 μ) :
    (WithLp.fstL 2 ℝ L L).compLp ((both i).compLp x) =
      i.compLp ((WithLp.fstL 2 ℝ Y Y).compLp x) := by
  let f := WithLp.fstL 2 ℝ Y Y
  let g := WithLp.fstL 2 ℝ L L
  apply Lp.ext
  filter_upwards [g.coeFn_compLp ((both i).compLp x), i.coeFn_compLp (f.compLp x),
    f.coeFn_compLp x, (both i).coeFn_compLp x] with t ht ht' hu hu'
  rw [ht, ht', hu, hu']
  rfl

/-- Along paths in a Hilbert sum, the second projection commutes with applying a
continuous linear map to both components. -/
public theorem second_both (i : Y →L[ℝ] L) (x : Lp (Pair Y) 2 μ) :
    (WithLp.sndL 2 ℝ L L).compLp ((both i).compLp x) =
      i.compLp ((WithLp.sndL 2 ℝ Y Y).compLp x) := by
  let f := WithLp.sndL 2 ℝ Y Y
  let g := WithLp.sndL 2 ℝ L L
  apply Lp.ext
  filter_upwards [g.coeFn_compLp ((both i).compLp x), i.coeFn_compLp (f.compLp x),
    f.coeFn_compLp x, (both i).coeFn_compLp x] with t ht ht' hu hu'
  rw [ht, ht', hu, hu']
  rfl

end «Pair»

section Shift

variable {Y U Hs Gs : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] [CompleteSpace Hs]
  [NormedAddCommGroup Gs] [InnerProductSpace ℝ Gs] [CompleteSpace Gs]

omit [CompleteSpace Hs] in
private lemma lower_order (P B J W : Hs →L[ℝ] Hs) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p r : Hs,
      -(b * (‖p‖ ^ 2 + ‖r‖ ^ 2)) ≤
        ⟪P (p - r), W p - r⟫ - ⟪B (p - r), p⟫ + ⟪J p, p⟫ := by
  let K := ‖P‖ * (‖W‖ + 1) + ‖B‖ + ‖J‖
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨2 * K, by positivity, fun p r => ?_⟩
  let d := ‖p‖ + ‖r‖
  have hp : ‖p‖ ≤ d := le_add_of_nonneg_right (norm_nonneg _)
  have hr : ‖r‖ ≤ d := le_add_of_nonneg_left (norm_nonneg _)
  have h : ‖W p - r‖ ≤ (‖W‖ + 1) * d := by
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (W.le_opNorm_of_le hp) hr)
  have h₁ := (neg_le_abs ⟪P (p - r), W p - r⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (P.le_opNorm_of_le (norm_sub_le p r)) h (norm_nonneg _) (by positivity)))
  have h₂ := (real_inner_le_norm (B (p - r)) p).trans
    (mul_le_mul (B.le_opNorm_of_le (norm_sub_le p r)) hp (norm_nonneg _) (by positivity))
  have h₃ := (neg_le_abs ⟪J p, p⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (J.le_opNorm_of_le hp) hp (norm_nonneg _) (by positivity)))
  have h₄ := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖p‖) (b := ‖r‖)) hK
  unfold K d at *
  linarith

private lemma component_shift (f g : Y →L[ℝ] U) (i : U →L[ℝ] Hs) (j : U →L[ℝ] Gs)
    (hn : ∀ z, ‖z‖ ^ 2 = (‖i (f z)‖ ^ 2 + ‖j (f z)‖ ^ 2) +
      (‖i (g z)‖ ^ 2 + ‖j (g z)‖ ^ 2))
    (P B J W : Hs →L[ℝ] Hs) (D : U →L[ℝ] Gs)
    (hd : ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ z,
      c * ‖j z‖ ^ 2 ≤ ⟪j z, D z⟫ + b * ‖i z‖ ^ 2) :
    ∃ (A : Y →L[ℝ] Y) (κ c : ℝ), 0 < c ∧ (∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) ∧
      ∀ z x, ⟪A z, x⟫ = ⟪j (f z), D (f x)⟫ + ⟪j (g z), j (g x)⟫ +
        ⟪P (i (f z) - i (g z)), W (i (f x)) - i (g x)⟫ -
        ⟪B (i (f z) - i (g z)), i (f x)⟫ + ⟪J (i (f z)), i (f x)⟫ +
        κ * (⟪i (f z), i (f x)⟫ + ⟪i (g z), i (g x)⟫) := by
  obtain ⟨c, b, hc, hb, hd⟩ := hd
  obtain ⟨m, hm, hr⟩ := lower_order P B J W
  let κ := b + m + 1
  let p := i.comp f
  let r := i.comp g
  let u := j.comp f
  let v := j.comp g
  let A : Y →L[ℝ] Y := (D.comp f).adjoint.comp u + v.adjoint.comp v +
    (W.comp p - r).adjoint.comp (P.comp (p - r)) - p.adjoint.comp (B.comp (p - r)) +
    p.adjoint.comp (J.comp p) + κ • (p.adjoint.comp p + r.adjoint.comp r)
  have he (z x : Y) : ⟪A z, x⟫ = ⟪j (f z), D (f x)⟫ + ⟪j (g z), j (g x)⟫ +
      ⟪P (i (f z) - i (g z)), W (i (f x)) - i (g x)⟫ -
      ⟪B (i (f z) - i (g z)), i (f x)⟫ + ⟪J (i (f z)), i (f x)⟫ +
      κ * (⟪i (f z), i (f x)⟫ + ⟪i (g z), i (g x)⟫) := by
    simp only [A, u, v, p, r, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, inner_add_left,
      inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨A, κ, min c 1, lt_min hc zero_lt_one, fun z => ?_, he⟩
  rw [he, hn, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg ‖j (f z)‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right c 1)
    (show 0 ≤ ‖i (f z)‖ ^ 2 + ‖i (g z)‖ ^ 2 + ‖j (g z)‖ ^ 2 by positivity)
  unfold κ
  linarith [hr (i (f z)) (i (g z)), hd (f z), mul_nonneg hb (sq_nonneg ‖i (g z)‖)]

end Shift

local notation "S" => Lp H 2 μ
local notation "R" => Lp G 2 μ
local notation "Z" => Lp V 2 μ

private lemma diagonal_cost {c M x y r b : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (he : r ≤ c / 4 * x + M * y) (hb : c * x ^ 2 - x * r ≤ b) :
    c / 2 * x ^ 2 ≤ b + (M ^ 2 / c) * y ^ 2 := by
  have h : x * (M * y) ≤ c / 4 * x ^ 2 + M ^ 2 / c * y ^ 2 := by
    field_simp
    linarith [sq_nonneg (c * x - 2 * M * y)]
  linarith [mul_le_mul_of_nonneg_left he hx]

set_option maxHeartbeats 1900000 in
-- The estimate involves three path spaces with different spatial exponents.
private lemma diagonal_bound {c : ℝ} (hc : 0 < c) (A : R →L[ℝ] R)
    (hA : ∀ p, c * ‖p‖ ^ 2 ≤ ⟪p, A p⟫) (B : Lp (Lp ℝ 3 ν) 2 μ →L[ℝ] R) (K : S →L[ℝ] R)
    {L : V →L[ℝ] Lp ℝ 3 ν} (hL : ∀ v : V, (L v : X → ℝ) =ᵐ[ν] value Ω v)
    {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ) (hN : N ≤ 3) :
    ∃ d b : ℝ, 0 < d ∧ 0 ≤ b ∧ ∀ z : Z, d * ‖(slope Ω).compLp z‖ ^ 2 ≤
      ⟪(slope Ω).compLp z, A ((slope Ω).compLp z) + B (L.compLp z) - K ((value Ω).compLp z)⟫ +
        b * ‖(value Ω).compLp z‖ ^ 2 := by
  let ε := c / 4 / (‖B‖ + 1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ‖B‖ * ε ≤ c / 4 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq ?_
    unfold ε
    exact mul_div_cancel₀ _ (by positivity : ‖B‖ + 1 ≠ 0)
  obtain ⟨C, hC, h⟩ := path_interpolation (T := T) hΩ hN hL he
  let M := ‖B‖ * C + ‖K‖
  refine ⟨c / 2, M ^ 2 / c, by positivity, by positivity, fun z => ?_⟩
  let p := (slope Ω).compLp z
  let v := (value Ω).compLp z
  let r := B (L.compLp z) - K v
  have hr : ‖r‖ ≤ c / 4 * ‖p‖ + M * ‖v‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add (B.le_opNorm_of_le (h z)) (K.le_opNorm v)).trans ?_)
    change ‖B‖ * (ε * ‖p‖ + C * ‖v‖) + ‖K‖ * ‖v‖ ≤ _
    unfold M
    linarith [mul_le_mul_of_nonneg_right he' (norm_nonneg p)]
  apply diagonal_cost hc (norm_nonneg p) hr
  rw [add_sub_assoc, inner_add_right]
  have h₁ := hA p
  have h₂ := neg_le_abs ⟪p, r⟫ |>.trans (abs_real_inner_le_norm p r)
  change c * ‖p‖ ^ 2 - ‖p‖ * ‖r‖ ≤ ⟪p, A p⟫ + ⟪p, r⟫
  linarith

variable {M : Model N}
local notation "ν₀" => volume.restrict M.Ω
local notation "μ₀" => volume.restrict (Ioo 0 M.T)
local notation "H₀" => Lp ℝ 2 ν₀
local notation "G₀" => Lp X 2 ν₀
local notation "V₀" => energySpace M.Ω
local notation "S₀" => Lp H₀ 2 μ₀
local notation "R₀" => Lp G₀ 2 μ₀
local notation "Z₀" => Lp V₀ 2 μ₀
local notation "Q₀" => cylinder M.Ω M.T

set_option maxHeartbeats 1100000 in
-- Comparing the two spatial projections in the lower bound expands nested L² instances.
/-- A pair of operators realizes the nonlocal weight if its values and gradients match
on every representative of almost every spatial slice, and its gradient pairing controls
the squared gradient norm up to a multiple of the squared value norm. -/
@[expose] public def IsWeightPair (D : X → X) (φ : SpaceTimeField N)
    (W : S₀ →L[ℝ] S₀) (DW : Z₀ →L[ℝ] R₀) : Prop :=
  (∀ p : S₀, ∀ᵐ t ∂μ₀, ∀ w : X → ℝ, (p t : X → ℝ) =ᵐ[ν₀] w →
    (W p t : X → ℝ) =ᵐ[ν₀] M.adjointWeight (φ.val t) w) ∧
  (∀ z : Z₀, ∀ᵐ t ∂μ₀, ∀ (w : X → ℝ) (Dw : X → X),
    (value M.Ω (z t) : X → ℝ) =ᵐ[ν₀] w → (slope M.Ω (z t) : X → X) =ᵐ[ν₀] Dw →
    (DW z t : X → X) =ᵐ[ν₀] weightGradient M D (φ.val t) (φ.grad t) w Dw) ∧
  ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ z : Z₀, c * ‖(slope M.Ω).compLp z‖ ^ 2 ≤
    ⟪(slope M.Ω).compLp z, DW z⟫ + b * ‖(value M.Ω).compLp z‖ ^ 2

variable [IsFiniteMeasure (volume.restrict M.Ω)]

set_option maxHeartbeats 900000 in
-- The product-measure representatives are compared with their spatial slices.
private lemma weight_bounds {φ : SpaceTimeField N} {D : X → X}
    {ρ : X → ℝ} (hΩ : IsC2Domain M.Ω ρ) (hJ : IsWeakGradientOn univ M.J D)
    {a b : ℝ} (ha : ∀ x ∈ M.Ω, ∫ y in M.Ω, ‖M.J (x - y)‖ ≤ a)
    (hb : ∀ x ∈ M.Ω, ∫ y in M.Ω, ‖D (x - y)‖ ≤ b)
    (hF : M.B2) (hφ : IsStrongClass M.Ω M.T 6 φ) :
    MemLp (uncurry fun t => coefficient M (φ.val t)) ⊤ Q₀ ∧
    AEStronglyMeasurable (uncurry fun t => coefficientGradient M D (φ.val t) (φ.grad t)) Q₀ ∧
    ∃ C : ℝ, ∀ᵐ t ∂μ₀, MemLp (coefficientGradient M D (φ.val t) (φ.grad t)) 6 ν₀ ∧
      lpNorm (coefficientGradient M D (φ.val t) (φ.grad t)) 6 ν₀ ≤ C := by
  have ho : IsOpen M.Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  obtain ⟨C, hC⟩ := bounded_state hΩ.2.1 hφ
  have hm : MemLp (uncurry φ.val) ⊤ Q₀ := by
    refine joint_bound hφ.2.1.aestronglyMeasurable (B := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  have hd : ContDiff ℝ 4 M.F := hF
  have h₂ := bounded_composition hm (hd.continuous_iteratedDeriv 2 (by decide))
  have h₃ := bounded_composition hm (hd.continuous_iteratedDeriv 3 (by decide))
  have h₄ := mass_bounds ho hΩ.2.1 (locallyIntegrableOn_univ.mp hJ.1) ha
  have h₅ := mass_bounds ho hΩ.2.1 (locallyIntegrableOn_univ.mp hJ.2.1) hb
  exact ⟨(h₂.const_mul M.A).add ((h₄.comp_snd μ₀).const_mul M.B),
    gradient_multiplier (a := fun t x => iteratedDeriv 3 M.F (φ.val t x))
      (b := fun x => ∫ y in M.Ω, D (x - y)) (Ω := M.Ω) (T := M.T) h₃ h₅ hφ M.A M.B⟩

set_option maxHeartbeats 1400000 in
-- Pass through both L² quotients to identify the scalar component on representatives.
omit [IsFiniteMeasure (volume.restrict M.Ω)] in
private lemma weight_value_formula {φ : SpaceTimeField N} (A : S₀ →L[ℝ] S₀) (K : H₀ →L[ℝ] H₀)
    (hA : ∀ p : S₀, ∀ᵐ t ∂μ₀, (A p t : X → ℝ) =ᵐ[ν₀]
      fun x => coefficient M (φ.val t) x • p t x)
    (hK : ∀ (v : H₀) (u : X → ℝ), (v : X → ℝ) =ᵐ[ν₀] u →
      (K v : X → ℝ) =ᵐ[ν₀] fun x => ∫ y in M.Ω, u y • M.J (x - y)) :
    ∀ p : S₀, ∀ᵐ t ∂μ₀, ∀ w : X → ℝ, (p t : X → ℝ) =ᵐ[ν₀] w →
      ((A p - M.B • K.compLpL 2 μ₀ p) t : X → ℝ) =ᵐ[ν₀] M.adjointWeight (φ.val t) w := by
  intro p
  filter_upwards [hA p, K.coeFn_compLpL p, Lp.coeFn_sub (A p) (M.B • K.compLpL 2 μ₀ p),
    Lp.coeFn_smul M.B (K.compLpL 2 μ₀ p)] with t ht hk hs hm
  intro w hw
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hk]
  filter_upwards [Lp.coeFn_sub (A p t) (M.B • K (p t)), Lp.coeFn_smul M.B (K (p t)),
    ht, hw, hK _ _ hw] with x hx hx' h₁ h₂ h₃
  simp only [hx, Pi.sub_apply, hx', Pi.smul_apply, h₁, h₂, h₃, smul_eq_mul,
    coefficient, Model.adjointWeight, Model.convolve, mul_comm (w _)]

set_option maxHeartbeats 2400000 in
-- The three gradient contributions are compared on both time and space representatives.
omit [IsFiniteMeasure (volume.restrict M.Ω)] in
private lemma weight_grad_formula {φ : SpaceTimeField N} {D : X → X}
    (B : R₀ →L[ℝ] R₀) (F : Lp (Lp ℝ 3 ν₀) 2 μ₀ →L[ℝ] R₀)
    (L : V₀ →L[ℝ] Lp ℝ 3 ν₀) (J : H₀ →L[ℝ] G₀)
    (hB : ∀ p : R₀, ∀ᵐ t ∂μ₀, (B p t : X → X) =ᵐ[ν₀]
      fun x => coefficient M (φ.val t) x • p t x)
    (hF' : ∀ p : Lp (Lp ℝ 3 ν₀) 2 μ₀, ∀ᵐ t ∂μ₀, (F p t : X → X) =ᵐ[ν₀]
      fun x => p t x • coefficientGradient M D (φ.val t) (φ.grad t) x)
    (hL : ∀ v : V₀, (L v : X → ℝ) =ᵐ[ν₀] value M.Ω v)
    (hJ' : ∀ (v : H₀) (u : X → ℝ), (v : X → ℝ) =ᵐ[ν₀] u →
      (J v : X → X) =ᵐ[ν₀] fun x => ∫ y in M.Ω, u y • D (x - y)) :
    ∀ z : Z₀, ∀ᵐ t ∂μ₀, ∀ (w : X → ℝ) (Dw : X → X),
      (value M.Ω (z t) : X → ℝ) =ᵐ[ν₀] w → (slope M.Ω (z t) : X → X) =ᵐ[ν₀] Dw →
      ((B ((slope M.Ω).compLp z) + F (L.compLp z) - M.B • J.compLp ((value M.Ω).compLp z)) t :
        X → X) =ᵐ[ν₀] weightGradient M D (φ.val t) (φ.grad t) w Dw := by
  intro z
  let p := (value M.Ω).compLp z
  let q := (slope M.Ω).compLp z
  let l := L.compLp z
  let r := B (q)
  let s := F (l)
  let u := J.compLp p
  filter_upwards [Lp.coeFn_sub (r + s) (M.B • u), Lp.coeFn_add r s,
    Lp.coeFn_smul M.B u, hB q, hF' l, J.coeFn_compLp p,
    (slope M.Ω).coeFn_compLp z, L.coeFn_compLp z, (value M.Ω).coeFn_compLp z]
    with t ht h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  intro w v hw hv
  have hab : (r + s - M.B • u) t = r t + s t - M.B • u t := by
    rw [ht, Pi.sub_apply, h₁, Pi.add_apply, h₂, Pi.smul_apply]
  refine (show (((r + s - M.B • u) t) : X → X) =ᵐ[ν₀]
    (r t + s t - M.B • u t : G₀) from by rw [hab]).trans ?_
  have hP : (p t : X → ℝ) =ᵐ[ν₀] w := by change p t = _ at h₈; rw [h₈]; exact hw
  have hU : (q t : X → X) =ᵐ[ν₀] v := by change q t = _ at h₆; rw [h₆]; exact hv
  have hR : (l t : X → ℝ) =ᵐ[ν₀] w := by
    change l t = _ at h₇
    rw [h₇]
    exact (hL _).trans hw
  have hJ₀ : (u t : X → X) =ᵐ[ν₀] fun x => ∫ y in M.Ω, w y • D (x - y) := by
    unfold u
    rw [h₅]
    exact hJ' _ _ hP
  filter_upwards [Lp.coeFn_sub (r t + s t) (M.B • u t), Lp.coeFn_add (r t) (s t),
    Lp.coeFn_smul M.B (u t), h₃, h₄, hU, hR, hJ₀] with x h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
  rw [h₉, Pi.sub_apply, h₁₀, Pi.add_apply, h₁₁, Pi.smul_apply]
  change r t x = _ at h₁₂
  change s t x = _ at h₁₃
  rw [h₁₂, h₁₃, h₁₄, h₁₅, h₁₆]
  rfl

set_option maxHeartbeats 3300000 in
-- The coordinate identities compare representatives of three nested L² operator products.
/-- For a strong state of exponent six on a bounded domain described by a regular `C²`
defining function in dimension at most three, hypotheses A2, A3 and B2 supply a weak
kernel gradient and bounded weight operators with a positive leading gradient bound. -/
public theorem weight_operators {φ : SpaceTimeField N} {ρ : X → ℝ} (hΩ : IsC2Domain M.Ω ρ)
    (hN : N ≤ 3) (h₂ : M.A2) (h₃ : M.A3) (hF : M.B2) (hφ : IsStrongClass M.Ω M.T 6 φ) :
    ∃ D : X → X, IsWeakGradientOn univ M.J D ∧
      ∃ W DW, IsWeightPair (M := M) D φ W DW := by
  have ho : IsOpen M.Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  obtain ⟨⟨D, hJ, b, hb⟩, _, _, a, ha⟩ := h₂
  obtain ⟨_, c, hc, hc'⟩ := h₃
  have hc₀ := (sq_nonneg _).trans_lt hc
  have hwb := weight_bounds (M := M) (φ := φ) (D := D) hΩ hJ (a := a) (b := b)
    (fun x hx => (ha x hx).2) (fun x hx => (hb x hx).2) hF hφ
  have hd := hwb.1
  have hgd := hwb.2.1
  have hC := hwb.2.2.choose_spec
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let d (t : ℝ) := coefficient M (φ.val t)
  let g (t : ℝ) := coefficientGradient M D (φ.val t) (φ.grad t)
  have hexA := bounded_product (E := ℝ) («μ» := μ₀) («ν» := ν₀) (a := d) hd
  let A := hexA.choose
  have hA := hexA.choose_spec
  have hexB := bounded_product (E := X) («μ» := μ₀) («ν» := ν₀) (a := d) hd
  let B := hexB.choose
  have hB := hexB.choose_spec
  have hexF := sixth_product («μ» := μ₀) («ν» := ν₀) (a := g) hgd hC
  let F := hexF.choose
  have hF' := hexF.choose_spec
  have hexL := cubic_embedding hΩ hN
  let L := hexL.choose
  have hL := hexL.choose_spec
  have hexK := kernel_operator ho hΩ.2.1 (locallyIntegrableOn_univ.mp hJ.1)
  let K := hexK.choose
  have hK := hexK.choose_spec
  have hexJ := kernel_operator ho hΩ.2.1 (locallyIntegrableOn_univ.mp hJ.2.1)
  let J := hexJ.choose
  have hJ' := hexJ.choose_spec
  let P := (value M.Ω).compLpL 2 μ₀
  let U := (slope M.Ω).compLpL 2 μ₀
  let R₁ := L.compLpL 2 μ₀
  let W : S₀ →L[ℝ] S₀ := A - M.B • K.compLpL 2 μ₀
  let DW : Z₀ →L[ℝ] R₀ := B.comp U + F.comp R₁ - (M.B • J.compLpL 2 μ₀).comp P
  have hl (z : R₀) : c * ‖z‖ ^ 2 ≤ ⟪z, B z⟫ := by
    refine positive_product (a := d) ?_ (hB z)
    exact Eventually.of_forall fun t => hc'.mono fun x hx => hx _
  refine ⟨D, hJ, W, DW, ?_, ?_, ?_⟩
  · exact weight_value_formula (M := M) (φ := φ) A K hA hK
  · exact weight_grad_formula (M := M) (φ := φ) (D := D) B F L J hB hF' hL hJ'
  · exact diagonal_bound (Ω := M.Ω) (T := M.T) (L := L) hc₀ B hl F
      (M.B • J.compLpL 2 μ₀) hL hΩ hN

/-- Lifting a bounded space-time coefficient to the space of scalar `L²` paths gives
a bounded linear operator, represented by the pointwise product almost everywhere on
almost every spatial slice. The spatial set has finite volume. -/
public theorem scalar_multiplier {a : ℝ → X → ℝ} (ha : MemLp (uncurry a) ⊤ Q) :
    ∃ L : S →L[ℝ] S, ∀ z, ∀ᵐ t ∂μ, (L z t : X → ℝ) =ᵐ[ν] fun x => a t x * z t x := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact bounded_product (E := ℝ) («μ» := μ) («ν» := ν) (a := a) ha

omit [IsFiniteMeasure (volume.restrict M.Ω)] in
/-- The three reaction coefficients for a strong state of exponent six on a bounded set
are essentially bounded on the cylinder when the control is essentially bounded and
`C4` holds. -/
public theorem reaction_bounds {φ ψ σ : SpaceTimeField N} {u : ℝ → X → ℝ}
    (hb : Bornology.IsBounded M.Ω) (h₄ : M.C4) (hu : MemLp (uncurry u) ⊤ Q₀)
    (hφ : IsStrongClass M.Ω M.T 6 φ) (hψ : IsStrongClass M.Ω M.T 6 ψ)
    (hσ : IsStrongClass M.Ω M.T 6 σ) :
    MemLp (fun z : ℝ × X => M.P (φ.val z.1 z.2)) ⊤ Q₀ ∧
    MemLp (fun z : ℝ × X => deriv M.P (φ.val z.1 z.2) * (σ.val z.1 z.2 - ψ.val z.1 z.2)) ⊤ Q₀ ∧
    MemLp (fun z : ℝ × X => deriv M.h (φ.val z.1 z.2) * u z.1 z.2) ⊤ Q₀ := by
  have hm (f : SpaceTimeField N) (hf : IsStrongClass M.Ω M.T 6 f) :
      MemLp (uncurry f.val) ⊤ Q₀ := by
    obtain ⟨C, hC⟩ := bounded_state hb hf
    refine joint_bound hf.2.1.aestronglyMeasurable (B := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Ioo_subset_Icc_self ht)
  have h := hm φ hφ
  exact ⟨bounded_composition h h₄.1.continuous,
    (bounded_composition h (h₄.1.continuous_deriv (by decide))).mul ((hm σ hσ).sub (hm ψ hψ)),
    (bounded_composition h (h₄.2.1.continuous_deriv (by decide))).mul hu⟩

local notation "Y₀" => WithLp 2 (V₀ × V₀)
local notation "E₀" => Lp Y₀ 2 μ₀
local notation "fst₀" => ContinuousLinearMap.compLpL 2 μ₀ (WithLp.fstL 2 ℝ V₀ V₀)
local notation "snd₀" => ContinuousLinearMap.compLpL 2 μ₀ (WithLp.sndL 2 ℝ V₀ V₀)
local notation "val₀" => ContinuousLinearMap.compLpL 2 μ₀ (value M.Ω)
local notation "grad₀" => ContinuousLinearMap.compLpL 2 μ₀ (slope M.Ω)

section GeneralSplit

variable {Y U Hs Gs : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] [NormedAddCommGroup Gs] [InnerProductSpace ℝ Gs]

private lemma split_path {α : Type*} [MeasurableSpace α] (σ : Measure α)
    (i : Y →L[ℝ] Hs) (j : Y →L[ℝ] Gs) (h : ∀ y, ‖y‖ ^ 2 = ‖i y‖ ^ 2 + ‖j y‖ ^ 2)
    (z : Lp Y 2 σ) : ‖z‖ ^ 2 = ‖i.compLp z‖ ^ 2 + ‖j.compLp z‖ ^ 2 := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (i.compLp z) (i.compLp z)
  have hj := L2.integrable_inner (𝕜 := ℝ) (j.compLp z) (j.compLp z)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [i.coeFn_compLp z, j.coeFn_compLp z] with t ht ht'
  simpa only [ht, ht', real_inner_self_eq_norm_sq] using h (z t)

end GeneralSplit

set_option maxHeartbeats 900000 in
-- This specialization compares the projected norms at two different levels of L².
omit [IsFiniteMeasure (volume.restrict M.Ω)] in
private lemma pair_split (z : E₀) : ‖z‖ ^ 2 =
    (‖val₀ (fst₀ z)‖ ^ 2 + ‖grad₀ (fst₀ z)‖ ^ 2) +
    (‖val₀ (snd₀ z)‖ ^ 2 + ‖grad₀ (snd₀ z)‖ ^ 2) := by
  have h := split_path μ₀ (value M.Ω) (slope M.Ω) norm_sq
  have h₁ := split_path μ₀ (WithLp.fstL 2 ℝ V₀ V₀) (WithLp.sndL 2 ℝ V₀ V₀)
    WithLp.prod_norm_sq_eq_of_L2 z
  exact h₁.trans (congrArg₂ (· + ·) (h (fst₀ z)) (h (snd₀ z)))

/-- Integrated first and second gradient terms and the three lower-order pairings of
the adjoint system, shifted by `κ` times the pivot inner product. -/
@[expose] public def shiftedPairing
    (W : S₀ →L[ℝ] S₀) (DW : Z₀ →L[ℝ] R₀) (P B J : S₀ →L[ℝ] S₀) (κ : ℝ) (z x : E₀) : ℝ :=
  let p := val₀ (fst₀ z)
  let r := val₀ (snd₀ z)
  let w := val₀ (fst₀ x)
  let l := val₀ (snd₀ x)
  ⟪grad₀ (fst₀ z), DW (fst₀ x)⟫ + ⟪grad₀ (snd₀ z), grad₀ (snd₀ x)⟫ +
    ⟪P (p - r), W w - l⟫ - ⟪B (p - r), w⟫ + ⟪J p, w⟫ + κ * (⟪p, w⟫ + ⟪r, l⟫)

set_option maxHeartbeats 2400000 in
-- Instantiating the abstract shift on both components of the graph takes extra reductions.
omit [IsFiniteMeasure (volume.restrict M.Ω)] in
/-- For any weight operators satisfying the slice formulas and the diagonal bound, and
any three bounded lower-order operators on scalar paths, a real shift makes the
integrated form coercive on pairs of energy paths. -/
public theorem shifted_form {φ : SpaceTimeField N} {D : X → X} {W : S₀ →L[ℝ] S₀}
    {DW : Z₀ →L[ℝ] R₀} (h : IsWeightPair (M := M) D φ W DW) (P B J : S₀ →L[ℝ] S₀) :
    ∃ (A : E₀ →L[ℝ] E₀) (κ c : ℝ), 0 < c ∧ (∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) ∧
      ∀ z x, ⟪A z, x⟫ = shiftedPairing (M := M) W DW P B J κ z x := by
  let A := component_shift (Y := E₀) (U := Z₀) (Hs := S₀) (Gs := R₀) fst₀ snd₀ val₀ grad₀
    (pair_split (M := M)) P B J W DW
  have H₁ := A h.2.2
  exact H₁

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
