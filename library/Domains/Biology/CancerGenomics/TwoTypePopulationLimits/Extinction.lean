/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Transform
import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy

/-!
# The law and zero event of one founder

Take moments of the exponential of the negative limit on the unit interval. The atom at zero
selects the smaller fixed point of the extinction recursion.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal unitInterval

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0

variable {b d p s : ℝ}

private theorem factor_nonneg (hp : 0 < p) (h₁ : p ≤ 1) :
    ∀ᵐ x ∂wildLimitFactorLaw p, 0 ≤ x := by
  have he : ∀ᵐ x ∂expMeasure p, 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    exact DriftDivisionThreshold.gammaMeasure_Iic_zero 1 p
  rw [wildLimitFactorLaw_eq hp h₁, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).mpr le_rfl) _,
    Measure.ae_smul_measure (he.mono fun _ h ↦ h.le) _⟩

private theorem factor_laplace (hp : 0 < p) (h₁ : p ≤ 1) (hs : 0 < s) :
    (∫ x, exp (-(s * x)) ∂wildLimitFactorLaw p) = 1 - s * p / (s + p) := by
  have he : (∫ x, exp (-(s * x)) ∂expMeasure p) = p / (p + s) :=
    (DriftDivisionThreshold.extinctionThreshold_expMeasure hp).1 s hs.le
  have hi := Integrable.of_integral_ne_zero (he.trans_ne (div_pos hp (add_pos hp hs)).ne')
  rw [wildLimitFactorLaw_eq hp h₁, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, he, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁),
    smul_eq_mul, smul_eq_mul, mul_zero, neg_zero, exp_zero, add_comm s p]
  field_simp
  ring

private theorem laplace_unique {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ᵐ x ∂μ, 0 ≤ x) (hn : ∀ᵐ x ∂ν, 0 ≤ x)
    (he : ∀ s : ℝ, 0 < s → (∫ x, exp (-(s * x)) ∂μ) = ∫ x, exp (-(s * x)) ∂ν) :
    μ = ν := by
  let f := fun x ↦ exp (-x)
  have hf : Measurable f := by unfold f; fun_prop
  have h (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) : ρ.map f (Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hf measurableSet_Icc.compl]
    apply ae_iff.mp
    filter_upwards [hρ] with x hx
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  have eq : μ.map f = ν.map f := by
    refine ext_of_forall_integral_pow_eq_of_compl_Icc (h μ hm) (h ν hn) fun n ↦ ?_
    rw [integral_map hf.aemeasurable (by fun_prop), integral_map hf.aemeasurable (by fun_prop)]
    by_cases h₀ : n = 0
    · simp [h₀]
    · simpa only [f, ← exp_nat_mul, mul_neg] using he (n : ℝ) (by positivity)
  let g := fun x ↦ -log x
  have hg : Measurable g := by unfold g; fun_prop
  have hgf : g ∘ f = id := by ext x; simp [g, f]
  have h' := congrArg (Measure.map g) eq
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_id] at h'

/-- For nonnegative rates with positive growth the one-founder limit has exactly the
Bernoulli-exponential factor law at parameter `(b - d) / b`. -/
public theorem single_law (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    HasLaw (value 1 b d) (wildLimitFactorLaw ((b - d) / b)) P := by
  have hb' : 0 < b := by linarith
  have hp := div_pos hr hb'
  have h₁ := (div_le_one hb').mpr (sub_le_self b hd)
  have : IsProbabilityMeasure (wildLimitFactorLaw ((b - d) / b)) := by
    have := isProbabilityMeasure_expMeasure hp
    unfold wildLimitFactorLaw
    infer_instance
  have hm := measurable_value 1 b d
  refine ⟨hm.aemeasurable, laplace_unique ?_ (factor_nonneg hp h₁) ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    exact (initial_limit 1 hb hd hr).mono fun _ hw ↦ hw.2.1
  · intro s hs
    rw [integral_map hm.aemeasurable (by fun_prop), value_laplace hb hd hr hs,
      factor_laplace hp h₁ hs]

private theorem extinct_prob (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    let q := (P).real {w | extinct 1 b d w}
    q = 1 - b / (b + d) + b / (b + d) * (q * q) := by
  intro q
  let E := {w | extinct 1 b d w}
  let D := {y : CellNoise | (y.2.1 : ℝ) < b / (b + d)}
  let S := (Dᶜ ×ˢ (univ : Set (Ω × Ω))) ∪ (D ×ˢ (E ×ˢ E))
  have hm : MeasurableSet E := (measurable_extinct 1 b d).setOf
  have hn : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hd' : (cellLaw 0).real D = b / (b + d) := by
    let A := {v : I | (v : ℝ) < b / (b + d)}
    have he : D = (univ : Set I) ×ˢ (A ×ˢ (univ : Set ℕ)) := by ext; simp [D, A]
    rw [he, cellLaw, measureReal_prod_prod, measureReal_prod_prod, probReal_univ,
      probReal_univ, one_mul, mul_one]
    exact mark_prob hb hd (by linarith) true
  have hs : MeasurableSet S := (hn.compl.prod .univ).union (hn.prod (hm.prod hm))
  have hq : q = ((cellLaw 0).prod ((P).prod P)).real S := by
    have he := split_law.hasLaw.measureReal_eq (p := fun z ↦ z ∈ S) hs
    refine (measureReal_congr ?_).trans he
    filter_upwards [extinct_split hb hd hr] with w hw
    simp only [S, D, E, mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ,
      and_true, hw, Divides]
    tauto
  have hdis : Disjoint (Dᶜ ×ˢ (univ : Set (Ω × Ω))) (D ×ˢ (E ×ˢ E)) :=
    disjoint_left.mpr fun _ h h' ↦ h.1 h'.1
  refine hq.trans ?_
  unfold S
  rw [measureReal_union hdis (hn.prod (hm.prod hm)), measureReal_prod_prod,
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, measureReal_compl hn,
    probReal_univ, hd', mul_one]

/-- With nonnegative rates and positive growth, the one-founder limit vanishes exactly on
integer-time extinction, almost surely. -/
public theorem single_zero (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ w ∂P, value 1 b d w = 0 ↔ extinct 1 b d w := by
  let E := {w | extinct 1 b d w}
  let Z := {w | value 1 b d w = 0}
  have hsub : E ≤ᵐ[P] Z := by
    filter_upwards [initial_limit 1 hb hd hr] with w hw
    rintro ⟨m, hm⟩
    apply tendsto_nhds_unique hw.2.2.1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (m : ℝ)] with t ht
    rw [stays_zero hw.1 (Nat.cast_nonneg _) hm ht, Nat.cast_zero, mul_zero]
  have hb' : 0 < b := by linarith
  have hp := div_pos hr hb'
  have h₁ := (div_le_one hb').mpr (sub_le_self b hd)
  have hZ : (P).real Z = 1 - (b - d) / b := by
    have hh := (single_law hb hd hr).measure_eq (p := fun x ↦ x = 0) (measurableSet_singleton _)
    change (P) Z = wildLimitFactorLaw _ {0} at hh
    rw [measureReal_def, hh, wildLimitFactorLaw_singleton_zero hp h₁,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]
  have hfin := ENNReal.toReal_le_toReal (measure_ne_top (P) E) (measure_ne_top (P) Z)
  have hq : (P).real E < 1 := lt_of_le_of_lt (hfin.mpr (measure_mono_ae hsub)) (by
    change (P).real Z < 1; rw [hZ]; linarith)
  have he : (P).real E = 1 - (b - d) / b := by
    have h := extinct_prob hb hd hr
    change (P).real E = 1 - b / (b + d) + b / (b + d) * ((P).real E * (P).real E) at h
    have hg : 0 < b + d := by linarith
    field_simp at h
    have h₀ : ((P).real E - 1) * (b * (P).real E - d) = 0 := by linarith
    have hx := (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr hq.ne)
    field_simp
    linarith
  have heq : E =ᵐ[P] Z := ae_eq_of_ae_subset_of_measure_ge hsub
    ((ENNReal.toReal_le_toReal (measure_ne_top (P) Z) (measure_ne_top (P) E)).mp
      (show (P).real Z ≤ (P).real E by rw [he, hZ]))
    (measurable_extinct 1 b d).setOf.nullMeasurableSet (measure_ne_top _ _)
  exact heq.mono fun _ hx ↦ hx.symm

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
