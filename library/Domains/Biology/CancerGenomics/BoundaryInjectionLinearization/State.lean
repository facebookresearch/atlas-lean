/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Paths
public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Testing
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous volume representatives and the spatial graph

Use the continuous volume path on every time slice. The product derivatives and trace
need agree with this choice only on a common full-measure set of times.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (cylMeasure surfaceMeasure IsH1 IsTrace IsContL2 IsL2H1Trace)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ} [IsFiniteMeasure (volume.restrict Ω)]
  [IsFiniteMeasure (surfaceMeasure Ω)]

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "μ" => volume.restrict Ω
local notation "σ" => surfaceMeasure Ω

private theorem scaled_slice {m : Measure (E n)} (f : Lp ℝ 2 m) (g : E n → ℝ)
    (h : ∀ᵐ y ∂m, g y = f y) (a : ℝ) : ⇑(a • f) =ᵐ[m] fun y => a * g y := by
  filter_upwards [h, Lp.coeFn_smul a f] with y hy he
  rw [he, Pi.smul_apply, smul_eq_mul, hy]

/-- Suppose every triple of a linearly embedded graph represents a spatial `H¹` function
with a trace. For a graph path whose value has a continuous version `p` vanishing at zero,
and compatible product `L²` classes for all coordinates, exponential rescaling gives a
continuous volume field with zero initial data, square-integrable weak gradient and lateral
trace. Volume and surface measures are finite. -/
public theorem component {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V →ₗᵢ[ℝ] Triple Ω)
    (he : ∀ z : V, ∀ v d γ, ⇑(e z).fst =ᵐ[μ] v → (∀ k, ⇑((e z).snd.fst k) =ᵐ[μ] d k) →
      ⇑(e z).snd.snd =ᵐ[σ] γ → IsH1 Ω v d ∧ IsTrace Ω v d γ)
    (l : ℝ) (x : ℝ → V) (p : ℝ → Lp ℝ 2 μ) (hp : Continuous p) (hp₀ : p 0 = 0)
    (hp' : ∀ᵐ t ∂τ, p t = (e (x t)).fst) (U : Lp ℝ 2 ((τ).prod μ))
    (D : Fin n → Lp ℝ 2 ((τ).prod μ)) (Z : Lp ℝ 2 ((τ).prod σ))
    (hU : ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, U (t, y) = (e (x t)).fst y)
    (hD : ∀ k, ∀ᵐ t ∂τ, ∀ᵐ y ∂μ, D k (t, y) = (e (x t)).snd.fst k y)
    (hZ : ∀ᵐ t ∂τ, ∀ᵐ y ∂σ, Z (t, y) = (e (x t)).snd.snd y) :
    ∃ (Y : ℝ → E n → ℝ) (d : Fin n → ℝ → E n → ℝ) (s : ℝ → E n → ℝ),
      IsL2H1Trace T Ω Y d s ∧ IsContL2 T Ω Y ∧ Y 0 =ᵐ[μ] (fun _ => 0) ∧
      (∀ᵐ z ∂(τ).prod μ, Y z.1 z.2 = Real.exp (l * z.1) * U z) ∧
      (∀ k, ∀ᵐ z ∂(τ).prod μ, d k z.1 z.2 = Real.exp (l * z.1) * D k z) ∧
      ∀ᵐ z ∂(τ).prod σ, s z.1 z.2 = Real.exp (l * z.1) * Z z := by
  let a := fun t => Real.exp (l * t)
  let d := fun k t y => a t * D k (t, y)
  let s := fun t y => a t * Z (t, y)
  have ha : Continuous a := by unfold a; fun_prop
  have hc : Continuous (fun t => a t • p t) := ha.smul hp
  have hm : MemLp (fun t => a t • p t) 2 τ := (time_bound hc T).mono_exponent le_top
  obtain ⟨Y, hY, hy⟩ := realize hm
  have hs : ∀ᵐ t ∂τ, IsH1 Ω (Y t) (fun k => d k t) ∧
      IsTrace Ω (Y t) (fun k => d k t) (s t) := by
    filter_upwards [hp', ae_all_iff.mpr hD, hZ] with t ht hd hz
    apply he (a t • x t)
    · rw [map_smul, WithLp.smul_fst, ← ht]
      exact (hy t).symm
    · intro k
      rw [map_smul, WithLp.smul_snd, WithLp.smul_fst, PiLp.smul_apply]
      exact scaled_slice _ _ (hd k) (a t)
    · rw [map_smul, WithLp.smul_snd, WithLp.smul_snd]
      exact scaled_slice _ _ hz (a t)
  have hμ : cylMeasure T Ω = (τ).prod μ := by
    rw [cylMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  refine ⟨Y, d, s, ⟨⟨hμ.symm ▸ hY, ?_, hs.mono fun _ ht k => (ht.1.2 k).2⟩, ?_,
    hs.mono fun _ ht => ht.2⟩, cont_volume hc.continuousOn (fun t _ => hy t), ?_, ?_,
    fun _ => .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩
  · intro k
    rw [hμ]
    exact ((time_bound ha T).comp_fst μ).fun_mul (Lp.memLp (D k))
  · exact ((time_bound ha T).comp_fst σ).fun_mul (Lp.memLp Z)
  · have hz := hy 0
    rw [hp₀, smul_zero] at hz
    exact hz.trans (Lp.coeFn_zero _ _ _)
  · apply equal_slices hY.aestronglyMeasurable.aemeasurable
      (((time_bound ha T).comp_fst μ).aestronglyMeasurable.aemeasurable.mul
        (Lp.aestronglyMeasurable U).aemeasurable)
    filter_upwards [hp', hU] with t ht hu
    have hyt := hy t
    rw [ht] at hyt
    exact hyt.trans (scaled_slice _ _ hu (a t))

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
