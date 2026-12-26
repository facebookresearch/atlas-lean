/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Dissipative
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The symmetric subspace and conservation of signed mass on the closed graph -/

open MeasureTheory Filter Set Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

/-- Sectorwise permutation invariance up to null sets. -/
@[expose] public def SymmetricAE (u : LabelledConfig → ℝ) : Prop :=
  ∀ k (e : Equiv.Perm (Fin k)), ∀ᵐ x ∂sector k, u ⟨k, x ∘ e⟩ = u ⟨k, x⟩

variable {u v : LabelledConfig → ℝ}

/-- Null modifications preserve sectorwise permutation invariance. -/
public theorem SymmetricAE.congr (hu : SymmetricAE u) (he : u =ᵐ[P] v) : SymmetricAE v := by
  intro k e
  have ha := ae_sectors.mp he k
  filter_upwards [ha, (sector_permute e).quasiMeasurePreserving.ae ha, hu k e]
    with x hx hy hz
  exact hy.symm.trans (hz.trans hx)

/-- Every exactly symmetric representative is also symmetric almost everywhere. -/
public theorem SymmetricLabels.ae (hu : SymmetricLabels u) : SymmetricAE u := by
  exact fun k e => ae_of_all _ (hu k e)

/-- The linear subspace of symmetric states in labelled `L¹`. -/
@[expose] public def symmetricSpace : Submodule ℝ StateSpace where
  carrier := {f | SymmetricAE f}
  zero_mem' := by
    refine SymmetricAE.congr ?_ (Lp.coeFn_zero ℝ 1 P).symm
    exact fun _ _ => ae_of_all _ fun _ => rfl
  add_mem' := by
    intro x y hx hy
    change SymmetricAE x at hx
    change SymmetricAE y at hy
    refine SymmetricAE.congr ?_ (Lp.coeFn_add x y).symm
    intro k e
    filter_upwards [hx k e, hy k e] with z hz hz'
    exact congrArg₂ (· + ·) hz hz'
  smul_mem' := by
    intro c x hx
    change SymmetricAE x at hx
    refine SymmetricAE.congr ?_ (Lp.coeFn_smul c x).symm
    intro k e
    filter_upwards [hx k e] with z hz
    exact congrArg (c • ·) hz

/-- The symmetric subspace is closed for the `L¹` norm. -/
public theorem symmetricSpace_closed : IsClosed (symmetricSpace : Set StateSpace) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  change SymmetricAE x
  intro k e
  have hl := ae_sectors.mp hs k
  have he : ∀ᵐ z ∂sector k, ∀ n, f (s n) ⟨k, z ∘ e⟩ = f (s n) ⟨k, z⟩ :=
    ae_all_iff.mpr fun n => (show SymmetricAE (f (s n)) from hf _ ) k e
  filter_upwards [hl, (sector_permute e).quasiMeasurePreserving.ae hl, he] with z hz hz' he'
  exact tendsto_nhds_unique hz' (hz.congr' (Eventually.of_forall fun n => (he' n).symm))

/-- The positive part of a symmetric state is symmetric. -/
public theorem symmetricSpace_posPart {x : StateSpace} (hx : x ∈ symmetricSpace) :
    Lp.posPart x ∈ symmetricSpace := by
  change SymmetricAE x at hx
  refine SymmetricAE.congr ?_ (Lp.coeFn_posPart x).symm
  intro k e
  filter_upwards [hx k e] with z hz
  exact congrArg (fun a : ℝ => max a 0) hz

/-- The signed mass of a state is its integral against Lebesgue–Poisson measure. -/
@[expose] public def mass : StateSpace →L[ℝ] ℝ := L1.integralCLM

/-- The signed mass is the integral of the chosen representative by `L1.integral_eq`
and `L1.integral_eq_integral`. -/
public theorem mass_eq (x : StateSpace) : mass x = ∫ γ, x γ ∂P := by
  exact (L1.integral_eq x).symm.trans (L1.integral_eq_integral x)

/-- The norm of a nonnegative state equals its signed mass. -/
public theorem IsPositive.norm_eq_mass {x : StateSpace} (hx : IsPositive x) : ‖x‖ = mass x := by
  rw [L1.norm_eq_integral_norm, mass_eq]
  refine integral_congr_ae ?_
  filter_upwards [hx] with γ hγ
  exact (Real.norm_eq_abs _).trans (abs_of_nonneg hγ)

variable {G : DaughterDensity} {m : ℝ}

private theorem graph_properties (hm : 0 < m) {p : StateSpace × StateSpace}
    (hp : p ∈ generatorGraph G m) :
    p.1 ∈ symmetricSpace ∧ p.2 ∈ symmetricSpace ∧ mass p.2 = 0 := by
  obtain ⟨hf, w, hw, he⟩ := hp
  have hs : SymmetricLabels w := hw.symm
  refine ⟨hs.ae.congr hw.ae_eq.symm, (hs.generator G m).ae.congr he.symm, ?_⟩
  rw [mass_eq, integral_congr_ae he]
  exact (hw.generator_mass G hm hf).2

/-- Both entries of every closed graph pair are symmetric, and the second entry has zero
mass, when the death rate is positive. -/
public theorem closure_properties (hm : 0 < m) {p : StateSpace × StateSpace}
    (hp : p ∈ closure (generatorGraph G m)) :
    p.1 ∈ symmetricSpace ∧ p.2 ∈ symmetricSpace ∧ mass p.2 = 0 := by
  have h : IsClosed {p : StateSpace × StateSpace |
      p.1 ∈ symmetricSpace ∧ p.2 ∈ symmetricSpace ∧ mass p.2 = 0} :=
    (symmetricSpace_closed.preimage continuous_fst).inter
      ((symmetricSpace_closed.preimage continuous_snd).inter
        (isClosed_eq (mass.continuous.comp continuous_snd) continuous_const))
  exact closure_minimal (fun _ hx => graph_properties hm hx) h hp

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
