/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Density
import Mathlib.MeasureTheory.Integral.Prod

/-! # The linear graph on the smooth core and its dense first projection -/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

variable {u v : LabelledConfig → ℝ} {m : ℝ} {G : DaughterDensity}

private theorem core_add (hu : CoreData u) (hv : CoreData v) : CoreData (u + v) := by
  obtain ⟨N, hN⟩ := hu.cutoff
  obtain ⟨M, hM⟩ := hv.cutoff
  refine ⟨fun k e x => congrArg₂ (· + ·) (hu.symm k e x) (hv.symm k e x),
    ⟨max N M, ?_⟩, fun n => (hu.smooth n).add (hv.smooth n),
    fun n => (hu.compact n).add (hv.compact n)⟩
  intro n hn x
  simp [hN n (max_le_iff.mp hn).1, hM n (max_le_iff.mp hn).2]

private theorem core_smul (hu : CoreData u) (r : ℝ) : CoreData (r • u) := by
  obtain ⟨N, hN⟩ := hu.cutoff
  refine ⟨fun k e x => congrArg (r • ·) (hu.symm k e x), ⟨N, ?_⟩,
    fun n => contDiff_const.smul (hu.smooth n), fun n => ?_⟩
  · intro n hn x
    simp [hN n hn]
  · exact (hu.compact n).comp_left (g := fun y : ℝ => r • y) (smul_zero r)

private theorem core_generator_add (hu : CoreData u) (hv : CoreData v) (G : DaughterDensity)
    (m : ℝ) : generatorApply G m (u + v) =ᵐ[P] generatorApply G m u + generatorApply G m v := by
  have hd : drift (u + v) = drift u + drift v := by
    funext ⟨k, x⟩
    rw [Pi.add_apply, (core_add hu hv).drift_eq, hu.drift_eq, hv.drift_eq]
    simp only [Pi.add_apply, fderiv_fun_add ((hu.smooth k).differentiable one_ne_zero x)
      ((hv.smooth k).differentiable one_ne_zero x), add_apply]
  have hb (γ) : divisionInflow G.density (u + v) γ =
      divisionInflow G.density u γ + divisionInflow G.density v γ := by
    obtain ⟨_ | _ | k, x⟩ := γ <;> simp [divisionInflow, mul_add, Finset.sum_add_distrib]
  have he : deathInflow (u + v) =ᵐ[P] deathInflow u + deathInflow v := by
    apply ae_sectors.mpr
    intro k
    have hi := (sector_cons k).integrable_comp_of_integrable
      ((integrable_sectors.mp hu.integrable).1 (k + 1))
    have hj := (sector_cons k).integrable_comp_of_integrable
      ((integrable_sectors.mp hv.integrable).1 (k + 1))
    filter_upwards [hi.prod_left_ae, hj.prod_left_ae] with x hx hx'
    exact integral_add hx hx'
  filter_upwards [he] with γ hγ
  simp only [generatorApply, hd, hγ, hb, Pi.add_apply]
  ring

private theorem core_generator_smul (hu : CoreData u) (r : ℝ) (G : DaughterDensity) (m : ℝ) :
    generatorApply G m (r • u) = r • generatorApply G m u := by
  have hd : drift (r • u) = r • drift u := by
    funext ⟨k, x⟩
    rw [Pi.smul_apply, (core_smul hu r).drift_eq, hu.drift_eq]
    simp only [Pi.smul_apply, fderiv_fun_const_smul ((hu.smooth k).differentiable one_ne_zero x),
      smul_apply]
  have hb (γ) : divisionInflow G.density (r • u) γ = r * divisionInflow G.density u γ := by
    obtain ⟨_ | _ | k, x⟩ := γ
    · simp [divisionInflow]
    · simp [divisionInflow]
    simp only [divisionInflow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm r]
  funext γ
  simp only [generatorApply, hd, hb, Pi.smul_apply, smul_eq_mul, deathInflow, integral_const_mul]
  ring

private def smoothPairs (G : DaughterDensity) (m : ℝ) : Submodule ℝ (StateSpace × StateSpace) where
  carrier := {p | ∃ u, CoreData u ∧ (p.1 : LabelledConfig → ℝ) =ᵐ[P] u ∧
    (p.2 : LabelledConfig → ℝ) =ᵐ[P] generatorApply G m u}
  zero_mem' := by
    have hz : CoreData 0 := ⟨fun _ _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩,
      fun _ => contDiff_const, fun _ => HasCompactSupport.zero⟩
    refine ⟨0, hz, Lp.coeFn_zero ℝ 1 P, ?_⟩
    have he := core_generator_smul hz 0 G m
    rw [zero_smul, zero_smul] at he
    rw [he]
    exact Lp.coeFn_zero ℝ 1 P
  add_mem' := by
    rintro p q ⟨f, hf, hp, hp'⟩ ⟨g, hg, hq, hq'⟩
    exact ⟨f + g, core_add hf hg, (Lp.coeFn_add p.1 q.1).trans (hp.add hq),
      (Lp.coeFn_add p.2 q.2).trans ((hp'.add hq').trans (core_generator_add hf hg G m).symm)⟩
  smul_mem' := by
    rintro c p ⟨f, hf, hp, hp'⟩
    refine ⟨c • f, core_smul hf c, ?_, ?_⟩
    · refine (Lp.coeFn_smul c p.1).trans ?_
      filter_upwards [hp] with γ hγ using congrArg (c • ·) hγ
    · rw [core_generator_smul hf]
      refine (Lp.coeFn_smul c p.2).trans ?_
      filter_upwards [hp'] with γ hγ using congrArg (c • ·) hγ

/-- The closure in the product of the two `L¹` spaces of the generator pairs represented by
symmetric, compactly supported, continuously differentiable data on finitely many sectors. -/
public def coreGraph (G : DaughterDensity) (m : ℝ) : Submodule ℝ (StateSpace × StateSpace) :=
  (smoothPairs G m).topologicalClosure

/-- By `Submodule.isClosed_topologicalClosure`, the closure of the smooth core graph is
closed in the product norm. -/
public theorem coreGraph_closed (G : DaughterDensity) (m : ℝ) :
    IsClosed (coreGraph G m : Set (StateSpace × StateSpace)) := by
  exact (smoothPairs G m).isClosed_topologicalClosure

/-- A positive death rate ensures that the closure of the smooth graph lies in the
closure of the original generator graph. -/
public theorem coreGraph_subset (hm : 0 < m) :
    (coreGraph G m : Set (StateSpace × StateSpace)) ⊆ closure (generatorGraph G m) := by
  rw [coreGraph, Submodule.topologicalClosure_coe]
  apply closure_mono
  rintro ⟨x, y⟩ ⟨u, hu, hx, hy⟩
  exact hu.graph hm hx hy

/-- Every core function gives a pair in the closed linear graph with its actual generator,
for positive death rate. -/
public theorem CoreData.exists_pair (hu : CoreData u) (G : DaughterDensity) (hm : 0 < m) :
    ∃ p ∈ coreGraph G m, (p.1 : LabelledConfig → ℝ) =ᵐ[P] u ∧
      (p.2 : LabelledConfig → ℝ) =ᵐ[P] generatorApply G m u := by
  have hi := memLp_one_iff_integrable.mpr hu.integrable
  let x : StateSpace := hi.toLp u
  have hx : (x : LabelledConfig → ℝ) =ᵐ[P] u := hi.coeFn_toLp
  have hf : HasFiniteMoment m x := by
    apply (finiteMoment_iff_size hm (L1.integrable_coeFn x)).mpr
    have hs := (finiteMoment_iff_size hm hu.integrable).mp (hu.moment hm)
    exact hs.congr (hx.symm.mono fun γ hγ => congrArg ((γ.1 : ℝ) * ·) hγ)
  have hj := memLp_one_iff_integrable.mpr ((hu.regular hx).generator_mass G hm hf).1
  refine ⟨(x, hj.toLp _), ?_, hx, hj.coeFn_toLp⟩
  exact (smoothPairs G m).le_topologicalClosure ⟨u, hu, hx, hj.coeFn_toLp⟩

private theorem positive_dense (G : DaughterDensity) (hm : 0 < m) {x : StateSpace}
    (hs : x ∈ symmetricSpace) (hp : IsPositive x) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ coreGraph G m, ‖x - p.1‖ < ε := by
  obtain ⟨g, hg, _, hε⟩ := approx_unweighted (L1.integrable_coeFn x) hp hs he
  obtain ⟨p, h, hx, -⟩ := hg.exists_pair G hm
  refine ⟨p, h, ?_⟩
  rw [L1.norm_eq_integral_norm]
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hε
  filter_upwards [Lp.coeFn_sub x p.1, hx] with γ hγ hx'
  simp only [Real.norm_eq_abs, hγ, Pi.sub_apply, hx']

/-- The pointwise identity `posPart_sub_negPart` for the `L¹` positive-part operation. -/
private theorem posPart_sub (x : StateSpace) : Lp.posPart x - Lp.posPart (-x) = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Lp.posPart x) (Lp.posPart (-x)), Lp.coeFn_posPart x,
    Lp.coeFn_posPart (-x), Lp.coeFn_neg x] with γ h ha hb hc
  simp only [h, Pi.sub_apply, ha, hb, hc, Pi.neg_apply]
  exact posPart_sub_negPart (x γ)

/-- The first projection of the closed linear graph approximates every symmetric state in
`L¹` for positive death rate. -/
public theorem coreGraph_dense (G : DaughterDensity) (hm : 0 < m) {x : StateSpace}
    (hs : x ∈ symmetricSpace) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ coreGraph G m, ‖x - p.1‖ < ε := by
  have ha (y : StateSpace) : IsPositive (Lp.posPart y) := by
    filter_upwards [Lp.coeFn_posPart y] with a h
    rw [h]
    exact le_max_right _ _
  obtain ⟨p, hp, he₁⟩ := positive_dense G hm (symmetricSpace_posPart hs) (ha x) (half_pos he)
  obtain ⟨q, hq, he₂⟩ := positive_dense G hm (symmetricSpace_posPart (symmetricSpace.neg_mem hs))
    (ha (-x)) (half_pos he)
  refine ⟨p - q, (coreGraph G m).sub_mem hp hq, ?_⟩
  have h : x - (p - q).1 = (Lp.posPart x - p.1) - (Lp.posPart (-x) - q.1) := by
    change x - (p.1 - q.1) = _
    calc
      _ = (Lp.posPart x - Lp.posPart (-x)) - (p.1 - q.1) := by rw [posPart_sub]
      _ = _ := by abel
  rw [h]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add he₁ he₂).trans_eq (add_halves ε))

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
