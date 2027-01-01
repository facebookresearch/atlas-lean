/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AdverseSelectionEquilibriumExists
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Instances.Nat

/-!
# A pooled two-type equilibrium

One consumer costs zero to serve, another costs two, and both must buy the same contract.
The existence theorem supplies an equilibrium; its price is exactly the mean cost, one.
-/

open Filter MeasureTheory TopologicalSpace Topology
open WantedExt.Economics.PerfectCompetitionWithAdverseSelection
open WantedExt.Economics.AdverseSelectionEquilibriumExists

namespace DomainsTest.Economics.AdverseSelectionEquilibriumExists

private abbrev T := {n : ℕ // n < 2}
private def low : T := ⟨0, by decide⟩
private def high : T := ⟨1, by decide⟩
private noncomputable def μ := (diracProba low).toFiniteMeasure + (diracProba high).toFiniteMeasure
private def c (_x : Unit) (θ : T) : ℝ := 2 * θ.val
private def u (_x : Unit) (p : ℝ) (_θ : T) : ℝ := -p
private theorem atoms : (μ : Measure T) = Measure.dirac low + Measure.dirac high := rfl
private theorem positive_mass : (μ : Measure T) ≠ 0 := by
  intro h
  have hw := congrArg (fun m : Measure T => m Set.univ) h
  simp [atoms, add_apply] at hw

private theorem pooled_balance (η : FiniteMeasure Unit) (p : Unit → ℝ)
    (α : FiniteMeasure ((T ⊕ Unit) × Unit)) (s : Finset Unit)
    (hw : WeakEquilibrium (T ⊕ Unit) Unit (μ.map Sum.inl + η.map Sum.inr)
      (extendedUtility T Unit u) (extendedCost T Unit c) (s : Set Unit) p α) :
    (2 + (η.mass : ℝ)) * p () = 2 := by
  let k (t : T ⊕ Unit) := t.elim (c ()) (fun _ => 0)
  let ν := μ.map (Sum.inl : T → T ⊕ Unit) + η.map Sum.inr
  have hm : α.mass = ν.mass := by
    have hEq : α.map Prod.fst = ν := FiniteMeasure.toMeasure_injective hw.2.1
    rw [← hEq]
    exact (FiniteMeasure.map_apply _ measurable_fst MeasurableSet.univ).symm
  have hmass : (α.mass : ℝ) = 2 + η.mass := by
    rw [hm]
    simp only [ν, FiniteMeasure.mass, add_apply,
      FiniteMeasure.map_apply _ measurable_inl MeasurableSet.univ,
      FiniteMeasure.map_apply _ measurable_inr MeasurableSet.univ, Set.preimage_univ, μ,
      ProbabilityMeasure.coeFn_toFiniteMeasure, ProbabilityMeasure.coeFn_univ,
      NNReal.coe_add, NNReal.coe_one]
    ring
  have hcond := hw.2.2.2.1
  have heq := integral_congr_ae hcond
  rw [integral_condExp measurable_snd.comap_le] at heq
  have hconst : (fun z : (T ⊕ Unit) × Unit => p z.2) = (fun _ => p ()) := rfl
  rw [hconst, integral_const] at heq
  have hint : (∫ z, extendedCost T Unit c z.2 z.1 ∂(α : Measure ((T ⊕ Unit) × Unit))) =
      ∫ t, k t ∂(ν : Measure (T ⊕ Unit)) := by
    rw [← hw.2.1, integral_map measurable_fst.aemeasurable
      (measurable_of_countable k).aestronglyMeasurable]
    rfl
  rw [hint] at heq
  change (α.mass : ℝ) * p () = _ at heq
  rw [hmass] at heq
  convert heq using 1
  dsimp only [ν]
  rw [FiniteMeasure.toMeasure_add, integral_add_measure Integrable.of_finite Integrable.of_finite,
    FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
    integral_map measurable_inl.aemeasurable (measurable_of_countable k).aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable (measurable_of_countable k).aestronglyMeasurable,
    atoms, integral_add_measure Integrable.of_finite Integrable.of_finite]
  norm_num [k, c, low, high]

/-- **The pooled equilibrium price equals one.** With unit masses at costs zero and two,
there is an equilibrium whose price for the single contract is $1=(0+2)/2$.

Source: derived here for the model of [Azevedo and Gottlieb, §3.3][azevedo2016perfect]. -/
public theorem pooled_price : ∃ p α,
    (p, α) ∈ equilibriumSet {n : ℕ // n < 2} Unit
      ((diracProba ⟨0, by decide⟩).toFiniteMeasure + (diracProba ⟨1, by decide⟩).toFiniteMeasure)
      (fun _ r _ => -r) (fun _ θ => 2 * θ.val) ∧ p () = 1 := by
  obtain ⟨⟨p, α⟩, h⟩ := equilibrium_nonempty T Unit μ positive_mass u c
    (fun _ _ _ _ hlt => neg_lt_neg hlt) (fun _ θ => by dsimp [c]; positivity)
    (continuous_neg.comp (continuous_snd.comp continuous_fst))
    ((continuous_of_discreteTopology (f := c ())).comp continuous_snd) 0 (by
      intro r s _ _ _ x y θ hle
      change -r ≤ -s at hle
      simpa using sub_nonpos.mpr (neg_le_neg_iff.mp hle))
  refine ⟨p, α, h, ?_⟩
  obtain ⟨_, _, s, η, q, β, _, hw, hnet, _, hprices⟩ := h
  obtain ⟨xs, hxs, hlim⟩ := hnet.1 ()
  have hq : Tendsto (fun n => q n ()) atTop (𝓝 (p ())) := hprices () xs hxs hlim
  have hprod := (tendsto_const_nhds (x := (2 : ℝ))).add hnet.2 |>.mul hq
  have hk : Tendsto (fun n => (2 + ((η n).mass : ℝ)) * q n ()) atTop (𝓝 2) :=
    tendsto_const_nhds.congr (fun n => (pooled_balance _ _ _ _ (hw n)).symm)
  have hfinal := tendsto_nhds_unique hprod hk
  linarith

end DomainsTest.Economics.AdverseSelectionEquilibriumExists
