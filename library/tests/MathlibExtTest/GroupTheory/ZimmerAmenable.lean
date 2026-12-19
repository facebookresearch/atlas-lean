/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ZimmerAmenable
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Batteries.Tactic.Lint

/-! A witness for Zimmer amenability when the group is trivial. -/

open MeasureTheory WantedExt.GroupTheory.ZimmerAmenableWanted

-- With normalized Haar measure on the trivial group, restriction to {1} × S is an isometry.
example (G S : Type*) [Group G] [Subsingleton G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [StandardBorelSpace S]
    [MulAction G S] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hb : Measurable (fun x : G × S ↦ x.1 • x.2))
    (hn : ∀ g : G, QuasiMeasurePreserving (fun s : S ↦ g • s) ν ν) :
    (ZimmerAmenable G S μ ν hb hn).val := by
  have hs : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have hi : MeasurePreserving (Prod.mk (1 : G)) ν (μ.prod ν) := by
    refine ⟨measurable_prodMk_left, ?_⟩
    have h : Prod.mk (1 : G) ∘ (Prod.snd : G × S → S) = id :=
      funext fun x ↦ Prod.ext (Subsingleton.elim _ _) rfl
    calc
      _ = (Measure.map Prod.snd (μ.prod ν)).map (Prod.mk (1 : G)) := by rw [hs.map_eq]
      _ = _ := by rw [Measure.map_map measurable_prodMk_left measurable_snd, h, Measure.map_id]
  let M : Lp ℝ ⊤ (μ.prod ν) →ₗᵢ[ℝ] Lp ℝ ⊤ ν := Lp.compMeasurePreservingₗᵢ ℝ _ hi
  have eval (f : Lp ℝ ⊤ (μ.prod ν)) : ∀ᵐ s ∂ν, M f s = f (1, s) :=
    Lp.coeFn_compMeasurePreserving f hi
  let u := Lp.const ⊤ (μ.prod ν) (1 : ℝ)
  have hu : ∀ᵐ x ∂μ.prod ν, u x = 1 := Lp.coeFn_const _ _ _
  have : Nontrivial (Lp ℝ ⊤ (μ.prod ν)) := by
    apply nontrivial_of_ne u 0
    intro e
    have h : ‖u‖ = 1 := by simp [u, Lp.norm_const]
    simp [e] at h
  refine ⟨{ toContinuousLinearMap := M.toContinuousLinearMap
            norm_one := M.norm_toContinuousLinearMap
            positive := ?_
            normalized := ⟨u, hu, ?_⟩
            equivariant := ?_
            module_map := ?_
            extends_pullback := ?_ }⟩
  · intro f hf
    filter_upwards [eval f, hi.quasiMeasurePreserving.ae hf] with s he hp
    exact he.symm ▸ hp
  · filter_upwards [eval u, hi.quasiMeasurePreserving.ae hu] with s he h
    exact he.trans h
  · intro g f
    rw [Subsingleton.elim g 1]
    exact ⟨f, by simp, by simp⟩
  · intro h f
    have hk := ((Lp.memLp h).comp_measurePreserving hs).mul (r := ⊤) (Lp.memLp f)
    refine ⟨hk.toLp _, hk.coeFn_toLp, ?_⟩
    filter_upwards [eval (hk.toLp _), eval f, hi.quasiMeasurePreserving.ae hk.coeFn_toLp]
      with s he hf hp
    exact he.trans (hp.trans (congrArg (h s * ·) hf.symm))
  · intro h
    refine ⟨Lp.compMeasurePreserving Prod.snd hs h, Lp.coeFn_compMeasurePreserving h hs, ?_⟩
    apply Lp.ext
    filter_upwards [eval (Lp.compMeasurePreserving Prod.snd hs h),
      hi.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving h hs)] with s he hp
    exact he.trans hp

#print axioms ZimmerAmenable
#lint only unusedArguments in MathlibExt.GroupTheory.ZimmerAmenable
