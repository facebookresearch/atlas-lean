/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.CutDistanceEqZeroIff
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LeftConvergence

namespace MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.LeftConvergence

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open Filter MeasureTheory Topology

private lemma isGraphon_const {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsGraphon fun _ _ : ℝ => c :=
  ⟨measurable_const, fun _ _ => rfl, fun _ _ => hc⟩

private lemma graphonHomDensity_const {k : ℕ} (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (c : ℝ) :
    graphonHomDensity F (fun _ _ : ℝ => c) =
      ∏ i : Fin k, ∏ j : Fin k, if i < j ∧ F.Adj i j then c else 1 := by
  simp [graphonHomDensity, measureReal_def, Real.volume_Icc_pi]

-- Constant graphons `p n → q` converge in cut distance via homomorphism-density
-- convergence.
example {p : ℕ → ℝ} {q : ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => cutDistance (fun _ _ : ℝ => p n) (fun _ _ : ℝ => q)) atTop (𝓝 0) := by
  refine (tendsto_graphonHomDensity_iff_tendsto_cutDistance
    (fun n => isGraphon_const (hp n)) (isGraphon_const hq)).mp fun k F _ => ?_
  simp_rw [graphonHomDensity_const]
  refine tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ => ?_
  split_ifs
  · exact hlim
  · exact tendsto_const_nhds

-- Cut-distance convergence implies convergence of homomorphism densities on `K₂`, `K₃`, and the
-- empty graph `Fin 0`.
example {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ}
    (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W')
    (hcut : Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0)) :
    Tendsto (fun n => graphonHomDensity (⊤ : SimpleGraph (Fin 2)) (W n)) atTop
        (𝓝 (graphonHomDensity (⊤ : SimpleGraph (Fin 2)) W')) ∧
      Tendsto (fun n => graphonHomDensity (⊤ : SimpleGraph (Fin 3)) (W n)) atTop
        (𝓝 (graphonHomDensity (⊤ : SimpleGraph (Fin 3)) W')) ∧
      Tendsto (fun n => graphonHomDensity (⊥ : SimpleGraph (Fin 0)) (W n)) atTop
        (𝓝 (graphonHomDensity (⊥ : SimpleGraph (Fin 0)) W')) := by
  have h := (tendsto_graphonHomDensity_iff_tendsto_cutDistance hW hW').mpr hcut
  exact ⟨h 2 ⊤, h 3 ⊤, h 0 ⊥⟩

-- A sequence converging in cut distance to `U` and left-converging to `V` forces `δ_□(U, V) = 0`
-- and equal homomorphism densities for every simple graph.
example {W : ℕ → ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    (hW : ∀ n, IsGraphon (W n)) (hU : IsGraphon U)
    (hV : IsGraphon V) (hcut : Tendsto (fun n => cutDistance (W n) U) atTop (𝓝 0))
    (hleft : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F V))) :
    cutDistance U V = 0 ∧
      ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
        graphonHomDensity F U = graphonHomDensity F V := by
  have hUden := (tendsto_graphonHomDensity_iff_tendsto_cutDistance hW hU).mpr hcut
  have heq : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      graphonHomDensity F U = graphonHomDensity F V := fun k F _ =>
    tendsto_nhds_unique (hUden k F) (hleft k F)
  exact ⟨(cutDistance_eq_zero_iff hU hV).mpr heq, heq⟩

-- A measure-preserving rearrangement of the limit graphon preserves cut-distance convergence.
example {W : ℕ → ℝ → ℝ → ℝ} {W' : ℝ → ℝ → ℝ}
    (hW : ∀ n, IsGraphon (W n)) (hW' : IsGraphon W')
    (φ : UnitIntervalMP) (hcut : Tendsto (fun n => cutDistance (W n) W') atTop (𝓝 0)) :
    Tendsto (fun n => cutDistance (W n) (fun x y => W' (φ.1 x) (φ.1 y))) atTop (𝓝 0) := by
  have hW'φ : IsGraphon (fun x y => W' (φ.1 x) (φ.1 y)) :=
    ⟨hW'.1.comp (f := Prod.map φ.1 φ.1) (φ.2.measurable.prodMap φ.2.measurable),
      fun _ _ => hW'.2.1 _ _, fun _ _ => hW'.2.2 _ _⟩
  have h1 : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      Tendsto (fun n => graphonHomDensity F (W n)) atTop (𝓝 (graphonHomDensity F W')) :=
    (tendsto_graphonHomDensity_iff_tendsto_cutDistance hW hW').mpr hcut
  have h0 : cutDistance (fun x y => W' (φ.1 x) (φ.1 y)) W' = 0 := by
    refine le_antisymm ?_ (Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    let hid : UnitIntervalMP := ⟨id, MeasurePreserving.id _⟩
    have hnn : ∀ p : UnitIntervalMP × UnitIntervalMP,
        0 ≤ graphonCutNorm fun x y =>
          W' (φ.1 (p.1.1 x)) (φ.1 (p.1.1 y)) - W' (p.2.1 x) (p.2.1 y) :=
      fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
    calc cutDistance (fun x y => W' (φ.1 x) (φ.1 y)) W'
        ≤ graphonCutNorm fun x y => W' (φ.1 (hid.1 x)) (φ.1 (hid.1 y)) - W' (φ.1 x) (φ.1 y) :=
          ciInf_le ⟨0, fun _ ⟨p, hp⟩ => hp ▸ hnn p⟩ (hid, φ)
      _ = 0 := by simp [hid, graphonCutNorm]
  have hden := (cutDistance_eq_zero_iff hW'φ hW').mp h0
  refine (tendsto_graphonHomDensity_iff_tendsto_cutDistance hW hW'φ).mp fun k F _ => ?_
  simpa only [hden k F] using h1 k F

end MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.LeftConvergence
