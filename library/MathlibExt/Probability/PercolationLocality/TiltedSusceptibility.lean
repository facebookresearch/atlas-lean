/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceCrossing
public import MathlibExt.Probability.PercolationLocality.BondRelabel
public import MathlibExt.Probability.PercolationLocality.TransitiveSharpness
public import MathlibExt.Probability.PercolationLocality.TiltedTransport
public import MathlibExt.Probability.PercolationLocality.MarkedAutomorphisms

/-! # A subcritical susceptibility bound for hitting modular upper half-spaces -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation StatMech MeasureTheory SimpleGraph
open scoped NNReal ENNReal

variable {V A : Type*} (G : SimpleGraph V) [Countable V] [G.LocallyFinite]

/-- **Upper half-space mass bound.** In a connected locally finite countable graph with
transitive mark-preserving automorphisms, the probability of an upper half-space crossing
multiplied by $e^t$ is at most the susceptibility, when the latter is finite. Heights are
logarithms of the modular ratio for this group.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exp_mul_halfSpaceProb_le_susceptibility (m : V → V → A) (hc : G.Connected)
    (ht : MarkTransitive G m) (p : ℝ≥0) (hp : p ≤ 1) (o : V) (t : ℝ)
    (hs : Summable (twoPoint G p hp o)) :
    Real.exp t * halfSpaceProb G (modularRatio (markedAut G m)) o p hp t ≤
      ∑' y, twoPoint G p hp o y := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let τ (x y : V) := ENNReal.ofReal (twoPoint G p hp x y)
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let C (y : V) := {ω | y ∈ gcluster G ω o}
  let H := halfSpaceEvent G D o t
  have htau (y : V) : μ (C y) = τ o y := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hT := tilted_mass_transport Γ (exists_markedAut_smul G m ht)
    (finite_markedAut_suborbit G m hc) τ
    (fun g x y => congrArg ENNReal.ofReal ((twoPoint_iso (markedAutIso G m g) p hp x y).symm)) o
  let S (y : V) := if Real.exp t ≤ D o y then C y else ∅
  have hsub : H ⊆ ⋃ y, S y := by
    rintro ω ⟨y, hy, hw⟩
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    rw [show S y = C y from ite_eq_left hy]
    exact hw.mono (inf_le_inf_left _ (inf_le_left : upperGraph G D o ≤ G))
  have hBound : ENNReal.ofReal (Real.exp t) * μ H ≤ ∑' y, τ o y := by
    calc _ ≤ ENNReal.ofReal (Real.exp t) * ∑' y, μ (S y) := by
           exact mul_le_mul_of_nonneg_left ((measure_mono hsub).trans (measure_iUnion_le S)) zero_le
         _ = ∑' y, ENNReal.ofReal (Real.exp t) * μ (S y) := (ENNReal.tsum_mul_left).symm
         _ ≤ ∑' y, τ y o * ENNReal.ofReal (D o y) := by
           apply tsum_le_tsum
           intro y
           change ENNReal.ofReal (Real.exp t) * μ (S y) ≤ τ y o * ENNReal.ofReal (D o y)
           by_cases hy : Real.exp t ≤ D o y
           · rw [show S y = C y from ite_eq_left hy, htau, mul_comm]
             exact mul_le_mul (le_of_eq (congrArg ENNReal.ofReal (twoPoint_comm G p hp o y)))
               (ENNReal.ofReal_le_ofReal hy) zero_le zero_le
           · simp [S, hy]
         _ = _ := hT.symm
  have hfin := hs.tsum_ofReal_ne_top
  have hh := ENNReal.toReal_mono hfin hBound
  have hnn (y : V) : 0 ≤ twoPoint G p hp o y := measureReal_nonneg
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at hh
  change Real.exp t * (μ H).toReal ≤ _
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos t).le,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)] using hh

end MathlibExt.Probability.PercolationLocality
