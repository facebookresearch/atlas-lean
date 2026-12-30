/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ShiftHalfSpace
public import MathlibExt.Probability.PercolationLocality.NonunitEdgeLimit
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Positive upper half-space crossing probabilities at positive density -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech MeasureTheory Filter
open scoped NNReal ENNReal

private theorem positive_walk {V : Type*} {G : SimpleGraph V} {o y : V} (w : G.Walk o y)
    (p : ℝ≥0) (hp₀ : 0 < p) (hp : p ≤ 1) : 0 < twoPoint G p hp o y := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let F := w.edges.toFinset
  let C := Set.pi (F : Set (Sym2 V)) (fun _ => ({true} : Set Bool))
  have hc : C ⊆ {ω | y ∈ gcluster G ω o} := by
    intro ω hω
    refine ⟨w.transfer _ fun e he => ?_⟩
    rw [openSubgraph, edgeSet_inf, edgeSet_fromEdgeSet]
    have hG := w.edges_subset_edgeSet he
    exact ⟨⟨hω e (List.mem_toFinset.mpr he), G.edgeSet_subset_compl_diagSet hG⟩, hG⟩
  have hC : 0 < μ C := by
    rw [show μ C = ∏ _e ∈ F, (StatMech.bernoulliMeasure p hp) {true} from
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton true)]
    simp only [bernoulliMeasure_apply_true, Finset.prod_const]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hp₀.ne'))
  exact ENNReal.toReal_pos ((hC.trans_le (measure_mono hc)).ne') (measure_ne_top μ _)

/-- **An upward edge exists at every root.** A nonunit modular ratio anywhere on a connected
locally finite mark-transitive graph implies an adjacent modular ratio strictly above $1$ at each
root.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_upward_neighbor {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (hm : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V) :
    ∃ y, G.Adj o y ∧ 1 < modularRatio (markedAut G m) o y := by
  obtain ⟨v, hadj, hne⟩ := exists_adj_modularRatio_ne_one G m hc hm hn o
  obtain hlow | hhigh := lt_or_gt_of_ne hne
  · let Γ := markedAut G m
    obtain ⟨g, hg⟩ := exists_markedAut_smul G m hm v o
    have hrev : 1 < modularRatio Γ v o := by
      have ho (x y : V) : 0 < ((suborbit Γ x y).ncard : ℝ) := Nat.cast_pos.mpr
        ((Set.ncard_pos (finite_markedAut_suborbit G m hc x y)).mpr ⟨y, MulAction.mem_orbit_self _⟩)
      change (↑(suborbit Γ v o).ncard : ℝ) / ↑(suborbit Γ o v).ncard < 1 at hlow
      exact (one_lt_div (ho v o)).mpr ((div_lt_one (ho o v)).mp hlow)
    refine ⟨g • o, ?_, ?_⟩
    · simpa only [hg] using
        (show G.Adj (g • v) (g • o) from (markedAutIso G m g).map_rel_iff.mpr hadj.symm)
    · simpa only [← hg, modularRatio_smul] using hrev
  · exact ⟨v, hadj, hhigh⟩

/-- **Positive crossing probability.** In a connected locally finite graph with a nonunimodular
transitive mark-preserving group, the probability of crossing any fixed height in the upper
half-space is positive at every positive bond density $p$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceProb_pos {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (hm : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V) (p : ℝ≥0)
    (hp₀ : 0 < p) (hp : p ≤ 1) (t : ℝ) :
    0 < halfSpaceProb G (modularRatio (markedAut G m)) o p hp t := by
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  obtain ⟨v, hAdj, hD⟩ := exists_upward_neighbor G m hc hm hn o
  have hstep (x : V) : ∃ y, G.Adj x y ∧ D x y = D o v := by
    obtain ⟨k, hk⟩ := exists_markedAut_smul G m hm o x
    have ha : G.Adj (k • o) (k • v) := (markedAutIso G m k).map_rel_iff.mpr hAdj
    exact ⟨k • v, hk ▸ ha, hk ▸ modularRatio_smul Γ k o v⟩
  have hf := finite_markedAut_suborbit G m hc
  have path (n : ℕ) : ∃ y, (upperGraph G D o).Reachable o y ∧ D o y = (D o v) ^ n := by
    induction n with
    | zero =>
      refine ⟨o, .refl _, ?_⟩
      exact (div_self (Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem
        (MulAction.mem_orbit_self o) (hf o o)))).trans (pow_zero _).symm
    | succ n ih =>
      obtain ⟨y, reach, hy⟩ := ih
      obtain ⟨z, hadj, hweight⟩ := hstep y
      have hz : D o z = (D o v) ^ (n+1) := by
        exact (modularRatio_mul Γ hf o y z).symm.trans
          ((congrArg₂ (· * ·) hy hweight).trans (pow_succ _ _).symm)
      exact ⟨z, reach.trans ((upper_adj.mpr ⟨hadj, hy ▸ one_le_pow₀ hD.le,
        hz ▸ one_le_pow₀ hD.le⟩).reachable), hz⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Real.exp t) hD
  obtain ⟨y, ⟨w⟩, hy⟩ := path k
  exact (positive_walk w p hp₀ hp).trans_le (measureReal_mono (μ := bernoulliProductMeasure p hp)
    (fun ω hw => ⟨y, hk.le.trans_eq hy.symm, hw⟩) (measure_ne_top _ _))

end MathlibExt.Probability.PercolationLocality
