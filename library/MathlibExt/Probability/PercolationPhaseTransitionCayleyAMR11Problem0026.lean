/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import MathlibExt.Probability.ProductBondPercolation
import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026.Grid
import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026.Switching
import MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026.Transfer
import Mathlib

/-!
# Phase transition on Cayley graphs

A sequence of small word balls leads to a copy of the square grid, with each grid edge replaced
by a path of bounded length. Otherwise, a finite-volume comparison supplies uniform lower bounds
for the probabilities of exiting finite sets.

Source: M. Abért, Some questions (2010), Question 26 (Lyons) (not read; unverified),
https://www.renyi.hu/~abert/questions.pdf. UnsolvedMath record UM-01200026 (`AMR-011-0026`),
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open MeasureTheory Filter SimpleGraph
open MathlibExt.Probability.ProductBondPercolation
open MathlibExt.Probability.CayleyPhaseTransition

namespace MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026Wanted

private theorem measurableEscape {V : Type} [Countable V] (G : SimpleGraph V) (o : V)
    (S : Finset V) : MeasurableSet {ω | ∃ y ∉ S, y ∈ gcluster G ω o} := by
  classical
  let U (F : Finset (Sym2 V)) := {ω : Sym2 V → Bool | ∀ e ∈ F, ω e = true}
  have hU (F) : MeasurableSet (U F) := by
    simp only [U, Set.ofPred_forall]
    exact F.measurableSet_biInter fun e _ =>
      (measurable_pi_apply (X := fun _ : Sym2 V => Bool) e) (measurableSet_singleton true)
  let E := {ω | ∃ y ∉ S, y ∈ gcluster G ω o}
  have hE : E = ⋃ F : Finset (Sym2 V), ⋃ (_ : U F ⊆ E), U F := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun F => Set.iUnion_subset fun h => h)
    rintro ω ⟨y, hy, ⟨w⟩⟩
    have he (e) (he : e ∈ w.edges) : ω e = true := by
      obtain ⟨a, b⟩ := e
      exact ((fromEdgeSet_adj _).mp (w.adj_of_mem_edges he).1).1
    refine Set.mem_iUnion₂.mpr ⟨w.edges.toFinset, ?_, fun e h => he e (List.mem_toFinset.mp h)⟩
    intro ω' hω'
    refine ⟨y, hy, ⟨w.transfer _ ?_⟩⟩
    rintro ⟨a, b⟩ hab
    have h := (w.adj_of_mem_edges hab).2
    exact ⟨(fromEdgeSet_adj _).mpr ⟨hω' _ (List.mem_toFinset.mpr hab), h.ne⟩, h⟩
  change MeasurableSet E
  rw [hE]
  exact MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => hU F

private theorem escapeToInfinity {V : Type} [Countable V] (G : SimpleGraph V) (o : V)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hlt : p < 1)
    (h : ∀ S : Finset V, o ∈ S →
      1 / 2 ≤ (gbernoulliLaw p h0 h1).real {ω | ∃ x ∉ S, x ∈ gcluster G ω o}) :
    criticalProb G < 1 := by
  classical
  let μ := gbernoulliLaw (V := V) p h0 h1
  have : IsProbabilityMeasure μ := by unfold μ gbernoulliLaw; infer_instance
  let U := fun S : Finset V => {ω | ∃ y ∉ S, y ∈ gcluster G ω o}
  have hm : Antitone U := fun _ _ hab _ ⟨y, hy, hc⟩ => ⟨y, fun h' => hy (hab h'), hc⟩
  have hm' : 0 < μ (⋂ S, U S) := by
    rw [hm.measure_iInter (fun S => (measurableEscape G o S).nullMeasurableSet)
      ⟨∅, measure_ne_top _ _⟩]
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < 1 / 2 by norm_num))
      (le_iInf fun S => ?_)
    apply le_trans _ (measure_mono (hm (Finset.subset_insert o S)))
    exact ENNReal.ofReal_le_of_le_toReal (h _ (Finset.mem_insert_self o S))
  have hpos : 0 < μ {ω | ∃ x, (gcluster G ω x).Infinite} := by
    refine hm'.trans_le (measure_mono fun ω hω => ⟨o, fun hf => ?_⟩)
    obtain ⟨y, hy, hc⟩ := Set.mem_iInter.mp hω hf.toFinset
    exact hy (hf.mem_toFinset.mpr hc)
  unfold criticalProb
  refine lt_of_le_of_lt (csInf_le ?_ (Set.mem_insert_of_mem 1 ⟨h0, h1, hpos⟩)) hlt
  refine ⟨0, ?_⟩
  rintro x (rfl | ⟨hx, -⟩)
  · exact zero_le_one
  · exact hx

/-- Lyons's question (Abért's Question 26), answered: for every infinite Cayley graph
`SimpleGraph.mulCayley S` of a finitely generated group that is not virtually cyclic
(`Group.IsVirtuallyCyclic`), Bernoulli bond percolation has an infinite cluster with positive
probability for some `p < 1`, i.e. `p_c < 1`. -/
@[expose] public def percolationPhaseTransitionCayley : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] (S : Finset Γ), Subgroup.closure (S : Set Γ) = ⊤ →
    Infinite Γ → ¬ Group.IsVirtuallyCyclic Γ →
      MathlibExt.Probability.ProductBondPercolation.criticalProb
        (SimpleGraph.mulCayley (S : Set Γ)) < 1

/--
Resolved true: Duminil-Copin, Goswami, Raoufi, Severo and Yadin proved `p_c(G) < 1` for every
quasi-transitive graph of super-linear growth, in particular for every Cayley graph of a finitely
generated group that is not virtually cyclic (by the source's remark after Question 26, not
virtually cyclic means not of linear growth). Source: M. Abért, Some questions (2010), Question 26
(Lyons), https://www.renyi.hu/~abert/questions.pdf; resolution: H. Duminil-Copin, S. Goswami, A.
Raoufi, F. Severo and A. Yadin, Existence of phase transition for percolation using the Gaussian
free field, Duke Math. J. 169 (2020), 3539-3563, arXiv:1806.07733, Theorem 1.3
(super-linear growth: limsup
|B_r(x)| / r = ∞); the abstract states it for infinite quasi-transitive graphs,
answering a conjecture of Benjamini and Schramm, https://arxiv.org/abs/1806.07733.
-/
public theorem percolationPhaseTransitionCayley_holds : percolationPhaseTransitionCayley := by
  intro Γ _ _ S hS hΓ hn
  let P := Group.Generators.ofSet hS
  have hr : Set.range P.val = (S : Set Γ) := Subtype.range_coe
  rw [← hr]
  by_cases h : ∀ᶠ n in atTop, (n + 1) ^ 12 ≤ P.growth n
  · obtain ⟨p, h0, h1, hp, he⟩ := uniformEscape P h
    exact escapeToInfinity _ 1 h0 h1 hp he
  rw [not_eventually] at h
  obtain ⟨φ, hi⟩ := squareOfSlowGrowth P hn (h.mono fun _ h' => not_le.mp h')
  exact thresholdOfSquare P φ hi

end MathlibExt.Probability.PercolationPhaseTransitionCayleyAMR11Problem0026Wanted
