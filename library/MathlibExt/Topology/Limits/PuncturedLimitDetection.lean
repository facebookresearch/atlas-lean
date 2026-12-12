/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.UrysohnsLemma

/-!
# When a restriction determines a punctured limit

For arbitrary functions, all nearby points of the larger domain except the center must be
in the smaller domain. In a metric space, for functions continuous away from the center one
may replace the smaller domain by its closure. When this weaker condition fails, a bounded
function continuous off the center can separate a whole sequence of missed points from the
smaller domain.
-/

public section

open Set Filter Topology

namespace Metric

/-- **A bounded continuous witness for failure of local density off a point.**
In a metric space let $c$ belong to the closure of $(S\setminus\{c\})\setminus\overline A$.
There is a function into $[0,1]$, continuous away from $c$ and zero on $A$, and a sequence
in $(S\setminus\{c\})\setminus\overline A$ tending to $c$ along which it is identically one.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.1, Exercise 3.1.7, p. 120,
https://www.jirka.org/ra/, asks for a restriction counterexample on two specific real intervals.
The metric-space construction and the continuity away from the center are derived here. -/
theorem exists_unit_witness_of_not_locally_dense {X : Type*} [MetricSpace X] {S A : Set X} {c : X}
    (hc : c ∈ closure ((S \ {c}) \ closure A)) : ∃ (f : X → ℝ) (u : ℕ → X),
      (∀ x, f x ∈ Icc 0 1) ∧ ContinuousOn f {c}ᶜ ∧ EqOn f 0 A ∧ Tendsto u atTop (𝓝 c) ∧
      ∀ n, u n ∈ (S \ {c}) \ closure A ∧ f (u n) = 1 := by
  classical
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  let P := ({c}ᶜ : Set X)
  let B : Set P := Subtype.val ⁻¹' closure A
  let K : Set P := Subtype.val ⁻¹' insert c (range u)
  have hB : IsClosed B := isClosed_closure.preimage continuous_subtype_val
  have hK : IsClosed K := hlim.isCompact_insert_range.isClosed.preimage continuous_subtype_val
  have hd : Disjoint B K := Set.disjoint_left.mpr fun x hx hk ↦ by
    rcases (mem_insert_iff.mp hk) with he | ⟨n, he⟩
    · exact x.2 he
    · exact (hu n).2 (he ▸ hx)
  obtain ⟨g, h₀, h₁, hg⟩ := exists_continuous_zero_one_of_isClosed hB hK hd
  let f (x : X) : ℝ := if hx : x ∈ P then g ⟨x, hx⟩ else 0
  refine ⟨f, u, ?_, ?_, ?_, hlim, ?_⟩
  · intro x
    by_cases hx : x ∈ P
    · simpa only [f, dite_eq_left hx] using hg ⟨x, hx⟩
    · simp [f, hx]
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact g.continuous.congr (fun x ↦ by change g x = f (x : X); simp [f, x.property])
  · intro x hx
    by_cases hp : x ∈ P
    · simpa only [f, dite_eq_left hp, Pi.zero_apply] using h₀ (x := ⟨x, hp⟩) (subset_closure hx)
    · simp [f, hp]
  · intro n
    have hp : u n ∈ P := (hu n).1.2
    refine ⟨hu n, ?_⟩
    simpa only [f, dite_eq_left hp, Pi.one_apply] using
      h₁ (x := ⟨u n, hp⟩) (mem_insert_of_mem c (mem_range_self n))

/-- **Local density is the exact test for detecting punctured limits of continuous functions.**
Let $A\subseteq S$ in a metric space and fix a center $c$. For all real-valued functions
continuous on $S\setminus\{c\}$, every limit along $A\setminus\{c\}$ at $c$ is also a limit
along $S\setminus\{c\}$ if and only if some ball about $c$ contains no point of
$S\setminus\{c\}$ outside $\overline A$. Limits here are punctured filter limits, so there
is no accumulation-point assumption.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.1, Proposition 3.1.15, p. 119, and Exercise
3.1.7, p. 120, https://www.jirka.org/ra/, discuss agreement of punctured domains and a failure
of restriction. The local-density equivalence for continuous functions is derived here. -/
theorem continuous_punctured_limits_detected_iff {X : Type*} [MetricSpace X] {A S : Set X}
    (hAS : A ⊆ S) (c : X) :
    (∀ (f : X → ℝ) (L : ℝ), ContinuousOn f (S \ {c}) → Tendsto f (𝓝[A \ {c}] c) (𝓝 L) →
      Tendsto f (𝓝[S \ {c}] c) (𝓝 L)) ↔ closure A ∈ 𝓝[S \ {c}] c := by
  constructor
  · intro h
    by_contra hn
    have hcl : c ∈ closure ((S \ {c}) \ closure A) := by
      apply mem_closure_iff_nhds.mpr
      intro V hV
      by_contra! he
      apply hn
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V, hV, ?_⟩
      rintro x ⟨hx, hs⟩
      by_contra ha
      exact (Set.eq_empty_iff_forall_notMem.mp he x) ⟨hx, hs, ha⟩
    obtain ⟨f, u, _, hf, hz, hu, hw⟩ := exists_unit_witness_of_not_locally_dense hcl
    have hA : Tendsto f (𝓝[A \ {c}] c) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (a := c) (s := A \ {c})] with x hx
      exact (hz hx.1).symm
    have hS := h f 0 (hf.mono (fun _ hx ↦ hx.2)) hA
    have hU : Tendsto u atTop (𝓝[S \ {c}] c) := tendsto_nhdsWithin_iff.mpr
      ⟨hu, Eventually.of_forall fun n ↦ (hw n).1.1⟩
    have h₁ : Tendsto (f ∘ u) atTop (𝓝 1) := tendsto_const_nhds.congr fun n ↦ (hw n).2.symm
    exact zero_ne_one (tendsto_nhds_unique (hS.comp hU) h₁)
  · intro hd f L hf ha
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp ha (ε / 2) (half_pos hε)
    let V := ball c δ \ {c}
    have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
    filter_upwards [hd, (nhdsWithin_le_nhds (s := S \ {c})) (ball_mem_nhds c hδ),
      self_mem_nhdsWithin (s := S \ {c})] with x hcl hx hS
    have hxcl : x ∈ closure (V ∩ A) := hV.inter_closure ⟨⟨hx, hS.2⟩, hcl⟩
    have hcont := (hf x hS).mono (show V ∩ A ⊆ S \ {c} from fun _ h ↦ ⟨hAS h.2, h.1.2⟩)
    have him : f '' (V ∩ A) ⊆ closedBall L (ε / 2) := by
      rintro _ ⟨y, ⟨hy, hA⟩, rfl⟩
      exact (hbound ⟨hA, hy.2⟩ hy.1).le
    exact lt_of_le_of_lt (closure_minimal him isClosed_closedBall (hcont.mem_closure_image hxcl))
      (half_lt_self hε)

/-- **Detecting all real punctured limits requires local inclusion, not just density.**
For subsets $A\subseteq S$ of a topological space, the punctured limits at $c$ along $A$ and
along $S$ agree for every real-valued function and every proposed limit precisely when all
sufficiently close points of $S$ other than $c$ belong to $A$. This statement uses filter
limits, including the vacuous limit on an empty punctured neighborhood.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.1, Proposition 3.1.15, p. 119, gives the
sufficiency in the real cluster-point setting. Exercise 3.1.7, p. 120, asks for an example
where restriction loses information about a limit; see https://www.jirka.org/ra/.
The topological equivalence is derived here. -/
theorem all_punctured_limits_detected_iff {X : Type*} [TopologicalSpace X] {A S : Set X}
    (hAS : A ⊆ S) (c : X) :
    (∀ (f : X → ℝ) (L : ℝ), Tendsto f (𝓝[A \ {c}] c) (𝓝 L) ↔ Tendsto f (𝓝[S \ {c}] c) (𝓝 L)) ↔
      A ∈ 𝓝[S \ {c}] c := by
  classical
  constructor
  · intro h
    let f (x : X) : ℝ := if x ∈ A then 0 else 1
    have ha : Tendsto f (𝓝[A \ {c}] c) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (a := c) (s := A \ {c})] with x hx
      simp [f, hx.1]
    have hS := (h f 0).mp ha
    filter_upwards [hS.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx
    by_contra hn
    simp [f, hn] at hx
  · intro h f L
    refine ⟨fun ha ↦ ha.mono_left ?_, fun hs ↦ hs.mono_left (nhdsWithin_mono _ ?_)⟩
    · apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      filter_upwards [h, self_mem_nhdsWithin (s := S \ {c})] with x hx hs
      exact ⟨hx, hs.2⟩
    · exact fun _ hx ↦ ⟨hAS hx.1, hx.2⟩

end Metric
