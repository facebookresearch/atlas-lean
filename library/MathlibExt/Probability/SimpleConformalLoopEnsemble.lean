/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Sets.VietorisTopology
public import MathlibExt.Topology.Inside

/-!
# Simple conformal loop ensembles

A law is a measure on collections of compact traces, not on enumerations of curves.
To specify conditional independence, mark distinct components of the remaining domain
by finitely many points and test the product formula against every outside event.
-/

@[expose] public section

namespace MathlibExt.Probability.SimpleCLE

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- An unlabelled collection of compact plane sets. The loop conditions are imposed by `good`. -/
structure Config where
  traces : Set (Set ℂ)
  compact : ∀ s ∈ traces, IsCompact s

/-- The counting σ-algebra: for each Borel set of compact subsets of the plane, in the
Vietoris topology, and each natural `n`, test whether it contains at least `n` traces. -/
instance instMeasurableSpaceConfig : MeasurableSpace Config :=
  MeasurableSpace.generateFrom
    {A | ∃ (E : Set (TopologicalSpace.Compacts ℂ)) (n : ℕ), @MeasurableSet _ (borel _) E ∧
      A = {C | (n : ℕ∞) ≤ {k ∈ E | (k : Set ℂ) ∈ C.traces}.encard}}

/-- A nonempty, open, simply connected proper subset of the complex plane. -/
def domain (D : Set ℂ) : Prop := D ≠ univ ∧ D.Nonempty ∧ IsOpen D ∧ IsSimplyConnected D

/-- A countable collection of disjoint Jordan curves contained in `D`, avoiding its frontier.
No curve meets the inside of another. A Jordan curve is the image of a continuous injection
of the unit circle, and `Set.inside` uses the bounded components of the complement. -/
def good (D : Set ℂ) (C : Config) : Prop :=
  C.traces.Countable ∧ (∀ s ∈ C.traces, s ⊆ D ∧ Disjoint s (frontier D) ∧
    ∃ f : Metric.sphere (0 : ℂ) 1 → ℂ, Continuous f ∧ Function.Injective f ∧ range f = s) ∧
    C.traces.Pairwise (fun s t => Disjoint s t ∧ Disjoint s.inside t)

/-- Send each trace through `f`, retaining the compact images. For `f` continuous on the
domain of a good configuration every image is retained. -/
def push (f : ℂ → ℂ) (C : Config) : Config :=
  ⟨{s ∈ (fun t => f '' t) '' C.traces | IsCompact s}, fun _ hs => hs.2⟩

/-- The traces not contained in `U`, including traces that cross its boundary. -/
def outside (U : Set ℂ) (C : Config) : Config :=
  ⟨{s ∈ C.traces | ¬ s ⊆ U}, fun s hs => C.compact s hs.1⟩

/-- The traces wholly contained in `U`. -/
def within (U : Set ℂ) (C : Config) : Config :=
  ⟨{s ∈ C.traces | s ⊆ U}, fun s hs => C.compact s hs.1⟩

/-- Remove from `U` the closures of the insides of all traces in the revealed collection `o`. -/
def remainder (U : Set ℂ) (o : Config) : Set ℂ := U \ ⋃ s ∈ o.traces, closure s.inside

/-- The connected component of the remainder containing `x`, empty if `x` is outside it. -/
def reg (U : Set ℂ) (o : Config) (x : ℂ) : Set ℂ := connectedComponentIn (remainder U o) x

/-- All marked points lie in the remainder and mark distinct connected components. -/
def active {n : ℕ} (U : Set ℂ) (z : Fin n → ℂ) (o : Config) : Prop :=
  (∀ i, z i ∈ remainder U o) ∧ Function.Injective (fun i => reg U o (z i))

open Classical in
/-- The restriction identity for `U` in `D`, with arbitrary measures `P`. Revealing the outside
traces is almost everywhere measurable under `P D`. Almost everywhere the remainder is open and
each component is a proper simply connected domain. For every finite tuple of marks and measurable
component events, the joint event on active tuples is null-measurable. Its intersection with any
measurable outside event has measure given by integrating the product of the component event
measures over that outside event. The integrand is zero on inactive tuples and almost everywhere
measurable under the outside measure. Only `simpleCLE` requires probability measures on domains. -/
def restriction (P : Set ℂ → Measure Config) (D U : Set ℂ) : Prop :=
  let out := outside U
  AEMeasurable out (P D) ∧
  (∀ᵐ C ∂P D, IsOpen (remainder U (out C)) ∧
    ∀ x ∈ remainder U (out C), domain (reg U (out C) x)) ∧
  ∀ (n : ℕ) (z : Fin n → ℂ) (A : Fin n → Set Config), (∀ i, MeasurableSet (A i)) →
    let K := fun o : Config => if active U z o then ∏ i, P (reg U o (z i)) (A i) else 0
    let E := {C : Config | active U z (out C) ∧ ∀ i, within (reg U (out C) (z i)) C ∈ A i}
    AEMeasurable K ((P D).map out) ∧ NullMeasurableSet E (P D) ∧
    ∀ B : Set Config, MeasurableSet B → P D (out ⁻¹' B ∩ E) = ∫⁻ o in B, K o ∂(P D).map out

/-- A simple conformal loop ensemble assigns to each proper simply connected planar domain
`D` a probability law, almost surely on `good` configurations, with positive probability of
at least one loop. Every holomorphic bijection onto another such domain induces an almost
everywhere measurable map on configurations carrying the first law to the second. In bounded
`D`, for each positive threshold almost surely only finitely many loops exceed it in diameter.
For every proper simply connected subdomain, conditional on the outside loops, the ensembles
in the remaining components have independent component laws as specified by `restriction`. -/
def simpleCLE (P : Set ℂ → Measure Config) : Prop :=
  ∀ D, domain D → IsProbabilityMeasure (P D) ∧ (∀ᵐ C ∂P D, good D C) ∧
    0 < P D {C | C.traces.Nonempty} ∧
    (∀ D', domain D' → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → BijOn f D D' →
      AEMeasurable (push f) (P D) ∧ (P D).map (push f) = P D') ∧
    (Bornology.IsBounded D → ∀ ε : ℝ, 0 < ε →
      ∀ᵐ C ∂P D, {s ∈ C.traces | ε < Metric.diam s}.Finite) ∧
    ∀ U, domain U → U ⊂ D → restriction P D U

/-- On good configurations a map continuous on `D` sends every trace to a compact image. -/
theorem push_traces {D : Set ℂ} {C : Config} (h : good D C) {f : ℂ → ℂ}
    (hc : ContinuousOn f D) : (push f C).traces = (fun t => f '' t) '' C.traces := by
  refine Set.Subset.antisymm (fun _ hs => hs.1) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨⟨t, ht, rfl⟩, (C.compact t ht).image_of_continuousOn (hc.mono (h.2.1 t ht).1)⟩

/-- Having a nonempty collection of traces is a measurable event. -/
theorem measurableSet_nonempty : MeasurableSet {C : Config | C.traces.Nonempty} := by
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨univ, 1, MeasurableSet.univ, ?_⟩
  ext C
  simp only [mem_ofPred_eq, Nat.cast_one, one_le_encard_iff_nonempty]
  exact ⟨fun ⟨s, hs⟩ => ⟨⟨s, C.compact s hs⟩, mem_univ _, hs⟩,
    fun ⟨s, _, hs⟩ => ⟨s, hs⟩⟩

end

end MathlibExt.Probability.SimpleCLE
