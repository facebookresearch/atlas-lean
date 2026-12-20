/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.AncestralSelectionGraph
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

@[expose] public section

namespace WantedExt.Biology.TypedAncestralSelectionGraphWanted

open Domains.Biology.PopulationGenetics.AncestralSelectionGraph
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

structure TypedASG where
  graph : ASGStream
  initial : ℕ → Fin 2
  types : ℕ → ℕ → Fin 2
  parent : ℕ → ℕ
  genealogy : ℕ → Finset ℕ

instance : MeasurableSpace TypedASG :=
  MeasurableSpace.comap
    (fun z => (z.graph, z.initial, z.types, z.parent, z.genealogy)) inferInstance

noncomputable def horizonEventCount (g : ASGStream) (t : ℝ≥0) : ℕ :=
  {k : ℕ | (g k).1 ≤ t}.ncard

def selectedParent (viability : Bool) (s : ASGState) (a : ℕ → Fin 2) : ℕ :=
  if viability then
    if a (s.nextFresh + 1) = 0 then s.nextFresh + 1 else s.nextFresh
  else
    if a s.nextFresh = 0 then s.nextFresh else s.nextFresh + 1

def branchParent (n : ℕ) (viability : Bool) (g : ASGStream) (k : ℕ)
    (a : ℕ → Fin 2) : ℕ :=
  let s := asgStateAfter n g k
  match (g k).2 with
  | .branch i => if i ∈ s.active then selectedParent viability s a else 0
  | _ => 0

def forwardTypes (n : ℕ) (viability : Bool) (g : ASGStream) (k : ℕ)
    (a : ℕ → Fin 2) : ℕ → Fin 2 :=
  let s := asgStateAfter n g k
  let b := match (g k).2 with
    | .branch i =>
        if i ∈ s.active then Function.update a i (a (selectedParent viability s a)) else a
    | .coalesce i j =>
        if i ∈ s.active ∧ j ∈ s.active ∧ i ≠ j then
          Function.update (Function.update a i (a s.nextFresh)) j (a s.nextFresh)
        else a
    | .mutation i j => if i ∈ s.active then Function.update a i j else a
    | .idle => a
  fun i => if i ∈ s.active then b i else 0

def ancestralStep (s : ASGState) (e : ASGChannel) (parent : ℕ)
    (a : Finset ℕ) : Finset ℕ :=
  match e with
  | .branch i =>
      if i ∈ s.active ∧ i ∈ a then insert parent (a.erase i) else a
  | .coalesce i j =>
      if i ∈ s.active ∧ j ∈ s.active ∧ i ≠ j then
        if i ∈ a ∨ j ∈ a then insert s.nextFresh ((a.erase i).erase j) else a
      else a
  | .mutation _ _ => a
  | .idle => a

def IsTypedASG (n : ℕ) (viability : Bool) (t : ℝ≥0) (z : TypedASG) : Prop :=
  let m := horizonEventCount z.graph t
  z.types m = (fun i =>
    if i ∈ (asgStateAfter n z.graph m).active then z.initial i else 0) ∧
  (∀ k, k < m → z.types k = forwardTypes n viability z.graph k (z.types (k + 1))) ∧
  (∀ k, k < m → z.parent k = branchParent n viability z.graph k (z.types (k + 1))) ∧
  z.genealogy 0 = Finset.range n ∧
  (∀ k, k < m → z.genealogy (k + 1) =
    ancestralStep (asgStateAfter n z.graph k) (z.graph k).2 (z.parent k) (z.genealogy k)) ∧
  (∀ k, m < k → z.types k = fun _ => 0) ∧
  (∀ k, m ≤ k → z.parent k = 0) ∧
  (∀ k, m < k → z.genealogy k = ∅)

/-- **Typed ancestral selection graph and the true genealogy of a sample.**
Given a probability law `G` of the ancestral selection graph of `n ≥ 1` sampled individuals,
with positive, strictly increasing backward event times and local finiteness, and a sampling
time `t > 0`, this is its joint law with initial types, forward types, actual branching parents,
and the true genealogy, for beneficial-type frequency `x ∈ [0, 1]` at population time zero.
An independent sequence indexed by persistent labels supplies the initial types, with weights
`x` and `1 - x`, independently of the entire graph. Only labels active after the events at
backward times at most `t` are used at population time zero. Forward propagation traverses this
finite prefix in reverse: mutation sets its destination type, and both coalescence descendants
inherit their common parent's type. With fecundity selection (`viability = false`), the incoming
branch is the parent if its type is zero, otherwise the continuing branch is; with viability
selection, the continuing branch is the parent if its type is zero, otherwise the incoming
branch is. The descendant inherits the chosen parent's type. Incoming and continuing labels
are respectively `nextFresh` and `nextFresh + 1`, as in `asgUpdate`.
The genealogy starts with all sample labels and follows only the chosen parent at each branching
and the common parent at coalescence; it therefore records precisely the line segments ancestral
to some sampled individual. Mutation marks remain on these segments and do not change topology.
Idle and stale events do nothing. Types outside active labels and outside the finite prefix,
and parent entries outside branching events, are zero; genealogy entries beyond the prefix are
empty. These are conventions for unused entries, not additional biological assumptions.
The given graph law is an input, with no assumption of an unproved wanted statement.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3 and Figures 3–4
(arXiv:1710.08209v1, pp. 7–9); R. Durrett, "Probability Models for DNA Sequence Evolution",
2nd ed., Springer (2008), https://doi.org/10.1007/978-0-387-78168-6, §6.1.4 and Figure 6.2. -/
public def_wanted typedAncestralSelectionGraph (n : ℕ) (hn : 1 ≤ n)
    (viability : Bool) (t : ℝ≥0) (ht : 0 < t) (x : ℝ≥0) (hx : x ≤ 1)
    (G : Measure ASGStream) (hG : IsProbabilityMeasure G)
    (hregular : ∀ᵐ g ∂G, 0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
      ∀ u : ℝ≥0, {k : ℕ | (g k).1 ≤ u}.Finite) :
    {L : Measure TypedASG //
      IsProbabilityMeasure L ∧
      Measure.map TypedASG.graph L = G ∧
      iIndepFun (fun i : ℕ => fun z : TypedASG => z.initial i) L ∧
      IndepFun TypedASG.initial TypedASG.graph L ∧
      (∀ i : ℕ, L {z | z.initial i = 0} = (x : ℝ≥0∞) ∧
        L {z | z.initial i = 1} = ((1 - x : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ᵐ z ∂L, IsTypedASG n viability t z)}

end WantedExt.Biology.TypedAncestralSelectionGraphWanted
