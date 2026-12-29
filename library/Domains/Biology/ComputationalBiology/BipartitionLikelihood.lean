/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.ForwardBackward
public import Domains.Biology.ComputationalBiology.DiploidPathGraph
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Weighted read-bipartition states and genotype likelihoods

The diploid path graph records compatible partitions of the rows of a finite alignment matrix.
A visible state adds an ordered pair of symbols to a column's active-row partition. Start, end,
and the intervening partition states are silent. The model uses transition and observation
weights; the transition weights out of a state need not sum to one.

## Reference

* J. Ebler, M. Haukness, T. Pesout, T. Marschall, and B. Paten,
  *Haplotype-aware diplotyping from noisy long reads*, Genome Biology 20 (2019) 116,
  Methods, “Overview of the genotype inference problem,” “A hidden Markov model for genotype
  and diplotype inference,” and “Computing genotype likelihoods,” Eq. (1).
  DOI: 10.1186/s13059-019-1709-0.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Domains.Biology.ComputationalBiology.BipartitionLikelihood

open Domains.Biology.ComputationalBiology.ReadAlignmentMatrix
open Domains.Biology.ComputationalBiology.DiploidPathGraph
open Cslib.MachineLearning.Sequence.HiddenMarkov

/-- A layered vertex of the diploid path graph of Ebler et al. (2019, Methods): a layer number
and an ordered bipartition of the rows present at that layer. -/
abbrev PartitionVertex (m : ℕ) := ℕ × Finset (Fin m) × Finset (Fin m)

/-- A decorated graph vertex for the model of Ebler et al. (2019, Methods). `none` denotes a
silent state; `some` stores the column and its ordered pair of symbols. -/
abbrev State (m n : ℕ) (A : Fin n → Type*) :=
  PartitionVertex m × Option (Σ j : Fin n, A j × A j)

/-- Real-valued input weights in the model of Ebler et al. (2019, Methods). This structure
alone does not impose nonnegativity or stochastic normalization. -/
structure Weights (m n : ℕ) (A : Fin n → Type*) where
  /-- Ancestral symbol weight at a column (Ebler et al., 2019, Methods). -/
  ancestral : (j : Fin n) → A j → ℝ
  /-- Hidden symbol weight given an ancestral symbol (Ebler et al., 2019, Methods). -/
  conditional : (j : Fin n) → A j → A j → ℝ
  /-- Observation weight indexed by column, row, hidden and observed symbols (Ebler et al.,
  2019, Methods). -/
  observation : (j : Fin n) → Fin m → A j → A j → ℝ

variable {m n : ℕ} {A : Fin n → Type*} (M : AlignmentMatrix m n A) (W : Weights m n A)

/-- A valid state for Ebler et al.'s model (2019, Methods) lies over a vertex of the diploid path
 graph, with no symbol pair in an even layer or a pair at column `j` in layer `2 * j + 1`. -/
def ValidState (s : State m n A) : Prop :=
  s.1 ∈ (diploidPathGraph M).1 ∧
    match s.2 with
    | none => s.1.1 % 2 = 0
    | some ⟨j, _⟩ => s.1.1 = 2 * j.val + 1

/-- Product of the observation weights for one part of a column partition in Ebler et al.
(2019, Methods). A gap has no observation and contributes the multiplicative identity. -/
def partObservationWeight (j : Fin n) (rows : Finset (Fin m)) (a : A j) : ℝ :=
  ∏ i ∈ rows, match M.entry i j with
    | none => 1
    | some x => W.observation j i a x

/-- Weight of symbol `a` in one part, conditional on ancestor `z` and observations in that part
(Ebler et al., 2019, Methods, genotype inference overview). The denominator sums over all
symbols at the column. A probability interpretation uses nonnegative input weights and a
positive denominator. -/
def conditionalPartWeight [∀ j, Fintype (A j)] (j : Fin n) (rows : Finset (Fin m))
    (z a : A j) : ℝ :=
  W.conditional j z a * partObservationWeight M W j rows a /
    (∑ y : A j, W.conditional j z y * partObservationWeight M W j rows y)

/-- Weight of the ordered pair of symbol sequences at a fixed bipartition, as in the genotype
inference overview of Ebler et al. (2019, Methods). A row's label is `false` in the first part
and `true` in the second. The product over columns mixes each pair of conditional part weights
using the ancestral weights. -/
def conditionalPairWeight [∀ j, Fintype (A j)] (rows : Fin m → Bool)
    (left right : (j : Fin n) → A j) : ℝ :=
  ∏ j : Fin n, ∑ z : A j,
    conditionalPartWeight M W j (Finset.univ.filter fun i => rows i = false) z (left j) *
      conditionalPartWeight M W j (Finset.univ.filter fun i => rows i = true) z (right j) *
        W.ancestral j z

/-- Prior weight of an ordered symbol pair at a column, summed over its shared ancestor
(Ebler et al., 2019, Methods, HMM construction). -/
def pairPrior [∀ j, Fintype (A j)] (j : Fin n) (a b : A j) : ℝ :=
  ∑ z : A j, W.conditional j z a * W.conditional j z b * W.ancestral j z

open Classical in
/-- The transition weight of Ebler et al. (2019, Methods, HMM construction). It is zero
unless both states are valid and the underlying vertices form an edge of the diploid path
 graph. An edge into a visible state carries its pair prior; an edge into a silent state has
weight one. Rows need not sum to one. -/
def transitionWeight [∀ j, Fintype (A j)] (s t : State m n A) : ℝ :=
  if ValidState M s ∧ ValidState M t ∧ (s.1, t.1) ∈ (diploidPathGraph M).2 then
    match t.2 with
    | none => 1
    | some ⟨j, (a, b)⟩ => pairPrior W j a b
  else 0

open Classical in
/-- The observation weight of Ebler et al. (2019, Methods, HMM construction). It is the
product of the two parts' observation weights at a visible state, one at a silent state,
and zero for an invalid state. -/
def emissionWeight (s : State m n A) : ℝ :=
  if ValidState M s then
    match s.2 with
    | none => 1
    | some ⟨j, (a, b)⟩ =>
      partObservationWeight M W j s.1.2.1 a * partObservationWeight M W j s.1.2.2 b
  else 0

/-- Graph vertices for the active-row bipartitions at column `j` in Ebler et al.'s layered
 graph (2019, Methods). Columns start at zero. -/
def columnPartitions (j : Fin n) : Finset (PartitionVertex m) :=
  (diploidPathGraph M).1.filter fun v => v.1 = 2 * j.val + 1

open Classical in
/-- The visible states at a column (Ebler et al., 2019, Methods, HMM construction): for every
active-row bipartition, enumerate each ordered pair from that column's alphabet. -/
def columnStates [∀ j, Fintype (A j)] (j : Fin n) : Finset (State m n A) :=
  (columnPartitions M j).biUnion fun v =>
    (Finset.univ : Finset (A j × A j)).image fun ab => (v, some ⟨j, ab⟩)

open Classical in
/-- The finite state set of Ebler et al. (2019, Methods, HMM construction): the visible states
from all columns and one silent state for each even-layer path-graph vertex. -/
def modelStates [∀ j, Fintype (A j)] : Finset (State m n A) :=
  ((diploidPathGraph M).1.filter (fun v => v.1 % 2 = 0) |>.image fun v => (v, none)) ∪
    (Finset.univ.biUnion (columnStates M))

/-- The states of Ebler et al.'s finite weighted model (2019, Methods), as a subtype of their
explicit enumeration. -/
abbrev ModelState [∀ j, Fintype (A j)] := ↥(modelStates M)

/-- The weighted model on the diploid path graph from Ebler et al. (2019, Methods, HMM
construction). Only the start layer has initial weight one. Unit is the observation type because
`emissionWeight` already evaluates the fixed observations in `M` at each state. -/
def weightedModel [∀ j, Fintype (A j)] : HMM (ModelState M) Unit ℝ where
  init s := if s.val.1.1 = 0 then 1 else 0
  trans s t := transitionWeight M W s.val t.val
  emit s _ := emissionWeight M W s.val

open Classical in
/-- The forward–backward numerator for Eq. (1) of Ebler et al. (2019, Methods). It uses the
model's own weights, at layer `2 * j + 1` with `2 * n - (2 * j + 1)` steps to the end. A state
outside the model has weight zero. -/
def columnPathWeight [∀ j, Fintype (A j)] (j : Fin n) (s : State m n A) : ℝ :=
  if hs : s ∈ modelStates M then
    let t := 2 * j.val + 1
    forward (weightedModel M W) (fun _ => ()) t ⟨s, hs⟩ *
      backward (weightedModel M W) (fun _ => ()) (2 * n - t) t ⟨s, hs⟩
  else 0

open Classical in
/-- Equation (1) of Ebler et al. (2019, Methods): normalize the model's forward–backward
weights within the visible states at the column, and give states outside it weight zero.
Nonnegative input weights and positive total column weight give a probability distribution
on those visible states. -/
def statePosterior [∀ j, Fintype (A j)] (j : Fin n) (s : State m n A) : ℝ :=
  if s ∈ columnStates M j then
    columnPathWeight M W j s / (∑ t ∈ columnStates M j, columnPathWeight M W j t)
  else 0

open Classical in
/-- Genotype weight in Ebler et al. (2019, Methods, after Eq. (1)): marginalize over the
active-row bipartitions and the ordered pairs representing `{a,b}`. A pair with equal
symbols is counted only once. -/
def genotypePosterior [∀ j, Fintype (A j)] (j : Fin n) (a b : A j) : ℝ :=
  ∑ v ∈ columnPartitions M j,
    ∑ ab ∈ (Finset.univ : Finset (A j × A j)).filter
        (fun ab => ab = (a, b) ∨ ab = (b, a)),
      statePosterior M W j (v, some ⟨j, ab⟩)

/-- Derived here from Eq. (1) of Ebler et al. (2019, Methods): the visible-state weights in a
column sum to one when their normalizing sum is nonzero. -/
theorem sum_statePosterior_eq_one [∀ j, Fintype (A j)] (j : Fin n)
    (h : (∑ t ∈ columnStates M j, columnPathWeight M W j t) ≠ 0) :
    (∑ s ∈ columnStates M j, statePosterior M W j s) = 1 := by
  classical
  calc
    _ = ∑ s ∈ columnStates M j,
        columnPathWeight M W j s / (∑ t ∈ columnStates M j, columnPathWeight M W j t) := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      simp only [statePosterior, ite_eq_left hs]
    _ = 1 := by rw [← Finset.sum_div, div_self h]

end Domains.Biology.ComputationalBiology.BipartitionLikelihood
