/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Decidability.RAMMachines
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Computability.BinaryNatEncoding
public import WantedExt.Biology.RFOptimalRefinementWanted
public import WantedExt.Biology.ShortQuartetSCMWanted
public import WantedExt.Biology.SupportTreeRankingWanted

/-!
# Disjoint tree merging with a guide tree

We state NP-hardness of the false-negative threshold problem, optimality and a quadratic
instruction bound for Guide Tree Merger (GTM) without blending, and consistency of the
pipeline that uses the starting tree as its guide. A run records the two collapses and
the recursive choices of bridges and attachment edges, independently of the objective.

Trees have degree-one leaves. Constraint trees are binary; guides and competing supertrees
may have unresolved vertices. Split families contain both sides, including pendant sides.

## References

* [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves species
  tree estimation* (Definitions 1–3 and Theorems 1–3)][smirnovWarnow2020gtm].
-/

@[expose] public section

namespace WantedExt.Biology.GuideTreeMerger

open Finset Filter Topology MeasureTheory
open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore (Separates)
open Cslib.Complexity (DecisionProblem NPHard)
open Cslib.Decidability (RAMInstr ramInit ramExecN)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open WantedExt.Biology.RFOptimalRefinementWanted (PhyloTree edgeSides)
open WantedExt.Biology.ShortQuartetSCMWanted (completeSides restrictSplits sourceTopology)
open WantedExt.Biology.SupportTreeRankingWanted (incidenceVector)

variable {X : Type} [finX : Fintype X] [eqX : DecidableEq X]

/-- The blocks partition all taxa. On each block `S`, `t S` gives the sides of an unrooted
binary tree labelled by exactly `S`. Values off the partition are immaterial. Each block
has at least two taxa since leaves have degree one.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Definitions 2–3)][smirnovWarnow2020gtm]. -/
def BinaryConstraints (P : Finpartition (univ : Finset X))
    (t : Finset X → Finset (Finset X)) : Prop :=
  ∀ S ∈ P.parts, ∃ T : UnrootedBinaryTree S, (sourceTopology S T).sides = t S

/-- A supertree on the full taxon set induces each constraint exactly, with degree-two
vertices suppressed by identifying repeated restrictions of edge splits.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Definition 1)][smirnovWarnow2020gtm]. -/
def IsSupertree (P : Finpartition (univ : Finset X)) (t : Finset X → Finset (Finset X))
    (T : PhyloTree X) : Prop :=
  ∀ S ∈ P.parts, restrictSplits S (edgeSides T) = t S

/-- The blocks are the nonempty leaf sets of the components after cutting edges of `T`.
For a compatibility supertree this expresses an unblended merge: the connected pieces
carrying distinct constraint trees are disjoint, with subdivisions allowed.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Definition 3 and The GTM method, convexity)][smirnovWarnow2020gtm]. -/
def CutPartition (P : Finpartition (univ : Finset X)) (T : PhyloTree X) : Prop :=
  ∃ E ⊆ T.G.edgeSet, ∀ x y : X,
    (T.G.deleteEdges E).Reachable (T.label x) (T.label y) ↔ ∃ S ∈ P.parts, x ∈ S ∧ y ∈ S

/-- False-negative distance to `G`: count each missing guide bipartition once, not once
per orientation.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (paragraph after Definition 1)][smirnovWarnow2020gtm]. -/
noncomputable def fnDistance (T G : PhyloTree X) : ℕ :=
  (edgeSides G \ edgeSides T).card / 2

/-! ## Input representation and unrestricted merging -/

/-- A side count followed by one length-`n` incidence row per side, in arbitrary order,
without repetitions. Columns are in taxon order. -/
def SideRows {n : ℕ} (F : Finset (Finset (Fin n))) (w : List ℕ) : Prop :=
  ∃ rows : List (Finset (Fin n)), rows.Nodup ∧ rows.toFinset = F ∧
    w = rows.length :: rows.flatMap (incidenceVector (List.finRange n))

/-- Encode the number of taxa and number of blocks, then each block's taxon row and
constraint tree, and finally the guide. No bridge, collapse or attachment data are supplied. -/
def InputRows {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (t : Finset (Fin n) → Finset (Finset (Fin n))) (G : PhyloTree (Fin n)) (w : List ℕ) : Prop :=
  ∃ (blocks : List (Finset (Fin n))) (rows : Finset (Fin n) → List ℕ) (guide : List ℕ),
    blocks.Nodup ∧ blocks.toFinset = P.parts ∧ (∀ S ∈ P.parts, SideRows (t S) (rows S)) ∧
    SideRows (edgeSides G) guide ∧
    w = n :: blocks.length ::
      (blocks.flatMap (fun S => incidenceVector (List.finRange n) S ++ rows S) ++ guide)

open Classical in
/-- DTM-GT-FN with a bound: accept exactly the bit encodings of an input and a natural
threshold for which some compatibility supertree misses at most that many guide splits.
Malformed words are rejected. There is no cut condition on the supertree.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Definition 2)][smirnovWarnow2020gtm]. -/
noncomputable def dtmGtFn : DecisionProblem := fun bits =>
  decide (∃ (w : List ℕ) (k n : ℕ) (P : Finpartition (univ : Finset (Fin n)))
    (t : Finset (Fin n) → Finset (Finset (Fin n))) (G T : PhyloTree (Fin n)),
    bits = bitEncode (w, k) ∧ InputRows P t G w ∧ BinaryConstraints P t ∧
    IsSupertree P t T ∧ fnDistance T G ≤ k)

/-- The unrestricted disjoint tree merging problem with a guide tree is NP-hard, in its
threshold formulation under polynomial-time many-one reductions. The incidence encoding
and reduction convention specify the decision version here.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Definition 2 and Theorem 1)][smirnovWarnow2020gtm]. -/
theorem_wanted dtmGtFn_npHard : NPHard dtmGtFn

/-! ## GTM in split coordinates -/

/-- First remove guide splits whose nonempty two-sided restriction to some block is absent
from its constraint tree. Then discard splits cutting more than one block. A split cutting
no block survives both tests.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (The GTM method, steps 1–2)][smirnovWarnow2020gtm]. -/
noncomputable def collapse (P : Finpartition (univ : Finset X))
    (t : Finset X → Finset (Finset X)) (G : PhyloTree X) : Finset (Finset X) := by
  classical
  let F := (edgeSides G).filter fun A =>
    ∀ S ∈ P.parts, Separates univ S A → A ∩ S ∈ t S
  exact F.filter fun A => (P.parts.filter fun S => Separates univ S A).card ≤ 1

/-- Viewed from a cut with side `A`, the branches incident on that side are the maximal
proper subsides of `A` in the current tree. Each is oriented away from the cut. -/
def Incident (F : Finset (Finset X)) (A B : Finset X) : Prop :=
  Maximal (fun D => D ∈ F ∧ D ⊂ A) B

/-- A border cut in a call on `U` never divides a block. It is either an existing bridge
or a refinement compatible with all current splits. In the latter case the branches on
one side are exactly those lying in a single block `S`, and a branch on the other side
lies in a different block `D`. The left side is oriented toward `S` in this case.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (The GTM method, Rejoin step 2)][smirnovWarnow2020gtm]. -/
def Border (P : Finpartition (univ : Finset X)) (U : Finset X) (F : Finset (Finset X))
    (A : Finset X) : Prop :=
  A ⊂ U ∧ A.Nonempty ∧ (∀ S ∈ P.parts, ¬ Separates U S A) ∧
    (A ∈ F ∨
      ((∀ B ∈ F, ¬ Separates U A B ∨ ¬ Separates U (U \ A) B) ∧
        ∃ S ∈ P.parts, ∃ D ∈ P.parts, S ≠ D ∧
          (∀ B, Incident F A B → Separates U S B) ∧
          ∃ B, Incident F (U \ A) B ∧ Separates U D B))

/-- Orient the sides of one rejoined subtree away from the new subdivision point on
edge `B`. Both halves of that edge remain, as do the branches contained in either half. -/
def outward (F : Finset (Finset X)) (B : Finset X) : Finset (Finset X) :=
  F.filter fun D => D ⊆ B ∨ Disjoint D B

/-- A recursive call on taxa `U` with current guide sides `F` returns a family of sides.
A single block returns its constraint. Otherwise choose a border cut and one incident
branch on each side. Recurse on the two restrictions and look up the chosen bipartitions
in the results. Subdivide the two matching edges and connect the new vertices, completing
all complements relative to `U`. The empty family records a failed lookup and propagates
to the parent; such a family cannot represent a tree with degree-one leaves.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (The GTM method, Rejoin and Fig. 2)][smirnovWarnow2020gtm]. -/
inductive Rejoin (P : Finpartition (univ : Finset X)) (t : Finset X → Finset (Finset X)) :
    Finset X → Finset (Finset X) → Finset (Finset X) → Prop
  | single (U F) (hU : U ∈ P.parts) : Rejoin P t U F (t U)
  | join (U F A a b L R) (cut : Border P U F A) (ha : Incident F A a)
      (hb : Incident F (U \ A) b) (left : Rejoin P t A (restrictSplits A F) L)
      (right : Rejoin P t (U \ A) (restrictSplits (U \ A) F) R) :
      Rejoin P t U F (if a ∈ L ∧ b ∈ R then
        completeSides U (insert A (outward L a ∪ outward R b)) else ∅)

/-- GTM runs `Rejoin` on the whole taxon set after both guide-tree collapses.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (The GTM method, steps 1–3)][smirnovWarnow2020gtm]. -/
def GTM (P : Finpartition (univ : Finset X)) (t : Finset X → Finset (Finset X))
    (G : PhyloTree X) (R : Finset (Finset X)) : Prop :=
  Rejoin P t univ (collapse P t G) R

/-- GTM has a run for every family of leaf-disjoint binary constraints and every guide
on their union. Every run yields an unblended compatibility supertree minimizing the
number of missing guide splits over all such supertrees.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Definition 3 and Theorem 2)][smirnovWarnow2020gtm]. -/
theorem_wanted gtm_optimal (P : Finpartition (univ : Finset X))
    (t : Finset X → Finset (Finset X)) (G : PhyloTree X) (ht : BinaryConstraints P t) :
    (∃ R, GTM P t G R) ∧ ∀ R, GTM P t G R →
      ∃ T : PhyloTree X, edgeSides T = R ∧ IsSupertree P t T ∧ CutPartition P T ∧
        ∀ V : PhyloTree X, IsSupertree P t V → CutPartition P V → fnDistance T G ≤ fnDistance V G

/-- One program on the unit-cost natural-number RAM halts within `C n²` instructions on
every incidence encoding of a valid `n`-taxon instance. Its initial output registers give
the count and incidence rows of a GTM result. This specifies the worst-case bound in RAM
instructions, not bit operations; the source does not specify this machine or row layout.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Theorem 2 and its proof sketch)][smirnovWarnow2020gtm]. -/
theorem_wanted gtm_quadratic :
    ∃ (p : List RAMInstr) (C : ℕ), ∀ (n : ℕ) (P : Finpartition (univ : Finset (Fin n)))
      (t : Finset (Fin n) → Finset (Finset (Fin n))) (G : PhyloTree (Fin n)) (w : List ℕ),
      BinaryConstraints P t → InputRows P t G w →
      let s := ramExecN p (C * n ^ 2) (ramInit w)
      p.length ≤ s.pc ∧ ∃ (T : PhyloTree (Fin n)) (r : List ℕ),
        GTM P t G (edgeSides T) ∧ SideRows (edgeSides T) r ∧ ∀ i : Fin r.length, s.regs i = r.get i

/-! ## Statistical consistency -/

/-- Fix a true tree `T` on finitely many taxa. Let `Φ m` be the law of the data at sample
size `m`, including any random choices. The starting tree `G` is also the guide; cutting
its edges selects the blocks. The binary subset method `Y` takes any set of at least two
taxa, so each selected block must have this size. Suppose the guide and `Y` on each fixed
set in its domain have error probabilities tending to zero. Then the probability that the
set of possible GTM outputs differs from the singleton true topology tends to zero.
Errors use outer probability, which agrees with probability on measurable events. No
independence is required. The fixed sets for the consistency hypothesis on `Y` include
the full taxon set.

Source: [V. Smirnov and T. Warnow, *Unblended disjoint tree merging using GTM improves
species tree estimation* (Theorem 3 and discussion of edge deletion)][smirnovWarnow2020gtm]. -/
theorem_wanted gtm_consistent {Ω : Type*} [measΩ : MeasurableSpace Ω]
    (Φ : ℕ → ProbabilityMeasure Ω) (T : PhyloTree X) (G : ℕ → Ω → PhyloTree X)
    (P : ℕ → Ω → Finpartition (univ : Finset X))
    (Y : ℕ → Ω → (S : Finset X) → 2 ≤ S.card → UnrootedBinaryTree S)
    (hcut : ∀ m ω, CutPartition (P m ω) (G m ω))
    (hsize : ∀ m ω, ∀ S ∈ (P m ω).parts, 2 ≤ S.card)
    (hG : Tendsto (fun m => (Φ m : Measure Ω) {ω | edgeSides (G m ω) ≠ edgeSides T})
      atTop (𝓝 0))
    (hY : ∀ (S : Finset X) (h : 2 ≤ S.card), Tendsto (fun m => (Φ m : Measure Ω)
      {ω | (sourceTopology S (Y m ω S h)).sides ≠ restrictSplits S (edgeSides T)}) atTop (𝓝 0)) :
    Tendsto (fun m => (Φ m : Measure Ω) {ω |
      let t := fun S : Finset X =>
        if h : 2 ≤ S.card then (sourceTopology S (Y m ω S h)).sides else ∅
      {R | GTM (P m ω) t (G m ω) R} ≠ {edgeSides T}}) atTop (𝓝 0)

end WantedExt.Biology.GuideTreeMerger
