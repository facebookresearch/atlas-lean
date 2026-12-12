/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SetFamily.VCDim
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.InformationTheory.Hamming

@[expose] public section

set_option autoImplicit false

namespace OneInclusion

/-- The one-inclusion graph of a finite family `S` of labelings `ι → Bool`, with `ι` finite:
its vertices are the members of `S`, and two of them are adjacent when their Hamming distance
is 1, that is, when they differ in exactly one coordinate. -/
noncomputable def graph {ι : Type*} [Fintype ι] (S : Finset (ι → Bool)) :
    SimpleGraph S where
  Adj f g := hammingDist f.val g.val = 1
  symm := ⟨fun f g h ↦ by simpa only [hammingDist_comm] using h⟩
  loopless := ⟨fun f h ↦ by simp at h⟩

/-- An edge in direction `i` changes exactly the label at `i`. -/
def inDirection {ι : Type*} (f g : ι → Bool) (i : ι) : Prop :=
  f i ≠ g i ∧ ∀ j, j ≠ i → f j = g j

/-- Boolean labelings represented as a finite family of positive subsets. -/
noncomputable def positiveFamily {ι : Type*} [Fintype ι]
    (S : Finset (ι → Bool)) : Finset (Finset ι) := by
  classical
  exact S.image fun f ↦ Finset.univ.filter fun i ↦ f i = true

/-- The number of edges whose tail is `v` in the directed graph `D`. -/
noncomputable def outdegree {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w ↦ D.Adj v w).card

/-- Distinct sample points together with the test point. -/
noncomputable def points {X : Type*} {m : ℕ} (s : Fin m → X × Bool) (x : X) :
    Finset X := by
  classical
  exact insert x (Finset.univ.image fun j ↦ (s j).1)

/-- The test point viewed as a coordinate of the finite restriction. -/
noncomputable def testCoordinate {X : Type*} {m : ℕ} (s : Fin m → X × Bool) (x : X) :
    points s x := by
  classical
  exact ⟨x, Finset.mem_insert_self x _⟩

/-- Restricted labelings, deduplicated independently of their realizing concepts. -/
noncomputable def labelings {X : Type*} (C : Set (X → Bool)) (U : Finset X) :
    Finset (U → Bool) := by
  classical
  exact Finset.univ.filter fun f ↦ ∃ c ∈ C, ∀ u : U, f u = c u.val

/-- Vertices of the restriction that agree with every labeled sample point. -/
noncomputable def consistent {X : Type*} (C : Set (X → Bool)) {m : ℕ}
    (s : Fin m → X × Bool) (x : X) : Finset (labelings C (points s x)) := by
  classical
  exact Finset.univ.filter fun f ↦
    ∀ j, ∀ u : points s x, u.val = (s j).1 → f.val u = (s j).2

open Classical in
/-- **The one-inclusion graph predictor relative to a fixed orientation.** The one-inclusion
graph of a finite Boolean labeling family joins precisely the labelings that differ in one
unique coordinate, its edge direction. An orientation assigns exactly one tail to each edge;
outdegree counts the edges with that tail. For a binary class `C` on an arbitrary domain `X`,
take as given one such orientation for every finite restriction, with outdegree at most the
VC dimension of its positive-set family. On a realizable sample, allowing repeated points,
the predictor returns the observed label if the test point has appeared in the sample.
Otherwise it uses the realized labelings on the distinct sample points and the test point.
The consistent labelings are nonempty; if they agree at the test point, it returns that label.
If they disagree, there are exactly two, joined by an edge in the test-point direction,
and it returns the label of the head in the supplied orientation.
Source: D. Haussler, N. Littlestone and M. K. Warmuth, "Predicting {0, 1}-Functions on Randomly
Drawn Points", Information and Computation, 1994. -/
def_wanted predictor {X : Type*} (C : Set (X → Bool))
    (orient : ∀ U : Finset X, Digraph (labelings C U))
    (orientation : ∀ U, ∀ f g : labelings C U,
      (graph (labelings C U)).Adj f g ↔ (orient U).Adj f g ∨ (orient U).Adj g f)
    (asymmetric : ∀ U, ∀ f g : labelings C U,
      (orient U).Adj f g → ¬ (orient U).Adj g f)
    (bounded : ∀ U, ∀ f : labelings C U,
      outdegree (orient U) f ≤ (positiveFamily (labelings C U)).vcDim) :
    {predict : ∀ m : ℕ, (Fin m → X × Bool) → X → Bool //
      (∀ (ι : Type*) [Fintype ι] (S : Finset (ι → Bool)), ∀ f g : S,
        (graph S).Adj f g ↔ ∃! i, inDirection f.val g.val i) ∧
      ∀ m s x, (∃ c ∈ C, ∀ j, c (s j).1 = (s j).2) →
        (∀ j, x = (s j).1 → predict m s x = (s j).2) ∧
        ((∀ j, x ≠ (s j).1) →
          let U := points s x
          let q := testCoordinate s x
          let T := consistent C s x
          T.Nonempty ∧
          (∀ b : Bool, (∀ f ∈ T, f.val q = b) → predict m s x = b) ∧
          ((∃ f ∈ T, ∃ g ∈ T, f.val q ≠ g.val q) →
            ∃ tail ∈ T, ∃ head ∈ T,
              tail ≠ head ∧
              (∀ f ∈ T, f = tail ∨ f = head) ∧
              (graph (labelings C U)).Adj tail head ∧
              inDirection tail.val head.val q ∧
              (orient U).Adj tail head ∧
              predict m s x = head.val q))}

end OneInclusion
