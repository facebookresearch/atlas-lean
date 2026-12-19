/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.ModelTheory.Semantics

/-!
# Unary expansions of affine betweenness structures

On a subset of a Euclidean space, restrict Mathlib's weak betweenness relation and allow one
unary predicate on the resulting domain. The first-order theories of all expansions and of the
expansions with a finite predicate are sets of sentences of the same relational language.

See Kuusisto, Meyers, and Virtema, [*Undecidable First-Order Theories of Affine Geometries*]
(https://arxiv.org/abs/1310.8200v3), Section 2.3.
-/

@[expose] public section

namespace AffineBetweenness

open FirstOrder

/-- The two relation symbols of the unary expansion language, indexed by arity. -/
inductive ExpansionRelation : ℕ → Type
  | between : ExpansionRelation 3
  | mark : ExpansionRelation 1

/-- The first-order language with ternary betweenness and a unary predicate. -/
def expansionLanguage : Language := ⟨fun _ ↦ Empty, ExpansionRelation⟩

/-- Expand a subset `T` of Euclidean space of dimension `n + 1` by a predicate `P` on `T`.
Betweenness is weak, so either endpoint is between the two endpoints. -/
@[instance_reducible]
def expansion {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) (P : Set T) :
    expansionLanguage.Structure T where
  funMap f := Empty.elim f
  RelMap := fun r ↦ match r with
    | .between => fun x ↦ Wbtw ℝ (x 0).val (x 1).val (x 2).val
    | .mark => fun x ↦ x 0 ∈ P

/-- Restricted weak betweenness is exactly the Euclidean distance equality. -/
theorem expansion_between_iff {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (P : Set T) (x : Fin 3 → T) :
    @Language.Structure.RelMap expansionLanguage T (expansion T P) 3 ExpansionRelation.between x ↔
      dist (x 0).val (x 2).val = dist (x 0).val (x 1).val + dist (x 1).val (x 2).val := by
  change Wbtw ℝ (x 0).val (x 1).val (x 2).val ↔ _
  exact (eq_comm.trans dist_add_dist_eq_iff).symm

/-- Sentences true in every expansion whose predicate belongs to `C`. -/
def theoryOfExpansions {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) (C : Set (Set T)) :
    expansionLanguage.Theory :=
  {φ | ∀ P ∈ C, @Language.Sentence.Realize expansionLanguage T (expansion T P) φ}

/-- The first-order theory of all unary expansions of `T`. -/
def unaryExpansionTheory {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    expansionLanguage.Theory := theoryOfExpansions T Set.univ

/-- The first-order theory of the unary expansions of `T` with a finite predicate. -/
def finiteUnaryExpansionTheory {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    expansionLanguage.Theory := theoryOfExpansions T {P | P.Finite}

/-- Restricting the permitted predicates can only add universally true sentences. -/
theorem unaryExpansionTheory_subset_finite {n : ℕ} (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    unaryExpansionTheory T ⊆ finiteUnaryExpansionTheory T :=
  fun _ h P _ ↦ h P (Set.mem_univ _)

end AffineBetweenness
