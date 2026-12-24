/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MathlibExt.ModelTheory.AffineBetweenness

/-!
# Lines and flats in restricted affine betweenness structures

`affineBetweennessStructures n` describes lines, linearly regular flats, and local linear extension
for subsets of real Euclidean space of positive finite dimension `n + 1`. Betweenness is equality
in the triangle inequality, and a unary mark is a subset of the restricted domain. The unrestricted
expansion theory consists of sentences true for every unary mark; the finite-predicate theory
consists of sentences true for every finite unary mark.

## References

* [A. Kuusisto, J. Meyers, and J. Virtema, *Undecidable First-Order Theories of Affine Geometries*
  (§2.3)][kuusisto2013undecidable].
-/

@[expose] public section

namespace MathlibExt.Logic.AffineBetweennessStructuresWanted

open AffineBetweenness FirstOrder

/-- Euclidean space of positive dimension `n + 1`. -/
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The predicates and defining properties of affine betweenness geometry in real Euclidean
dimension `n + 1`: for a subset, the data specify its lines, its linearly regular flats and local
linear extension, with their defining equivalences; restricted weak betweenness is the equality
of distances, the unary mark is membership, and the two expansion theories are truth for all
marks and for all finite marks. -/
structure AffineBetweennessData (n : ℕ) where
  /-- Restricted betweenness is the Euclidean distance equality. -/
  between_iff : ∀ (T : Set (Point n)) (P : Set T) (x : Fin 3 → T),
    @Language.Structure.RelMap expansionLanguage T (expansion T P) 3
      ExpansionRelation.between x ↔
        dist (x 0).val (x 2).val = dist (x 0).val (x 1).val + dist (x 1).val (x 2).val
  /-- The unary relation is the chosen subset of the restricted domain. -/
  mark_iff : ∀ (T : Set (Point n)) (P : Set T) (x : Fin 1 → T),
    @Language.Structure.RelMap expansionLanguage T (expansion T P) 1
      ExpansionRelation.mark x ↔ x 0 ∈ P
  /-- The theory of all expansions quantifies over every unary predicate. -/
  unaryTheory_iff : ∀ (T : Set (Point n)) (φ : expansionLanguage.Sentence),
    φ ∈ unaryExpansionTheory T ↔
      ∀ P : Set T, @Language.Sentence.Realize expansionLanguage T (expansion T P) φ
  /-- The finite-predicate theory quantifies over exactly the finite predicates. -/
  finiteTheory_iff : ∀ (T : Set (Point n)) (φ : expansionLanguage.Sentence),
    φ ∈ finiteUnaryExpansionTheory T ↔
      ∀ P : Set T, P.Finite →
        @Language.Sentence.Realize expansionLanguage T (expansion T P) φ
  /-- Lines of a restricted betweenness structure. -/
  isLine : Set (Point n) → Set (Point n) → Prop
  /-- Lines contain two distinct points and satisfy collinearity and betweenness closure. -/
  isLine_iff : ∀ (T L : Set (Point n)),
    isLine T L ↔ L ⊆ T ∧ (∃ s ∈ L, ∃ t ∈ L, s ≠ t) ∧ Collinear ℝ L ∧
      ∀ s ∈ L, ∀ t ∈ L, s ≠ t → ∀ u ∈ T,
        (Wbtw ℝ s u t ∨ Wbtw ℝ s t u) → u ∈ L
  /-- Linearly regular flats of a specified affine dimension. -/
  isRegularFlat : ℕ → Set (Point n) → Prop
  /-- Regular flats are nonempty, have exact affine dimension, and are complete and closed. -/
  isRegularFlat_iff : ∀ (m : ℕ) (U : Set (Point n)),
    isRegularFlat m U ↔ U.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ U).direction = m ∧
      (∀ L : Set (Point n), isLine U L →
        ∀ r ∈ affineSpan ℝ L, ∀ ε : ℝ, 0 < ε → ∃ s ∈ L, dist s r < ε) ∧
      (∀ L₁ L₂ : Set (Point n), isLine U L₁ → isLine U L₂ → L₁ ≠ L₂ →
        ((affineSpan ℝ L₁ : Set (Point n)) ∩
          (affineSpan ℝ L₂ : Set (Point n))).Nonempty →
        ∃ s ∈ U, s ∈ L₁ ∩ L₂)
  /-- Local containment of a linearly regular flat. -/
  extendsLinearly : ℕ → Set (Point n) → Prop
  /-- Linear extension contains a positive-radius neighborhood in a regular flat. -/
  extendsLinearly_iff : ∀ (m : ℕ) (T : Set (Point n)),
    extendsLinearly m T ↔ ∃ S : Set (Point n), isRegularFlat m S ∧
      ∃ x ∈ S ∩ T, ∃ ε : ℝ, 0 < ε ∧ {u ∈ S | dist x u < ε} ⊆ T

/-- **Line, flat and extension predicates for affine betweenness.**
Affine betweenness structures, their unrestricted and finite unary expansion theories,
lines, linearly regular flats, and linear extension, as defined by A. Kuusisto, J. Meyers,
and J. Virtema, *Undecidable First-Order Theories of Affine Geometries*, Section 2.3,
Logical Methods in Computer Science 9(4:26), 2013,
https://doi.org/10.2168/LMCS-9(4:26)2013; https://arxiv.org/abs/1310.8200v3.

The ambient space is real Euclidean space of dimension $n+1$. Write $B(s,t,u)$ for
$d(s,u)=d(s,t)+d(t,u)$. A line in $T$ is a collinear subset $L$ of $T$ containing two distinct
points and satisfying this closure condition: for every pair of distinct points $s,t$ of $L$ and
every $u$ in $T$, if $B(s,u,t)$ or $B(s,t,u)$, then $u$ is in $L$. A linearly regular $m$-flat is a
nonempty set $U$ whose affine span has dimension $m$, in which every line is dense in its own affine
span and any two distinct lines with intersecting affine spans meet in $U$. A set $T$ extends
linearly in dimension $m$ if there are a linearly regular $m$-flat $S$, a point $x$ in both $S$ and
$T$, and a radius $r>0$ such that every $u$ in $S$ with $d(x,u)<r$ belongs to $T$. A unary mark is
any subset of $T$, including the empty subset; the unrestricted and finite expansion theories
consist of the sentences true for every mark and for every finite mark, respectively. -/
def affineBetweennessStructures (n : ℕ) : AffineBetweennessData n where
  between_iff _ P x := expansion_between_iff P x
  mark_iff _ _ _ := Iff.rfl
  unaryTheory_iff T φ := by simp [unaryExpansionTheory, theoryOfExpansions]
  finiteTheory_iff _ _ := Iff.rfl
  -- Each predicate is the right-hand side of its defining equivalence.
  isLine := _
  isLine_iff _ _ := Iff.rfl
  isRegularFlat := _
  isRegularFlat_iff _ _ := Iff.rfl
  extendsLinearly := _
  extendsLinearly_iff _ _ := Iff.rfl

end MathlibExt.Logic.AffineBetweennessStructuresWanted
