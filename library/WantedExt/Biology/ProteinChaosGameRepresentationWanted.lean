/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.PlatonicClassificationWanted

@[expose] public section

namespace WantedExt.Biology.ProteinChaosGameRepresentationWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

/-- The twenty amino-acid labels. -/
abbrev AminoAcid := Fin 20

/-- The seed and center of the enclosing unit ball. -/
def center : E 3 := WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))

/-- The contraction parameter for the dodecahedral protein representation. -/
noncomputable def contraction : ℝ :=
  (Real.sqrt 5 - 1) / (Real.sqrt 5 + 2 * Real.sqrt 3 - 1)

/-- The enclosing unit ball. -/
noncomputable def enclosingBall : Set (E 3) := Metric.closedBall center 1

/-- The center of the ball controlled by a vertex. -/
noncomputable def aminoCenter (a : E 3) : E 3 :=
  contraction • center + (1 - contraction) • a

/-- The closed ball controlled by a vertex. -/
noncomputable def aminoBall (a : E 3) : Set (E 3) :=
  Metric.closedBall (aminoCenter a) contraction

/-- The center controlled by chronological vertices `a`, then `b`. -/
noncomputable def dipeptideCenter (a b : E 3) : E 3 :=
  (contraction * (1 - contraction)) • (a - center) + aminoCenter b

/-- The closed ball controlled by chronological vertices `a`, then `b`. -/
noncomputable def dipeptideBall (a b : E 3) : Set (E 3) :=
  Metric.closedBall (dipeptideCenter a b) (contraction ^ 2)

/-- Two distinct points on a common one-dimensional face. For vertices of the polytope, this is
vertex adjacency. -/
def Adjacent (P : ConvexPolytope 3) (a b : E 3) : Prop :=
  a ≠ b ∧ ∃ F : Set (E 3),
    P.IsFace F ∧ ConvexPolytope.faceDim F = 1 ∧ a ∈ F ∧ b ∈ F

/-- Read a finite word from left to right, starting at the seed. -/
noncomputable def chaosPoint (v : AminoAcid → E 3) (w : List AminoAcid) : E 3 :=
  w.foldl (fun x a => (1 - contraction) • v a + contraction • x) center

/-- Indexed visits at every cut `0..w.length`, including the seed, counted with multiplicity. -/
noncomputable def aminoVisits (v : AminoAcid → E 3) (w : List AminoAcid)
    (a : AminoAcid) : ℕ := by
  classical
  exact ((Finset.range (w.length + 1)).filter fun i =>
    chaosPoint v (w.take i) ∈ aminoBall (v a)).card

/-- Overlapping occurrences of the chronological dipeptide `a`, then `b`. -/
def dipeptideOccurrences (w : List AminoAcid) (a b : AminoAcid) : ℕ :=
  ((Finset.range (w.length - 1)).filter fun i => (w.drop i).take 2 = [a, b]).card

/-- Indexed visits at every cut `0..w.length`, including the seed, counted with multiplicity. -/
noncomputable def dipeptideVisits (v : AminoAcid → E 3) (w : List AminoAcid)
    (a b : AminoAcid) : ℕ := by
  classical
  exact ((Finset.range (w.length + 1)).filter fun i =>
    chaosPoint v (w.take i) ∈ dipeptideBall (v a) (v b)).card

/-- For a bijective labelling of the twenty vertices of a regular convex dodecahedron on the
unit sphere centered at `(1, 1, 1)`, the protein chaos game has internally tangent controlled
balls, the stated one-letter and chronological two-letter memberships, disjoint amino-ball
interiors and tangency along edges, and exact occurrence counts from indexed visits at every
cut `0..w.length`, including the seed. The seed contributes no amino-acid or dipeptide visit,
and the first point contributes no dipeptide visit.
Every endpoint determines its entire finite word, including its length; applying this to
`w.take n` recovers the prefix preceding the point at cut `n`. Dipeptide occurrences count
overlapping positions, and their controlled balls lie inside the second letter's amino ball.

Source: Z. Sun, S. Pei, R. L. He, S. S.-T. Yau, "A novel numerical representation for proteins:
three-dimensional chaos game representation and its extended natural vector", Computational
and Structural Biotechnology Journal 18 (2020), 1904–1913, Section 2.1, Equation (1),
Definitions 1–2 and Theorem 1, https://doi.org/10.1016/j.csbj.2020.07.004. -/
public theorem_wanted protein_chaos_game_representation (P : ConvexPolytope 3)
    (labelling : AminoAcid ≃ {x : E 3 // x ∈ P.vertices})
    (hregular : P.IsRegular)
    (hsphere : ∀ a : AminoAcid, (labelling a).val ∈ Metric.sphere center 1) :
    let v : AminoAcid → E 3 := fun a => (labelling a).val
    (∀ a, aminoBall (v a) ⊆ enclosingBall ∧
      Metric.sphere (aminoCenter (v a)) contraction ∩ Metric.sphere center 1 = {v a}) ∧
    (∀ a b, dipeptideBall (v a) (v b) ⊆ aminoBall (v b) ∧
      Metric.sphere (dipeptideCenter (v a) (v b)) (contraction ^ 2) ∩
        Metric.sphere (aminoCenter (v b)) contraction =
          {(1 - contraction) • v b + contraction • v a}) ∧
    (∀ (w : List AminoAcid) (i : ℕ) (hi : i < w.length),
      chaosPoint v (w.take (i + 1)) ∈ aminoBall (v w[i])) ∧
    (∀ (w : List AminoAcid) (i : ℕ) (a b : AminoAcid),
      i + 2 ≤ w.length → (w.drop i).take 2 = [a, b] →
        chaosPoint v (w.take (i + 2)) ∈ dipeptideBall (v a) (v b)) ∧
    (∀ a b : AminoAcid, a ≠ b →
      Disjoint (interior (aminoBall (v a))) (interior (aminoBall (v b)))) ∧
    (∀ a b : AminoAcid, Adjacent P (v a) (v b) →
      ∃ p : E 3, Metric.sphere (aminoCenter (v a)) contraction ∩
        Metric.sphere (aminoCenter (v b)) contraction = {p}) ∧
    (∀ (w : List AminoAcid) (a : AminoAcid), w.count a = aminoVisits v w a) ∧
    (∀ (w : List AminoAcid) (a b : AminoAcid),
      dipeptideOccurrences w a b = dipeptideVisits v w a b) ∧
    Function.Injective (chaosPoint v)

end WantedExt.Biology.ProteinChaosGameRepresentationWanted
