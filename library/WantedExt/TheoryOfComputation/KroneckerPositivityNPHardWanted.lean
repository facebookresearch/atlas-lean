/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import MathlibExt.RepresentationTheory.KroneckerCoefficient
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Deciding positivity of Kronecker coefficients is NP-hard

KRONECKER is the problem of deciding whether the Kronecker coefficient of three partitions,
given in unary, is positive. Ikenmeyer, Mulmuley and Walter prove that it is NP-hard with
respect to polynomial-time many-one reductions, and that the Kronecker cone contains triples
of partitions whose Kronecker coefficient vanishes.

The instance type, its well-formedness, the Young diagram of a partition written in unary, the
Kronecker coefficient of a triple of diagrams and the Kronecker cone are written here; the
Kronecker coefficient itself is `CharacterTheory.kroneckerCoefficient`.

Source: C. Ikenmeyer, K. D. Mulmuley, M. Walter, *On vanishing of Kronecker coefficients*,
Comput. Complexity 26 (2017), 949-992, arXiv:1507.02955v2.
-/

@[expose] public noncomputable section

namespace CharacterTheory.KroneckerPositivityNPHardWanted

-- An instance of KRONECKER: three partitions, each the list of its parts, each part written in
-- unary as a list of `true`s. An instance is therefore as long as the number of boxes plus the
-- number of parts, up to the constant factor of the canonical encoding of a list of lists.
abbrev KroneckerPositivityInstance :=
  List (List Bool) × List (List Bool) × List (List Bool)

-- A partition is well formed when each of its parts is a nonempty list of `true`s and the
-- lengths of its parts do not increase.
def WellFormedPartition (p : List (List Bool)) : Prop :=
  (∀ part ∈ p, part ≠ [] ∧ ∀ b ∈ part, b = true) ∧ (p.map List.length).SortedGE

-- An instance is well formed when each of its three partitions is.
def KroneckerPositivityWellFormed (i : KroneckerPositivityInstance) : Prop :=
  WellFormedPartition i.1 ∧ WellFormedPartition i.2.1 ∧ WellFormedPartition i.2.2

open Classical in
-- The Young diagram whose row `i` has as many boxes as part `i` of `p` has digits, and the
-- empty diagram when the lengths of the parts of `p` increase somewhere.
def partitionDiagram (p : List (List Bool)) : YoungDiagram :=
  if h : (p.map List.length).SortedGE then YoungDiagram.ofRowLens _ h else ⊥

open Classical in
-- The Kronecker coefficient of three Young diagrams with the same number of boxes, taken with
-- labelings of their cells by that number, on which it does not depend
-- (`CharacterTheory.kroneckerCoefficient_eq_of_relabel`), and `0` when the three numbers of
-- boxes are not all equal.
def kroneckerCoefficientOfDiagrams (lam mu nu : YoungDiagram) : ℕ :=
  if h : mu.card = lam.card ∧ nu.card = lam.card then
    kroneckerCoefficient (Fintype.equivFinOfCardEq (Fintype.card_coe lam.cells)).symm
      (Fintype.equivFinOfCardEq ((Fintype.card_coe mu.cells).trans h.1)).symm
      (Fintype.equivFinOfCardEq ((Fintype.card_coe nu.cells).trans h.2)).symm
  else 0

-- The lengths of rows `0, …, r - 1` of a Young diagram, as rational numbers; a row past the
-- diagram has length `0`.
def rowLenVector (r : ℕ) (lam : YoungDiagram) : Fin r → ℚ := fun i => (lam.rowLen i : ℚ)

-- The Kronecker cone of height bound `r`: the cone generated in `(Fin r → ℚ)³` by the triples
-- of row-length vectors of Young diagrams of height at most `r` whose Kronecker coefficient is
-- positive, that is, the set of finite sums of nonnegative rational multiples of them.
def kroneckerCone (r : ℕ) : PointedCone ℚ ((Fin r → ℚ) × (Fin r → ℚ) × (Fin r → ℚ)) :=
  PointedCone.hull ℚ
    {v | ∃ lam mu nu : YoungDiagram, lam.colLen 0 ≤ r ∧ mu.colLen 0 ≤ r ∧ nu.colLen 0 ≤ r ∧
      0 < kroneckerCoefficientOfDiagrams lam mu nu ∧
      v = (rowLenVector r lam, rowLenVector r mu, rowLenVector r nu)}

open Classical in
-- KRONECKER as a decision problem over bitstrings: a bitstring is accepted exactly when it
-- decodes, under the repository's canonical bitstring encoding, to a well-formed instance whose
-- three diagrams have a positive Kronecker coefficient. Bitstrings that do not decode, and
-- bitstrings decoding to instances that are not well formed, are rejected.
def kroneckerPositivityDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := KroneckerPositivityInstance) x with
  | some i =>
    decide (KroneckerPositivityWellFormed i ∧
      0 < kroneckerCoefficientOfDiagrams (partitionDiagram i.1) (partitionDiagram i.2.1)
        (partitionDiagram i.2.2))
  | none => false

/-- **Ikenmeyer-Mulmuley-Walter: deciding positivity of Kronecker coefficients is NP-hard.**
For Young diagrams `λ`, `μ`, `ν` with the same number of boxes, `g(λ, μ, ν)` is their Kronecker
coefficient `CharacterTheory.kroneckerCoefficient`: the dimension over the complex numbers of
the space of symmetric-group equivariant maps from the Specht representation of `ν` to the
tensor product of the Specht representations of `λ` and `μ`, with the cells of each diagram
labelled by the common number of boxes, on which the dimension does not depend. It is read as
`0` when the three diagrams do not all have the same number of boxes. The height of a diagram
is its number of rows, `colLen 0`, and its row vector in `r` rows lists the lengths of rows
`0, …, r - 1`, which are `0` past its height.

The statement is the conjunction of two claims.

First, KRONECKER is NP-hard: every decision problem in NP has a polynomial-time many-one
reduction to KRONECKER. KRONECKER accepts a bitstring exactly when that bitstring decodes, under
the repository's canonical bitstring encoding, to a triple of lists of parts in which every part
is a nonempty list of `true`s and the lengths of the parts of each list do not increase, and the
three Young diagrams with those row lengths have a positive Kronecker coefficient. Each part is
written in unary, so an instance is as long as its number of boxes plus its number of parts, up
to a constant factor. A bitstring that does not decode, and one that decodes to a triple not of
that form, is rejected, and so is a triple of that form whose three diagrams do not all have the
same number of boxes, their coefficient being `0`.

Second, infinitely many triples `(λ, μ, ν)` of Young diagrams with the same number of boxes have
`g(λ, μ, ν) = 0` and lie in the Kronecker cone: for some `r` bounding the three heights, the
triple of their row vectors in `r` rows is a finite sum of nonnegative rational multiples of
triples of row vectors in `r` rows of Young diagrams of height at most `r` whose Kronecker
coefficient is positive.

Source: C. Ikenmeyer, K. D. Mulmuley, M. Walter, *On vanishing of Kronecker coefficients*,
Comput. Complexity 26 (2017), 949-992, with locators to arXiv:1507.02955v2. The source defines
the Kronecker coefficient in section 1.1 as the multiplicity of the irreducible
`V_μ ⊗ V_π` of `GL_r × GL_r` in the Weyl module `V_λ` of `GL_(r²)`;
`CharacterTheory.KroneckerCoefficientsWanted.kronecker_coefficients` is where this repository
records that description and the symmetric-group one used here as the same number. The first
claim is the theorem of section 1.2, that KRONECKER, positivity of `g(λ, μ, ν)` for `λ`, `μ` and
`ν` given in unary, is NP-hard; section 3 proves it with respect to polynomial-time many-one
reductions. The Kronecker cone of section 1.1 is the cone generated by the triples of partitions
of height at most `r` with positive Kronecker coefficient, which the source records as the
moment cone of the corresponding representations, attributed to Kirwan. The main result of
section 1.5 proves more than the second claim: for every `0 < ε ≤ 1` there is `0 < a < 1` such
that for every `m` there are `Ω(2 ^ (m ^ a))` triples `(λ, μ, μ)` in the Kronecker cone of
height bound `m` with `g(λ, μ, μ) = 0`, the height of `μ` equal to `m`, the height of `λ` at
most `m ^ ε`, at most `m ^ 3` boxes, and `λ` not a hook. The statement here keeps only that
infinitely many such triples exist. -/
public theorem_wanted kroneckerPositivity_npHard_and_cone_vanishing :
    Cslib.Complexity.NPHard kroneckerPositivityDec ∧
      {t : YoungDiagram × YoungDiagram × YoungDiagram |
        t.2.1.card = t.1.card ∧ t.2.2.card = t.1.card ∧
        kroneckerCoefficientOfDiagrams t.1 t.2.1 t.2.2 = 0 ∧
        ∃ r : ℕ, t.1.colLen 0 ≤ r ∧ t.2.1.colLen 0 ≤ r ∧ t.2.2.colLen 0 ≤ r ∧
          (rowLenVector r t.1, rowLenVector r t.2.1, rowLenVector r t.2.2) ∈
            kroneckerCone r}.Infinite

end CharacterTheory.KroneckerPositivityNPHardWanted

end
