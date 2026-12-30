/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Real.Basic
public import Mathlib.ModelTheory.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Metric Wu planes and ordered origami planes

Beklemishev, Dmitrieva and Makowsky axiomatize plane geometry in two-sorted vocabularies of points
and lines: $\tau_{wu}$, with incidence and orthogonality, and $\tau_{o\text{-}wu}$, which adds
betweenness. A *metric Wu plane* satisfies Wu's axioms of orthogonal geometry: Hilbert's incidence
axioms, the parallel axiom, an axiom schema of infinity, Desargues' axioms, the orthogonality
axioms and the axiom of symmetric axes. The betweenness axioms give *ordered metric Wu planes*,
and the origami axioms (H*5) and (H*6) give *Euclidean ordered metric Wu planes* and *ordered
origami planes*.

## Main definitions

* `WuPlane.WuStructure` and `WuPlane.OrderedWuStructure`: two-sorted structures in the vocabularies
  $\tau_{wu}$ and $\tau_{o\text{-}wu}$, with a type `Pt` of points and a type `Ln` of lines.
* `WuPlane.language` and `WuPlane.WuStructure.languageStructure`: $\tau_{wu}$ as a one-sorted
  first-order language, and the one-sorted structure on the points and lines of a
  $\tau_{wu}$-structure.
* `WuPlane.WuStructure.IsMetricWuPlane`: metric Wu planes.
* `WuPlane.WuStructure.IsSymmetricPoint`, `IsMidpoint`, `IsPerpendicularBisector`, `Sym`,
  `IsSymmetricLine` and `IsSymmetricAxis`: the constructions behind the axiom of symmetric axes.
* `WuPlane.OrderedWuStructure.IsOrderedMetricWuPlane`, `IsEuclideanOrderedMetricWuPlane` and
  `IsOrderedOrigamiPlane`, with `WuPlane.OrderedWuStructure.Closer`,
  `WuPlane.WuStructure.IsFoldOnto` and the axioms `WuPlane.OrderedWuStructure.AxiomH5` and
  `WuPlane.WuStructure.AxiomH6`.
* `WuPlane.coordinatePlane` and `WuPlane.realPlane`: the plane over a field and the real plane.
* `WuPlane.WuStructure.PrintedInfLines`: the schema (InfLines) as the source prints it.

## Main results

* `WuPlane.WuStructure.IsMetricWuPlane.sorts_definable`: in a metric Wu plane, points and lines are
  definable from incidence.
* `WuPlane.WuStructure.IsMetricWuPlane.not_printedInfLines`: no metric Wu plane satisfies the schema
  as the source prints it.
* `WuPlane.WuStructure.IsMetricWuPlane.isSymmetricPoint_unique`: in a metric Wu plane, the symmetric
  point of a point with respect to a point does not depend on the choices made in its construction.
* `WuPlane.WuStructure.IsMetricWuPlane.isMidpoint_unique`: in a metric Wu plane, any two midpoint
  constructions for the same endpoints give the same point.
* `WuPlane.realPlane_infLinesStep_cycle`: in the real plane, the construction of the printed
  schema returns to its first point, in a configuration where $BC$ is not parallel to $\ell$, so
  that the printed schema applies to it and the corrected one does not.
* `WuPlane.coordinatePlane_infLinesStep_iff` and `WuPlane.coordinatePlane_infLines_iff_charZero`:
  in the plane over a field, the construction of (InfLines) gives $A_n = A + n (C - B)$, and the
  schema holds exactly when the field has characteristic $0$.
* `WuPlane.coordinatePlane_isSymmetricPoint_iff`, `WuPlane.coordinatePlane_isMidpoint_iff` and
  `WuPlane.coordinatePlane_sym_xAxis_iff`: in the plane over a field, the symmetric point of $A$
  with respect to $B$ is $2B - A$; when $2 \ne 0$, the midpoint of $A$ and $B$ is $(A + B)/2$ and
  the symmetric point with respect to the line $y = 0$ is the usual reflection.
* `WuPlane.WuStructure.axiomH6_iff`: the clause "$P_1 \ne P_2$ or $\ell_1 \ne \ell_2$" of (H*6)
  adds nothing.

## Implementation notes

Mathlib's first-order logic is one-sorted. The structures here are two-sorted Lean structures with
a type of points and a type of lines, the axioms are Lean propositions about them, and
`WuPlane.WuStructure.languageStructure` reads a $\tau_{wu}$-structure as a one-sorted structure of
`WuPlane.language` on the disjoint union of its points and lines.

The line $XY$ through distinct points $X$ and $Y$ enters an axiom as a universally quantified line
$\ell$ with $X \in \ell$ and $Y \in \ell$; under (I-1) it is the unique such line. Accordingly,
Desargues' axioms assume $A \ne A'$, $B \ne B'$ and $C \ne C'$, so that $AA'$, $BB'$ and $CC'$ are
lines through distinct points. Lines are parallel when they are equal or have no common point,
lines are concurrent or intersect when they have a common point, and lines are parallel to each
other when they are pairwise parallel. The constructions of symmetric points and midpoints
quantify existentially over their auxiliary choices. In a metric Wu plane the symmetric point does
not depend on them: for a choice of $E$, the construction completes the parallelograms $ABDE$ and
$EBCD$, and (De-2) for parallel lines makes $C$ independent of $E$; when two choices $E_1$, $E_2$
lie on a line parallel to $AB$, a third choice off that line, a third point of the line $AE_1$
given by (InfLines), connects them. For distinct $A,B$, any constructed midpoint $M$ is the unique
point of $AB$ about which $A$ reflects to $B$. Complete the parallelogram on $AM$ and $AM'$, where
$M'$ is the auxiliary point: doubling both sides from $A$ gives points on a line parallel to $MM'$.

The schema (InfLines) has the hypothesis $BC \parallel \ell$, which the source omits; no metric Wu
plane satisfies the schema as the source prints it. Since equal lines are parallel here, the clause
"$P_1 \ne P_2$ or $\ell_1 \ne \ell_2$" of (H*6) adds nothing (`WuPlane.WuStructure.axiomH6_iff`);
the source's (H*6), read with a $\parallel$ that excludes equal lines as its (O-3) suggests, also
covers $\ell_1 = \ell_2$ with $P_1 \ne P_2$.

## References

* [L. Beklemishev, A. Dmitrieva and J. A. Makowsky, *Axiomatizing Origami Planes*
  (pp. 353–377; arXiv v2, §2, p. 8)][beklemishev2024origami].
-/

@[expose] public section

namespace WuPlane

/-- **Structures in the vocabulary $\tau_{wu}$.** A $\tau_{wu}$-structure with a type of points
and a type of lines consists of an incidence relation $P \in \ell$ between points and lines and an
orthogonality relation $\ell \perp m$ between lines.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
structure WuStructure (Pt Ln : Type*) where
  /-- The incidence relation: `Inc P ℓ`, written $P \in \ell$, says that the point $P$ lies on
  the line $\ell$. -/
  Inc : Pt → Ln → Prop
  /-- The orthogonality relation: `Perp ℓ m`, written $\ell \perp m$, says that the lines $\ell$
  and $m$ are orthogonal. -/
  Perp : Ln → Ln → Prop

/-- **Structures in the vocabulary $\tau_{o\text{-}wu}$.** A $\tau_{o\text{-}wu}$-structure is a
$\tau_{wu}$-structure, its $\tau_{wu}$-reduct, together with a ternary betweenness relation
$\mathit{Be}(P_1, P_2, P_3)$ between points.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
structure OrderedWuStructure (Pt Ln : Type*) extends WuStructure Pt Ln where
  /-- The betweenness relation: `Be P₁ P₂ P₃`, written $\mathit{Be}(P_1, P_2, P_3)$, says that
  the point $P_2$ lies between the points $P_1$ and $P_3$. -/
  Be : Pt → Pt → Pt → Prop

section FirstOrder

open FirstOrder Language

/-- **The relation symbols of $\tau_{wu}$ in one sort.** The relation symbols of the vocabulary
$\tau_{wu}$ read as a one-sorted vocabulary: two binary symbols, one for incidence and one for
orthogonality.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
inductive LanguageRel : ℕ → Type
  /-- The binary relation symbol of incidence. -/
  | inc : LanguageRel 2
  /-- The binary relation symbol of orthogonality. -/
  | perp : LanguageRel 2

/-- **The vocabulary $\tau_{wu}$ as a one-sorted first-order language.** The first-order language
with no function symbols and with two binary relation symbols, one for incidence and one for
orthogonality.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def language : Language := ⟨fun _ ↦ Empty, LanguageRel⟩

variable {Pt Ln : Type*}

/-- **The one-sorted structure of a $\tau_{wu}$-structure.** For a $\tau_{wu}$-structure with a type
of points and a type of lines, the structure for the one-sorted language of $\tau_{wu}$ on the
disjoint union of the points and the lines in which the incidence symbol holds of $(x, y)$ exactly
when $x$ is a point $P$, $y$ is a line $\ell$ and $P \in \ell$, and the orthogonality symbol holds
of $(x, y)$ exactly when $x$ and $y$ are lines $\ell$ and $m$ with $\ell \perp m$.

Source: derived here (the encoding on the disjoint union, with both relation symbols false
across the sorts), as a reading of L. Beklemishev, A. Dmitrieva and J. A. Makowsky,
"Axiomatizing origami planes", in *Dick de Jongh on Intuitionistic and Provability Logics*
(eds. N. Bezhanishvili, R. Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer,
2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, p. 6 (the remark that a language with sorts for
points and lines may be read as a language with one sort). -/
@[instance_reducible]
def WuStructure.languageStructure (S : WuStructure Pt Ln) : language.Structure (Pt ⊕ Ln) where
  funMap f := Empty.elim f
  RelMap
    | .inc => fun v ↦ match v 0, v 1 with
      | .inl P, .inr ℓ => S.Inc P ℓ
      | _, _ => False
    | .perp => fun v ↦ match v 0, v 1 with
      | .inr ℓ, .inr m => S.Perp ℓ m
      | _, _ => False

end FirstOrder

namespace WuStructure

variable {Pt Ln : Type*}

/-- **Parallel lines.** Lines $\ell$ and $m$ of a $\tau_{wu}$-structure are parallel,
$\ell \parallel m$, if they are equal or have no common point: $\ell = m$, or no point $P$
satisfies $P \in \ell$ and $P \in m$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def Parallel (S : WuStructure Pt Ln) (ℓ m : Ln) : Prop :=
  ℓ = m ∨ ¬ ∃ P : Pt, S.Inc P ℓ ∧ S.Inc P m

/-- **Collinear points.** Points $A$, $B$, $C$ of a $\tau_{wu}$-structure are collinear if some
line $\ell$ satisfies $A \in \ell$, $B \in \ell$ and $C \in \ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def Collinear (S : WuStructure Pt Ln) (A B C : Pt) : Prop :=
  ∃ ℓ : Ln, S.Inc A ℓ ∧ S.Inc B ℓ ∧ S.Inc C ℓ

/-- **Isotropic lines.** A line $\ell$ of a $\tau_{wu}$-structure is isotropic if
$\ell \perp \ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def IsIsotropic (S : WuStructure Pt Ln) (ℓ : Ln) : Prop :=
  S.Perp ℓ ℓ

/-- **A step of the construction in the infinity schema.** For a line $\ell$ and points $B$,
$C$, $P$, $Q$ of a $\tau_{wu}$-structure, the step from $P$ to $Q$ holds if $Q \in \ell$ and
there are lines $k$ and $m$ with $C \in k$, $Q \in k$, $P \in m$, $B \in m$ and
$k \parallel m$. That is, $Q$ lies on $\ell$ and on a line through $C$ parallel to a line through
$P$ and $B$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def InfLinesStep (S : WuStructure Pt Ln) (ℓ : Ln) (B C P Q : Pt) : Prop :=
  S.Inc Q ℓ ∧ ∃ k m : Ln, S.Inc C k ∧ S.Inc Q k ∧ S.Inc P m ∧ S.Inc B m ∧ S.Parallel k m

/-- **The infinity axiom schema (InfLines).** One condition for each pair of indices $1 \le i < j$:
for all points $A$, $B$, $C$ that are not collinear, all lines $\ell$ and $m$ with $A \in \ell$,
$B \notin \ell$, $C \notin \ell$, $B \in m$, $C \in m$ and $m \parallel \ell$ (so
$BC \parallel \ell$), and all points $A_1, \dots, A_j$ such that $A_1$ lies on $\ell$ and on a line
through $C$ parallel to a line through $A$ and $B$ and, for $1 \le n < j$, $A_{n+1}$ lies on $\ell$
and on a line through $C$ parallel to a line through $A_n$ and $B$, we have $A_i \ne A_j$. The
points $A_n$ are the values $a(n)$ of a sequence $a$ of points, whose other values do not matter.

The source prints the schema without the hypothesis $BC \parallel \ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def InfLines (S : WuStructure Pt Ln) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → ∀ (A B C : Pt) (ℓ m : Ln), ¬ S.Collinear A B C → S.Inc A ℓ →
    ¬ S.Inc B ℓ → ¬ S.Inc C ℓ → S.Inc B m → S.Inc C m → S.Parallel m ℓ → ∀ a : ℕ → Pt,
      S.InfLinesStep ℓ B C A (a 1) →
      (∀ n : ℕ, 1 ≤ n → n < j → S.InfLinesStep ℓ B C (a n) (a (n + 1))) → a i ≠ a j

/-- **The infinity schema as the source prints it.** The infinity axiom schema (InfLines) without
the hypothesis $BC \parallel \ell$: for each pair of indices $1 \le i < j$, for all points $A$, $B$,
$C$ that are not collinear, every line $\ell$ with $A \in \ell$, $B \notin \ell$ and
$C \notin \ell$, and all points $A_1, \dots, A_j$ such that $A_1$ lies on $\ell$ and on a line
through $C$ parallel to a line through $A$ and $B$ and, for $1 \le n < j$, $A_{n+1}$ lies on $\ell$
and on a line through $C$ parallel to a line through $A_n$ and $B$, we have $A_i \ne A_j$. The
points $A_n$ are the values $a(n)$ of a sequence $a$ of points, whose other values do not matter.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def PrintedInfLines (S : WuStructure Pt Ln) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → ∀ (A B C : Pt) (ℓ : Ln), ¬ S.Collinear A B C → S.Inc A ℓ →
    ¬ S.Inc B ℓ → ¬ S.Inc C ℓ → ∀ a : ℕ → Pt, S.InfLinesStep ℓ B C A (a 1) →
      (∀ n : ℕ, 1 ≤ n → n < j → S.InfLinesStep ℓ B C (a n) (a (n + 1))) → a i ≠ a j

/-- **Symmetric point of a point with respect to a point.** In a $\tau_{wu}$-structure, the point
$C$ is the symmetric point of $A$ with respect to $B$ if either $A = B$ and $C = A$, or $A \ne B$
and $C$ comes out of the following construction for some choices: a line $\ell$ with
$A, B \in \ell$; a point $E \notin \ell$; a line $k \ni E$ with $k \parallel \ell$; a line $m$
with $A, E \in m$; a line $k' \ni B$ with $k' \parallel m$; a point $D$ on $k$ and $k'$; a line
$n$ with $E, B \in n$; a line $k'' \ni D$ with $k'' \parallel n$; and $C$ on $\ell$ and $k''$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def IsSymmetricPoint (S : WuStructure Pt Ln) (A B C : Pt) : Prop :=
  (A = B ∧ C = A) ∨
    (A ≠ B ∧ ∃ (ℓ k m k' n k'' : Ln) (E D : Pt), S.Inc A ℓ ∧ S.Inc B ℓ ∧ ¬ S.Inc E ℓ ∧
      S.Inc E k ∧ S.Parallel k ℓ ∧ S.Inc A m ∧ S.Inc E m ∧ S.Inc B k' ∧ S.Parallel k' m ∧
      S.Inc D k ∧ S.Inc D k' ∧ S.Inc E n ∧ S.Inc B n ∧ S.Inc D k'' ∧ S.Parallel k'' n ∧
      S.Inc C ℓ ∧ S.Inc C k'')

/-- **Midpoint.** In a $\tau_{wu}$-structure, the point $M$ is the midpoint of $A$ and $B$ if either
$A = B$ and $M = A$, or $A \ne B$ and $M$ comes out of the following construction for some choices:
a line $\ell$ with $A, B \in \ell$; a line $\ell' \ne \ell$ with $A \in \ell'$; a point
$M' \in \ell'$ with $M' \ne A$; a symmetric point $B'$ of $A$ with respect to $M'$; a line $n$ with
$B', B \in n$; a line $k \ni M'$ with $k \parallel n$; and $M$ on $\ell$ and $k$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def IsMidpoint (S : WuStructure Pt Ln) (A B M : Pt) : Prop :=
  (A = B ∧ M = A) ∨
    (A ≠ B ∧ ∃ (ℓ ℓ' n k : Ln) (M' B' : Pt), S.Inc A ℓ ∧ S.Inc B ℓ ∧ ℓ' ≠ ℓ ∧ S.Inc A ℓ' ∧
      S.Inc M' ℓ' ∧ M' ≠ A ∧ S.IsSymmetricPoint A M' B' ∧ S.Inc B' n ∧ S.Inc B n ∧
      S.Inc M' k ∧ S.Parallel k n ∧ S.Inc M ℓ ∧ S.Inc M k)

/-- **Perpendicular bisector.** In a $\tau_{wu}$-structure, the line $\ell$ is the perpendicular
bisector of the points $A$ and $B$ if $A \ne B$ and $\ell$ passes through a midpoint of $A$ and $B$
and is perpendicular to the line $AB$: there are a point $M$ that is a midpoint of $A$ and $B$ and
a line $m$ with $A, B \in m$, $M \in \ell$ and $m \perp \ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def IsPerpendicularBisector (S : WuStructure Pt Ln) (A B : Pt) (ℓ : Ln) : Prop :=
  A ≠ B ∧ ∃ (M : Pt) (m : Ln), S.IsMidpoint A B M ∧ S.Inc A m ∧ S.Inc B m ∧ S.Inc M ℓ ∧
    S.Perp m ℓ

/-- **Symmetric point with respect to a line.** In a $\tau_{wu}$-structure,
$\mathit{Sym}(A, \ell, B)$, which says that $A$ and $B$ are mirror images of each other in the line
$\ell$, holds if $\ell$ is the perpendicular bisector of $A$ and $B$, or if $A = B$ and
$A \in \ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def Sym (S : WuStructure Pt Ln) (A : Pt) (ℓ : Ln) (B : Pt) : Prop :=
  S.IsPerpendicularBisector A B ℓ ∨ (A = B ∧ S.Inc A ℓ)

/-- **Symmetric line.** In a $\tau_{wu}$-structure, the line $\ell_2$ is the symmetric line of the
line $\ell_1$ with respect to the line $\ell$ if $\ell$ is not isotropic ($\ell \not\perp \ell$) and
$\ell_2$ is the unique line containing every point $B$ with $\mathit{Sym}(B, \ell, A)$ for some
$A \in \ell_1$: a line $m$ contains all these points if and only if $m = \ell_2$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def IsSymmetricLine (S : WuStructure Pt Ln) (ℓ₁ ℓ ℓ₂ : Ln) : Prop :=
  ¬ S.IsIsotropic ℓ ∧ ∀ m : Ln, (∀ A B : Pt, S.Inc A ℓ₁ → S.Sym B ℓ A → S.Inc B m) ↔ m = ℓ₂

/-- **Symmetric axis.** In a $\tau_{wu}$-structure, the line $\ell$ is a symmetric axis of the
lines $\ell_1$ and $\ell_2$ if $\ell_2$ is the symmetric line of $\ell_1$ with respect to $\ell$
(in particular $\ell$ is not isotropic).

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
def IsSymmetricAxis (S : WuStructure Pt Ln) (ℓ ℓ₁ ℓ₂ : Ln) : Prop :=
  S.IsSymmetricLine ℓ₁ ℓ ℓ₂

/-- **Metric Wu planes.** We call a $\tau_{wu}$-structure a metric Wu plane when all of the axioms
below hold in it. A triangle $ABC$ is a triple of points that are not collinear (no line contains
all three), and a line $XY$ through points $X \ne Y$ is any line $\ell$ with $X \in \ell$ and
$Y \in \ell$.

* (I-1): any two distinct points lie on a unique line.
* (I-2): each line has at least two distinct points on it.
* (I-3): there are three distinct points that are not collinear.
* (ParAx): for every line $\ell$ and point $A \notin \ell$, exactly one line through $A$ has no
  point in common with $\ell$.
* (InfLines): the infinity axiom schema (InfLines), with the hypothesis $BC \parallel \ell$ that
  the schema as the source prints it lacks.
* (De-1): for triangles $ABC$ and $A'B'C'$ with $A \ne A'$, $B \ne B'$ and $C \ne C'$, if
  $AB \parallel A'B'$, $AC \parallel A'C'$ and $BC \parallel B'C'$, then the lines $AA'$, $BB'$,
  $CC'$ are pairwise parallel or have a common point.
* (De-2): for triangles $ABC$ and $A'B'C'$ with $A \ne A'$, $B \ne B'$ and $C \ne C'$, if
  $AB \parallel A'B'$ and $AC \parallel A'C'$, and the lines $AA'$, $BB'$, $CC'$ are pairwise
  distinct and either have a common point or are pairwise parallel, then $BC \parallel B'C'$.
* (O-1): $\ell_1 \perp \ell_2$ if and only if $\ell_2 \perp \ell_1$.
* (O-2): for every point $O$ and line $\ell_1$, exactly one line $\ell_2$ satisfies
  $\ell_1 \perp \ell_2$ and $O \in \ell_2$.
* (O-3): if $\ell_1 \perp \ell_2$ and $\ell_1 \perp \ell_3$, then $\ell_2 \parallel \ell_3$.
* (O-4): through every point passes a line $\ell$ with $\ell \not\perp \ell$, that is, a line that
  is not isotropic.
* (O-5): for every triangle $ABC$, the three altitudes have a common point; the altitude through
  $A$ is a line $h$ with $A \in h$ and $BC \perp h$, and likewise for $B$ and $C$.
* (AxSymAx): any two lines $\ell_1$, $\ell_2$ that are not isotropic and have a common point have
  a symmetric axis.

Here two lines are parallel ($\parallel$) when they are equal or have no common point.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
structure IsMetricWuPlane (S : WuStructure Pt Ln) : Prop where
  /-- (I-1): any two distinct points lie on a unique line. -/
  exists_unique_line : ∀ A B : Pt, A ≠ B → ∃! ℓ : Ln, S.Inc A ℓ ∧ S.Inc B ℓ
  /-- (I-2): each line has at least two distinct points on it. -/
  exists_two_points : ∀ ℓ : Ln, ∃ A B : Pt, A ≠ B ∧ S.Inc A ℓ ∧ S.Inc B ℓ
  /-- (I-3): there are three distinct points that are not collinear. -/
  exists_noncollinear : ∃ A B C : Pt, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ¬ S.Collinear A B C
  /-- (ParAx): through a point not on a line passes exactly one line that does not meet it. -/
  exists_unique_parallel : ∀ (ℓ : Ln) (A : Pt), ¬ S.Inc A ℓ →
    ∃! m : Ln, S.Inc A m ∧ ¬ ∃ P : Pt, S.Inc P m ∧ S.Inc P ℓ
  /-- (InfLines): the infinity axiom schema. -/
  infLines : S.InfLines
  /-- (De-1): the first axiom of Desargues. -/
  desargues_one : ∀ (A B C A' B' C' : Pt) (a b c a' b' c' p q r : Ln),
    ¬ S.Collinear A B C → ¬ S.Collinear A' B' C' → A ≠ A' → B ≠ B' → C ≠ C' →
    S.Inc B a → S.Inc C a → S.Inc A b → S.Inc C b → S.Inc A c → S.Inc B c →
    S.Inc B' a' → S.Inc C' a' → S.Inc A' b' → S.Inc C' b' → S.Inc A' c' → S.Inc B' c' →
    S.Inc A p → S.Inc A' p → S.Inc B q → S.Inc B' q → S.Inc C r → S.Inc C' r →
    S.Parallel c c' → S.Parallel b b' → S.Parallel a a' →
    (S.Parallel p q ∧ S.Parallel q r ∧ S.Parallel p r) ∨
      ∃ O : Pt, S.Inc O p ∧ S.Inc O q ∧ S.Inc O r
  /-- (De-2): the second axiom of Desargues. -/
  desargues_two : ∀ (A B C A' B' C' : Pt) (a b c a' b' c' p q r : Ln),
    ¬ S.Collinear A B C → ¬ S.Collinear A' B' C' → A ≠ A' → B ≠ B' → C ≠ C' →
    S.Inc B a → S.Inc C a → S.Inc A b → S.Inc C b → S.Inc A c → S.Inc B c →
    S.Inc B' a' → S.Inc C' a' → S.Inc A' b' → S.Inc C' b' → S.Inc A' c' → S.Inc B' c' →
    S.Inc A p → S.Inc A' p → S.Inc B q → S.Inc B' q → S.Inc C r → S.Inc C' r →
    S.Parallel c c' → S.Parallel b b' → p ≠ q → q ≠ r → p ≠ r →
    ((∃ O : Pt, S.Inc O p ∧ S.Inc O q ∧ S.Inc O r) ∨
      (S.Parallel p q ∧ S.Parallel q r ∧ S.Parallel p r)) →
    S.Parallel a a'
  /-- (O-1): orthogonality is symmetric. -/
  perp_comm : ∀ ℓ₁ ℓ₂ : Ln, S.Perp ℓ₁ ℓ₂ ↔ S.Perp ℓ₂ ℓ₁
  /-- (O-2): through every point passes exactly one line orthogonal to a given line. -/
  exists_unique_perp : ∀ (O : Pt) (ℓ₁ : Ln), ∃! ℓ₂ : Ln, S.Perp ℓ₁ ℓ₂ ∧ S.Inc O ℓ₂
  /-- (O-3): two lines orthogonal to the same line are parallel. -/
  parallel_of_perp : ∀ ℓ₁ ℓ₂ ℓ₃ : Ln, S.Perp ℓ₁ ℓ₂ → S.Perp ℓ₁ ℓ₃ → S.Parallel ℓ₂ ℓ₃
  /-- (O-4): through every point passes a line that is not isotropic. -/
  exists_not_isotropic : ∀ O : Pt, ∃ ℓ : Ln, S.Inc O ℓ ∧ ¬ S.IsIsotropic ℓ
  /-- (O-5): the three altitudes of a triangle have a common point. -/
  altitudes_concurrent : ∀ (A B C : Pt) (a b c hA hB hC : Ln), ¬ S.Collinear A B C →
    S.Inc B a → S.Inc C a → S.Inc A b → S.Inc C b → S.Inc A c → S.Inc B c →
    S.Inc A hA → S.Perp a hA → S.Inc B hB → S.Perp b hB → S.Inc C hC → S.Perp c hC →
    ∃ H : Pt, S.Inc H hA ∧ S.Inc H hB ∧ S.Inc H hC
  /-- (AxSymAx): two non-isotropic lines with a common point have a symmetric axis. -/
  exists_isSymmetricAxis : ∀ ℓ₁ ℓ₂ : Ln, (∃ P : Pt, S.Inc P ℓ₁ ∧ S.Inc P ℓ₂) →
    ¬ S.IsIsotropic ℓ₁ → ¬ S.IsIsotropic ℓ₂ → ∃ ℓ : Ln, S.IsSymmetricAxis ℓ ℓ₁ ℓ₂

/-- **Folds.** In a $\tau_{wu}$-structure, the line $m$ is a fold placing the point $P$ onto the
line $\ell$ if the symmetric point of $P$ with respect to $m$ lies on $\ell$: some point $Q$
satisfies $\mathit{Sym}(Q, m, P)$ and $Q \in \ell$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
def IsFoldOnto (S : WuStructure Pt Ln) (m : Ln) (P : Pt) (ℓ : Ln) : Prop :=
  ∃ Q : Pt, S.Sym Q m P ∧ S.Inc Q ℓ

/-- **The origami axiom (H*6).** A $\tau_{wu}$-structure satisfies (H*6) if for all points $P_1$,
$P_2$ and lines $\ell_1$, $\ell_2$ with $P_1 \notin \ell_1$, $P_2 \notin \ell_2$,
$\ell_1 \not\parallel \ell_2$, and $P_1 \ne P_2$ or $\ell_1 \ne \ell_2$, some line $m$ is both a
fold placing $P_1$ onto $\ell_1$ and a fold placing $P_2$ onto $\ell_2$. Here two lines
are parallel ($\parallel$) when they are equal or have no common point.

Read with a $\parallel$ that excludes equal lines, the source's (H*6) also applies when
$\ell_1 = \ell_2$ and $P_1 \ne P_2$, a case this axiom leaves out.

Source claims: the source words (H*6) with the same conditions as here (Section 9, p. 26). Its
(O-3) (Section 2, p. 7) offers $\ell_2 \parallel \ell_3$ and $\ell_2 = \ell_3$ as two separate
alternatives, which points to a $\parallel$ that excludes equal lines. Its Section 4 (p. 12)
instead counts equal lines as parallel, both in its definition of slopes and in its Lemma 3 (i),
by which two lines have the same slope exactly when they are parallel.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
def AxiomH6 (S : WuStructure Pt Ln) : Prop :=
  ∀ (P₁ P₂ : Pt) (ℓ₁ ℓ₂ : Ln), ¬ S.Inc P₁ ℓ₁ → ¬ S.Inc P₂ ℓ₂ → ¬ S.Parallel ℓ₁ ℓ₂ →
    (P₁ ≠ P₂ ∨ ℓ₁ ≠ ℓ₂) → ∃ m : Ln, S.IsFoldOnto m P₁ ℓ₁ ∧ S.IsFoldOnto m P₂ ℓ₂

/-- **The clause on distinct points or lines in (H*6) is idle.** A $\tau_{wu}$-structure satisfies
(H*6) if and only if for all points $P_1$, $P_2$ and lines $\ell_1$, $\ell_2$ with
$P_1 \notin \ell_1$, $P_2 \notin \ell_2$ and $\ell_1 \not\parallel \ell_2$ (where equal lines count
as parallel), some line $m$ is both a fold placing $P_1$ onto $\ell_1$ and a fold placing $P_2$ onto
$\ell_2$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 9 ((H*5), (H*6), the relation Closer, Definitions 10 and 12). -/
theorem axiomH6_iff (S : WuStructure Pt Ln) :
    S.AxiomH6 ↔ ∀ (P₁ P₂ : Pt) (ℓ₁ ℓ₂ : Ln), ¬ S.Inc P₁ ℓ₁ → ¬ S.Inc P₂ ℓ₂ →
      ¬ S.Parallel ℓ₁ ℓ₂ → ∃ m : Ln, S.IsFoldOnto m P₁ ℓ₁ ∧ S.IsFoldOnto m P₂ ℓ₂ :=
  ⟨fun h P₁ P₂ ℓ₁ ℓ₂ h₁ h₂ h₁₂ ↦ h P₁ P₂ ℓ₁ ℓ₂ h₁ h₂ h₁₂ (Or.inr fun e ↦ h₁₂ (Or.inl e)),
    fun h P₁ P₂ ℓ₁ ℓ₂ h₁ h₂ h₁₂ _ ↦ h P₁ P₂ ℓ₁ ℓ₂ h₁ h₂ h₁₂⟩

/-- **No metric Wu plane satisfies the printed infinity schema.** No metric Wu plane satisfies
the schema (InfLines) as the source prints it, without the hypothesis $BC \parallel \ell$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 2, on axiomatic geometry (the vocabularies, the axioms and Definitions 1–3, with the
symmetric-point, midpoint and symmetric-axis constructions). -/
theorem IsMetricWuPlane.not_printedInfLines {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) :
    ¬ S.PrintedInfLines := by
  -- For non-collinear `A`, `B`, `A₁`, let `C` be the fourth vertex of the parallelogram
  -- `A B A₁ C` and `ℓ = AA₁`: the construction gives `A₁`, `A`, `A₁`. Only (I-1), (I-3) and
  -- (ParAx) are used.
  intro hP
  obtain ⟨A, B, A₁, hAB, hAA₁, hBA₁, hcol⟩ := hS.exists_noncollinear
  obtain ⟨c, ⟨hAc, hBc⟩, hc⟩ := hS.exists_unique_line A B hAB
  obtain ⟨ℓ, ⟨hAℓ, hA₁ℓ⟩, -⟩ := hS.exists_unique_line A A₁ hAA₁
  obtain ⟨b, ⟨hBb, hA₁b⟩, -⟩ := hS.exists_unique_line B A₁ hBA₁
  have hA₁c : ¬ S.Inc A₁ c := fun h ↦ hcol ⟨c, hAc, hBc, h⟩
  have hAb : ¬ S.Inc A b := fun h ↦ hcol ⟨b, h, hBb, hA₁b⟩
  have hBℓ : ¬ S.Inc B ℓ := fun h ↦ hcol ⟨ℓ, hAℓ, h, hA₁ℓ⟩
  -- `k` is the line through `A₁` parallel to `c = AB`, and `d` the line through `A` parallel to
  -- `b = BA₁`; their common point `C` is the fourth vertex of the parallelogram `A B A₁ C`.
  obtain ⟨k, ⟨hA₁k, hkc⟩, -⟩ := hS.exists_unique_parallel c A₁ hA₁c
  obtain ⟨d, ⟨hAd, hdb⟩, -⟩ := hS.exists_unique_parallel b A hAb
  have hAk : ¬ S.Inc A k := fun h ↦ hkc ⟨A, h, hAc⟩
  obtain ⟨C, hCk, hCd⟩ : ∃ C, S.Inc C k ∧ S.Inc C d := by
    by_contra hkd
    obtain ⟨p, -, hp⟩ := hS.exists_unique_parallel k A hAk
    have hd : d = p := hp d ⟨hAd, fun ⟨P, hPd, hPk⟩ ↦ hkd ⟨P, hPk, hPd⟩⟩
    have hc' : c = p := hp c ⟨hAc, fun ⟨P, hPc, hPk⟩ ↦ hkc ⟨P, hPk, hPc⟩⟩
    exact hdb ⟨B, hd.trans hc'.symm ▸ hBc, hBb⟩
  have hABC : ¬ S.Collinear A B C := by
    rintro ⟨L, hAL, hBL, hCL⟩
    exact hkc ⟨C, hCk, hc L ⟨hAL, hBL⟩ ▸ hCL⟩
  have hCℓ : ¬ S.Inc C ℓ := by
    intro hCℓ
    by_cases hCA₁ : C = A₁
    · exact hdb ⟨A₁, hCA₁ ▸ hCd, hA₁b⟩
    · obtain ⟨L, -, hL⟩ := hS.exists_unique_line C A₁ hCA₁
      exact hAk ((hL k ⟨hCk, hA₁k⟩).trans (hL ℓ ⟨hCℓ, hA₁ℓ⟩).symm ▸ hAℓ)
  have step₁ : S.InfLinesStep ℓ B C A A₁ := ⟨hA₁ℓ, k, c, hCk, hA₁k, hAc, hBc, Or.inr hkc⟩
  have step₂ : S.InfLinesStep ℓ B C A₁ A := ⟨hAℓ, d, b, hCd, hAd, hA₁b, hBb, Or.inr hdb⟩
  refine hP 1 3 le_rfl (by decide) A B C ℓ hABC hAℓ hBℓ hCℓ
    (fun n ↦ if n % 2 = 1 then A₁ else A) step₁ (fun n hn hn3 ↦ ?_) rfl
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · exact step₂
  · exact step₁

open FirstOrder Language in
/-- **Points and lines are definable from incidence.** In the one-sorted structure of a metric Wu
plane, on the disjoint union of its points and lines, an element $x$ is a point if and only if the
incidence symbol holds of $(x, y)$ for some element $y$, and an element $y$ is a line if and only if
the incidence symbol holds of $(x, y)$ for some element $x$: a point is an element $P$ with
$\exists \ell\, (P \in \ell)$, and a line an element $\ell$ with $\exists P\, (P \in \ell)$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
theorem IsMetricWuPlane.sorts_definable {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) :
    (∀ x : Pt ⊕ Ln, (∃ P : Pt, x = .inl P) ↔
      ∃ y, @Structure.RelMap language _ S.languageStructure 2 .inc ![x, y]) ∧
    (∀ y : Pt ⊕ Ln, (∃ ℓ : Ln, y = .inr ℓ) ↔
      ∃ x, @Structure.RelMap language _ S.languageStructure 2 .inc ![x, y]) := by
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨P, rfl⟩
    obtain ⟨ℓ, hPℓ, -⟩ := hS.exists_not_isotropic P
    exact ⟨.inr ℓ, hPℓ⟩
  · rintro ⟨y, h⟩
    rcases x with P | ℓ
    · exact ⟨P, rfl⟩
    · rcases y with Q | m <;> exact h.elim
  · rintro ⟨ℓ, rfl⟩
    obtain ⟨P, -, -, hPℓ, -⟩ := hS.exists_two_points ℓ
    exact ⟨.inl P, hPℓ⟩
  · rintro ⟨x, h⟩
    rcases y with P | ℓ
    · rcases x with Q | m <;> exact h.elim
    · exact ⟨ℓ, rfl⟩

/-! ### The symmetric point does not depend on the choices -/

section SymmetricPoint

variable {S : WuStructure Pt Ln}

-- Parallelism is symmetric.
theorem Parallel.symm {ℓ m : Ln} (h : S.Parallel ℓ m) : S.Parallel m ℓ :=
  Or.imp Eq.symm (fun h' ⟨P, hm, hℓ⟩ ↦ h' ⟨P, hℓ, hm⟩) h

-- Parallel lines with a common point are equal.
theorem Parallel.eq_of_inc {ℓ m : Ln} {P : Pt} (h : S.Parallel ℓ m) (hℓ : S.Inc P ℓ)
    (hm : S.Inc P m) : ℓ = m :=
  Or.resolve_right h fun h' ↦ h' ⟨P, hℓ, hm⟩

-- Distinct parallel lines have no common point.
theorem Parallel.not_inc_of_ne {ℓ m : Ln} {P : Pt} (h : S.Parallel ℓ m) (hne : ℓ ≠ m)
    (hℓ : S.Inc P ℓ) : ¬ S.Inc P m :=
  fun hm ↦ hne (h.eq_of_inc hℓ hm)

-- Lines that are not parallel have a common point.
theorem exists_inc_of_not_parallel {ℓ m : Ln} (h : ¬ S.Parallel ℓ m) :
    ∃ P : Pt, S.Inc P ℓ ∧ S.Inc P m :=
  Classical.byContradiction fun h' ↦ h (Or.inr h')

namespace IsMetricWuPlane

-- Through every point passes a line parallel to a given line.
theorem exists_parallel (hS : S.IsMetricWuPlane) (ℓ : Ln) (P : Pt) :
    ∃ k : Ln, S.Inc P k ∧ S.Parallel k ℓ := by
  by_cases hP : S.Inc P ℓ
  · exact ⟨ℓ, hP, Or.inl rfl⟩
  · obtain ⟨k, ⟨hPk, hk⟩, -⟩ := hS.exists_unique_parallel ℓ P hP
    exact ⟨k, hPk, Or.inr hk⟩

-- Through every point passes at most one line parallel to a given line.
theorem parallel_eq (hS : S.IsMetricWuPlane) {ℓ k k' : Ln} {P : Pt} (hk : S.Inc P k)
    (hk' : S.Inc P k') (h : S.Parallel k ℓ) (h' : S.Parallel k' ℓ) : k = k' := by
  by_cases hP : S.Inc P ℓ
  · rw [h.eq_of_inc hk hP, h'.eq_of_inc hk' hP]
  · have hne : k ≠ ℓ := fun e ↦ hP (e ▸ hk)
    have hne' : k' ≠ ℓ := fun e ↦ hP (e ▸ hk')
    exact (hS.exists_unique_parallel ℓ P hP).unique ⟨hk, Or.resolve_left h hne⟩
      ⟨hk', Or.resolve_left h' hne'⟩

-- Parallelism is transitive.
theorem parallel_trans (hS : S.IsMetricWuPlane) {ℓ m n : Ln} (h₁ : S.Parallel ℓ m)
    (h₂ : S.Parallel m n) : S.Parallel ℓ n := by
  by_cases e : ℓ = n
  · exact Or.inl e
  · exact Or.inr fun ⟨P, hℓ, hn⟩ ↦ e (hS.parallel_eq hℓ hn h₁ h₂.symm)

-- The construction of the symmetric point of `A` with respect to `B` with its choices fixed: the
-- line `ℓ` through `A` and `B`, the point `E` off `ℓ`, the line `k` through `E` parallel to `ℓ`,
-- the line `m` through `A` and `E`, the line `k'` through `B` parallel to `m`, the point `D` on
-- `k` and `k'`, the line `n` through `E` and `B`, the line `k''` through `D` parallel to `n`, and
-- the point `C` on `ℓ` and `k''`.
private structure Construction (S : WuStructure Pt Ln) (A B C E D : Pt) (ℓ k m k' n k'' : Ln) :
    Prop where
  hAℓ : S.Inc A ℓ
  hBℓ : S.Inc B ℓ
  hEℓ : ¬ S.Inc E ℓ
  hEk : S.Inc E k
  hkℓ : S.Parallel k ℓ
  hAm : S.Inc A m
  hEm : S.Inc E m
  hBk' : S.Inc B k'
  hk'm : S.Parallel k' m
  hDk : S.Inc D k
  hDk' : S.Inc D k'
  hEn : S.Inc E n
  hBn : S.Inc B n
  hDk'' : S.Inc D k''
  hk''n : S.Parallel k'' n
  hCℓ : S.Inc C ℓ
  hCk'' : S.Inc C k''

-- The points and lines of a construction are in general position.
private theorem Construction.facts (hS : S.IsMetricWuPlane) {A B C E D : Pt}
    {ℓ k m k' n k'' : Ln} (hAB : A ≠ B) (h : Construction S A B C E D ℓ k m k' n k'') :
    E ≠ A ∧ E ≠ B ∧ k ≠ ℓ ∧ ¬ S.Inc B m ∧ ¬ S.Inc D ℓ ∧ D ≠ E ∧ ¬ S.Inc D n ∧ C ≠ B ∧
      k'' ≠ ℓ ∧ k' ≠ m := by
  have hEA : E ≠ A := fun e ↦ h.hEℓ (e ▸ h.hAℓ)
  have hEB : E ≠ B := fun e ↦ h.hEℓ (e ▸ h.hBℓ)
  have hkℓ : k ≠ ℓ := fun e ↦ h.hEℓ (e ▸ h.hEk)
  have hBm : ¬ S.Inc B m := fun hBm ↦
    h.hEℓ ((hS.exists_unique_line _ _ hAB).unique ⟨h.hAm, hBm⟩ ⟨h.hAℓ, h.hBℓ⟩ ▸ h.hEm)
  have hDℓ : ¬ S.Inc D ℓ := h.hkℓ.not_inc_of_ne hkℓ h.hDk
  have hk'm : k' ≠ m := fun e ↦ hBm (e ▸ h.hBk')
  have hDE : D ≠ E := fun e ↦ h.hk'm.not_inc_of_ne hk'm h.hDk' (e ▸ h.hEm)
  have hDn : ¬ S.Inc D n := fun hDn ↦
    h.hkℓ.not_inc_of_ne hkℓ
      ((hS.exists_unique_line _ _ hDE).unique ⟨hDn, h.hEn⟩ ⟨h.hDk, h.hEk⟩ ▸ h.hBn) h.hBℓ
  have hk''n : k'' ≠ n := fun e ↦ hDn (e ▸ h.hDk'')
  have hCB : C ≠ B := fun e ↦ h.hk''n.not_inc_of_ne hk''n (e ▸ h.hCk'') h.hBn
  have hk''ℓ : k'' ≠ ℓ := fun e ↦ hDℓ (e ▸ h.hDk'')
  exact ⟨hEA, hEB, hkℓ, hBm, hDℓ, hDE, hDn, hCB, hk''ℓ, hk'm⟩

-- For two constructions whose second point `E₂` is off the line `k₁` through the first point `E₁`
-- parallel to `AB`, the line `E₁E₂` is parallel to the line `D₁D₂`.
private theorem Construction.parallel (hS : S.IsMetricWuPlane) {A B C₁ C₂ E₁ D₁ E₂ D₂ : Pt}
    {ℓ₁ k₁ m₁ k₁' n₁ k₁'' ℓ₂ k₂ m₂ k₂' n₂ k₂'' : Ln} (hAB : A ≠ B)
    (h₁ : Construction S A B C₁ E₁ D₁ ℓ₁ k₁ m₁ k₁' n₁ k₁'')
    (h₂ : Construction S A B C₂ E₂ D₂ ℓ₂ k₂ m₂ k₂' n₂ k₂'') (hE : ¬ S.Inc E₂ k₁) {p q : Ln}
    (hE₁p : S.Inc E₁ p) (hE₂p : S.Inc E₂ p) (hD₁q : S.Inc D₁ q) (hD₂q : S.Inc D₂ q) :
    S.Parallel p q := by
  obtain ⟨hE₁A, -, hk₁ℓ, -, hD₁ℓ, hD₁E₁, -, -, -, -⟩ := h₁.facts hS hAB
  obtain ⟨hE₂A, -, hk₂ℓ, -, hD₂ℓ, hD₂E₂, -, -, -, -⟩ := h₂.facts hS hAB
  have hℓ : ℓ₂ = ℓ₁ := (hS.exists_unique_line _ _ hAB).unique ⟨h₂.hAℓ, h₂.hBℓ⟩ ⟨h₁.hAℓ, h₁.hBℓ⟩
  subst hℓ
  have hE₁E₂ : E₁ ≠ E₂ := fun e ↦ hE (e ▸ h₁.hEk)
  have hk₁k₂ : k₁ ≠ k₂ := fun e ↦ hE (e ▸ h₂.hEk)
  have hD₁D₂ : D₁ ≠ D₂ := fun e ↦ hk₁k₂ (hS.parallel_eq h₁.hDk (e ▸ h₂.hDk) h₁.hkℓ h₂.hkℓ)
  by_cases hEm : S.Inc E₂ m₁
  · -- `E₂` on the line `AE₁`: then `p = AE₁` and `q` is the line through `B` parallel to it.
    have hp : p = m₁ := (hS.exists_unique_line _ _ hE₁E₂).unique ⟨hE₁p, hE₂p⟩ ⟨h₁.hEm, hEm⟩
    have hm : m₂ = m₁ := (hS.exists_unique_line _ _ hE₂A.symm).unique ⟨h₂.hAm, h₂.hEm⟩ ⟨h₁.hAm, hEm⟩
    have hk' : k₂' = k₁' := hS.parallel_eq h₂.hBk' h₁.hBk' (hm ▸ h₂.hk'm) h₁.hk'm
    have hq : q = k₁' :=
      (hS.exists_unique_line _ _ hD₁D₂).unique ⟨hD₁q, hD₂q⟩ ⟨h₁.hDk', hk' ▸ h₂.hDk'⟩
    rw [hp, hq]
    exact h₁.hk'm.symm
  · -- Otherwise (De-2) applies to the triangles `A E₁ E₂` and `B D₁ D₂`.
    have hAE₁E₂ : ¬ S.Collinear A E₁ E₂ := by
      rintro ⟨L, hAL, hE₁L, hE₂L⟩
      exact hEm ((hS.exists_unique_line _ _ hE₁A.symm).unique ⟨hAL, hE₁L⟩ ⟨h₁.hAm, h₁.hEm⟩ ▸ hE₂L)
    have hBD₁D₂ : ¬ S.Collinear B D₁ D₂ := by
      rintro ⟨L, hBL, hD₁L, hD₂L⟩
      have hBD₁ : B ≠ D₁ := fun e ↦ hD₁ℓ (e ▸ h₁.hBℓ)
      have hBD₂ : B ≠ D₂ := fun e ↦ hD₂ℓ (e ▸ h₂.hBℓ)
      have hL : L = k₁' := (hS.exists_unique_line _ _ hBD₁).unique ⟨hBL, hD₁L⟩ ⟨h₁.hBk', h₁.hDk'⟩
      have hk' : k₁' = k₂' :=
        (hS.exists_unique_line _ _ hBD₂).unique ⟨h₁.hBk', hL ▸ hD₂L⟩ ⟨h₂.hBk', h₂.hDk'⟩
      have hk'm₂ : S.Parallel k₁' m₂ := hk' ▸ h₂.hk'm
      have hm : m₁ = m₂ := (hS.parallel_trans h₁.hk'm.symm hk'm₂).eq_of_inc h₁.hAm h₂.hAm
      exact hEm (hm ▸ h₂.hEm)
    exact hS.desargues_two A E₁ E₂ B D₁ D₂ p m₂ m₁ q k₂' k₁' ℓ₂ k₁ k₂ hAE₁E₂ hBD₁D₂ hAB
      hD₁E₁.symm hD₂E₂.symm hE₁p hE₂p h₂.hAm h₂.hEm h₁.hAm h₁.hEm hD₁q hD₂q h₂.hBk' h₂.hDk'
      h₁.hBk' h₁.hDk' h₁.hAℓ h₁.hBℓ h₁.hEk h₁.hDk h₂.hEk h₂.hDk h₁.hk'm.symm h₂.hk'm.symm
      hk₁ℓ.symm hk₁k₂ hk₂ℓ.symm
      (Or.inr ⟨h₁.hkℓ.symm, hS.parallel_trans h₁.hkℓ h₂.hkℓ.symm, h₂.hkℓ.symm⟩)

-- Two constructions whose second point `E₂` is off the line `k₁` through the first point `E₁`
-- parallel to `AB` give the same point.
private theorem Construction.eq (hS : S.IsMetricWuPlane) {A B C₁ C₂ E₁ D₁ E₂ D₂ : Pt}
    {ℓ₁ k₁ m₁ k₁' n₁ k₁'' ℓ₂ k₂ m₂ k₂' n₂ k₂'' : Ln} (hAB : A ≠ B)
    (h₁ : Construction S A B C₁ E₁ D₁ ℓ₁ k₁ m₁ k₁' n₁ k₁'')
    (h₂ : Construction S A B C₂ E₂ D₂ ℓ₂ k₂ m₂ k₂' n₂ k₂'') (hE : ¬ S.Inc E₂ k₁) : C₁ = C₂ := by
  obtain ⟨-, hE₁B, hk₁ℓ, -, hD₁ℓ, hD₁E₁, -, hC₁B, -, -⟩ := h₁.facts hS hAB
  obtain ⟨-, hE₂B, hk₂ℓ, -, hD₂ℓ, hD₂E₂, -, -, hk₂''ℓ, -⟩ := h₂.facts hS hAB
  have hℓ : ℓ₂ = ℓ₁ := (hS.exists_unique_line _ _ hAB).unique ⟨h₂.hAℓ, h₂.hBℓ⟩ ⟨h₁.hAℓ, h₁.hBℓ⟩
  subst hℓ
  have hE₁E₂ : E₁ ≠ E₂ := fun e ↦ hE (e ▸ h₁.hEk)
  have hk₁k₂ : k₁ ≠ k₂ := fun e ↦ hE (e ▸ h₂.hEk)
  have hD₁D₂ : D₁ ≠ D₂ := fun e ↦ hk₁k₂ (hS.parallel_eq h₁.hDk (e ▸ h₂.hDk) h₁.hkℓ h₂.hkℓ)
  obtain ⟨p, hE₁p, hE₂p⟩ := (hS.exists_unique_line _ _ hE₁E₂).exists
  obtain ⟨q, hD₁q, hD₂q⟩ := (hS.exists_unique_line _ _ hD₁D₂).exists
  have hpq : S.Parallel p q := h₁.parallel hS hAB h₂ hE hE₁p hE₂p hD₁q hD₂q
  -- It suffices that `C₁` lies on the line `k₂''` through `D₂` parallel to `E₂B`.
  suffices hC₁ : S.Inc C₁ k₂'' by
    by_contra hC
    exact hk₂''ℓ ((hS.exists_unique_line _ _ hC).unique ⟨hC₁, h₂.hCk''⟩ ⟨h₁.hCℓ, h₂.hCℓ⟩)
  by_cases hEn : S.Inc E₂ n₁
  · -- `E₂` on the line `E₁B`: then `D₂` is on the line `k₁''` through `D₁` parallel to it.
    have hn : n₂ = n₁ := (hS.exists_unique_line _ _ hE₂B).unique ⟨h₂.hEn, h₂.hBn⟩ ⟨hEn, h₁.hBn⟩
    have hp : p = n₁ := (hS.exists_unique_line _ _ hE₁E₂).unique ⟨hE₁p, hE₂p⟩ ⟨h₁.hEn, hEn⟩
    have hq : q = k₁'' := hS.parallel_eq hD₁q h₁.hDk'' (hp ▸ hpq.symm) h₁.hk''n
    have hk'' : k₂'' = k₁'' :=
      hS.parallel_eq h₂.hDk'' (hq ▸ hD₂q) (hn ▸ h₂.hk''n) h₁.hk''n
    exact hk'' ▸ h₁.hCk''
  · -- Otherwise (De-2) applies to the triangles `E₁ B E₂` and `D₁ C₁ D₂`.
    have hC₁D₂ : C₁ ≠ D₂ := fun e ↦ hD₂ℓ (e ▸ h₁.hCℓ)
    obtain ⟨r, hC₁r, hD₂r⟩ := (hS.exists_unique_line _ _ hC₁D₂).exists
    have hE₁BE₂ : ¬ S.Collinear E₁ B E₂ := by
      rintro ⟨L, hE₁L, hBL, hE₂L⟩
      exact hEn ((hS.exists_unique_line _ _ hE₁B).unique ⟨hE₁L, hBL⟩ ⟨h₁.hEn, h₁.hBn⟩ ▸ hE₂L)
    have hD₁C₁D₂ : ¬ S.Collinear D₁ C₁ D₂ := by
      rintro ⟨L, hD₁L, hC₁L, hD₂L⟩
      have hD₁C₁ : D₁ ≠ C₁ := fun e ↦ hD₁ℓ (e ▸ h₁.hCℓ)
      have hL : L = k₁'' :=
        (hS.exists_unique_line _ _ hD₁C₁).unique ⟨hD₁L, hC₁L⟩ ⟨h₁.hDk'', h₁.hCk''⟩
      have hq : q = k₁'' :=
        (hS.exists_unique_line _ _ hD₁D₂).unique ⟨hD₁q, hD₂q⟩ ⟨h₁.hDk'', hL ▸ hD₂L⟩
      have hpn : S.Parallel p n₁ := hS.parallel_trans hpq (hq ▸ h₁.hk''n)
      exact hEn (hpn.eq_of_inc hE₁p h₁.hEn ▸ hE₂p)
    have hn₂r : S.Parallel n₂ r := hS.desargues_two E₁ B E₂ D₁ C₁ D₂ n₂ p n₁ r q k₁'' k₁ ℓ₂ k₂
      hE₁BE₂ hD₁C₁D₂ hD₁E₁.symm hC₁B.symm hD₂E₂.symm h₂.hBn h₂.hEn hE₁p hE₂p h₁.hEn h₁.hBn
      hC₁r hD₂r hD₁q hD₂q h₁.hDk'' h₁.hCk'' h₁.hEk h₁.hDk h₁.hBℓ h₁.hCℓ h₂.hEk h₂.hDk
      h₁.hk''n.symm hpq hk₁ℓ hk₂ℓ.symm hk₁k₂
      (Or.inr ⟨h₁.hkℓ, h₂.hkℓ.symm, hS.parallel_trans h₁.hkℓ h₂.hkℓ.symm⟩)
    have hr : r = k₂'' := hS.parallel_eq hD₂r h₂.hDk'' hn₂r.symm h₂.hk''n
    exact hr ▸ hC₁r

-- For every point `E` off a line `ℓ` through `A` and `B`, the construction of the symmetric point
-- of `A` with respect to `B` through `E` can be carried out.
private theorem exists_construction (hS : S.IsMetricWuPlane) {A B E : Pt} {ℓ : Ln}
    (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hEℓ : ¬ S.Inc E ℓ) :
    ∃ (C D : Pt) (k m k' n k'' : Ln), Construction S A B C E D ℓ k m k' n k'' := by
  have hAE : A ≠ E := fun e ↦ hEℓ (e ▸ hAℓ)
  have hEB : E ≠ B := fun e ↦ hEℓ (e ▸ hBℓ)
  obtain ⟨k, hEk, hkℓ⟩ := hS.exists_parallel ℓ E
  obtain ⟨m, hAm, hEm⟩ := (hS.exists_unique_line _ _ hAE).exists
  obtain ⟨k', hBk', hk'm⟩ := hS.exists_parallel m B
  obtain ⟨D, hDk, hDk'⟩ := exists_inc_of_not_parallel (S := S) (ℓ := k) (m := k') fun hkk' ↦
    hEℓ ((hS.parallel_trans (hS.parallel_trans hkℓ.symm hkk') hk'm).eq_of_inc hAℓ hAm ▸ hEm)
  obtain ⟨n, hEn, hBn⟩ := (hS.exists_unique_line _ _ hEB).exists
  obtain ⟨k'', hDk'', hk''n⟩ := hS.exists_parallel n D
  obtain ⟨C, hCℓ, hCk''⟩ := exists_inc_of_not_parallel (S := S) (ℓ := ℓ) (m := k'') fun hℓk'' ↦
    hEℓ ((hS.parallel_trans hℓk'' hk''n).eq_of_inc hBℓ hBn ▸ hEn)
  exact ⟨C, D, k, m, k', n, k'', hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm, hBk', hk'm, hDk, hDk', hEn,
    hBn, hDk'', hk''n, hCℓ, hCk''⟩

end IsMetricWuPlane

/-- In a metric Wu plane, given a line `ℓ` through `A` and `B` and a point `E` off `ℓ`, there exist
points and lines satisfying the incidence and parallelism conditions of the symmetric-point
construction, even when `A = B`. -/
theorem IsSymmetricPoint.exists_construction (hS : S.IsMetricWuPlane) {A B E : Pt} {ℓ : Ln}
    (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hEℓ : ¬ S.Inc E ℓ) :
    ∃ (C D : Pt) (k m k' n k'' : Ln), S.Inc E k ∧ S.Parallel k ℓ ∧ S.Inc A m ∧ S.Inc E m ∧
      S.Inc B k' ∧ S.Parallel k' m ∧ S.Inc D k ∧ S.Inc D k' ∧ S.Inc E n ∧ S.Inc B n ∧
      S.Inc D k'' ∧ S.Parallel k'' n ∧ S.Inc C ℓ ∧ S.Inc C k'' := by
  obtain ⟨C, D, k, m, k', n, k'', h⟩ := IsMetricWuPlane.exists_construction hS hAℓ hBℓ hEℓ
  exact ⟨C, D, k, m, k', n, k'', h.hEk, h.hkℓ, h.hAm, h.hEm, h.hBk', h.hk'm, h.hDk, h.hDk',
    h.hEn, h.hBn, h.hDk'', h.hk''n, h.hCℓ, h.hCk''⟩

namespace IsMetricWuPlane

-- Next to a construction, some point is off the line `AB` and off the line `k` through `E`
-- parallel to it: by the infinity schema, the line `m = AE` has a point other than `A` and `E`.
private theorem Construction.exists_point (hS : S.IsMetricWuPlane) {A B C E D : Pt}
    {ℓ k m k' n k'' : Ln} (hAB : A ≠ B) (h : Construction S A B C E D ℓ k m k' n k'') :
    ∃ X : Pt, ¬ S.Inc X ℓ ∧ ¬ S.Inc X k := by
  obtain ⟨-, -, hkℓ, hBm, hDℓ, -, -, -, -, hk'm⟩ := h.facts hS hAB
  -- `X` is the common point of `m` and the line `k''` through `D` parallel to `EB`.
  obtain ⟨X, hXm, hXk''⟩ := exists_inc_of_not_parallel (S := S) (ℓ := m) (m := k'') fun hmk'' ↦
    hBm ((hS.parallel_trans hmk'' h.hk''n).eq_of_inc h.hEm h.hEn ▸ h.hBn)
  have hABD : ¬ S.Collinear A B D := by
    rintro ⟨L, hAL, hBL, hDL⟩
    exact hDℓ ((hS.exists_unique_line _ _ hAB).unique ⟨hAL, hBL⟩ ⟨h.hAℓ, h.hBℓ⟩ ▸ hDL)
  have hDm : ¬ S.Inc D m := h.hk'm.not_inc_of_ne hk'm h.hDk'
  have step₁ : S.InfLinesStep m B D A E := ⟨h.hEm, k, ℓ, h.hDk, h.hEk, h.hAℓ, h.hBℓ, h.hkℓ⟩
  have step₂ : S.InfLinesStep m B D E X := ⟨hXm, k'', n, h.hDk'', hXk'', h.hEn, h.hBn, h.hk''n⟩
  -- The sequence `E, X, E, …`: the schema gives `E ≠ X`, and `X ≠ A` since otherwise its third
  -- term would follow from `X = A` as `E` follows from `A`.
  have hEX : E ≠ X := by
    refine hS.infLines 1 2 le_rfl (by decide) A B D m k' hABD h.hAm hBm hDm h.hBk' h.hDk' h.hk'm
      (fun i ↦ if i = 2 then X else E) step₁ (fun i hi hi2 ↦ ?_)
    obtain rfl : i = 1 := by omega
    exact step₂
  have hXA : X ≠ A := by
    intro hXA
    refine hS.infLines 1 3 le_rfl (by decide) A B D m k' hABD h.hAm hBm hDm h.hBk' h.hDk' h.hk'm
      (fun i ↦ if i = 2 then X else E) step₁ (fun i hi hi3 ↦ ?_) rfl
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · exact step₂
    · exact hXA ▸ step₁
  refine ⟨X, fun hXℓ ↦ ?_, fun hXk ↦ ?_⟩
  · exact h.hEℓ ((hS.exists_unique_line _ _ hXA).unique ⟨hXℓ, h.hAℓ⟩ ⟨hXm, h.hAm⟩ ▸ h.hEm)
  · exact h.hkℓ.not_inc_of_ne hkℓ
      ((hS.exists_unique_line _ _ hEX.symm).unique ⟨hXk, h.hEk⟩ ⟨hXm, h.hEm⟩ ▸ h.hAm) h.hAℓ

end IsMetricWuPlane

end SymmetricPoint

end WuStructure

/-- **The symmetric point does not depend on the choices.** In a metric Wu plane, if $C$ and $C'$
are both symmetric points of $A$ with respect to $B$ (possibly through different choices of the
point $E$ and of the auxiliary lines), then $C = C'$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 2, p. 8 (the construction
of the symmetric point, whose independence of the choices the source attributes to Desargues'
axioms). The source does not prove it. -/
theorem WuStructure.IsMetricWuPlane.isSymmetricPoint_unique {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B C C' : Pt}
    (hC : S.IsSymmetricPoint A B C) (hC' : S.IsSymmetricPoint A B C') : C = C' := by
  rcases hC with ⟨rfl, rfl⟩ | ⟨hAB, ℓ₁, k₁, m₁, k₁', n₁, k₁'', E₁, D₁, h₁⟩
  · rcases hC' with ⟨-, rfl⟩ | ⟨hAB, -⟩
    · rfl
    · exact absurd rfl hAB
  rcases hC' with ⟨hAB', -⟩ | ⟨-, ℓ₂, k₂, m₂, k₂', n₂, k₂'', E₂, D₂, h₂⟩
  · exact absurd hAB' hAB
  have h₁ : WuStructure.IsMetricWuPlane.Construction S A B C E₁ D₁ ℓ₁ k₁ m₁ k₁' n₁ k₁'' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h₁
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have h₂ : WuStructure.IsMetricWuPlane.Construction S A B C' E₂ D₂ ℓ₂ k₂ m₂ k₂' n₂ k₂'' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h₂
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  by_cases hE : S.Inc E₂ k₁
  · -- `E₂` on the line `k₁` through `E₁` parallel to `AB`: a third construction through a point
    -- off `AB` and off `k₁` gives the same point as both.
    obtain ⟨X, hXℓ, hXk⟩ := h₁.exists_point hS hAB
    obtain ⟨C₃, D₃, k₃, m₃, k₃', n₃, k₃'', h₃⟩ :=
      WuStructure.IsMetricWuPlane.exists_construction hS h₁.hAℓ h₁.hBℓ hXℓ
    have hk : k₂ = k₁ := hS.parallel_eq h₂.hEk hE
      ((hS.exists_unique_line _ _ hAB).unique ⟨h₂.hAℓ, h₂.hBℓ⟩ ⟨h₁.hAℓ, h₁.hBℓ⟩ ▸ h₂.hkℓ) h₁.hkℓ
    exact (h₁.eq hS hAB h₃ hXk).trans (h₂.eq hS hAB h₃ (hk ▸ hXk)).symm
  · exact h₁.eq hS hAB h₂ hE

end WuPlane

end

namespace WuPlane.WuStructure.IsMetricWuPlane

variable {Pt Ln : Type*} {S : WuStructure Pt Ln}

-- Two distinct lines have at most one common point.
private theorem eq_of_intersection (hS : S.IsMetricWuPlane) {P Q : Pt} {s t : Ln} (hst : s ≠ t)
    (hPs : S.Inc P s) (hPt : S.Inc P t) (hQs : S.Inc Q s) (hQt : S.Inc Q t) : P = Q := by
  by_contra hPQ
  exact hst ((hS.exists_unique_line _ _ hPQ).unique ⟨hPs, hQs⟩ ⟨hPt, hQt⟩)

-- Forget the auxiliary choices in a construction.
private theorem Construction.toSymmetricPoint {A M B X D : Pt} {ℓ k m k' n r : Ln}
    (c : Construction S A M B X D ℓ k m k' n r) (hAM : A ≠ M) : S.IsSymmetricPoint A M B :=
  Or.inr ⟨hAM, ℓ, k, m, k', n, r, X, D, c.hAℓ, c.hBℓ, c.hEℓ, c.hEk, c.hkℓ, c.hAm, c.hEm,
    c.hBk', c.hk'm, c.hDk, c.hDk', c.hEn, c.hBn, c.hDk'', c.hk''n, c.hCℓ, c.hCk''⟩

-- In a triangle A M X, double AM and AX. Both doubled points lie on the parallel to MX
-- through the fourth vertex D of the parallelogram A M D X: interchanging M and X uses
-- the same D and the same final line in the symmetric-point construction.
private theorem double_triangle (hS : S.IsMetricWuPlane) {A M X U : Pt} {ℓ p : Ln}
    (hAM : A ≠ M) (hAℓ : S.Inc A ℓ) (hMℓ : S.Inc M ℓ) (hXℓ : ¬ S.Inc X ℓ)
    (hMp : S.Inc M p) (hXp : S.Inc X p) (hU : S.IsSymmetricPoint A X U) :
    ∃ (V : Pt) (q : Ln), S.IsSymmetricPoint A M V ∧ S.Inc V ℓ ∧ S.Inc V q ∧ S.Inc U q ∧
      S.Parallel q p := by
  obtain ⟨V, D, k, m, k', n, q, c⟩ := exists_construction hS hAℓ hMℓ hXℓ
  obtain ⟨hXA, hXM, -, hMm, -⟩ := c.facts hS hAM
  obtain ⟨U', hU'm, hU'q⟩ := exists_inc_of_not_parallel (S := S) (ℓ := m) (m := q) fun h ↦
    hMm ((hS.parallel_trans h c.hk''n).eq_of_inc c.hEm c.hEn ▸ c.hBn)
  have swapped : Construction S A X U' M D m k' ℓ k n q :=
    ⟨c.hAm, c.hEm, hMm, c.hBk', c.hk'm, c.hAℓ, c.hBℓ, c.hEk, c.hkℓ, c.hDk', c.hDk,
      c.hBn, c.hEn, c.hDk'', c.hk''n, hU'm, hU'q⟩
  have hU'U := hS.isSymmetricPoint_unique (swapped.toSymmetricPoint hXA.symm) hU
  have hnp : n = p := (hS.exists_unique_line _ _ hXM).unique ⟨c.hEn, c.hBn⟩ ⟨hXp, hMp⟩
  exact ⟨V, q, c.toSymmetricPoint hAM, c.hCℓ, c.hCk'', hU'U ▸ hU'q, hnp ▸ c.hk''n⟩

-- The symmetric point stays on the line of the original point and the center.
private theorem inc_of_isSymmetricPoint (hS : S.IsMetricWuPlane) {A X U : Pt} {t : Ln}
    (hU : S.IsSymmetricPoint A X U) (hAt : S.Inc A t) (hXt : S.Inc X t) : S.Inc U t := by
  rcases hU with ⟨-, rfl⟩ | ⟨hAX, ℓ, _, _, _, _, _, _, _, hA, hX, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hU, -⟩
  · exact hAt
  · exact (hS.exists_unique_line _ _ hAX).unique ⟨hA, hX⟩ ⟨hAt, hXt⟩ ▸ hU

-- When U is the double of X from A, a candidate B on AP is the double of P precisely
-- when UB is parallel to XP. Compare B to the double V given by the triangle construction.
private theorem parallel_iff_isSymmetricPoint (hS : S.IsMetricWuPlane) {A B P X U : Pt}
    {ℓ p n : Ln} (hAP : A ≠ P) (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hPℓ : S.Inc P ℓ)
    (hXℓ : ¬ S.Inc X ℓ) (hXp : S.Inc X p) (hPp : S.Inc P p) (hU : S.IsSymmetricPoint A X U)
    (hUB : U ≠ B) (hUn : S.Inc U n) (hBn : S.Inc B n) :
    S.Parallel p n ↔ S.IsSymmetricPoint A P B := by
  obtain ⟨V, q, hV, hVℓ, hVq, hUq, hqp⟩ := double_triangle hS hAP hAℓ hPℓ hXℓ hPp hXp hU
  constructor
  · intro hpn
    have hqn := hS.parallel_eq hUq hUn hqp hpn.symm
    have hnℓ : n ≠ ℓ := fun e ↦ hXℓ ((e ▸ hpn : S.Parallel p ℓ).eq_of_inc hPp hPℓ ▸ hXp)
    exact eq_of_intersection hS hnℓ (hqn ▸ hVq) hVℓ hBn hBℓ ▸ hV
  · intro hB
    have hVB := hS.isSymmetricPoint_unique hV hB
    have hqn : q = n := (hS.exists_unique_line _ _ hUB).unique ⟨hUq, hVB ▸ hVq⟩ ⟨hUn, hBn⟩
    exact hqn ▸ hqp.symm

-- For a fixed midpoint construction on AB, its output is the only point of AB about
-- which A reflects to B. This characterization no longer mentions the auxiliary triangle.
private theorem midpoint_center_iff (hS : S.IsMetricWuPlane) {A B M : Pt} {ℓ : Ln}
    (hAB : A ≠ B) (hAℓ : S.Inc A ℓ) (hBℓ : S.Inc B ℓ) (hM : S.IsMidpoint A B M) :
    S.Inc M ℓ ∧ ∀ P, S.Inc P ℓ → (S.IsSymmetricPoint A P B ↔ P = M) := by
  rcases hM with ⟨e, -⟩ | ⟨-, l, t, n, k, X, U, hAl, hBl, htl, hAt, hXt, hXA, hU,
    hUn, hBn, hXk, hkn, hMℓ, hMk⟩
  · exact (hAB e).elim
  have el : l = ℓ := (hS.exists_unique_line _ _ hAB).unique ⟨hAl, hBl⟩ ⟨hAℓ, hBℓ⟩
  subst l
  have hXℓ : ¬ S.Inc X ℓ := fun h ↦ hXA (eq_of_intersection hS htl hXt h hAt hAℓ)
  have hBt : ¬ S.Inc B t := fun h ↦ hAB (eq_of_intersection hS htl hAt hAℓ h hBℓ)
  have hUt := inc_of_isSymmetricPoint hS hU hAt hXt
  have hUB : U ≠ B := fun e ↦ hBt (e ▸ hUt)
  have hAM : A ≠ M := by
    rintro rfl
    have hkt : k = t := (hS.exists_unique_line _ _ hXA).unique ⟨hXk, hMk⟩ ⟨hXt, hAt⟩
    exact hBt ((hkt ▸ hkn : S.Parallel t n).eq_of_inc hUt hUn ▸ hBn)
  refine ⟨hMℓ, fun P hPℓ ↦ ?_⟩
  by_cases hAP : A = P
  · subst P
    simp [IsSymmetricPoint, hAB.symm, hAM]
  have hXP : X ≠ P := fun e ↦ hXℓ (e ▸ hPℓ)
  obtain ⟨p, hXp, hPp⟩ := (hS.exists_unique_line _ _ hXP).exists
  rw [← parallel_iff_isSymmetricPoint hS hAP hAℓ hBℓ hPℓ hXℓ hXp hPp hU hUB hUn hBn]
  constructor
  · intro hpn
    have hpk := hS.parallel_eq hXp hXk hpn hkn
    have hkℓ : k ≠ ℓ := fun e ↦ hXℓ (e ▸ hXk)
    exact eq_of_intersection hS hkℓ (hpk ▸ hPp) hPℓ hMk hMℓ
  · rintro rfl
    exact (hS.exists_unique_line _ _ hXP).unique ⟨hXp, hPp⟩ ⟨hXk, hMk⟩ ▸ hkn

end WuPlane.WuStructure.IsMetricWuPlane

@[expose] public section

namespace WuPlane

/-- **The midpoint does not depend on the choices.** In a metric Wu plane, if $M_1$ and $M_2$ are
both midpoints of $A$ and $B$ (possibly through different choices of the line $\ell'$, the point
$M'$ and the auxiliary lines), then $M_1 = M_2$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in *Dick de
Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and F. Yang),
Outstanding Contributions to Logic, Springer, 2024, pp. 353–377, doi:10.1007/978-3-031-47921-2_12;
read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>: Section 2, p. 8 (the construction
of the midpoint and its independence of the choices). The source does not prove it. -/
public theorem WuStructure.IsMetricWuPlane.isMidpoint_unique {Pt Ln : Type*}
    {S : WuStructure Pt Ln} (hS : S.IsMetricWuPlane) {A B M₁ M₂ : Pt}
    (hM₁ : S.IsMidpoint A B M₁) (hM₂ : S.IsMidpoint A B M₂) : M₁ = M₂ := by
  by_cases hAB : A = B
  · subst B
    simp [WuStructure.IsMidpoint] at hM₁ hM₂
    exact hM₁.trans hM₂.symm
  obtain ⟨ℓ, hAℓ, hBℓ⟩ := (hS.exists_unique_line _ _ hAB).exists
  obtain ⟨hM₁ℓ, h₁⟩ := hS.midpoint_center_iff hAB hAℓ hBℓ hM₁
  obtain ⟨-, h₂⟩ := hS.midpoint_center_iff hAB hAℓ hBℓ hM₂
  exact (h₂ M₁ hM₁ℓ).mp ((h₁ M₁ hM₁ℓ).mpr rfl)

namespace OrderedWuStructure

variable {Pt Ln : Type*}

/-- **Ordered metric Wu planes.** We call a $\tau_{o\text{-}wu}$-structure an ordered metric Wu
plane when its $\tau_{wu}$-reduct is a metric Wu plane, when $\mathit{Be}(A, B, C)$, which puts $B$
between $A$ and $C$, holds only for three distinct collinear points $A$, $B$, $C$, and when the
betweenness axioms hold:

* (B-1): for distinct collinear $A$, $B$, $C$, if $\mathit{Be}(A, B, C)$ then
  $\mathit{Be}(C, B, A)$.
* (B-2): for distinct points $A$, $C$ and a line $\ell$ through them, there are points $B$ and $D$
  on $\ell$ with $\mathit{Be}(A, B, C)$ and $\mathit{Be}(A, C, D)$.
* (B-3): for distinct collinear $A$, $B$, $C$, exactly one of $\mathit{Be}(A, B, C)$,
  $\mathit{Be}(B, A, C)$ and $\mathit{Be}(A, C, B)$ holds.
* (B-4) (Pasch): if $A$, $B$, $C$ are not collinear, none of them lies on the line $\ell$, and
  $\ell$ meets a line through $A$ and $B$ in a point $D$ with $\mathit{Be}(A, D, B)$, then $\ell$
  contains a point $D'$ with $\mathit{Be}(A, D', C)$ or $\mathit{Be}(B, D', C)$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 8 (the betweenness axioms and Definition 9). -/
structure IsOrderedMetricWuPlane (S : OrderedWuStructure Pt Ln) : Prop
    extends S.toWuStructure.IsMetricWuPlane where
  /-- $\mathit{Be}(A, B, C)$ holds only for three distinct collinear points. -/
  distinct_collinear_of_be : ∀ A B C : Pt, S.Be A B C →
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ S.Collinear A B C
  /-- (B-1): for distinct collinear points, betweenness is symmetric in the outer points. -/
  be_symm : ∀ A B C : Pt, A ≠ B → A ≠ C → B ≠ C → S.Collinear A B C → S.Be A B C →
    S.Be C B A
  /-- (B-2): between two distinct points lies a point of their line, and beyond the second lies
  another. -/
  exists_be : ∀ (A C : Pt) (ℓ : Ln), A ≠ C → S.Inc A ℓ → S.Inc C ℓ →
    ∃ B D : Pt, S.Inc B ℓ ∧ S.Inc D ℓ ∧ S.Be A B C ∧ S.Be A C D
  /-- (B-3): of three distinct collinear points, exactly one lies between the other two. -/
  be_trichotomy : ∀ A B C : Pt, A ≠ B → A ≠ C → B ≠ C → S.Collinear A B C →
    (S.Be A B C ∨ S.Be B A C ∨ S.Be A C B) ∧ ¬ (S.Be A B C ∧ S.Be B A C) ∧
      ¬ (S.Be A B C ∧ S.Be A C B) ∧ ¬ (S.Be B A C ∧ S.Be A C B)
  /-- (B-4), Pasch's axiom. -/
  pasch : ∀ (A B C D : Pt) (ℓ m : Ln), ¬ S.Collinear A B C → ¬ S.Inc A ℓ → ¬ S.Inc B ℓ →
    ¬ S.Inc C ℓ → S.Inc A m → S.Inc B m → S.Inc D ℓ → S.Inc D m → S.Be A D B →
    ∃ D' : Pt, S.Inc D' ℓ ∧ (S.Be A D' C ∨ S.Be B D' C)

/-- **Closer to a line than to a point.** In a $\tau_{o\text{-}wu}$-structure, the point $A$ is
closer to the line $\ell$ than to the point $B$ when some line $m$ through $A$ is the mirror
between a point $H$ of $\ell$ and a point $B'$ ($\mathit{Sym}(H, m, B')$) where $B'$ is $B$ itself
or lies between $A$ and $B$ ($\mathit{Be}(A, B', B)$).

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
def Closer (S : OrderedWuStructure Pt Ln) (A : Pt) (ℓ : Ln) (B : Pt) : Prop :=
  ∃ (H B' : Pt) (m : Ln), S.Inc H ℓ ∧ S.Inc A m ∧ S.Sym H m B' ∧ (S.Be A B' B ∨ B = B')

/-- **The origami axiom (H*5).** A $\tau_{o\text{-}wu}$-structure satisfies (H*5) if for all
points $P_1$, $P_2$ and lines $\ell_1$ such that $P_2$ is closer to $\ell_1$ than to $P_1$,
some fold placing $P_1$ onto $\ell_1$ passes through $P_2$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
def AxiomH5 (S : OrderedWuStructure Pt Ln) : Prop :=
  ∀ (P₁ P₂ : Pt) (ℓ₁ : Ln), S.Closer P₂ ℓ₁ P₁ → ∃ m : Ln, S.IsFoldOnto m P₁ ℓ₁ ∧ S.Inc P₂ m

/-- **Euclidean ordered metric Wu planes.** An ordered metric Wu plane is called Euclidean when the
origami axiom (H*5) also holds in it.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
structure IsEuclideanOrderedMetricWuPlane (S : OrderedWuStructure Pt Ln) : Prop
    extends S.IsOrderedMetricWuPlane where
  /-- (H*5). -/
  axiomH5 : S.AxiomH5

/-- **Ordered origami planes.** We call a $\tau_{o\text{-}wu}$-structure an ordered origami plane
when it is a Euclidean ordered metric Wu plane in which (H*6) holds as well; equivalently, an
ordered metric Wu plane in which both origami axioms (H*5) and (H*6) hold. This is the source's
ordered Wu origami plane, with the infinity schema corrected by the hypothesis $BC \parallel \ell$
and with (H*6) read with equal lines counted as parallel.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 9 ((H*5), (H*6), the relation Closer, Definitions 10
and 12). -/
structure IsOrderedOrigamiPlane (S : OrderedWuStructure Pt Ln) : Prop
    extends S.IsEuclideanOrderedMetricWuPlane where
  /-- (H*6). -/
  axiomH6 : S.AxiomH6

end OrderedWuStructure

/-- **Lines of the plane over a field.** For a field $F$, a line of the plane over $F$ is a set
$\{(x, y) \in F \times F \mid a x + b y + c = 0\}$ for some $a, b, c \in F$ with $a \ne 0$ or
$b \ne 0$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 4, on coordinatization (the plane
$PP^*_{wu}(F)$), and the proof of Theorem 1 in Section 5 (its lines $ax + by + c = 0$). -/
def CoordinateLine (F : Type*) [Field F] : Type _ :=
  {s : Set (F × F) // ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ s = {p | a * p.1 + b * p.2 + c = 0}}

/-- **The line with a given equation.** For a field $F$ and $a, b, c \in F$ with $a \ne 0$ or
$b \ne 0$, the line $\{(x, y) \in F \times F \mid a x + b y + c = 0\}$ of the plane over $F$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: the proof of Theorem 1 in Section 5 (lines
$ax + by + c = 0$). -/
def CoordinateLine.ofEquation {F : Type*} [Field F] (a b c : F) (h : a ≠ 0 ∨ b ≠ 0) :
    CoordinateLine F :=
  ⟨{p | a * p.1 + b * p.2 + c = 0}, a, b, c, h, rfl⟩

@[simp]
theorem CoordinateLine.mem_ofEquation {F : Type*} [Field F] {a b c : F} {h : a ≠ 0 ∨ b ≠ 0}
    {P : F × F} : P ∈ (CoordinateLine.ofEquation a b c h).1 ↔ a * P.1 + b * P.2 + c = 0 :=
  Iff.rfl

/-- **The plane over a field.** For a field $F$, the $\tau_{wu}$-structure whose points are the
pairs in $F \times F$ and whose lines are the sets $\{(x, y) \mid a x + b y + c = 0\}$ with
$a \ne 0$ or $b \ne 0$, with incidence the membership $P \in \ell$, and with $\ell \perp m$ if
$\ell$ and $m$ are given by equations $a_0 x + b_0 y + c_0 = 0$ and $a_1 x + b_1 y + c_1 = 0$ with
$a_0 a_1 + b_0 b_1 = 0$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 4, on coordinatization (the plane
$PP^*_{wu}(F)$), and the proof of Theorem 1 in Section 5 (incidence, and orthogonality
$a_0 a_1 + b_0 b_1 = 0$). -/
def coordinatePlane (F : Type*) [Field F] : WuStructure (F × F) (CoordinateLine F) where
  Inc P ℓ := P ∈ ℓ.1
  Perp ℓ m := ∃ a₀ b₀ c₀ a₁ b₁ c₁ : F, ℓ.1 = {p | a₀ * p.1 + b₀ * p.2 + c₀ = 0} ∧
    m.1 = {p | a₁ * p.1 + b₁ * p.2 + c₁ = 0} ∧ a₀ * a₁ + b₀ * b₁ = 0

/-- **The real plane $\Pi_\mathbb{R}$.** The $\tau_{o\text{-}wu}$-structure whose $\tau_{wu}$-reduct
is the plane over $\mathbb{R}$ (points $\mathbb{R} \times \mathbb{R}$, lines $a x + b y + c = 0$
with $(a, b) \ne (0, 0)$, incidence, and orthogonality $a_0 a_1 + b_0 b_1 = 0$), with betweenness
$\mathit{Be}(A, B, C)$ strict betweenness: $B$ lies on the segment from $A$ to $C$, $B \ne A$ and
$B \ne C$.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 6 (the real plane
$\Pi_\mathbb{R} = PP^*_{wu}(\mathbb{R})$) and Section 8 (betweenness on the plane over an ordered
field, defined in the standard way). -/
noncomputable def realPlane : OrderedWuStructure (ℝ × ℝ) (CoordinateLine ℝ) where
  toWuStructure := coordinatePlane ℝ
  Be A B C := Sbtw ℝ A B C

section CoordinatePlane

variable {F : Type*} [Field F]

private theorem eq_zero_of_mul_eq_zero_of_mul_eq_zero {a b x : F} (hab : a ≠ 0 ∨ b ≠ 0)
    (ha : a * x = 0) (hb : b * x = 0) : x = 0 := by
  rcases hab with h | h
  · exact (mul_eq_zero.mp ha).resolve_left h
  · exact (mul_eq_zero.mp hb).resolve_left h

private theorem sub_ne_zero_or_sub_ne_zero {X Y : F × F} (h : X ≠ Y) :
    Y.1 - X.1 ≠ 0 ∨ Y.2 - X.2 ≠ 0 := by
  by_contra hc
  rw [not_or, ne_eq, not_not, ne_eq, not_not] at hc
  exact h (Prod.ext (sub_eq_zero.mp hc.1).symm (sub_eq_zero.mp hc.2).symm)

/-- Two vectors annihilated by a nonzero linear form are proportional. -/
private theorem cross_eq_zero {a b u₁ u₂ v₁ v₂ : F} (hab : a ≠ 0 ∨ b ≠ 0)
    (hu : a * u₁ + b * u₂ = 0) (hv : a * v₁ + b * v₂ = 0) : u₁ * v₂ - u₂ * v₁ = 0 :=
  eq_zero_of_mul_eq_zero_of_mul_eq_zero hab (by linear_combination v₂ * hu - u₂ * hv)
    (by linear_combination u₁ * hv - v₁ * hu)

/-- Parallel lines through `C, Q` and through `P, B` have proportional directions. -/
private theorem cross_eq_zero_of_parallel {k m : CoordinateLine F} {C Q P B : F × F}
    (hkm : (coordinatePlane F).Parallel k m) (hC : C ∈ k.1) (hQ : Q ∈ k.1) (hP : P ∈ m.1)
    (hB : B ∈ m.1) : (Q.1 - C.1) * (B.2 - P.2) - (Q.2 - C.2) * (B.1 - P.1) = 0 := by
  obtain ⟨s, a, b, c, hab, rfl⟩ := k
  obtain ⟨t, a', b', c', hab', rfl⟩ := m
  simp only [Set.mem_ofPred_eq] at hC hQ hP hB
  rcases hkm with h | h
  · have hset := Set.ext_iff.mp (congrArg Subtype.val h)
    have hP' : a * P.1 + b * P.2 + c = 0 := (hset P).mpr hP
    have hB' : a * B.1 + b * B.2 + c = 0 := (hset B).mpr hB
    exact cross_eq_zero hab (by linear_combination hQ - hC) (by linear_combination hB' - hP')
  · have hdet : a * b' - a' * b = 0 := by
      by_contra hd
      have hinv := mul_inv_cancel₀ hd
      refine h ⟨((b * c' - b' * c) / (a * b' - a' * b), (a' * c - a * c') / (a * b' - a' * b)),
        (?_ : a * _ + b * _ + c = 0), (?_ : a' * _ + b' * _ + c' = 0)⟩
      · linear_combination (-c) * hinv
      · linear_combination (-c') * hinv
    have hv : a' * (B.1 - P.1) + b' * (B.2 - P.2) = 0 := by linear_combination hB - hP
    exact cross_eq_zero hab (by linear_combination hQ - hC)
      (eq_zero_of_mul_eq_zero_of_mul_eq_zero hab'
        (by linear_combination a * hv - (B.2 - P.2) * hdet)
        (by linear_combination b * hv + (B.1 - P.1) * hdet))

/-- Lines through `C ≠ Q` and through `P ≠ B` with proportional directions are parallel. -/
private theorem parallel_of_cross_eq_zero {k m : CoordinateLine F} {C Q P B : F × F}
    (hCQ : C ≠ Q) (hPB : P ≠ B) (hC : C ∈ k.1) (hQ : Q ∈ k.1) (hP : P ∈ m.1) (hB : B ∈ m.1)
    (h : (Q.1 - C.1) * (B.2 - P.2) - (Q.2 - C.2) * (B.1 - P.1) = 0) :
    (coordinatePlane F).Parallel k m := by
  obtain ⟨s, a, b, c, hab, rfl⟩ := k
  obtain ⟨t, a', b', c', hab', rfl⟩ := m
  simp only [Set.mem_ofPred_eq] at hC hQ hP hB
  have hv : a' * (B.1 - P.1) + b' * (B.2 - P.2) = 0 := by linear_combination hB - hP
  have h₁ : a' * (Q.1 - C.1) + b' * (Q.2 - C.2) = 0 :=
    eq_zero_of_mul_eq_zero_of_mul_eq_zero (sub_ne_zero_or_sub_ne_zero hPB)
      (by linear_combination (Q.1 - C.1) * hv - b' * h)
      (by linear_combination (Q.2 - C.2) * hv + a' * h)
  have h₂ : a * (Q.1 - C.1) + b * (Q.2 - C.2) = 0 := by linear_combination hQ - hC
  have hdet : a * b' - a' * b = 0 :=
    eq_zero_of_mul_eq_zero_of_mul_eq_zero (sub_ne_zero_or_sub_ne_zero hCQ)
      (by linear_combination b' * h₂ - b * h₁) (by linear_combination a * h₁ - a' * h₂)
  by_cases hZ : ∃ Z : F × F, (coordinatePlane F).Inc Z ⟨_, a, b, c, hab, rfl⟩ ∧
      (coordinatePlane F).Inc Z ⟨_, a', b', c', hab', rfl⟩
  · obtain ⟨Z, hZk, hZm⟩ := hZ
    change a * Z.1 + b * Z.2 + c = 0 at hZk
    change a' * Z.1 + b' * Z.2 + c' = 0 at hZm
    refine Or.inl (Subtype.ext (Set.ext fun X ↦ ?_))
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hX
      have hw : a * (X.1 - Z.1) + b * (X.2 - Z.2) = 0 := by linear_combination hX - hZk
      have hw' : a' * (X.1 - Z.1) + b' * (X.2 - Z.2) = 0 :=
        eq_zero_of_mul_eq_zero_of_mul_eq_zero hab
          (by linear_combination a' * hw + (X.2 - Z.2) * hdet)
          (by linear_combination b' * hw - (X.1 - Z.1) * hdet)
      linear_combination hw' + hZm
    · intro hX
      have hw' : a' * (X.1 - Z.1) + b' * (X.2 - Z.2) = 0 := by linear_combination hX - hZm
      have hw : a * (X.1 - Z.1) + b * (X.2 - Z.2) = 0 :=
        eq_zero_of_mul_eq_zero_of_mul_eq_zero hab'
          (by linear_combination a * hw' - (X.2 - Z.2) * hdet)
          (by linear_combination b * hw' + (X.1 - Z.1) * hdet)
      linear_combination hw + hZk
  · exact Or.inr hZ

/-- Any two points of the plane over a field lie on a common line. -/
private theorem exists_line_through (X Y : F × F) :
    ∃ ℓ : CoordinateLine F, X ∈ ℓ.1 ∧ Y ∈ ℓ.1 := by
  by_cases hXY : X = Y
  · subst hXY
    exact ⟨CoordinateLine.ofEquation 1 0 (-X.1) (Or.inl one_ne_zero), by simp, by simp⟩
  · have h : Y.2 - X.2 ≠ 0 ∨ X.1 - Y.1 ≠ 0 := by
      rcases sub_ne_zero_or_sub_ne_zero hXY with h | h
      · exact Or.inr fun h' ↦ h (by linear_combination -h')
      · exact Or.inl h
    refine ⟨CoordinateLine.ofEquation (Y.2 - X.2) (X.1 - Y.1)
      (-((Y.2 - X.2) * X.1) - (X.1 - Y.1) * X.2) h, ?_, ?_⟩ <;>
      simp only [CoordinateLine.mem_ofEquation] <;> ring

/-- In the plane over a field, for `C ∉ ℓ` and `P ≠ B`, the step from `P` to `Q` holds exactly
when `Q ∈ ℓ` and `Q - C` is proportional to `B - P`. -/
private theorem coordinatePlane_infLinesStep_iff_cross {ℓ : CoordinateLine F} {B C P Q : F × F}
    (hC : C ∉ ℓ.1) (hPB : P ≠ B) :
    (coordinatePlane F).InfLinesStep ℓ B C P Q ↔
      Q ∈ ℓ.1 ∧ (Q.1 - C.1) * (B.2 - P.2) - (Q.2 - C.2) * (B.1 - P.1) = 0 := by
  constructor
  · rintro ⟨hQ, k, m, hCk, hQk, hPm, hBm, hkm⟩
    exact ⟨hQ, cross_eq_zero_of_parallel hkm hCk hQk hPm hBm⟩
  · rintro ⟨hQ, h⟩
    have hCQ : C ≠ Q := fun hCQ ↦ hC (hCQ ▸ hQ)
    obtain ⟨k, hCk, hQk⟩ := exists_line_through C Q
    obtain ⟨m, hPm, hBm⟩ := exists_line_through P B
    exact ⟨hQ, k, m, hCk, hQk, hPm, hBm, parallel_of_cross_eq_zero hCQ hPB hCk hQk hPm hBm h⟩

/-- A vector proportional to a nonzero vector `w` is annihilated by every linear form that
annihilates `w`. -/
private theorem dot_eq_zero_of_cross_eq_zero {a b u₁ u₂ w₁ w₂ : F} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0)
    (haw : a * w₁ + b * w₂ = 0) (h : u₁ * w₂ - u₂ * w₁ = 0) : a * u₁ + b * u₂ = 0 :=
  eq_zero_of_mul_eq_zero_of_mul_eq_zero hw (by linear_combination u₁ * haw - b * h)
    (by linear_combination u₂ * haw + a * h)

/-- In the configuration of (InfLines) in the plane over a field, the step from
`A + s • (C - B)` goes to `A + (s + 1) • (C - B)` and nowhere else. -/
private theorem coordinatePlane_infLinesStep_iff_eq_add {A B C : F × F} {ℓ m : CoordinateLine F}
    (hABC : ¬ (coordinatePlane F).Collinear A B C) (hAℓ : A ∈ ℓ.1) (hBℓ : B ∉ ℓ.1)
    (hCℓ : C ∉ ℓ.1) (hBm : B ∈ m.1) (hCm : C ∈ m.1) (hmℓ : (coordinatePlane F).Parallel m ℓ)
    (s : F) (Q : F × F) :
    (coordinatePlane F).InfLinesStep ℓ B C (A + s • (C - B)) Q ↔
      Q = A + (s + 1) • (C - B) := by
  have hBC : B ≠ C := by
    rintro rfl
    obtain ⟨L, hAL, hBL⟩ := exists_line_through A B
    exact hABC ⟨L, hAL, hBL, hBL⟩
  have hw := sub_ne_zero_or_sub_ne_zero hBC
  -- `A - B` and `C - B` are not proportional.
  have hX : (A.1 - B.1) * (C.2 - B.2) - (A.2 - B.2) * (C.1 - B.1) ≠ 0 := by
    intro hX
    obtain ⟨⟨_, a, b, c, hab, rfl⟩, hBL, hCL⟩ := exists_line_through B C
    change a * B.1 + b * B.2 + c = 0 at hBL
    change a * C.1 + b * C.2 + c = 0 at hCL
    have hA := dot_eq_zero_of_cross_eq_zero (a := a) (b := b) hw
      (by linear_combination hCL - hBL) hX
    have hA' : a * A.1 + b * A.2 + c = 0 := by linear_combination hA + hBL
    exact hABC ⟨⟨_, a, b, c, hab, rfl⟩, hA', hBL, hCL⟩
  -- The points of `ℓ` are the points `Q` with `Q - A` proportional to `C - B`.
  have hline : ∀ Q : F × F,
      Q ∈ ℓ.1 ↔ (Q.1 - A.1) * (C.2 - B.2) - (Q.2 - A.2) * (C.1 - B.1) = 0 := by
    obtain ⟨_, a, b, c, hab, rfl⟩ := ℓ
    obtain ⟨_, a', b', c', hab', rfl⟩ := m
    change a * A.1 + b * A.2 + c = 0 at hAℓ
    change ¬ a * B.1 + b * B.2 + c = 0 at hBℓ
    change a' * B.1 + b' * B.2 + c' = 0 at hBm
    change a' * C.1 + b' * C.2 + c' = 0 at hCm
    rcases hmℓ with h | h
    · exact (hBℓ ((Set.ext_iff.mp (congrArg Subtype.val h) B).mp hBm)).elim
    have hdet : a' * b - a * b' = 0 := by
      by_contra hd
      have hinv := mul_inv_cancel₀ hd
      refine h ⟨((b' * c - b * c') / (a' * b - a * b'), (a * c' - a' * c) / (a' * b - a * b')),
        (?_ : a' * _ + b' * _ + c' = 0), (?_ : a * _ + b * _ + c = 0)⟩
      · linear_combination (-c') * hinv
      · linear_combination (-c) * hinv
    have hvm : a' * (C.1 - B.1) + b' * (C.2 - B.2) = 0 := by linear_combination hCm - hBm
    have hvℓ : a * (C.1 - B.1) + b * (C.2 - B.2) = 0 :=
      eq_zero_of_mul_eq_zero_of_mul_eq_zero hab'
        (by linear_combination a * hvm + (C.2 - B.2) * hdet)
        (by linear_combination b * hvm - (C.1 - B.1) * hdet)
    intro Q
    change a * Q.1 + b * Q.2 + c = 0 ↔ _
    constructor
    · intro hQ
      exact cross_eq_zero hab (by linear_combination hQ - hAℓ) hvℓ
    · intro hQ
      linear_combination dot_eq_zero_of_cross_eq_zero hw hvℓ hQ + hAℓ
  have hP : A + s • (C - B) ∈ ℓ.1 := by
    rw [hline]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring
  have hPB : A + s • (C - B) ≠ B := fun h ↦ hBℓ (h ▸ hP)
  rw [coordinatePlane_infLinesStep_iff_cross hCℓ hPB, hline]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  constructor
  · rintro ⟨h₁, h₂⟩
    have e₁ : Q.1 - (A.1 + (s + 1) * (C.1 - B.1)) = 0 :=
      (mul_eq_zero.mp (by linear_combination (A.1 - B.1 + s * (C.1 - B.1)) * h₁ + (C.1 - B.1) * h₂ :
        ((A.1 - B.1) * (C.2 - B.2) - (A.2 - B.2) * (C.1 - B.1)) *
          (Q.1 - (A.1 + (s + 1) * (C.1 - B.1))) = 0)).resolve_left hX
    have e₂ : Q.2 - (A.2 + (s + 1) * (C.2 - B.2)) = 0 :=
      (mul_eq_zero.mp (by linear_combination (A.2 - B.2 + s * (C.2 - B.2)) * h₁ + (C.2 - B.2) * h₂ :
        ((A.1 - B.1) * (C.2 - B.2) - (A.2 - B.2) * (C.1 - B.1)) *
          (Q.2 - (A.2 + (s + 1) * (C.2 - B.2))) = 0)).resolve_left hX
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    · linear_combination e₁
    · linear_combination e₂
  · rintro rfl
    constructor <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring

/-- The construction of (InfLines) in the plane over a field, up to the index `j`. -/
private theorem coordinatePlane_eq_add_of_infLinesStep {A B C : F × F} {ℓ m : CoordinateLine F}
    (hABC : ¬ (coordinatePlane F).Collinear A B C) (hAℓ : A ∈ ℓ.1) (hBℓ : B ∉ ℓ.1)
    (hCℓ : C ∉ ℓ.1) (hBm : B ∈ m.1) (hCm : C ∈ m.1) (hmℓ : (coordinatePlane F).Parallel m ℓ)
    {a : ℕ → F × F} {j : ℕ} (h₁ : (coordinatePlane F).InfLinesStep ℓ B C A (a 1))
    (h : ∀ n : ℕ, 1 ≤ n → n < j → (coordinatePlane F).InfLinesStep ℓ B C (a n) (a (n + 1))) :
    ∀ n : ℕ, 1 ≤ n → n ≤ j → a n = A + (n : F) • (C - B) := by
  have key := coordinatePlane_infLinesStep_iff_eq_add hABC hAℓ hBℓ hCℓ hBm hCm hmℓ
  intro n hn hnj
  induction n, hn using Nat.le_induction with
  | base =>
    have h₁' : (coordinatePlane F).InfLinesStep ℓ B C (A + (0 : F) • (C - B)) (a 1) := by
      rwa [zero_smul, add_zero]
    simpa using (key 0 (a 1)).mp h₁'
  | succ n hn ih =>
    have hstep := h n hn (by omega)
    rw [ih (by omega)] at hstep
    rw [(key n (a (n + 1))).mp hstep]
    push_cast
    rfl

/-- A point lies on a line through two distinct points `A`, `B` exactly when `P - A` is
proportional to `B - A`. -/
private theorem mem_iff_cross_eq_zero {ℓ : CoordinateLine F} {A B : F × F} (hAB : A ≠ B)
    (hA : A ∈ ℓ.1) (hB : B ∈ ℓ.1) (P : F × F) :
    P ∈ ℓ.1 ↔ (P.1 - A.1) * (B.2 - A.2) - (P.2 - A.2) * (B.1 - A.1) = 0 := by
  obtain ⟨_, a, b, c, hab, rfl⟩ := ℓ
  change a * A.1 + b * A.2 + c = 0 at hA
  change a * B.1 + b * B.2 + c = 0 at hB
  change a * P.1 + b * P.2 + c = 0 ↔ _
  have hv : a * (B.1 - A.1) + b * (B.2 - A.2) = 0 := by linear_combination hB - hA
  constructor
  · intro hP
    exact cross_eq_zero hab (by linear_combination hP - hA) hv
  · intro h
    linear_combination dot_eq_zero_of_cross_eq_zero (sub_ne_zero_or_sub_ne_zero hAB) hv h + hA

/-- For distinct points `A`, `B`, some vector is not proportional to `B - A`. -/
private theorem exists_cross_ne_zero {A B : F × F} (hAB : A ≠ B) :
    ∃ e₁ e₂ : F, e₁ * (B.2 - A.2) - e₂ * (B.1 - A.1) ≠ 0 := by
  by_cases h : B.2 - A.2 = 0
  · have h1 := (sub_ne_zero_or_sub_ne_zero hAB).resolve_right (not_not.mpr h)
    refine ⟨0, 1, fun h' ↦ h1 ?_⟩
    linear_combination -h'
  · exact ⟨1, 0, by simpa using h⟩

/-- Points are distinct if their difference has a nonzero cross product with some vector. -/
private theorem ne_of_cross_ne_zero {P Q : F × F} (w₁ w₂ : F)
    (h : (Q.1 - P.1) * w₂ - (Q.2 - P.2) * w₁ ≠ 0) : P ≠ Q := by
  rintro rfl
  simp at h

/-- **Symmetric points in the plane over a field.** In the plane over a field $F$, the point $C$ is
the symmetric point of $A$ with respect to $B$ if and only if $C = 2B - A$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 2, on axiomatic geometry (the vocabularies, the axioms and Definitions 1–3, with the
symmetric-point, midpoint and symmetric-axis constructions). -/
theorem coordinatePlane_isSymmetricPoint_iff {A B C : F × F} :
    (coordinatePlane F).IsSymmetricPoint A B C ↔ C = (2 : F) • B - A := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hAB, ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, hEℓ, hEk, hkℓ, hAm, hEm,
      hBk', hk'm, hDk, hDk', hEn, hBn, hDk'', hk''n, hCℓ, hCk''⟩)
    · ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    · have hX : (E.1 - A.1) * (B.2 - A.2) - (E.2 - A.2) * (B.1 - A.1) ≠ 0 :=
        fun h ↦ hEℓ ((mem_iff_cross_eq_zero hAB hAℓ hBℓ E).mpr h)
      have ha := cross_eq_zero_of_parallel hkℓ hEk hDk hAℓ hBℓ
      have hb := cross_eq_zero_of_parallel hk'm hBk' hDk' hAm hEm
      have hc := cross_eq_zero_of_parallel hk''n hDk'' hCk'' hEn hBn
      have hd := (mem_iff_cross_eq_zero hAB hAℓ hBℓ C).mp hCℓ
      -- `ABDE` is a parallelogram.
      have hD₁ : D.1 = E.1 + B.1 - A.1 := by
        have := (mul_eq_zero.mp (by linear_combination (E.1 - A.1) * ha - (B.1 - A.1) * hb :
          ((E.1 - A.1) * (B.2 - A.2) - (E.2 - A.2) * (B.1 - A.1)) *
            (D.1 - (E.1 + B.1 - A.1)) = 0)).resolve_left hX
        linear_combination this
      have hD₂ : D.2 = E.2 + B.2 - A.2 := by
        have := (mul_eq_zero.mp (by linear_combination (E.2 - A.2) * ha - (B.2 - A.2) * hb :
          ((E.1 - A.1) * (B.2 - A.2) - (E.2 - A.2) * (B.1 - A.1)) *
            (D.2 - (E.2 + B.2 - A.2)) = 0)).resolve_left hX
        linear_combination this
      rw [hD₁, hD₂] at hc
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · have := (mul_eq_zero.mp (by
          linear_combination (E.1 - A.1 - (B.1 - A.1)) * hd + (B.1 - A.1) * hc :
          ((E.1 - A.1) * (B.2 - A.2) - (E.2 - A.2) * (B.1 - A.1)) *
            (C.1 - (2 * B.1 - A.1)) = 0)).resolve_left hX
        linear_combination this
      · have := (mul_eq_zero.mp (by
          linear_combination (E.2 - A.2 - (B.2 - A.2)) * hd + (B.2 - A.2) * hc :
          ((E.1 - A.1) * (B.2 - A.2) - (E.2 - A.2) * (B.1 - A.1)) *
            (C.2 - (2 * B.2 - A.2)) = 0)).resolve_left hX
        linear_combination this
  · intro hC
    have hC₁ : C.1 = 2 * B.1 - A.1 := by rw [hC]; simp [smul_eq_mul]
    have hC₂ : C.2 = 2 * B.2 - A.2 := by rw [hC]; simp [smul_eq_mul]
    by_cases hAB : A = B
    · subst hAB
      refine Or.inl ⟨rfl, Prod.ext ?_ ?_⟩
      · linear_combination hC₁
      · linear_combination hC₂
    refine Or.inr ⟨hAB, ?_⟩
    obtain ⟨e₁, e₂, he⟩ := exists_cross_ne_zero hAB
    obtain ⟨E, hE₁, hE₂⟩ : ∃ E : F × F, E.1 = A.1 + e₁ ∧ E.2 = A.2 + e₂ :=
      ⟨(A.1 + e₁, A.2 + e₂), rfl, rfl⟩
    obtain ⟨D, hD₁, hD₂⟩ : ∃ D : F × F, D.1 = B.1 + e₁ ∧ D.2 = B.2 + e₂ :=
      ⟨(B.1 + e₁, B.2 + e₂), rfl, rfl⟩
    obtain ⟨ℓ, hAℓ, hBℓ⟩ := exists_line_through A B
    obtain ⟨k, hEk, hDk⟩ := exists_line_through E D
    obtain ⟨m, hAm, hEm⟩ := exists_line_through A E
    obtain ⟨k', hBk', hDk'⟩ := exists_line_through B D
    obtain ⟨n, hEn, hBn⟩ := exists_line_through E B
    obtain ⟨k'', hDk'', hCk''⟩ := exists_line_through D C
    refine ⟨ℓ, k, m, k', n, k'', E, D, hAℓ, hBℓ, ?_, hEk, ?_, hAm, hEm, hBk', ?_, hDk, hDk',
      hEn, hBn, hDk'', ?_, ?_, hCk''⟩
    · change E ∉ ℓ.1
      rw [mem_iff_cross_eq_zero hAB hAℓ hBℓ, hE₁, hE₂]
      intro h
      exact he (by linear_combination h)
    · refine parallel_of_cross_eq_zero (ne_of_cross_ne_zero e₁ e₂ ?_) hAB hEk hDk hAℓ hBℓ ?_
      · rw [hD₁, hD₂, hE₁, hE₂]
        intro h
        exact he (by linear_combination -h)
      · rw [hD₁, hD₂, hE₁, hE₂]
        ring
    · refine parallel_of_cross_eq_zero (ne_of_cross_ne_zero (B.1 - A.1) (B.2 - A.2) ?_)
        (ne_of_cross_ne_zero (B.1 - A.1) (B.2 - A.2) ?_) hBk' hDk' hAm hEm ?_
      · rw [hD₁, hD₂]
        intro h
        exact he (by linear_combination h)
      · rw [hE₁, hE₂]
        intro h
        exact he (by linear_combination h)
      · rw [hD₁, hD₂, hE₁, hE₂]
        ring
    · refine parallel_of_cross_eq_zero (ne_of_cross_ne_zero (B.1 - A.1) (B.2 - A.2) ?_)
        (ne_of_cross_ne_zero (B.1 - A.1) (B.2 - A.2) ?_) hDk'' hCk'' hEn hBn ?_
      · rw [hC₁, hC₂, hD₁, hD₂]
        intro h
        exact he (by linear_combination -h)
      · rw [hE₁, hE₂]
        intro h
        exact he (by linear_combination -h)
      · rw [hC₁, hC₂, hD₁, hD₂, hE₁, hE₂]
        ring
    · change C ∈ ℓ.1
      rw [mem_iff_cross_eq_zero hAB hAℓ hBℓ, hC₁, hC₂]
      ring

/-- **Midpoints in the plane over a field.** In the plane over a field $F$ in which $2 \ne 0$, the
point $M$ is the midpoint of $A$ and $B$ if and only if $2M = A + B$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 2, on axiomatic geometry (the vocabularies, the axioms and Definitions 1–3, with the
symmetric-point, midpoint and symmetric-axis constructions). -/
theorem coordinatePlane_isMidpoint_iff (h2 : (2 : F) ≠ 0) {A B M : F × F} :
    (coordinatePlane F).IsMidpoint A B M ↔ (2 : F) • M = A + B := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hAB, ℓ, ℓ', n, k, M', B', hAℓ, hBℓ, hℓ', hAℓ', hM'ℓ', hM'A, hB', hB'n,
      hBn, hM'k, hkn, hMℓ, hMk⟩)
    · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    · rw [coordinatePlane_isSymmetricPoint_iff] at hB'
      have hB'₁ : B'.1 = 2 * M'.1 - A.1 := by rw [hB']; simp [smul_eq_mul]
      have hB'₂ : B'.2 = 2 * M'.2 - A.2 := by rw [hB']; simp [smul_eq_mul]
      -- `M'` is off `ℓ`, since `ℓ' ≠ ℓ`.
      have hX : (M'.1 - A.1) * (B.2 - A.2) - (M'.2 - A.2) * (B.1 - A.1) ≠ 0 := by
        intro h
        have hM'ℓ := (mem_iff_cross_eq_zero hAB hAℓ hBℓ M').mpr h
        exact hℓ' (Subtype.ext (Set.ext fun P ↦
          (mem_iff_cross_eq_zero hM'A.symm hAℓ' hM'ℓ' P).trans
            (mem_iff_cross_eq_zero hM'A.symm hAℓ hM'ℓ P).symm))
      have hc := cross_eq_zero_of_parallel hkn hM'k hMk hB'n hBn
      have hd := (mem_iff_cross_eq_zero hAB hAℓ hBℓ M).mp hMℓ
      rw [hB'₁, hB'₂] at hc
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · have := (mul_eq_zero.mp (by
          linear_combination (2 * (M'.1 - A.1) - (B.1 - A.1)) * hd + (B.1 - A.1) * hc :
          ((M'.1 - A.1) * (B.2 - A.2) - (M'.2 - A.2) * (B.1 - A.1)) *
            (2 * (M.1 - A.1) - (B.1 - A.1)) = 0)).resolve_left hX
        linear_combination this
      · have := (mul_eq_zero.mp (by
          linear_combination (2 * (M'.2 - A.2) - (B.2 - A.2)) * hd + (B.2 - A.2) * hc :
          ((M'.1 - A.1) * (B.2 - A.2) - (M'.2 - A.2) * (B.1 - A.1)) *
            (2 * (M.2 - A.2) - (B.2 - A.2)) = 0)).resolve_left hX
        linear_combination this
  · intro hM
    have hM₁ : 2 * M.1 = A.1 + B.1 := by simpa [smul_eq_mul] using congrArg Prod.fst hM
    have hM₂ : 2 * M.2 = A.2 + B.2 := by simpa [smul_eq_mul] using congrArg Prod.snd hM
    by_cases hAB : A = B
    · subst hAB
      refine Or.inl ⟨rfl, Prod.ext ?_ ?_⟩
      · exact mul_left_cancel₀ h2 (by linear_combination hM₁)
      · exact mul_left_cancel₀ h2 (by linear_combination hM₂)
    refine Or.inr ⟨hAB, ?_⟩
    obtain ⟨e₁, e₂, he⟩ := exists_cross_ne_zero hAB
    obtain ⟨M', hM'₁, hM'₂⟩ : ∃ M' : F × F, M'.1 = A.1 + e₁ ∧ M'.2 = A.2 + e₂ :=
      ⟨(A.1 + e₁, A.2 + e₂), rfl, rfl⟩
    obtain ⟨B', hB'₁, hB'₂⟩ : ∃ B' : F × F, B'.1 = A.1 + 2 * e₁ ∧ B'.2 = A.2 + 2 * e₂ :=
      ⟨(A.1 + 2 * e₁, A.2 + 2 * e₂), rfl, rfl⟩
    obtain ⟨ℓ, hAℓ, hBℓ⟩ := exists_line_through A B
    obtain ⟨ℓ', hAℓ', hM'ℓ'⟩ := exists_line_through A M'
    obtain ⟨n, hB'n, hBn⟩ := exists_line_through B' B
    obtain ⟨k, hM'k, hMk⟩ := exists_line_through M' M
    refine ⟨ℓ, ℓ', n, k, M', B', hAℓ, hBℓ, ?_, hAℓ', hM'ℓ', ?_, ?_, hB'n, hBn, hM'k, ?_, ?_, hMk⟩
    · rintro rfl
      have h := (mem_iff_cross_eq_zero hAB hAℓ' hBℓ M').mp hM'ℓ'
      rw [hM'₁, hM'₂] at h
      exact he (by linear_combination h)
    · intro h
      rw [h] at hM'₁ hM'₂
      exact he (by linear_combination (A.2 - B.2) * hM'₁ + (B.1 - A.1) * hM'₂)
    · rw [coordinatePlane_isSymmetricPoint_iff]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [hB'₁, hM'₁]
        ring
      · rw [hB'₂, hM'₂]
        ring
    · refine parallel_of_cross_eq_zero (ne_of_cross_ne_zero (B.1 - A.1) (B.2 - A.2) ?_)
        (ne_of_cross_ne_zero (B.1 - A.1) (B.2 - A.2) ?_) hM'k hMk hB'n hBn ?_
      · rw [hM'₁, hM'₂]
        intro h
        refine he ((mul_eq_zero.mp (?_ : (2 : F) * _ = 0)).resolve_left h2)
        linear_combination (-2) * h + (B.2 - A.2) * hM₁ - (B.1 - A.1) * hM₂
      · rw [hB'₁, hB'₂]
        intro h
        refine he ((mul_eq_zero.mp (?_ : (2 : F) * _ = 0)).resolve_left h2)
        linear_combination -h
      · refine (mul_eq_zero.mp (?_ : (2 : F) * _ = 0)).resolve_left h2
        rw [hM'₁, hM'₂, hB'₁, hB'₂]
        linear_combination (B.2 - A.2 - 2 * e₂) * hM₁ - (B.1 - A.1 - 2 * e₁) * hM₂
    · change M ∈ ℓ.1
      rw [mem_iff_cross_eq_zero hAB hAℓ hBℓ]
      refine (mul_eq_zero.mp (?_ : (2 : F) * _ = 0)).resolve_left h2
      linear_combination (B.2 - A.2) * hM₁ - (B.1 - A.1) * hM₂

/-- **Symmetry in the first axis of the plane over a field.** In the plane over a field $F$ in which
$2 \ne 0$, with $\ell$ the line $y = 0$, the point $B$ is the symmetric point of $A$ with respect to
$\ell$, $\mathit{Sym}(B, \ell, A)$, if and only if $B = (A_1, -A_2)$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 2, on axiomatic geometry (the vocabularies, the axioms and Definitions 1–3, with the
symmetric-point, midpoint and symmetric-axis constructions). -/
theorem coordinatePlane_sym_xAxis_iff (h2 : (2 : F) ≠ 0) {A B : F × F} :
    (coordinatePlane F).Sym B (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero)) A ↔
      B = (A.1, -A.2) := by
  constructor
  · rintro (⟨hBA, M, m, hM, hBm, hAm, hMx, a₀, b₀, c₀, a₁, b₁, c₁, h₀, h₁, h⟩ | ⟨rfl, hBx⟩)
    · rw [coordinatePlane_isMidpoint_iff h2] at hM
      have hM₂ : 2 * M.2 = B.2 + A.2 := by simpa [smul_eq_mul] using congrArg Prod.snd hM
      have hMx : 0 * M.1 + 1 * M.2 + 0 = 0 := hMx
      -- The line `y = 0` has only the equations `b₁ y = 0` with `b₁ ≠ 0`.
      have e₁ := Set.ext_iff.mp h₁
      have hc₁ : a₁ * 0 + b₁ * 0 + c₁ = 0 := (e₁ (0, 0)).mp (by simp)
      have ha₁ : a₁ * 1 + b₁ * 0 + c₁ = 0 := (e₁ (1, 0)).mp (by simp)
      have hb₁ : a₁ * 0 + b₁ * 1 + c₁ ≠ 0 := fun h' ↦ by simpa using (e₁ (0, 1)).mpr h'
      have hb₁' : b₁ ≠ 0 := fun hb ↦ hb₁ (by linear_combination hc₁ + hb)
      have hb₀ : b₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination h - a₀ * (ha₁ - hc₁) : b₀ * b₁ = 0)).resolve_right
          hb₁'
      -- So `m` is a line `a₀ x + c₀ = 0` with `a₀ ≠ 0`, and `A`, `B` have the same abscissa.
      obtain ⟨_, a, b, c, hab, rfl⟩ := m
      have e₀ := Set.ext_iff.mp h₀
      have hA₀ : a₀ * A.1 + b₀ * A.2 + c₀ = 0 := (e₀ A).mp hAm
      have hB₀ : a₀ * B.1 + b₀ * B.2 + c₀ = 0 := (e₀ B).mp hBm
      have ha₀ : a₀ ≠ 0 := by
        intro ha
        have hall : ∀ P : F × F, a * P.1 + b * P.2 + c = 0 := fun P ↦
          (e₀ P).mpr (show a₀ * P.1 + b₀ * P.2 + c₀ = 0 by
            rw [ha, hb₀]; linear_combination hA₀ - A.1 * ha - A.2 * hb₀)
        have p₀ := hall (0, 0)
        have p₁ := hall (1, 0)
        have p₂ := hall (0, 1)
        simp only [mul_zero, mul_one, add_zero, zero_add] at p₀ p₁ p₂
        rcases hab with h' | h'
        · exact h' (by linear_combination p₁ - p₀)
        · exact h' (by linear_combination p₂ - p₀)
      have h₁' : B.1 = A.1 :=
        mul_left_cancel₀ ha₀ (by linear_combination hB₀ - hA₀ - (B.2 - A.2) * hb₀)
      refine Prod.ext h₁' ?_
      change B.2 = -A.2
      linear_combination -hM₂ + 2 * hMx
    · have hBx : 0 * B.1 + 1 * B.2 + 0 = 0 := hBx
      refine Prod.ext rfl ?_
      change B.2 = -B.2
      linear_combination 2 * hBx
  · intro hB
    subst hB
    by_cases hA : A.2 = 0
    · refine Or.inr ⟨Prod.ext rfl (by simp [hA]), ?_⟩
      change 0 * A.1 + 1 * (-A.2) + 0 = 0
      simp [hA]
    · refine Or.inl ⟨fun h ↦ hA ?_, (A.1, 0), CoordinateLine.ofEquation 1 0 (-A.1)
        (Or.inl one_ne_zero), ?_, ?_, ?_, ?_, ⟨1, 0, -A.1, 0, 1, 0, rfl, rfl, by ring⟩⟩
      · have h' : -A.2 = A.2 := congrArg Prod.snd h
        exact (mul_eq_zero.mp (by linear_combination -h' : (2 : F) * A.2 = 0)).resolve_left h2
      · rw [coordinatePlane_isMidpoint_iff h2]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] <;> ring
      · change 1 * A.1 + 0 * (-A.2) + -A.1 = 0
        ring
      · change 1 * A.1 + 0 * A.2 + -A.1 = 0
        ring
      · change 0 * A.1 + 1 * 0 + 0 = 0
        ring

end CoordinatePlane

/-- **The construction of the printed infinity schema can cycle.** In the real plane
$\Pi_\mathbb{R}$, let $\ell$ be the line $y = 0$, $A = (0, 0)$, $B = (1, 1)$ and $C = (0, -1)$.
Points $A_1$, $A_2$, $A_3$ follow the construction of (InfLines) (with $A_0 = A$, each $A_{n+1}$
lies on $\ell$ and on a line through $C$ parallel to a line through $A_n$ and $B$) if and only if
$A_1 = (1, 0)$, $A_2 = (0, 0)$ and $A_3 = (1, 0)$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 2, on axiomatic geometry (the vocabularies, the axioms and Definitions 1–3, with the
symmetric-point, midpoint and symmetric-axis constructions). -/
theorem realPlane_infLinesStep_cycle {ℓ : CoordinateLine ℝ}
    (hℓ : ∀ P : ℝ × ℝ, realPlane.Inc P ℓ ↔ P.2 = 0) (a : ℕ → ℝ × ℝ) :
    (realPlane.InfLinesStep ℓ (1, 1) (0, -1) (0, 0) (a 1) ∧
        realPlane.InfLinesStep ℓ (1, 1) (0, -1) (a 1) (a 2) ∧
        realPlane.InfLinesStep ℓ (1, 1) (0, -1) (a 2) (a 3)) ↔
      a 1 = (1, 0) ∧ a 2 = (0, 0) ∧ a 3 = (1, 0) := by
  have hC : ((0 : ℝ), (-1 : ℝ)) ∉ ℓ.1 := fun h ↦ by simpa using (hℓ _).mp h
  have hmem : ∀ P : ℝ × ℝ, P ∈ ℓ.1 ↔ P.2 = 0 := hℓ
  have step : ∀ P Q : ℝ × ℝ, P.2 = 0 →
      (realPlane.InfLinesStep ℓ (1, 1) (0, -1) P Q ↔ Q = (1 - P.1, 0)) := by
    intro P Q hP
    have hPB : P ≠ (1, 1) := fun h ↦ by simp [h] at hP
    change (coordinatePlane ℝ).InfLinesStep ℓ (1, 1) (0, -1) P Q ↔ _
    rw [coordinatePlane_infLinesStep_iff_cross hC hPB, hmem]
    constructor
    · rintro ⟨hQ, h⟩
      refine Prod.ext ?_ hQ
      simp only [hP, hQ] at h ⊢
      linear_combination h
    · rintro rfl
      simp [hP]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have e₁ : a 1 = (1, 0) := by simpa using (step (0, 0) (a 1) rfl).mp h₁
    rw [e₁] at h₂
    have e₂ : a 2 = (0, 0) := by simpa using (step (1, 0) (a 2) rfl).mp h₂
    rw [e₂] at h₃
    have e₃ : a 3 = (1, 0) := by simpa using (step (0, 0) (a 3) rfl).mp h₃
    exact ⟨e₁, e₂, e₃⟩
  · rintro ⟨e₁, e₂, e₃⟩
    rw [e₁, e₂, e₃]
    refine ⟨(step _ _ rfl).mpr ?_, (step _ _ rfl).mpr ?_, (step _ _ rfl).mpr ?_⟩ <;> norm_num

/-- **The construction of (InfLines) in the plane over a field.** Let $F$ be a field and, in the
plane over $F$, let $A$, $B$, $C$ be points that are not collinear and $\ell$, $m$ lines with
$A \in \ell$, $B \notin \ell$, $C \notin \ell$, $B \in m$, $C \in m$ and $m \parallel \ell$ (so
$BC \parallel \ell$). A sequence $a(1), a(2), \dots$ of points follows the construction of
(InfLines), that is, $a(1)$ lies on $\ell$ and on a line through $C$ parallel to a line through $A$
and $B$, and $a(n+1)$ lies on $\ell$ and on a line through $C$ parallel to a line through $a(n)$ and
$B$ for every $n \ge 1$, if and only if $a(n) = A + n (C - B)$ for every $n \ge 1$.

Source: derived here, after L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami
planes", in *Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R.
Iemhoff and F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2, <https://arxiv.org/abs/2012.03250v2>:
Section 2, on axiomatic geometry (the vocabularies, the axioms and Definitions 1–3, with the
symmetric-point, midpoint and symmetric-axis constructions). -/
theorem coordinatePlane_infLinesStep_iff {F : Type*} [Field F] {A B C : F × F}
    {ℓ m : CoordinateLine F} (hABC : ¬ (coordinatePlane F).Collinear A B C)
    (hAℓ : (coordinatePlane F).Inc A ℓ) (hBℓ : ¬ (coordinatePlane F).Inc B ℓ)
    (hCℓ : ¬ (coordinatePlane F).Inc C ℓ) (hBm : (coordinatePlane F).Inc B m)
    (hCm : (coordinatePlane F).Inc C m) (hmℓ : (coordinatePlane F).Parallel m ℓ)
    (a : ℕ → F × F) :
    ((coordinatePlane F).InfLinesStep ℓ B C A (a 1) ∧
        ∀ n : ℕ, 1 ≤ n → (coordinatePlane F).InfLinesStep ℓ B C (a n) (a (n + 1))) ↔
      ∀ n : ℕ, 1 ≤ n → a n = A + (n : F) • (C - B) := by
  have key := coordinatePlane_infLinesStep_iff_eq_add hABC hAℓ hBℓ hCℓ hBm hCm hmℓ
  constructor
  · rintro ⟨h₁, h⟩ n hn
    exact coordinatePlane_eq_add_of_infLinesStep hABC hAℓ hBℓ hCℓ hBm hCm hmℓ (j := n) h₁
      (fun k hk _ ↦ h k hk) n hn le_rfl
  · intro h
    refine ⟨?_, fun n hn ↦ ?_⟩
    · have h₁ := (key 0 (a 1)).mpr (by rw [h 1 le_rfl, Nat.cast_one, zero_add])
      rwa [zero_smul, add_zero] at h₁
    · rw [h n hn, h (n + 1) (by omega)]
      exact (key n _).mpr (by rw [Nat.cast_add_one])

/-- **(InfLines) in the plane over a field.** For a field $F$, the plane over $F$ satisfies the
infinity axiom schema (InfLines) if and only if $F$ has characteristic $0$.

The source asserts that the infinity axiom holds in the plane over a field of characteristic $0$
(proof of Theorem 1 (i), Section 5), for the schema as it prints it. For the corrected schema the
equivalence is derived here.

Source: L. Beklemishev, A. Dmitrieva and J. A. Makowsky, "Axiomatizing origami planes", in
*Dick de Jongh on Intuitionistic and Provability Logics* (eds. N. Bezhanishvili, R. Iemhoff and
F. Yang), Outstanding Contributions to Logic, Springer, 2024, pp. 353–377,
doi:10.1007/978-3-031-47921-2_12; read as arXiv:2012.03250v2,
<https://arxiv.org/abs/2012.03250v2>: Section 2, on axiomatic geometry (the
vocabularies, the axioms and Definitions 1–3, with the symmetric-point, midpoint and
symmetric-axis constructions). -/
theorem coordinatePlane_infLines_iff_charZero (F : Type*) [Field F] :
    (coordinatePlane F).InfLines ↔ CharZero F := by
  have mem : ∀ (P : F × F) (a b c : F) (h : a ≠ 0 ∨ b ≠ 0),
      (coordinatePlane F).Inc P (CoordinateLine.ofEquation a b c h) ↔
        a * P.1 + b * P.2 + c = 0 := fun _ _ _ _ _ ↦ Iff.rfl
  constructor
  · intro hInf
    refine charZero_of_inj_zero fun p hp ↦ ?_
    by_contra hp0
    -- The line `ℓ : y = 0` through `A = (0, 0)`, and `B = (0, 1)`, `C = (1, 1)` on `m : y = 1`.
    have hABC : ¬ (coordinatePlane F).Collinear ((0 : F), (0 : F)) ((0 : F), (1 : F))
        ((1 : F), (1 : F)) := by
      rintro ⟨⟨_, a, b, c, hab, rfl⟩, hA, hB, hC⟩
      change a * 0 + b * 0 + c = 0 at hA
      change a * 0 + b * 1 + c = 0 at hB
      change a * 1 + b * 1 + c = 0 at hC
      rcases hab with h | h
      · exact h (by linear_combination hC - hB)
      · exact h (by linear_combination hB - hA)
    have hAℓ : (coordinatePlane F).Inc ((0 : F), (0 : F))
        (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero)) := (mem _ _ _ _ _).mpr (by ring)
    have hBℓ : ¬ (coordinatePlane F).Inc ((0 : F), (1 : F))
        (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero)) := by rw [mem]; norm_num
    have hCℓ : ¬ (coordinatePlane F).Inc ((1 : F), (1 : F))
        (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero)) := by rw [mem]; norm_num
    have hBm : (coordinatePlane F).Inc ((0 : F), (1 : F))
        (CoordinateLine.ofEquation 0 1 (-1) (Or.inr one_ne_zero)) := (mem _ _ _ _ _).mpr (by ring)
    have hCm : (coordinatePlane F).Inc ((1 : F), (1 : F))
        (CoordinateLine.ofEquation 0 1 (-1) (Or.inr one_ne_zero)) := (mem _ _ _ _ _).mpr (by ring)
    have hmℓ : (coordinatePlane F).Parallel
        (CoordinateLine.ofEquation 0 1 (-1) (Or.inr one_ne_zero))
        (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero)) :=
      Or.inr fun ⟨P, h₁, h₂⟩ ↦ one_ne_zero (by
        rw [mem] at h₁ h₂
        linear_combination h₂ - h₁)
    have hstep := (coordinatePlane_infLinesStep_iff hABC hAℓ hBℓ hCℓ hBm hCm hmℓ
      (fun n : ℕ ↦ ((0 : F), (0 : F)) + (n : F) • (((1 : F), (1 : F)) - ((0 : F), (1 : F))))).mpr
      fun _ _ ↦ rfl
    refine hInf 1 (p + 1) le_rfl (by omega) _ _ _ _ _ hABC hAℓ hBℓ hCℓ hBm hCm hmℓ
      (fun n : ℕ ↦ ((0 : F), (0 : F)) + (n : F) • (((1 : F), (1 : F)) - ((0 : F), (1 : F))))
      hstep.1 (fun n hn _ ↦ hstep.2 n hn) ?_
    rw [Nat.cast_add_one p, hp, zero_add, Nat.cast_one]
  · intro hF i j hi hij A B C ℓ m hABC hAℓ hBℓ hCℓ hBm hCm hmℓ a h₁ h heq
    have e := coordinatePlane_eq_add_of_infLinesStep hABC hAℓ hBℓ hCℓ hBm hCm hmℓ h₁ h
    rw [e i hi hij.le, e j (by omega) le_rfl] at heq
    have hBC : B ≠ C := by
      rintro rfl
      obtain ⟨L, hAL, hBL⟩ := exists_line_through A B
      exact hABC ⟨L, hAL, hBL, hBL⟩
    have e₁ := congrArg Prod.fst heq
    have e₂ := congrArg Prod.snd heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at e₁ e₂
    have hij' : (i : F) - j = 0 :=
      eq_zero_of_mul_eq_zero_of_mul_eq_zero (sub_ne_zero_or_sub_ne_zero hBC)
        (by linear_combination e₁) (by linear_combination e₂)
    exact hij.ne (Nat.cast_injective (sub_eq_zero.mp hij'))

end WuPlane
