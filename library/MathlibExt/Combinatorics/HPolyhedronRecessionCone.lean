/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib

/-!
# Recession cone and lineality space of an H-polyhedron

`MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.hPolyhedron` is the set
of vectors satisfying finitely many componentwise affine inequalities.
`MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.polyhedralCone` is the
homogeneous case. `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.recessionCone`
contains directions preserving a set along every nonnegative ray, and
`MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.linealitySpace` is its
intersection with its negative.
`MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.IsRationalPolyhedron` says
that the data `(A, b)` of an H-polyhedron have rational entries, and
`MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.IsPolytope` that the
H-polyhedron is bounded. `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.fgCone`
is the cone of nonnegative combinations of a finite set, and
`MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.IsPointed` says that a set has
lineality space `{0}`.

## Main results

* `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.hPolyhedron_empty`:
  an H-polyhedron with no constraints is the whole space.
* `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.fgCone_empty`:
  the empty set spans the cone `{0}`.
* `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.recession_cone_hPolyhedron`:
  for a nonempty H-polyhedron, the recession cone is the homogeneous polyhedral
  cone and the lineality space is the kernel of the constraint matrix.

Sources:
A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986
(paperback 1998), Ch. 7-8 (§7.1-7.2, §8.2).
G. M. Ziegler, _Lectures on Polytopes_, Graduate Texts in Mathematics 152,
Springer, 1995, Lecture 1, pp. 27-31.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted

open Matrix
open scoped BigOperators Pointwise

/-- **H-polyhedron.** The H-polyhedron defined by a real `m × n` matrix `A` and
a vector `b ∈ ℝᵐ` is the set `{x ∈ ℝⁿ : A x ≤ b}` with the inequality
componentwise. With no constraints (`m = 0`) this is all of `ℝⁿ`
(`hPolyhedron_empty`).

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def hPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- **H-polyhedron with no constraints.** With `m = 0` there are no inequalities,
so the H-polyhedron is all of `ℝⁿ`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1. -/
theorem hPolyhedron_empty {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℝ)
    (b : Fin 0 → ℝ) : hPolyhedron A b = Set.univ := by
  ext x
  simp [hPolyhedron]

/-- **Rational polyhedron.** The pair `(A, b)` defining the H-polyhedron `P(A, b)` is
rational when the constraint matrix `A` and the right-hand side `b` have rational entries;
this is a property of the pair, not of the set `P(A, b)`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def IsRationalPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Prop :=
  ∃ (Aq : Matrix (Fin m) (Fin n) ℚ) (bq : Fin m → ℚ),
    A = Aq.map Rat.cast ∧ b = fun i => (bq i : ℝ)

/-- **Polytope.** An H-polyhedron is a polytope when it is bounded.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def IsPolytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Prop :=
  Bornology.IsBounded (hPolyhedron A b)

/-- **Polyhedral cone.** The polyhedral cone cut out by a real `m × n` matrix
`A` is the H-polyhedron `P(A, 0) = {x : A x ≤ 0}`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.1; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def polyhedralCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  hPolyhedron A 0

/-- **Finitely generated cone.** The cone spanned by a finite set `R ⊆ ℝⁿ` is
the set of sums `∑ r ∈ R, λ_r r` with coefficients `λ_r ≥ 0` (the weights are
functions on all of `ℝⁿ`, supported on `R`). The empty set spans `{0}`
(`fgCone_empty`).

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.2; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def fgCone {n : ℕ} (R : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∃ w : (Fin n → ℝ) → ℝ, (∀ r ∈ R, 0 ≤ w r) ∧ (∀ r ∉ R, w r = 0) ∧
    ∑ r ∈ R, w r • r = y}

/-- **Cone spanned by the empty set.** With no generators the only nonnegative
combination is the empty sum `0`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§7.2. -/
theorem fgCone_empty {n : ℕ} : fgCone (∅ : Finset (Fin n → ℝ)) = {0} := by
  ext y
  simp only [fgCone, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, _, _, hsum⟩
    rw [Finset.sum_empty] at hsum
    exact hsum.symm
  · intro hy
    refine ⟨0, fun r _ => le_rfl, fun r _ => rfl, ?_⟩
    rw [Finset.sum_empty]
    exact hy.symm

/-- **Recession cone.** The recession (characteristic) cone of `P ⊆ ℝⁿ` is the
set of directions `d` such that `x + t d ∈ P` for every `x ∈ P` and every
`t ≥ 0`. It is defined for every set `P`; for `P = ∅` the condition is vacuous
and the cone is all of `ℝⁿ`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§8.2; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def recessionCone {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {d | ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ P}

/-- **Lineality space.** The lineality space of `P ⊆ ℝⁿ` is
`rec(P) ∩ (-rec(P))`, where `rec(P)` is the recession cone of `P` and
`-rec(P) = {-d : d ∈ rec(P)}`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§8.2; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def linealitySpace {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  recessionCone P ∩ -recessionCone P

/-- **Pointed polyhedron.** A set `P ⊆ ℝⁿ`, such as a polyhedron, is pointed when
its lineality space is `{0}`.

Source: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986,
§8.2; G. M. Ziegler, _Lectures on Polytopes_, Springer, 1995, Lecture 1. -/
def IsPointed {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  linealitySpace P = {0}

/-- **Recession cone and lineality space of an H-polyhedron.** Let
`P = P(A, b)` be nonempty. Then its recession cone is `{d : A d ≤ 0}`, the
polyhedral cone `polyhedralCone A`, independent of `b`; and its lineality
space is `ker A = {d : A d = 0}`.

Sources: A. Schrijver, _Theory of Linear and Integer Programming_, Wiley, 1986
(paperback 1998), Ch. 7-8 (§7.1-7.2, §8.2),
https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326;
G. M. Ziegler, _Lectures on Polytopes_, Graduate Texts in Mathematics 152,
Springer, 1995, Lecture 1, pp. 27-31,
https://doi.org/10.1007/978-1-4613-8431-1. -/
public theorem recession_cone_hPolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (hPolyhedron A b).Nonempty) :
    recessionCone (hPolyhedron A b) = polyhedralCone A ∧
      linealitySpace (hPolyhedron A b) = {d | A *ᵥ d = 0}
    := by
  have hrec : recessionCone (hPolyhedron A b) = polyhedralCone A := by
    ext d
    constructor
    · intro hd
      obtain ⟨x, hx⟩ := hne
      change A *ᵥ d ≤ 0
      intro i
      by_contra h
      have hpos : 0 < (A *ᵥ d) i := lt_of_not_ge h
      let t : ℝ := (b i - (A *ᵥ x) i + 1) / (A *ᵥ d) i
      have ht : 0 ≤ t := div_nonneg (by linarith [hx i]) hpos.le
      have hbound := hd x hx t ht i
      rw [mulVec_add, mulVec_smul] at hbound
      have hmul : t * (A *ᵥ d) i = b i - (A *ᵥ x) i + 1 :=
        div_mul_cancel₀ _ (ne_of_gt hpos)
      change (A *ᵥ x) i + t * (A *ᵥ d) i ≤ b i at hbound
      linarith
    · intro hd x hx t ht i
      change (A *ᵥ (x + t • d)) i ≤ b i
      rw [mulVec_add, mulVec_smul]
      change (A *ᵥ x) i + t * (A *ᵥ d) i ≤ b i
      have hmul : t * (A *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hd i)
      linarith [hx i]
  refine ⟨hrec, ?_⟩
  rw [linealitySpace, hrec]
  ext d
  simp only [Set.mem_inter_iff, Set.mem_neg, polyhedralCone, hPolyhedron,
    Set.mem_ofPred_eq, mulVec_neg, neg_nonpos]
  constructor
  · rintro ⟨hneg, hpos⟩
    exact le_antisymm hneg hpos
  · intro h
    rw [h]
    exact ⟨le_rfl, le_rfl⟩

end MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted
