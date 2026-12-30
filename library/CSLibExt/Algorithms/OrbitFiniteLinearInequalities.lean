/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.OrbitFinite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Orbit-finite systems of linear inequalities

An orbit-finite system of linear inequalities has rows and unknowns indexed by orbit-finite sets
with atoms: infinitely many inequalities and unknowns, but only finitely many up to renaming
atoms. A solution is a finitely supported real vector over the unknowns whose inner product with
every row of the matrix is defined and at least the row's target; a finitary solution has finitely
many nonzero entries. This module defines vectors, their inner product, orbit-finite systems,
their real and integer solutions, the atom dimension of an orbit, the finite representation of a
system and the decision problem FinIneqSolv.

## Conventions

- Atoms form a type `𝔸` acted on by the group `Equiv.Perm 𝔸` of all its permutations; the page
  fixes a countably infinite set of atoms, and the finite representation takes `𝔸 = ℕ`. A set
  with atoms is a subset of a carrier type with an action of `Equiv.Perm 𝔸`. Supports are
  Mathlib's `MulAction.Supports`, for sets through the pointwise action, and orbit-finiteness is
  `Cslib.Nominal.OrbitFinite (Equiv.Perm 𝔸) 𝔸`.
- A vector over `B : Set X` is a function `X → ℝ` whose values outside `B` are ignored. It is
  finitely supported when some finite set `T` of atoms supports `B` and every permutation fixing
  `T` pointwise preserves its values on `B` (`IsFinitelySupportedOn`).
- A matrix is a function `X → Y → ℤ` read on `B × C`, with the diagonal action on pairs, and a
  target is a function `X → ℤ` read on `B`.
- `innerProduct` is Mathlib's `finsum` over `B`: the sum of the nonzero terms when there are
  finitely many of them (`InnerDefined`), and `0` otherwise.
- In the finite representation an atom is a natural number and an integer is a pair `(p, q)` of
  natural numbers standing for `p - q`; natural numbers are encoded in binary. An orbit is given
  by a tuple of distinct atoms, as a list, and a group of permutations of its positions, listed
  by its elements, each the list of its values; it stands for the orbit of the set of
  rearrangements of the tuple by the group.

## References

* [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*][ghosh2024orbitv4]
  (not read; unverified).
-/

public section

open MulAction
open scoped Pointwise

namespace Cslib.Nominal.OrbitFiniteSystems

variable {𝔸 X Y : Type*}

section Vectors

variable [MulAction (Equiv.Perm 𝔸) X]

variable (𝔸) in
/-- **Finitely supported function on a set with atoms.** A function $v$ on a set $B$ with atoms
is finitely supported when some finite set $T$ of atoms supports $B$ and $v(\pi b) = v(b)$ for
every $b \in B$ and every permutation $\pi$ of the atoms fixing $T$ pointwise. Reading a function
on $B$ through a function on the whole carrier, whose values outside $B$ are ignored, is
introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
def IsFinitelySupportedOn {R : Type*} (B : Set X) (v : X → R) : Prop :=
  ∃ T : Finset 𝔸, MulAction.Supports (Equiv.Perm 𝔸) (T : Set 𝔸) B ∧
    ∀ π ∈ fixingSubgroup (Equiv.Perm 𝔸) (T : Set 𝔸), ∀ b ∈ B, v (π • b) = v b

-- Unfolds the unexposed definition, for computations in the tests.
theorem isFinitelySupportedOn_iff {R : Type*} {B : Set X} {v : X → R} :
    IsFinitelySupportedOn 𝔸 B v ↔
      ∃ T : Finset 𝔸, MulAction.Supports (Equiv.Perm 𝔸) (T : Set 𝔸) B ∧
        ∀ π ∈ fixingSubgroup (Equiv.Perm 𝔸) (T : Set 𝔸), ∀ b ∈ B, v (π • b) = v b := by
  rw [IsFinitelySupportedOn]

variable (𝔸) in
/-- **Vector over a set with atoms.** A vector over a set $B$ with atoms is a finitely supported
function $v : B \to \mathbb{R}$.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
def IsVector (B : Set X) (v : X → ℝ) : Prop :=
  IsFinitelySupportedOn 𝔸 B v

-- Unfolds the unexposed definition, for computations in the tests.
theorem isVector_iff {B : Set X} {v : X → ℝ} : IsVector 𝔸 B v ↔ IsFinitelySupportedOn 𝔸 B v := by
  rw [IsVector]

variable (𝔸) in
/-- **Integer vector.** A vector $v$ over a set $B$ with atoms is an integer vector when every
value $v(b)$ with $b \in B$ is an integer.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
def IsIntegerVector (B : Set X) (v : X → ℝ) : Prop :=
  IsVector 𝔸 B v ∧ ∀ b ∈ B, ∃ z : ℤ, v b = z

-- Unfolds the unexposed definition, for computations in the tests.
theorem isIntegerVector_iff {B : Set X} {v : X → ℝ} :
    IsIntegerVector 𝔸 B v ↔ IsVector 𝔸 B v ∧ ∀ b ∈ B, ∃ z : ℤ, v b = z := by
  rw [IsIntegerVector]

end Vectors

/-- **Finitary vector.** A vector $v$ over a set $B$ is finitary when $v(b) \ne 0$ for only
finitely many $b \in B$.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
def IsFinitary (B : Set X) (v : X → ℝ) : Prop :=
  {b ∈ B | v b ≠ 0}.Finite

-- Unfolds the unexposed definition, for computations in the tests.
theorem isFinitary_iff {B : Set X} {v : X → ℝ} : IsFinitary B v ↔ {b ∈ B | v b ≠ 0}.Finite := by
  rw [IsFinitary]

/-- **Definedness of the inner product.** The inner product of $x$ and $y$ over a set $B$ is
defined when $x(b) y(b) \ne 0$ for only finitely many $b \in B$.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
def InnerDefined (B : Set X) (x y : X → ℝ) : Prop :=
  {b ∈ B | x b * y b ≠ 0}.Finite

-- Unfolds the unexposed definition, for computations in the tests.
theorem innerDefined_iff {B : Set X} {x y : X → ℝ} :
    InnerDefined B x y ↔ {b ∈ B | x b * y b ≠ 0}.Finite := by
  rw [InnerDefined]

/-- **Inner product.** The inner product $\langle x, y \rangle = \sum_{b \in B} x(b) y(b)$ over a
set $B$, the sum of its finitely many nonzero terms when it is defined. The value $0$ when it is
not defined is introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
noncomputable def innerProduct (B : Set X) (x y : X → ℝ) : ℝ :=
  ∑ᶠ b ∈ B, x b * y b

-- Unfolds the unexposed definition, for computations in the tests.
theorem innerProduct_eq {B : Set X} {x y : X → ℝ} : innerProduct B x y = ∑ᶠ b ∈ B, x b * y b := by
  rw [innerProduct]

/-- **System of linear inequalities indexed by sets with atoms.** A system has rows indexed by a
set $B$ and unknowns indexed by a set $C$, with an integer matrix $A : B \times C \to \mathbb{Z}$
and an integer target $t : B \to \mathbb{Z}$. Reading $A$ and $t$ through functions on the whole
carriers, whose values outside $B \times C$ and $B$ are ignored, is introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 3, the paragraph "Orbit-finite systems of linear inequalities")][ghosh2024orbitv4]
(not read; unverified). -/
structure LinearSystem (X Y : Type*) where
  /-- The row index set $B$. -/
  rows : Set X
  /-- The column index set $C$, which indexes the unknowns. -/
  cols : Set Y
  /-- The matrix $A$, read on $B \times C$. -/
  matrix : X → Y → ℤ
  /-- The target $t$, read on $B$. -/
  target : X → ℤ

section Systems

variable [MulAction (Equiv.Perm 𝔸) X] [MulAction (Equiv.Perm 𝔸) Y]

variable (𝔸) in
/-- **Orbit-finite system of linear inequalities.** A system with row index $B$ and column index
$C$ is orbit-finite when $B$ and $C$ are orbit-finite sets and the matrix
$A : B \times C \to \mathbb{Z}$ and the target $t : B \to \mathbb{Z}$ are finitely supported.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 3, the paragraph "Orbit-finite systems of linear inequalities")][ghosh2024orbitv4]
(not read; unverified). -/
def LinearSystem.IsOrbitFinite (S : LinearSystem X Y) : Prop :=
  OrbitFinite (Equiv.Perm 𝔸) 𝔸 S.rows ∧ OrbitFinite (Equiv.Perm 𝔸) 𝔸 S.cols ∧
    IsFinitelySupportedOn 𝔸 (S.rows ×ˢ S.cols) (fun p => S.matrix p.1 p.2) ∧
    IsFinitelySupportedOn 𝔸 S.rows S.target

-- Unfolds the unexposed definition, for computations in the tests.
theorem LinearSystem.isOrbitFinite_iff {S : LinearSystem X Y} :
    S.IsOrbitFinite 𝔸 ↔
      OrbitFinite (Equiv.Perm 𝔸) 𝔸 S.rows ∧ OrbitFinite (Equiv.Perm 𝔸) 𝔸 S.cols ∧
        IsFinitelySupportedOn 𝔸 (S.rows ×ˢ S.cols) (fun p => S.matrix p.1 p.2) ∧
        IsFinitelySupportedOn 𝔸 S.rows S.target := by
  rw [LinearSystem.IsOrbitFinite]

variable (𝔸) in
/-- **Solution of a system.** A vector $x$ over the column index $C$ is a solution of the system
$(A, t)$ when, for every row $b \in B$, the inner product $\langle A(b, \cdot), x \rangle$ is
defined and $\langle A(b, \cdot), x \rangle \ge t(b)$.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 3, the paragraph "Orbit-finite systems of linear inequalities")][ghosh2024orbitv4]
(not read; unverified). -/
def IsSolution (S : LinearSystem X Y) (x : Y → ℝ) : Prop :=
  IsVector 𝔸 S.cols x ∧ ∀ b ∈ S.rows,
    InnerDefined S.cols (fun c => (S.matrix b c : ℝ)) x ∧
      (S.target b : ℝ) ≤ innerProduct S.cols (fun c => (S.matrix b c : ℝ)) x

-- Unfolds the unexposed definition, for computations in the tests.
omit [MulAction (Equiv.Perm 𝔸) X] in
theorem isSolution_iff {S : LinearSystem X Y} {x : Y → ℝ} :
    IsSolution 𝔸 S x ↔ IsVector 𝔸 S.cols x ∧ ∀ b ∈ S.rows,
      InnerDefined S.cols (fun c => (S.matrix b c : ℝ)) x ∧
        (S.target b : ℝ) ≤ innerProduct S.cols (fun c => (S.matrix b c : ℝ)) x := by
  rw [IsSolution]

variable (𝔸) in
/-- **Integer solution of a system.** A $\mathbb{Z}$-solution of a system is a solution that is
an integer vector.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 3, the paragraph "Orbit-finite systems of linear inequalities")][ghosh2024orbitv4]
(not read; unverified). -/
def IsIntegerSolution (S : LinearSystem X Y) (x : Y → ℝ) : Prop :=
  IsSolution 𝔸 S x ∧ IsIntegerVector 𝔸 S.cols x

-- Unfolds the unexposed definition, for computations in the tests.
omit [MulAction (Equiv.Perm 𝔸) X] in
theorem isIntegerSolution_iff {S : LinearSystem X Y} {x : Y → ℝ} :
    IsIntegerSolution 𝔸 S x ↔ IsSolution 𝔸 S x ∧ IsIntegerVector 𝔸 S.cols x := by
  rw [IsIntegerSolution]

/-- **Solution domains.** The two domains $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$ in which
FinIneqSolv looks for solutions.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4)][ghosh2024orbitv4] (not read; unverified). -/
inductive SolutionDomain
  /-- Real solutions, $\mathbb{F} = \mathbb{R}$. -/
  | real
  /-- Integer solutions, $\mathbb{F} = \mathbb{Z}$. -/
  | int

variable (𝔸) in
/-- **Finitary solvability.** A system has a finitary $\mathbb{F}$-solution when it has a
finitary solution, which for $\mathbb{F} = \mathbb{Z}$ is moreover a $\mathbb{Z}$-solution.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4)][ghosh2024orbitv4] (not read; unverified). -/
def HasFinitarySolution (F : SolutionDomain) (S : LinearSystem X Y) : Prop :=
  ∃ x : Y → ℝ, IsFinitary S.cols x ∧
    match F with
    | .real => IsSolution 𝔸 S x
    | .int => IsIntegerSolution 𝔸 S x

-- Unfolds the unexposed definition for real solutions, for computations in the tests.
omit [MulAction (Equiv.Perm 𝔸) X] in
theorem hasFinitarySolution_real_iff {S : LinearSystem X Y} :
    HasFinitarySolution 𝔸 .real S ↔ ∃ x : Y → ℝ, IsFinitary S.cols x ∧ IsSolution 𝔸 S x := by
  rw [HasFinitarySolution]

-- Unfolds the unexposed definition for integer solutions, for computations in the tests.
omit [MulAction (Equiv.Perm 𝔸) X] in
theorem hasFinitarySolution_int_iff {S : LinearSystem X Y} :
    HasFinitarySolution 𝔸 .int S ↔
      ∃ x : Y → ℝ, IsFinitary S.cols x ∧ IsIntegerSolution 𝔸 S x := by
  rw [HasFinitarySolution]

end Systems

variable (𝔸) in
/-- **Atom dimension.** The atom dimension of the orbit of an element $x$ is the least size of a
finite set of atoms supporting $x$. The value $0$ for an element with no finite support is
introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Sections 2 and 3)][ghosh2024orbitv4] (not read; unverified). -/
noncomputable def atomDimension [MulAction (Equiv.Perm 𝔸) X] (x : X) : ℕ :=
  sInf {n | ∃ T : Finset 𝔸, T.card = n ∧ MulAction.Supports (Equiv.Perm 𝔸) (T : Set 𝔸) x}

/-! ### The finite representation -/

/-- **Sets of tuples of atoms.** Finite sets of finite tuples of natural numbers, the atoms of the
finite representation, on which a permutation of the atoms acts by renaming every entry of every
tuple. Taking the natural numbers as the atoms, and finite sets of tuples as the elements of the
represented sets, is introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4, the paragraph "Representation of input", item (2))][ghosh2024orbitv4] (not read;
unverified). -/
structure TupleSet where
  /-- The tuples, each a list of atoms. -/
  tuples : Finset (List ℕ)

instance instMulActionTupleSet : MulAction (Equiv.Perm ℕ) TupleSet where
  smul π s := ⟨s.tuples.image (List.map π)⟩
  one_smul s := by
    obtain ⟨s⟩ := s
    change TupleSet.mk (s.image (List.map ((1 : Equiv.Perm ℕ) : ℕ → ℕ))) = ⟨s⟩
    simp
  mul_smul π σ s := by
    obtain ⟨s⟩ := s
    change TupleSet.mk (s.image (List.map ⇑(π * σ))) =
      TupleSet.mk ((s.image (List.map σ)).image (List.map π))
    rw [Finset.image_image]
    congr 2
    funext l
    simp [Function.comp_def, List.map_map]

/-- **Finite representation of a system.** The data of a system given finitely: a finite common
support $T$ of the matrix and the target, as a list of atoms; the $T$-orbits making up the row
index $B$ and the column index $C$, each given by a tuple of distinct atoms and a group of
permutations of its positions; the $T$-orbits of $B \times C$, each given by one element, a pair
of such codes, with the value of the matrix there; and the value of the target on each listed
$T$-orbit of $B$. Integers are pairs $(p, q)$ of natural numbers standing for $p - q$, and the
listing of a group by its elements, each the list of its values, is introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4, the paragraph "Representation of input", items (1)–(3))][ghosh2024orbitv4] (not read;
unverified). -/
abbrev SystemCode : Type :=
  List ℕ × List (List ℕ × List (List ℕ)) × List (List ℕ × List (List ℕ)) ×
    List (((List ℕ × List (List ℕ)) × (List ℕ × List (List ℕ))) × (ℕ × ℕ)) × List (ℕ × ℕ)

/-- The tuple whose entries are those of the tuple $a$ at the positions listed by $\sigma$. -/
private def rearrange (a σ : List ℕ) : List ℕ :=
  σ.map fun i => a.getD i 0

/-- The set of rearrangements of the tuple of an orbit code by its permutations. -/
private def orbitElement (o : List ℕ × List (List ℕ)) : TupleSet :=
  ⟨(o.2.map (rearrange o.1)).toFinset⟩

/-- An orbit code is well formed when its tuple has distinct entries and its permutations, each a
list of positions, form a group of permutations of the positions. -/
private def OrbitCodeWellFormed (o : List ℕ × List (List ℕ)) : Prop :=
  o.1.Nodup ∧ (∀ σ ∈ o.2, σ.Perm (List.range o.1.length)) ∧ List.range o.1.length ∈ o.2 ∧
    ∀ σ ∈ o.2, ∀ τ ∈ o.2, rearrange σ τ ∈ o.2

/-- The orbit of $z$ under the permutations of the atoms fixing $T$ pointwise. -/
private def tOrbit {Z : Type*} [MulAction (Equiv.Perm ℕ) Z] (T : Finset ℕ) (z : Z) : Set Z :=
  MulAction.orbit (fixingSubgroup (Equiv.Perm ℕ) (T : Set ℕ)) z

/-- The row index of a representation: the union of its listed row orbits. -/
private def codeRows (c : SystemCode) : Set TupleSet :=
  {b | ∃ o ∈ c.2.1, b ∈ tOrbit c.1.toFinset (orbitElement o)}

/-- The column index of a representation: the union of its listed column orbits. -/
private def codeCols (c : SystemCode) : Set TupleSet :=
  {e | ∃ o ∈ c.2.2.1, e ∈ tOrbit c.1.toFinset (orbitElement o)}

/-- The orbit of a listed pair of orbit codes. -/
private def pairOrbit (c : SystemCode)
    (q : (List ℕ × List (List ℕ)) × (List ℕ × List (List ℕ))) : Set (TupleSet × TupleSet) :=
  tOrbit c.1.toFinset (orbitElement q.1, orbitElement q.2)

open Classical in
/-- The matrix of a representation: its value on the first listed orbit containing the pair. -/
private noncomputable def codeMatrix (c : SystemCode) (b e : TupleSet) : ℤ :=
  ((c.2.2.2.1.find? fun q => decide ((b, e) ∈ pairOrbit c q.1)).map
    fun q => (q.2.1 : ℤ) - q.2.2).getD 0

open Classical in
/-- The target of a representation: its value on the first listed row orbit containing $b$. -/
private noncomputable def codeTarget (c : SystemCode) (b : TupleSet) : ℤ :=
  (((c.2.1.zip c.2.2.2.2).find? fun q => decide (b ∈ tOrbit c.1.toFinset (orbitElement q.1))).map
    fun q => (q.2.1 : ℤ) - q.2.2).getD 0

/-- **System of a finite representation.** The system that a finite representation describes:
the row index $B$ and the column index $C$ are the unions of the listed $T$-orbits, the orbit
given by a tuple $\bar a$ of distinct atoms and a group $G$ of permutations of its positions being
the $T$-orbit of the set $\{\bar a \circ \sigma : \sigma \in G\}$ of rearrangements of $\bar a$;
the matrix takes on each $T$-orbit of $B \times C$ the value listed for it, and the target takes
on each $T$-orbit of $B$ the value listed for it. This reading of a tuple and a group as the set
of rearrangements is introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4, the paragraph "Representation of input", items (1)–(3))][ghosh2024orbitv4] (not read;
unverified). -/
noncomputable def SystemCode.toSystem (c : SystemCode) : LinearSystem TupleSet TupleSet where
  rows := codeRows c
  cols := codeCols c
  matrix := codeMatrix c
  target := codeTarget c

/-- **Well-formed finite representation.** A finite representation with support $T$ is well
formed when every tuple in it has distinct entries and every group in it is a group of
permutations of the positions of its tuple; the listed $T$-orbits of the row index $B$ are
pairwise distinct, and so are those of the column index $C$ and those of $B \times C$; the listed
elements of $B \times C$ lie in $B \times C$ and their $T$-orbits cover it; and one target value is
listed for each listed $T$-orbit of $B$.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4, the paragraph "Representation of input", items (1)–(3))][ghosh2024orbitv4] (not read;
unverified). -/
def SystemCode.WellFormed (c : SystemCode) : Prop :=
  (∀ o ∈ c.2.1, OrbitCodeWellFormed o) ∧ (∀ o ∈ c.2.2.1, OrbitCodeWellFormed o) ∧
    (∀ q ∈ c.2.2.2.1, OrbitCodeWellFormed q.1.1 ∧ OrbitCodeWellFormed q.1.2) ∧
    c.2.1.Pairwise (fun o o' =>
      tOrbit c.1.toFinset (orbitElement o) ≠ tOrbit c.1.toFinset (orbitElement o')) ∧
    c.2.2.1.Pairwise (fun o o' =>
      tOrbit c.1.toFinset (orbitElement o) ≠ tOrbit c.1.toFinset (orbitElement o')) ∧
    c.2.2.2.1.Pairwise (fun q q' => pairOrbit c q.1 ≠ pairOrbit c q'.1) ∧
    (∀ q ∈ c.2.2.2.1, orbitElement q.1.1 ∈ codeRows c ∧ orbitElement q.1.2 ∈ codeCols c) ∧
    (∀ b ∈ codeRows c, ∀ e ∈ codeCols c, ∃ q ∈ c.2.2.2.1, (b, e) ∈ pairOrbit c q.1) ∧
    c.2.2.2.2.length = c.2.1.length

open Classical in
/-- **The decision problem FinIneqSolv.** For $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$, the
problem $\mathrm{FinIneqSolv}(\mathbb{F})$ asks whether a given orbit-finite system has a finitary
$\mathbb{F}$-solution: it accepts exactly the bitstrings that decode to a well-formed finite
representation whose system has one. Rejecting every other bitstring is introduced here.

Source: as defined on the repository page
[Orbit-finite systems of linear inequalities](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/algebraic-and-numerical-algorithms/orbit-finite-linear-programming/orbit-finite-systems-of-linear-inequalities.md),
which credits [A. Ghosh, P. Hofman and S. Lasota, *Orbit-finite linear programming*
(Section 4)][ghosh2024orbitv4] (not read; unverified). -/
noncomputable def finIneqSolv (F : SolutionDomain) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun w =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := SystemCode) w with
  | some c => decide (SystemCode.WellFormed c ∧ HasFinitarySolution ℕ F (SystemCode.toSystem c))
  | none => false

open Classical in
-- Unfolds the unexposed definition, for computations in the tests.
theorem finIneqSolv_apply (F : SolutionDomain) (w : List Bool) :
    finIneqSolv F w =
      match MetaMathlibExt.BitstringEncoding.bitDecode (α := SystemCode) w with
      | some c => decide (SystemCode.WellFormed c ∧ HasFinitarySolution ℕ F (SystemCode.toSystem c))
      | none => false := by
  rw [finIneqSolv]
  rfl

end Cslib.Nominal.OrbitFiniteSystems
