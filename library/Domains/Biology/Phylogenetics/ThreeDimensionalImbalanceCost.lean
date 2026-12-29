/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.PointerMachine
public import Domains.Biology.Phylogenetics.ThreeDimensionalImbalance
import Mathlib.Data.Fintype.Card

/-! # Pointer-machine layout for the node statistics of rooted 3D trees

The machine and the input and output layout for computing the four node statistics of a rooted 3D
tree on a pointer machine (`Cslib.Computability.Machines.PointerMachine`). The scalars
are real numbers. The primitive operations are the natural-number literals, the four field
operations, the square root and the arccosine; the primitive predicates are `≤` and `=`. Every
executed instruction costs one step.

A tree is given as one record per vertex, numbered by an enumeration of the vertices. A record
holds the three coordinates of its vertex, the weight of the incoming edge, a pointer to the
record of the parent (null at the root) and a pointer to the next record of the enumeration (null
at the last record). The first pointer register points to record `0`; every other register, field
and scalar starts blank. The four statistics of a vertex are read from four scalar fields of its
record. A machine with parameter `k` also has `k` working pointer fields, `k` working scalar
fields, `k` further pointer registers and `k` scalar registers.

## Main definitions

- `ScalarOp`, `ScalarPred` and `signature`: the machine.
- `IsDescendantsFirst`: enumerations that list every vertex after all its descendants.
- `input`: the records of a rooted 3D tree.
- `Outputs`: the four statistics of every vertex other than the root in its record.

## References

- [S. J. Kersting, A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
  graph-theoretical approaches*][kersting2023measuring]
-/

public section

namespace Domains.Biology.Phylogenetics.ThreeDimensionalImbalance.Cost

open Cslib.Computability.Machines

/-- **Primitive scalar operations.** The primitive operations of the machine on real scalars:
the literal $n$ for each natural number $n$, addition, subtraction, multiplication, division,
the square root and the arccosine.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10, proof in Appendix B.2,
p. 34)][kersting2023measuring], which takes the statistics of one vertex to be computable in
constant time from the positions of the vertex and its parent and the centroid of the subtree
below it. -/
inductive ScalarOp
  /-- The literal $n$. -/
  | lit (n : ℕ)
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division. -/
  | div
  /-- The square root. -/
  | sqrt
  /-- The arccosine. -/
  | arccos

/-- **Values of the primitive scalar operations.** Every operation takes two real arguments $a$
and $b$: the literal $n$ gives the real number $n$; the field operations give $a + b$, $a - b$,
$a b$ and $a / b$, with $a / 0$ read as $0$; the square root gives $\sqrt{a}$, read as $0$ for
$a < 0$; and the arccosine gives $\arccos a$, read as $\pi$ for $a < -1$ and as $0$ for
$a > 1$.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
noncomputable def ScalarOp.eval : ScalarOp → (Fin 2 → ℝ) → ℝ
  | .lit n, _ => n
  | .add, a => a 0 + a 1
  | .sub, a => a 0 - a 1
  | .mul, a => a 0 * a 1
  | .div, a => a 0 / a 1
  | .sqrt, a => Real.sqrt (a 0)
  | .arccos, a => Real.arccos (a 0)

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_lit (n : ℕ) (a : Fin 2 → ℝ) : (ScalarOp.lit n).eval a = n := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_add (a : Fin 2 → ℝ) : ScalarOp.add.eval a = a 0 + a 1 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_sub (a : Fin 2 → ℝ) : ScalarOp.sub.eval a = a 0 - a 1 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_mul (a : Fin 2 → ℝ) : ScalarOp.mul.eval a = a 0 * a 1 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_div (a : Fin 2 → ℝ) : ScalarOp.div.eval a = a 0 / a 1 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_sqrt (a : Fin 2 → ℝ) : ScalarOp.sqrt.eval a = Real.sqrt (a 0) := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_arccos (a : Fin 2 → ℝ) :
    ScalarOp.arccos.eval a = Real.arccos (a 0) := by
  rw [ScalarOp.eval]

/-- **Primitive scalar predicates.** The primitive tests of the machine on two real scalars:
$a \le b$ and $a = b$.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
inductive ScalarPred
  /-- The test $a \le b$. -/
  | le
  /-- The test $a = b$. -/
  | eq

/-- **Values of the primitive scalar predicates.** The test $a \le b$, respectively $a = b$, of
two real scalars $a$ and $b$.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
noncomputable def ScalarPred.eval : ScalarPred → (Fin 2 → ℝ) → Bool
  | .le, a => decide (a 0 ≤ a 1)
  | .eq, a => decide (a 0 = a 1)

-- Unfold `ScalarPred.eval`.
@[simp] theorem ScalarPred.eval_le (a : Fin 2 → ℝ) : ScalarPred.le.eval a = decide (a 0 ≤ a 1) := by
  rw [ScalarPred.eval]

-- Unfold `ScalarPred.eval`.
@[simp] theorem ScalarPred.eval_eq (a : Fin 2 → ℝ) : ScalarPred.eq.eval a = decide (a 0 = a 1) := by
  rw [ScalarPred.eval]

/-- **Pointer fields of a vertex record.** The pointer to the record of the parent and the pointer
to the next record of the enumeration.

Source: introduced here, for the data structure in [S. J. Kersting, A. L. Kühn and M. Fischer,
*Measuring 3D tree imbalance of plant models using graph-theoretical approaches* (proof of
Proposition 4.10 in Appendix B.2, p. 34)][kersting2023measuring], which gives the parent and the
children of a vertex in constant time and an order listing every vertex after all its
descendants. -/
inductive VertexPtr
  /-- The pointer to the record of the parent. -/
  | parent
  /-- The pointer to the next record of the enumeration. -/
  | next
  deriving DecidableEq

instance instFiniteVertexPtr : Finite VertexPtr :=
  Finite.of_injective (fun x : VertexPtr => match x with | .parent => (0 : Fin 2) | .next => 1)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- **Scalar fields of a vertex record.** The three coordinates of the vertex, the weight of its
incoming edge, and four output fields for the node statistics.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
inductive VertexScalar
  /-- The coordinate with index $j$ of the vertex. -/
  | coord (j : Fin 3)
  /-- The weight of the incoming edge. -/
  | weight
  /-- The output field with index $j$. -/
  | stat (j : Fin 4)
  deriving DecidableEq

-- Scalar fields as `Fin 3 ⊕ Unit ⊕ Fin 4`.
private def VertexScalar.code : VertexScalar → Fin 3 ⊕ Unit ⊕ Fin 4
  | .coord j => .inl j
  | .weight => .inr (.inl ())
  | .stat j => .inr (.inr j)

instance instFiniteVertexScalar : Finite VertexScalar :=
  Finite.of_injective VertexScalar.code
    (by intro a b h; cases a <;> cases b <;> simp_all [VertexScalar.code])

/-- **Output fields.** The output field of each node statistic: $0$ for the centroid angle
$\mathcal{A}$, $1$ for the minimal centroid angle $\alpha$, $2$ for the relative centroid distance
$\mu$ and $3$ for the expanded relative centroid distance $\mathcal{M}$.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
def outputSlot : NodeStatistic → Fin 4
  | .centroidAngle => 0
  | .minimalCentroidAngle => 1
  | .relativeCentroidDistance => 2
  | .expandedRelativeCentroidDistance => 3

-- Unfold `outputSlot`.
@[simp] theorem outputSlot_centroidAngle : outputSlot .centroidAngle = 0 := by
  rw [outputSlot]

-- Unfold `outputSlot`.
@[simp] theorem outputSlot_minimalCentroidAngle : outputSlot .minimalCentroidAngle = 1 := by
  rw [outputSlot]

-- Unfold `outputSlot`.
@[simp] theorem outputSlot_relativeCentroidDistance : outputSlot .relativeCentroidDistance = 2 := by
  rw [outputSlot]

-- Unfold `outputSlot`.
@[simp] theorem outputSlot_expandedRelativeCentroidDistance :
    outputSlot .expandedRelativeCentroidDistance = 3 := by
  rw [outputSlot]

-- An `abbrev`, so that importers see the machine's field, register and scalar types and can
-- write programs for it.
/-- **Pointer machine for the node statistics.** For $k \in \mathbb{N}$, the pointer machine whose
scalars are real numbers, blank $0$. Its primitive operations take two real registers: the
natural-number literals (which ignore both), addition, subtraction, multiplication and division,
and the square root and the arccosine (which ignore the second). Its primitive tests are $a \le b$
and $a = b$ on two real registers. Its records have the pointer fields of a vertex record (to the
parent and to the next record), $k$ working pointer fields, the scalar fields of a vertex record
(three coordinates, an edge weight and four outputs) and $k$ working scalar fields; it has
$k + 1$ pointer registers and $k$ scalar registers. Every executed instruction costs one step.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
noncomputable abbrev signature (k : ℕ) : PointerMachine.Signature where
  PtrField := VertexPtr ⊕ Fin k
  ScalarField := VertexScalar ⊕ Fin k
  PtrReg := Fin (k + 1)
  ScalarReg := Fin k
  Scalar := ℝ
  blank := 0
  Op := ScalarOp
  opArity _ := 2
  evalOp := ScalarOp.eval
  Pred := ScalarPred
  predArity _ := 2
  evalPred := ScalarPred.eval

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Descendants-first enumerations.** An enumeration $e$ of the vertices of a rooted 3D tree
lists every vertex after all its descendants: $e(u) \le e(v)$ whenever $u$ lies in the pending
subtree $\mathsf{T}_v$.

Source: introduced here, for the node order in [S. J. Kersting, A. L. Kühn and M. Fischer,
*Measuring 3D tree imbalance of plant models using graph-theoretical approaches* (proof of
Proposition 4.10 in Appendix B.2, p. 34)][kersting2023measuring], which lists each vertex after
every vertex below it. -/
def IsDescendantsFirst (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ u v, u ∈ T.descendants v → e u ≤ e v

omit [DecidableEq V] in
-- Unfold `IsDescendantsFirst`.
theorem isDescendantsFirst_iff (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V)) :
    IsDescendantsFirst T e ↔ ∀ u v, u ∈ T.descendants v → e u ≤ e v := by
  rw [IsDescendantsFirst]

/-- **Input records of a rooted 3D tree.** For $k \in \mathbb{N}$, a rooted 3D tree $\mathsf{T}$
and an enumeration $e$ of its vertices, the starting configuration of the machine `signature k`:
program counter $0$, records $0, \dots, |V| - 1$, where record $e(v)$ holds the coordinates of
$v$, the weight of its incoming edge (the number stored at the root, for the root), a pointer to
record $e(p(v))$ (null for the root) and a pointer to record $e(v) + 1$ (null for the last
record); pointer register $0$ points to record $0$, and all other registers, fields and scalars
are blank (null or $0$).

Source: introduced here, for the data structure in [S. J. Kersting, A. L. Kühn and M. Fischer,
*Measuring 3D tree imbalance of plant models using graph-theoretical approaches* (proof of
Proposition 4.10 in Appendix B.2, p. 34)][kersting2023measuring], which gives the parent and the
children of a vertex in constant time and an order listing every vertex after all its
descendants. -/
noncomputable def input (k : ℕ) (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V)) :
    PointerMachine.Config (signature k) where
  pc := 0
  ptrReg r := if r = (show (signature k).PtrReg from (0 : Fin (k + 1))) then some 0 else none
  scalarReg _ := (0 : ℝ)
  size := Fintype.card V
  ptrField a f :=
    if h : a < Fintype.card V then
      match (f : VertexPtr ⊕ Fin k) with
      | .inl .parent =>
          if e.symm ⟨a, h⟩ = T.root then none else some (e (T.parent (e.symm ⟨a, h⟩)) : ℕ)
      | .inl .next => if a + 1 < Fintype.card V then some (a + 1) else none
      | .inr _ => none
    else none
  scalarField a f :=
    if h : a < Fintype.card V then
      match (f : VertexScalar ⊕ Fin k) with
      | .inl (.coord j) => (T.pos (e.symm ⟨a, h⟩) j : ℝ)
      | .inl .weight => T.weight (e.symm ⟨a, h⟩)
      | .inl (.stat _) => (0 : ℝ)
      | .inr _ => (0 : ℝ)
    else (0 : ℝ)
  cost := 0
  halted := false

section Input

variable (k : ℕ) (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V))

-- Unfold `input`.
@[simp] theorem input_pc : (input k T e).pc = 0 := by
  simp only [input]

-- Unfold `input`.
theorem input_ptrReg (r : Fin (k + 1)) :
    (input k T e).ptrReg r = if r = 0 then some 0 else none := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_scalarReg (r : Fin k) : (input k T e).scalarReg r = 0 := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_size : (input k T e).size = Fintype.card V := by
  simp only [input]

-- Unfold `input`.
theorem input_ptrField_parent (a : ℕ) :
    (input k T e).ptrField a (Sum.inl .parent) =
      if h : a < Fintype.card V then
        if e.symm ⟨a, h⟩ = T.root then none else some (e (T.parent (e.symm ⟨a, h⟩)) : ℕ)
      else none := by
  simp only [input]

-- Unfold `input`.
theorem input_ptrField_next (a : ℕ) :
    (input k T e).ptrField a (Sum.inl .next) =
      if a < Fintype.card V ∧ a + 1 < Fintype.card V then some (a + 1) else none := by
  simp only [input]
  split_ifs <;> simp_all

-- Unfold `input`.
@[simp] theorem input_ptrField_work (a : ℕ) (j : Fin k) :
    (input k T e).ptrField a (Sum.inr j) = none := by
  simp only [input]
  split_ifs <;> rfl

-- Unfold `input`.
theorem input_scalarField_coord (a : ℕ) (j : Fin 3) :
    (input k T e).scalarField a (Sum.inl (.coord j)) =
      if h : a < Fintype.card V then T.pos (e.symm ⟨a, h⟩) j else 0 := by
  simp only [input]

-- Unfold `input`.
theorem input_scalarField_weight (a : ℕ) :
    (input k T e).scalarField a (Sum.inl .weight) =
      if h : a < Fintype.card V then T.weight (e.symm ⟨a, h⟩) else 0 := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_scalarField_stat (a : ℕ) (j : Fin 4) :
    (input k T e).scalarField a (Sum.inl (.stat j)) = 0 := by
  simp only [input]
  split_ifs <;> rfl

-- Unfold `input`.
@[simp] theorem input_scalarField_work (a : ℕ) (j : Fin k) :
    (input k T e).scalarField a (Sum.inr j) = 0 := by
  simp only [input]
  split_ifs <;> rfl

-- Unfold `input`.
@[simp] theorem input_cost : (input k T e).cost = 0 := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_halted : (input k T e).halted = false := by
  simp only [input]

end Input

/-- **Outputs of the node statistics.** A configuration of the machine `signature k` holds, for
every vertex $v \ne \rho$ of a rooted 3D tree and every statistic
$i \in \{\mathcal{A}, \alpha, \mu, \mathcal{M}\}$, the value $i(v)$ in the output field
`outputSlot i` of record $e(v)$.

Source: introduced here, for the computation of the node statistics in [S. J. Kersting,
A. L. Kühn and M. Fischer, *Measuring 3D tree imbalance of plant models using
graph-theoretical approaches* (Proposition 4.10)][kersting2023measuring]. -/
def Outputs {k : ℕ} (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V))
    (c : PointerMachine.Config (signature k)) : Prop :=
  ∀ v, v ≠ T.root → ∀ i : NodeStatistic,
    c.scalarField (e v) (Sum.inl (.stat (outputSlot i)) : VertexScalar ⊕ Fin k) =
      T.nodeStatistic i v

-- Unfold `Outputs`.
theorem outputs_iff {k : ℕ} (T : RootedTree3D V) (e : V ≃ Fin (Fintype.card V))
    (c : PointerMachine.Config (signature k)) :
    Outputs T e c ↔ ∀ v, v ≠ T.root → ∀ i : NodeStatistic,
      c.scalarField (e v) (Sum.inl (.stat (outputSlot i))) = T.nodeStatistic i v := by
  rw [Outputs]

end Domains.Biology.Phylogenetics.ThreeDimensionalImbalance.Cost
