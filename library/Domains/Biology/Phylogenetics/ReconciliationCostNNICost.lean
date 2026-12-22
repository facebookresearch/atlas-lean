/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.PointerMachine
public import Domains.Biology.Phylogenetics.ReconciliationCostNNI
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Finite.Sum

/-! # Pointer-machine layout for evaluating nearest-neighbour interchanges

The machine and the input and output layout for evaluating nearest-neighbour interchanges of a
gene tree by the optimal costs from their cost matrices on a pointer machine
(`Cslib.Computability.Machines.PointerMachine`). The scalars are extended real numbers. The
primitive operations are the literals $0$, $1$ and $\infty$, addition and the minimum; the
primitive predicates are `≤` and `=`. Every executed instruction costs one step.

The input consists of one record per vertex of the species tree, in an order of non-decreasing
dates, holding the date of the vertex, pointers to the records of its first and second children
and a pointer to the next record of the order; one record per node of the gene tree, in preorder,
holding pointers to the records of its children (at an internal node) or of its species vertex
(at a leaf); and one record per candidate interchange, holding a pointer to the record of the
lower end of its edge, its direction and a pointer to the next candidate. The event costs are in
three scalar registers. The optimal cost after each interchange is read from a scalar field of
its record.

## Main definitions

- `ScalarOp`, `ScalarPred` and `signature`: the machine.
- `IsDateOrder`: enumerations of the species vertices by non-decreasing dates.
- `input`: the records of a species tree, a gene tree and a list of candidate interchanges.
- `Outputs`: the optimal cost from the cost matrix after each candidate interchange, in its
  record.

## References

* T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
  *Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
  Molecular Biology 8 (2013), article 12.
-/

public section

open scoped ENNReal NNReal

namespace Domains.Biology.Phylogenetics.ReconciliationCostNNI.Cost

open Cslib.Computability.Machines

/-- **Primitive scalar operations.** The primitive operations of the machine on extended real
scalars: the literals $0$, $1$ and $\infty$, addition and the minimum.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2), whose cost matrix takes sums and minima of costs. -/
inductive ScalarOp
  /-- The literal $0$. -/
  | zero
  /-- The literal $1$. -/
  | one
  /-- The literal $\infty$. -/
  | top
  /-- Addition. -/
  | add
  /-- The minimum. -/
  | min

/-- **Values of the primitive scalar operations.** Every operation takes two extended real
arguments $a$ and $b$: the literals give $0$, $1$ and $\infty$; addition gives $a + b$ and the
minimum gives $\min(a, b)$.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2). -/
noncomputable def ScalarOp.eval : ScalarOp → (Fin 2 → EReal) → EReal
  | .zero, _ => 0
  | .one, _ => 1
  | .top, _ => ⊤
  | .add, a => a 0 + a 1
  | .min, a => Min.min (a 0) (a 1)

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_zero (a : Fin 2 → EReal) : ScalarOp.zero.eval a = 0 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_one (a : Fin 2 → EReal) : ScalarOp.one.eval a = 1 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_top (a : Fin 2 → EReal) : ScalarOp.top.eval a = ⊤ := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_add (a : Fin 2 → EReal) : ScalarOp.add.eval a = a 0 + a 1 := by
  rw [ScalarOp.eval]

-- Unfold `ScalarOp.eval`.
@[simp] theorem ScalarOp.eval_min (a : Fin 2 → EReal) :
    ScalarOp.min.eval a = Min.min (a 0) (a 1) := by
  rw [ScalarOp.eval]

/-- **Primitive scalar predicates.** The primitive tests of the machine on two extended real
scalars: $a \le b$ and $a = b$.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2). -/
inductive ScalarPred
  /-- The test $a \le b$. -/
  | le
  /-- The test $a = b$. -/
  | eq

/-- **Values of the primitive scalar predicates.** The test $a \le b$, respectively $a = b$, of
two extended real scalars $a$ and $b$.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2). -/
noncomputable def ScalarPred.eval : ScalarPred → (Fin 2 → EReal) → Bool
  | .le, a => decide (a 0 ≤ a 1)
  | .eq, a => decide (a 0 = a 1)

-- Unfold `ScalarPred.eval`.
@[simp] theorem ScalarPred.eval_le (a : Fin 2 → EReal) :
    ScalarPred.le.eval a = decide (a 0 ≤ a 1) := by
  rw [ScalarPred.eval]

-- Unfold `ScalarPred.eval`.
@[simp] theorem ScalarPred.eval_eq (a : Fin 2 → EReal) :
    ScalarPred.eq.eval a = decide (a 0 = a 1) := by
  rw [ScalarPred.eval]

/-- **Pointer fields of the input records.** The first and second children and the next record
of a species vertex; the left and right children and the species vertex of a gene node; the
lower end of the edge of a candidate interchange and the next candidate.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2 and Algorithm 1). -/
inductive PtrName
  /-- The first child of a species vertex. -/
  | child₁
  /-- The second child of a species vertex. -/
  | child₂
  /-- The next species vertex of the order, or the next candidate. -/
  | next
  /-- The left child of a gene node. -/
  | left
  /-- The right child of a gene node. -/
  | right
  /-- The species vertex of a gene leaf. -/
  | species
  /-- The lower end of the edge of a candidate interchange. -/
  | lower
  deriving DecidableEq

instance instFinitePtrName : Finite PtrName :=
  Finite.of_injective
    (fun x : PtrName => match x with
      | .child₁ => (0 : Fin 7) | .child₂ => 1 | .next => 2 | .left => 3 | .right => 4
      | .species => 5 | .lower => 6)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- **Scalar fields of the input records.** The date of a species vertex; the direction of a
candidate interchange ($1$ when the sibling subtree is exchanged with the right child subtree,
$0$ for the left one); and the output field of a candidate.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2 and Algorithm 1). -/
inductive ScalarName
  /-- The date of a species vertex. -/
  | date
  /-- The direction of a candidate interchange. -/
  | dir
  /-- The output field of a candidate interchange. -/
  | out
  deriving DecidableEq

instance instFiniteScalarName : Finite ScalarName :=
  Finite.of_injective
    (fun x : ScalarName => match x with | .date => (0 : Fin 3) | .dir => 1 | .out => 2)
    (by intro a b h; cases a <;> cases b <;> simp_all)

-- An `abbrev`, so that importers see the machine's field, register and scalar types and can
-- write programs for it.
/-- **Pointer machine for evaluating interchanges.** For $k \in \mathbb{N}$, the pointer machine
whose scalars are extended real numbers, blank $0$. Its primitive operations take two scalar
registers: the literals $0$, $1$ and $\infty$ (which ignore both), addition and the minimum. Its
primitive tests are $a \le b$ and $a = b$ on two scalar registers. Its records have the pointer
fields of the input records (first child, second child, next, left child, right child, species
vertex and lower end of an edge) and $k$ working pointer fields, and the scalar fields of the
input records (date, direction and output) and $k$ working scalar fields; it has $k + 3$ pointer
registers and $k + 3$ scalar registers. Every executed instruction costs one step.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2). -/
noncomputable abbrev signature (k : ℕ) : PointerMachine.Signature where
  PtrField := PtrName ⊕ Fin k
  ScalarField := ScalarName ⊕ Fin k
  PtrReg := Fin (k + 3)
  ScalarReg := Fin (k + 3)
  Scalar := EReal
  blank := 0
  Op := ScalarOp
  opArity _ := 2
  evalOp := ScalarOp.eval
  Pred := ScalarPred
  predArity _ := 2
  evalPred := ScalarPred.eval

variable {X V : Type*} [Fintype X]

/-- **Date order of the species vertices.** An enumeration $e$ of the vertices of a dated species
tree lists them by non-decreasing dates: $\theta(x) \le \theta(y)$ whenever $e(x) \le e(y)$.

Source: introduced here, for the order of the species vertices in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(section "Finding a most parsimonious reconciliation"), which visits the vertices of $S'$ in
time order. -/
def IsDateOrder (S : DatedSpeciesTree X) (e : X ≃ Fin (Fintype.card X)) : Prop :=
  ∀ x y, e x ≤ e y → S.date x ≤ S.date y

-- Unfold `IsDateOrder`.
theorem isDateOrder_iff (S : DatedSpeciesTree X) (e : X ≃ Fin (Fintype.card X)) :
    IsDateOrder S e ↔ ∀ x y, e x ≤ e y → S.date x ≤ S.date y := by
  rw [IsDateOrder]

/-- **Subtrees of a gene tree in preorder.** The list of the subtrees rooted at the nodes of a
gene tree, in the preorder of their roots.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2). -/
def subtreeList : GeneTree V X → List (GeneTree V X)
  | .leaf u s => [.leaf u s]
  | .node u l r => .node u l r :: (subtreeList l ++ subtreeList r)

omit [Fintype X] in
-- Unfold `subtreeList`.
theorem subtreeList_leaf (u : V) (s : X) :
    subtreeList (.leaf u s : GeneTree V X) = [.leaf u s] := by
  rw [subtreeList]

omit [Fintype X] in
-- Unfold `subtreeList`.
theorem subtreeList_node (u : V) (l r : GeneTree V X) :
    subtreeList (.node u l r) = .node u l r :: (subtreeList l ++ subtreeList r) := by
  rw [subtreeList]

/-- **Height of a gene tree.** The largest number of edges on a path from the root to a leaf:
$0$ for a leaf.

Source: T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry,
*Reconciliation and local gene tree rearrangement can be of mutual profit*, Algorithms for
Molecular Biology 8 (2013), article 12 (Theorem 2, the height $h(G)$). -/
def height : GeneTree V X → ℕ
  | .leaf _ _ => 0
  | .node _ l r => max (height l) (height r) + 1

omit [Fintype X] in
-- Unfold `height`.
theorem height_leaf (u : V) (s : X) : height (.leaf u s : GeneTree V X) = 0 := by
  rw [height]

omit [Fintype X] in
-- Unfold `height`.
theorem height_node (u : V) (l r : GeneTree V X) :
    height (.node u l r) = max (height l) (height r) + 1 := by
  rw [height]

variable [DecidableEq V]

/-- **Input records.** For $k \in \mathbb{N}$, a dated species tree $S'$ on finitely many vertices
$X$, event costs $\delta, \tau, \lambda$, a gene tree $G$, a list of candidate interchanges
$(v_j, e_j)$ and an enumeration $e$ of $X$, the starting configuration of the machine `signature k`,
with $n = |X|$ and $m$ the number of nodes of $G$: program counter $0$; records $0, \dots, n - 1$,
where record $e(x)$ holds the date $\theta(x)$, pointers to the records of the first and second
children of $x$ (null when absent) and a pointer to record $e(x) + 1$ (null for the last); records
$n, \dots, n + m - 1$, where record $n + i$ belongs to the $i$-th node of $G$ in preorder and holds,
at an internal node, pointers to the records of the first nodes in preorder named like its left and
right children (the records of its children when the names of $G$ are distinct) and, at a leaf, a
pointer to record $e(s)$ of its species vertex $s$; records $n + m, \dots, n + m + N - 1$ for the
$N$ candidates, where record $n + m + j$ holds a pointer to the record of the first node in preorder
named $v_j$ (null when there is none), the direction $1$ if $e_j$ is true and $0$ otherwise, and a
pointer to the next candidate (null for the last); pointer registers $0$, $1$ and $2$ point to
record $0$, to the record of the root of $G$ and to the first candidate (null when there are none);
scalar registers $0$, $1$ and $2$ hold $\delta$, $\tau$ and $\lambda$; all other registers, fields
and scalars are blank (null or $0$).

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2 and Algorithm 1). -/
noncomputable def input (k : ℕ) (S : DatedSpeciesTree X) (κ : EventCosts) (G : GeneTree V X)
    (cands : List (V × Bool)) (e : X ≃ Fin (Fintype.card X)) :
    PointerMachine.Config (signature k) where
  pc := 0
  ptrReg r :=
    if (r : Fin (k + 3)).val = 0 then some 0
    else if (r : Fin (k + 3)).val = 1 then some (Fintype.card X)
    else if (r : Fin (k + 3)).val = 2 then
      (if cands = [] then none else some (Fintype.card X + G.names.length))
    else none
  scalarReg r :=
    if (r : Fin (k + 3)).val = 0 then ((κ.dup : ℝ≥0∞) : EReal)
    else if (r : Fin (k + 3)).val = 1 then ((κ.transfer : ℝ≥0∞) : EReal)
    else if (r : Fin (k + 3)).val = 2 then ((κ.loss : ℝ≥0∞) : EReal)
    else 0
  size := Fintype.card X + G.names.length + cands.length
  ptrField a f :=
    if h : a < Fintype.card X then
      match (f : PtrName ⊕ Fin k) with
      | .inl .child₁ => ((S.children (e.symm ⟨a, h⟩))[0]?).map fun y => (e y : ℕ)
      | .inl .child₂ => ((S.children (e.symm ⟨a, h⟩))[1]?).map fun y => (e y : ℕ)
      | .inl .next => if a + 1 < Fintype.card X then some (a + 1) else none
      | _ => none
    else if a < Fintype.card X + G.names.length then
      match (f : PtrName ⊕ Fin k), (subtreeList G)[a - Fintype.card X]? with
      | .inl .left, some (.node _ l _) => some (Fintype.card X + G.names.idxOf l.name)
      | .inl .right, some (.node _ _ r) => some (Fintype.card X + G.names.idxOf r.name)
      | .inl .species, some (.leaf _ s) => some (e s : ℕ)
      | _, _ => none
    else
      match (f : PtrName ⊕ Fin k), cands[a - Fintype.card X - G.names.length]? with
      | .inl .lower, some (v, _) =>
          if v ∈ G.names then some (Fintype.card X + G.names.idxOf v) else none
      | .inl .next, some _ =>
          if a + 1 < Fintype.card X + G.names.length + cands.length then some (a + 1) else none
      | _, _ => none
  scalarField a f :=
    if h : a < Fintype.card X then
      match (f : ScalarName ⊕ Fin k) with
      | .inl .date => (S.date (e.symm ⟨a, h⟩) : EReal)
      | _ => 0
    else
      match (f : ScalarName ⊕ Fin k), cands[a - Fintype.card X - G.names.length]? with
      | .inl .dir, some (_, true) =>
          if Fintype.card X + G.names.length ≤ a then 1 else 0
      | _, _ => 0
  cost := 0
  halted := false

section Input

variable (k : ℕ) (S : DatedSpeciesTree X) (κ : EventCosts) (G : GeneTree V X)
  (cands : List (V × Bool)) (e : X ≃ Fin (Fintype.card X))

-- Unfold `input`.
@[simp] theorem input_pc : (input k S κ G cands e).pc = 0 := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_size :
    (input k S κ G cands e).size = Fintype.card X + G.names.length + cands.length := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_cost : (input k S κ G cands e).cost = 0 := by
  simp only [input]

-- Unfold `input`.
@[simp] theorem input_halted : (input k S κ G cands e).halted = false := by
  simp only [input]

-- Unfold `input`.
theorem input_ptrReg (r : Fin (k + 3)) :
    (input k S κ G cands e).ptrReg r =
      if r.val = 0 then some 0
      else if r.val = 1 then some (Fintype.card X)
      else if r.val = 2 then
        (if cands = [] then none else some (Fintype.card X + G.names.length))
      else none := by
  simp only [input]

-- Unfold `input`.
theorem input_scalarReg (r : Fin (k + 3)) :
    (input k S κ G cands e).scalarReg r =
      if r.val = 0 then ((κ.dup : ℝ≥0∞) : EReal)
      else if r.val = 1 then ((κ.transfer : ℝ≥0∞) : EReal)
      else if r.val = 2 then ((κ.loss : ℝ≥0∞) : EReal)
      else 0 := by
  simp only [input]

-- Unfold `input`.
theorem input_ptrField (a : ℕ) (f : PtrName ⊕ Fin k) :
    (input k S κ G cands e).ptrField a f =
      if h : a < Fintype.card X then
        match f with
        | .inl .child₁ => ((S.children (e.symm ⟨a, h⟩))[0]?).map fun y => (e y : ℕ)
        | .inl .child₂ => ((S.children (e.symm ⟨a, h⟩))[1]?).map fun y => (e y : ℕ)
        | .inl .next => if a + 1 < Fintype.card X then some (a + 1) else none
        | _ => none
      else if a < Fintype.card X + G.names.length then
        match f, (subtreeList G)[a - Fintype.card X]? with
        | .inl .left, some (.node _ l _) => some (Fintype.card X + G.names.idxOf l.name)
        | .inl .right, some (.node _ _ r) => some (Fintype.card X + G.names.idxOf r.name)
        | .inl .species, some (.leaf _ s) => some (e s : ℕ)
        | _, _ => none
      else
        match f, cands[a - Fintype.card X - G.names.length]? with
        | .inl .lower, some (v, _) =>
            if v ∈ G.names then some (Fintype.card X + G.names.idxOf v) else none
        | .inl .next, some _ =>
            if a + 1 < Fintype.card X + G.names.length + cands.length then some (a + 1) else none
        | _, _ => none := by
  unfold input; rfl

-- Unfold `input`.
theorem input_scalarField (a : ℕ) (f : ScalarName ⊕ Fin k) :
    (input k S κ G cands e).scalarField a f =
      if h : a < Fintype.card X then
        match f with
        | .inl .date => (S.date (e.symm ⟨a, h⟩) : EReal)
        | _ => 0
      else
        match f, cands[a - Fintype.card X - G.names.length]? with
        | .inl .dir, some (_, true) =>
            if Fintype.card X + G.names.length ≤ a then 1 else 0
        | _, _ => 0 := by
  unfold input; rfl

end Input

/-- **Outputs of the interchange evaluations.** A configuration of the machine `signature k`
holds, for every candidate interchange $(v_j, e_j)$ of the list, in the output field of record
$n + m + j$ (with $n$ the number of species vertices and $m$ the number of nodes of $G$), the
optimal cost $C(G'_j, S') = \min_x c'_j(r, x)$ from the cost matrix $c'_j$ of Definition 3 of the
source of the tree $G'_j$ obtained from $G$ by the nearest-neighbour interchange at the name $v_j$
in the direction $e_j$, where $r$ is the root of $G'_j$.

Source: introduced here, for the evaluation of interchanges in T. H. Nguyen, V. Ranwez,
S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon and V. Berry, *Reconciliation and local gene tree
rearrangement can be of mutual profit*, Algorithms for Molecular Biology 8 (2013), article 12
(Theorem 2 and Algorithm 1). -/
def Outputs {k : ℕ} (S : DatedSpeciesTree X) (κ : EventCosts) (G : GeneTree V X)
    (cands : List (V × Bool)) (c : PointerMachine.Config (signature k)) : Prop :=
  ∀ j (hj : j < cands.length),
    c.scalarField (Fintype.card X + G.names.length + j) (Sum.inl .out : ScalarName ⊕ Fin k) =
      (((G.nni cands[j].1 cands[j].2).optimalCost S κ : ℝ≥0∞) : EReal)

-- Unfold `Outputs`.
theorem outputs_iff {k : ℕ} (S : DatedSpeciesTree X) (κ : EventCosts) (G : GeneTree V X)
    (cands : List (V × Bool)) (c : PointerMachine.Config (signature k)) :
    Outputs S κ G cands c ↔ ∀ j (hj : j < cands.length),
      c.scalarField (Fintype.card X + G.names.length + j) (Sum.inl .out : ScalarName ⊕ Fin k) =
        (((G.nni cands[j].1 cands[j].2).optimalCost S κ : ℝ≥0∞) : EReal) := by
  rw [Outputs]

end Domains.Biology.Phylogenetics.ReconciliationCostNNI.Cost
