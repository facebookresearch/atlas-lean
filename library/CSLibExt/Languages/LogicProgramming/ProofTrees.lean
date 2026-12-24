/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel

/-!
# Proof trees for ground definite programs

This file is about ground definite programs: sets `P` of ground definite clauses over a type `α`
of ground atoms, as in `CSLibExt.Languages.LogicProgramming.LeastHerbrandModel`. A proof tree of
an atom `a` from `P` is a finite tree whose nodes are labelled by atoms, with root `a`, such that
for every node with label `A₀` and children labelled `A₁, …, Aₙ` (in order) the clause
`A₀ ← A₁, …, Aₙ` belongs to `P`. In particular a leaf with label `A₀` needs the fact `A₀ ←` in `P`.
A ground atom has a proof tree from `P` exactly when it lies in the least Herbrand model of `P`.

## Main definitions

- `ProofTree α`: finite trees with nodes labelled by elements of `α`.
- `ProofTree.root t`: the label of the root of `t`.
- `ProofTree.IsValid P t`: `t` is a proof tree from `P`.

## Main results

- `mem_leastModel_iff_exists_proofTree`: an atom lies in the least Herbrand model of `P` if and
  only if it is the root of a proof tree from `P`.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Section 12.4)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.LogicProgramming

variable {α : Type*}

/-- **Labelled finite tree.** A tree whose nodes are labelled by elements of $\alpha$: a node
carries a label and the list of its subtrees, in order.

Source: defined here. -/
inductive ProofTree (α : Type*) where
  /-- The tree with root label `label` and the subtrees `children`, in order. -/
  | node (label : α) (children : List (ProofTree α))

namespace ProofTree

/-- **Root label of a tree.** For a finite tree whose nodes are labelled by elements of $\alpha$,
its root label is the label of its root node.

Source: defined here. -/
def root : ProofTree α → α
  | node a _ => a

/-- **Root label of a node.** The tree with root label $a$ and subtrees $t_1, \dots, t_n$ has root
label $a$.

Source: derived here. -/
@[simp]
theorem root_node (a : α) (ts : List (ProofTree α)) : (node a ts).root = a := rfl

/-- **Proof tree from a set of ground definite clauses.** For a set $P$ of ground definite clauses
over a type $\alpha$ of ground atoms, a labelled tree is a proof tree from $P$ if for every node,
with label $A_0$ and children with root labels $A_1, \dots, A_n$ in order, the clause
$A_0 \leftarrow A_1, \dots, A_n$ belongs to $P$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Section 12.4, p. 286)][abiteboul1995foundations] (proof trees); giving the leaves as fact clauses
of $P$ is derived here. -/
inductive IsValid (P : Set (DefiniteClause α)) : ProofTree α → Prop
  /-- A node is valid if its clause is in `P` and all its subtrees are valid. -/
  | node {a : α} {ts : List (ProofTree α)} :
      (⟨a, ts.map root⟩ : DefiniteClause α) ∈ P → (∀ t ∈ ts, IsValid P t) → IsValid P (node a ts)

/-- **Proof trees with a given root node.** Let $P$ be a set of ground definite clauses over a
type $\alpha$ of ground atoms. The tree with root label $a$ and subtrees $t_1, \dots, t_n$ is a
proof tree from $P$ if and only if the clause $a \leftarrow b_1, \dots, b_n$ belongs to $P$, where
$b_k$ is the root label of $t_k$, and every $t_k$ is a proof tree from $P$.

Source: derived here. -/
theorem isValid_node_iff {P : Set (DefiniteClause α)} {a : α} {ts : List (ProofTree α)} :
    IsValid P (node a ts) ↔ (⟨a, ts.map root⟩ : DefiniteClause α) ∈ P ∧ ∀ t ∈ ts, IsValid P t :=
  ⟨fun | .node hc hts => ⟨hc, hts⟩, fun ⟨hc, hts⟩ ↦ .node hc hts⟩

end ProofTree

open ProofTree

/-- **Proof trees characterize the least Herbrand model of a ground definite program.** Let $P$ be
a set of ground definite clauses over a type $\alpha$ of ground atoms. A ground atom $a$ lies in
the least Herbrand model $M_P$ of $P$ if and only if there is a proof tree from $P$ with root
label $a$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Section 12.4, p. 287)][abiteboul1995foundations], with proof trees as defined on p. 286; the
formulation for ground definite programs, with the input instance given as fact clauses of the
program, and its proof are derived here. -/
theorem mem_leastModel_iff_exists_proofTree {P : Set (DefiniteClause α)} {a : α} :
    a ∈ leastModel P ↔ ∃ t : ProofTree α, t.IsValid P ∧ t.root = a := by
  have hleast := (leastModel_characterization P).2.1
  constructor
  · -- The roots of proof trees form a Herbrand model of `P`.
    refine fun ha ↦ hleast.2 (show IsModel P {x | ∃ t : ProofTree α, t.IsValid P ∧ t.root = x}
      from fun c hc hb ↦ ?_) ha
    choose f hf using hb
    refine ⟨node c.head (c.body.attach.map fun b ↦ f b.1 b.2), .node ?_ ?_, rfl⟩
    · have hroots : (c.body.attach.map fun b ↦ f b.1 b.2).map root = c.body := by
        rw [List.map_map]
        conv_rhs => rw [← List.attach_map_subtype_val c.body]
        exact List.map_congr_left fun b _ ↦ (hf b.1 b.2).2
      rw [hroots]
      exact hc
    · intro t ht
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
      exact (hf b.1 b.2).1
  · rintro ⟨t, ht, rfl⟩
    induction ht with
    | @node b ts hc _ ih =>
      refine hleast.1 _ hc fun x hx ↦ ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact ih t ht

end Cslib.LogicProgramming
