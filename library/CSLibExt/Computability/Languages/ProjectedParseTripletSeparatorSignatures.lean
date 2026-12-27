/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Three-leaf separator reports in a reversible parse frontier -/

@[expose] public section
namespace ParseSeparator

/-- **A fork of an ordered parse carries an orientation control, and a leaf carries a label.**
The two child positions are distinguished before any reversals. The same control may be used
at multiple forks; those forks always reverse together. The type prescribes neither a root
orientation nor a reference orientation satisfying any reports.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parse trees. The two rosters of labels are local. Defined here. -/
inductive Tree (I A : Type*) where
  | leaf (a : A)
  | fork (i : I) (l r : Tree I A)

/-- **The observed frontier lists the leaf labels in the chosen orientation.**
A Boolean value at each fork name selects whether its two children are exchanged. The exchange
is made after orienting the children by the very same table. Repeated leaf labels, if any,
still occur at each of their original leaf positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse frontiers. The shared reversal table is local. Defined here. -/
def fringe {I A : Type*} (x : I → Bool) : Tree I A → List A
  | .leaf a => [a]
  | .fork i l r => if x i then fringe x r++fringe x l else fringe x l++fringe x r

/-- **The spine lists its forks from root toward a distinguished terminal tip.**
Each natural name in the list appears both on a spine fork and on its single side leaf.
Initially that side leaf is to the left of the remaining spine. A separate natural label
marks the last leaf. Distinctness and numerical order are not required for this definition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. The named spine and its shared terminal leaf are local. Defined here. -/
def spine (tip : ℕ) : List ℕ → Tree ℕ ℕ
  | [] => .leaf tip
  | i::l => .fork i (.leaf i) (spine tip l)

private def segment (x : ℕ → Bool) (ids : List ℕ) (t : List ℕ) :=
  (ids.filter (fun i => !(x i))) ++ t ++ (ids.filter x).reverse

private theorem order (x : ℕ → Bool) (tip : ℕ) (ids : List ℕ) :
    fringe x (spine tip ids) = segment x ids [tip] := by
  induction ids with
  | nil => rfl
  | cons a l ih => cases h : x a <;> simp [fringe,spine,h,ih,segment,List.append_assoc]

private theorem proj (x : ℕ → Bool) (ids : List ℕ) (p : ℕ → Bool) (t : List ℕ) :
    (segment x ids t).filter p = segment x (ids.filter p) (t.filter p) := by
  simp only [segment,List.filter_append,List.filter_reverse,List.filter_filter]
  congr 2 <;> congr 1 <;> funext i <;> cases x i <;> cases p i <;> rfl

private theorem keepTwo {i j n : ℕ} (lt : i < j) (hi : j < n) :
    (List.range n).filter (fun k => decide (k=i ∨ k=j ∨ k=n)) = [i,j] := by
  have pair (m : ℕ) : (List.range m).filter (fun k => decide (k=i ∨ k=j)) =
      (if i<m then [i] else []) ++ (if j<m then [j] else []) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.filter_append,ih]; by_cases a : m=i <;> by_cases b : m=j <;>
        simp only [List.filter_cons,List.filter_nil,decide_eq_true_eq] <;>
          split_ifs <;> simp_all <;> omega
  have same : (List.range n).filter (fun k => decide (k=i ∨ k=j ∨ k=n)) =
      (List.range n).filter (fun k => decide (k=i ∨ k=j)) := by
    apply List.filter_congr; intro a ha; have h:=List.mem_range.mp ha; simp [show a≠n by omega]
  rw [same,pair]; simp [hi,lt.trans hi]

/-- **A projected separator report ignores every leaf outside its named triple.**
The root-to-tip spine uses names zero through $n-1$, in order, and terminal label $n$.
Keep occurrences of $i,j,n$ in the oriented frontier and inspect the middle position. A
false sign requests $j$ there; a true sign requests the tip there. The characterization
uses ordered distinct side leaves $i<j<n$. No adjacency in the original word is requested.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered leaf lists. The projected middle test is local. Defined here. -/
def report (n : ℕ) (x : ℕ → Bool) (i j : ℕ) (b : Bool) :=
  ((fringe x (spine n (List.range n))).filter (fun k => decide (k=i ∨ k=j ∨ k=n)))[1]? =
    some (if b then n else j)

private theorem decode (n i j : ℕ) (lt : i < j) (hi : j < n) (x : ℕ → Bool) (b : Bool) :
    report n x i j b ↔ xor (x i) (x j) = b := by
  rw [report,order,proj,keepTwo lt hi]
  cases l : x i <;> cases r : x j <;> cases b <;> simp [segment,l,r,hi.ne,hi.ne.symm]

/-- **A signed walk adds its pair differences in either traversal direction.**
Each requested report on an ordered pair supplies a Boolean sign. A walk can take a signed
step either way between the pair and carries the exclusive-or of the traversed signs. The
empty walk at a vertex carries false. The same pair may be reported with conflicting signs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named parse forks. The report-walk labels are local. Defined here. -/
inductive Walk (E : ℕ → ℕ → Bool → Prop) : ℕ → ℕ → Bool → Prop
  | nil (i : ℕ) : Walk E i i false
  | step {o i j : ℕ} {t b : Bool} (walk : Walk E o i t) (edge : E i j b ∨ E j i b) :
      Walk E o j (xor t b)

private theorem append {E : ℕ → ℕ → Bool → Prop} {o i j : ℕ} {t u : Bool}
    (p : Walk E o i t) (q : Walk E i j u) : Walk E o j (xor t u) := by
  induction q with
  | nil => simpa using p
  | @step _ _ a b _ e ih => simpa [Bool.xor_assoc] using Walk.step ih e

private theorem reverse {E : ℕ → ℕ → Bool → Prop} {o i : ℕ} {t : Bool} (p : Walk E o i t) :
    Walk E i o t := by
  induction p with
  | nil => exact .nil _
  | @step k l a b _ e ih =>
    have one : Walk E l k b := by simpa using Walk.step (.nil l) e.symm
    simpa [Bool.xor_comm] using append one ih

private theorem parity {E : ℕ → ℕ → Bool → Prop} {x : ℕ → Bool}
    (ok : ∀ i j b, E i j b → xor (x i) (x j) = b) {i j} {t} (p : Walk E i j t) :
    xor (x i) (x j)=t := by
  induction p with
  | nil => simp
  | @step k l a b _ e ih =>
    have h : xor (x k) (x l)=b :=
      e.elim (ok k l b) (fun v => (Bool.xor_comm ..).trans (ok l k b v))
    rw [←h,←ih]; cases x i <;> cases x k <;> cases x l <;> rfl

/-- **One binary comb realizes every signed menu, with odd closed walks exactly the obstruction.**
Use one spine with $n$ named control forks and its common tip. Every requested pair has
$i<j<n$ and carries an arbitrary sign; no satisfying reference orientation is supplied.
For every orientation its projected separator reports agree exactly with the specified pair
differences. Hence the whole menu is realizable on that one fixed parse if and only if no
closed walk has true accumulated sign. This allows competing reports on the same pair,
disconnected menus, and projections that skip arbitrarily many intervening side leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse trees. The common-comb obstruction is local. Proved here. -/
theorem realize (n : ℕ) (E : ℕ → ℕ → Bool → Prop) (valid : ∀ i j b, E i j b → i < j ∧ j < n) :
    (∀ x, (∀ i j b, E i j b → report n x i j b) ↔ ∀ i j b, E i j b → xor (x i) (x j) = b) ∧
      ((∃ x, ∀ i j b, E i j b → report n x i j b) ↔ ∀ i, ¬Walk E i i true) := by
  classical
  have first x : (∀ i j b, E i j b → report n x i j b) ↔
      ∀ i j b, E i j b → xor (x i) (x j) = b := by
    constructor <;> intro yes i j b h
    · exact (decode n i j (valid i j b h).1 (valid i j b h).2 x b).mp (yes i j b h)
    · exact (decode n i j (valid i j b h).1 (valid i j b h).2 x b).mpr (yes i j b h)
  refine ⟨first,?_,?_⟩
  · rintro ⟨x,ok⟩ i bad; have contra:=parity ((first x).mp ok) bad; simp at contra
  · intro no
    let accessible := fun i j => ∃ b, Walk E i j b
    have has i : ∃ j, accessible i j := ⟨i,false,.nil i⟩
    let root := fun i => Nat.find (has i)
    have reach i : accessible i (root i) := Nat.find_spec (has i)
    choose x seen using reach
    refine ⟨x,(first x).mpr ?_⟩; intro i j b edge
    have ij : Walk E i j b := by simpa using Walk.step (.nil i) (Or.inl edge)
    have r : root i=root j := by
      apply le_antisymm
      · exact Nat.find_min' (has i) ⟨_,append ij (seen j)⟩
      · exact Nat.find_min' (has j) ⟨_,append (reverse ij) (seen i)⟩
    have back : Walk E (root j) i (x i) := r ▸ reverse (seen i)
    have loop:=append (append ij (seen j)) back
    cases v : x i <;> cases w : x j <;> cases h : b <;> simp_all

end ParseSeparator
