/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Terminal substitution cost for a fixed binary parse shape -/

@[expose] public section
namespace ShapeRepair

/-- **Fix the bracketing and record the observed terminal at each leaf.**
Internal nodes stand for binary productions. A leaf stands for a terminal-producing
variable; it may emit a terminal different from its observation at unit cost.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104; §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This fixes a nonempty
binary production shape of the form used in the text. -/
inductive Tree (A : Type*) where
  | leaf (seen : A) | fork (left right : Tree A)
  deriving Repr, DecidableEq

/-- **A root can attain a cost when the labels of both children form a permitted production.**
The terminal and binary tables are indexed by the parent label. A terminal mismatch costs
one. At a branch, add the costs of the two subtrees. Duplicate productions are harmless
because this judgment asks about existence, not the number of derivations.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104; §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This uses the
terminal and binary forms of the textbook rules. -/
def attains {A Q : Type*} [DecidableEq A] (term : Q → List A) (bin : Q → List (Q × Q)) :
    Tree A → Q → Nat → Prop
  | .leaf a,q,k => ∃ b ∈ term q, k=(decide (a≠b)).toNat
  | .fork l r,q,k => ∃ p ∈ bin q, ∃ i j, attains term bin l p.1 i ∧ attains term bin r p.2 j ∧ k=i+j

private def cheapest : List Nat → Option Nat
  | [] => none | a::s => some (min a ((cheapest s).getD a))

private def plusCost : Option Nat → Option Nat → Option Nat
  | some i,some j => some (i+j) | _,_ => none

/-- **Compute the least substitution cost for a proposed root label, or none if impossible.**
Consider only two legal child costs from the same binary production. Their sum competes
against other legal splits. This does not search alternative bracketings or allow any
insertions or deletions of terminals.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104; §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text mentions
dynamic programming for membership. The optimization here fixes the shape in advance and
computes a minimum over its possible labelings. -/
@[no_expose] def cost {A Q : Type*} [DecidableEq A] (term : Q → List A) (bin : Q → List (Q × Q)) :
    Tree A → Q → Option Nat
  | .leaf a,q => cheapest ((term q).map (fun b => (decide (a≠b)).toNat))
  | .fork l r,q => cheapest ((bin q).filterMap (fun p =>
      plusCost (cost term bin l p.1) (cost term bin r p.2)))

/-- **A successful computation attains its bound and no cheaper compatible labeling exists.**
For each budget $b$, some root-compatible labeling costs at most $b$ exactly when the
computed answer exists and is at most $b$. In particular at budget zero all leaves must
use their observed terminals. A missing answer excludes labelings at every finite budget.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104; §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The shape-constrained
minimum and budget equivalence are proved here. The result does not assert a running-time
bound or an unrestricted language edit-distance algorithm. -/
theorem optimal {A Q : Type*} [DecidableEq A] (term : Q → List A) (bin : Q → List (Q × Q))
    (t : Tree A) (q : Q) (budget : Nat) :
    (∀ k, cost term bin t q=some k → attains term bin t q k) ∧
    ((∃ k≤budget, cost term bin t q=some k) ↔ ∃ k≤budget, attains term bin t q k) := by
  have pick (s : List Nat) : (match cheapest s with
      | none => s=[] | some k => k ∈ s ∧ ∀ i ∈ s, k ≤ i) := by
    induction s with
    | nil => rfl
    | cons a s ih => cases e : cheapest s <;> simp [cheapest,e] at ih ⊢ <;> grind
  have law (s : List Nat) (b : Nat) : (∃ k≤b, cheapest s=some k) ↔ ∃ i ∈ s, i≤b := by
    have p := pick s; cases e : cheapest s <;> simp_all; grind
  have add (x y : Option Nat) (k : Nat) : plusCost x y=some k ↔
      ∃ i, x=some i ∧ ∃ j, y=some j ∧ i+j=k := by cases x <;> cases y <;> simp [plusCost]
  have exactCost (u : Tree A) (r : Q) (b : Nat) :
      (∃ k≤b, cost term bin u r=some k) ↔ ∃ k≤b, attains term bin u r k := by
    induction u generalizing r b with
    | leaf a => simp [cost,attains,law]; grind
    | fork l r il ir =>
      simp only [cost,law,attains,List.mem_filterMap,add]
      constructor
      · rintro ⟨k,⟨p,hp,i,hi,j,hj,e⟩,kb⟩
        obtain ⟨x,xle,hx⟩ := (il p.1 i).1 ⟨i,le_rfl,hi⟩
        obtain ⟨y,yle,hy⟩ := (ir p.2 j).1 ⟨j,le_rfl,hj⟩
        exact ⟨x+y,by omega,p,hp,x,y,hx,hy,rfl⟩
      · rintro ⟨k,kb,p,hp,x,y,hx,hy,e⟩
        obtain ⟨i,ile,hi⟩ := (il p.1 x).2 ⟨x,le_rfl,hx⟩
        obtain ⟨j,jle,hj⟩ := (ir p.2 y).2 ⟨y,le_rfl,hy⟩
        exact ⟨i+j,⟨p,hp,i,hi,j,hj,rfl⟩,by omega⟩
  refine ⟨?_,exactCost ..⟩; intro k e
  obtain ⟨i,ile,hi⟩ := (exactCost t q k).1 ⟨k,le_rfl,e⟩
  obtain ⟨j,jle,hj⟩ := (exactCost t q i).2 ⟨i,le_rfl,hi⟩
  have jk : j=k := Option.some.inj (hj.symm.trans e); have eq : i=k := by omega
  simpa [eq] using hi

/-- **A zero repair budget is exactly the ordinary labeling check on this fixed shape.**
Every leaf must use its observed terminal. Each internal label must have a production
whose two children pass the same check. This statement does not allow rebracketing.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.4, Definition 3.4.1, p. 104; §6.2, Theorem 6.2.3, p. 200,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This specializes the
cost theorem to the unchanged terminal productions. -/
theorem unchanged {A Q : Type*} [DecidableEq A] (term : Q → List A) (bin : Q → List (Q × Q))
    (t : Tree A) (q : Q) : cost term bin t q=some 0 ↔ match t with
      | .leaf a => a ∈ term q
      | .fork l r => ∃ p ∈ bin q, cost term bin l p.1=some 0 ∧ cost term bin r p.2=some 0 := by
  have z (u : Tree A) (s : Q) : cost term bin u s=some 0 ↔ attains term bin u s 0 := by
    simpa using (optimal term bin u s 0).2
  cases t with
  | leaf a =>
    rw [z]; constructor
    · rintro ⟨b,hb,h⟩; by_cases eq : a=b
      · simpa [eq] using hb
      · simp [eq] at h
    · intro h; exact ⟨a,h,by simp⟩
  | fork l r =>
    simp only [z,attains]; constructor
    · rintro ⟨p,hp,i,j,hi,hj,e⟩; have ei : i=0 := by omega
      have ej : j=0 := by omega
      exact ⟨p,hp,ei ▸ hi,ej ▸ hj⟩
    · rintro ⟨p,hp,hl,hr⟩; exact ⟨p,hp,0,0,hl,hr,rfl⟩

end ShapeRepair
