/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-! # Selective erasures inside an ordered comparison batch -/

@[expose] public section
namespace ThresholdJam
open Finset

/-- **The erasure bill joins a consecutive interval of nominal answer bins.**
Bins run from boundary index $i$ up to, but not including, $j$. To hide the
cuts strictly between those endpoints, pay their individual natural prices.
A single bin has no internal cuts and costs zero to join.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies decision-tree
queries. The cut-suppression bill is local. Defined here. -/
def bill (w : ℕ → ℕ) (i j : ℕ) := ∑ k ∈ Ioo i j,w k

/-- **A split is safe for every affordable pattern of missing individual replies.**
There are $n$ nominal consecutive answer bins. The cumulative size after
$j$ bins is $s_j$, so bins $[i,j)$ contain $s_j-s_i$ candidate ranks.
Every erased cut is announced and costs its posted price. With budget $B$
and continuation capacity $C$ as a function of remaining budget, every
consecutive group left indistinguishable by an erasure pattern must fit the
continuation. The test allows empty bins and repeated thresholds.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies answer transcripts.
The priced-erasure split test is local. Defined here. -/
def safe (n B : ℕ) (w C s : ℕ → ℕ) := ∀ E : Finset ℕ,(∑ k ∈ E,w k) ≤ B →
  ∀ i j,i<j → j ≤ n → Ioo i j⊆E → s j-s i ≤ C (B-∑ k ∈ E,w k)

private theorem localRule (n B : ℕ) (w C s : ℕ → ℕ) (anti : Antitone C) :
    safe n B w C s ↔ ∀ i j,i<j → j ≤ n → bill w i j ≤ B → s j ≤ s i+C (B-bill w i j) := by
  constructor
  · intro h i j ij jn cost; have t:=h (Ioo i j) cost i j ij jn Subset.rfl; dsimp [bill] at *; omega
  · intro h E cost i j ij jn sub
    have le : bill w i j ≤ ∑ k ∈ E,w k :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    have t:=h i j ij jn (le.trans cost); have q:=anti (Nat.sub_le_sub_left le B); omega

/-- **An obstruction partition adds the continuation capacities of its consecutive pieces.**
A partition starts at zero. It may extend from $i$ to $j>i$ if the internal
cuts of that piece can all be erased at total price at most $B$. Its charge
increases by the continuation capacity at the budget remaining after that
piece's loss. Different pieces describe alternative observations; their
erasure prices need not be jointly affordable.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies individual input
queries. The interval-partition charge is local. Defined here. -/
inductive Partition (B : ℕ) (w C : ℕ → ℕ) : ℕ → ℕ → Prop where
  | nil : Partition B w C 0 0
  | piece {i z} (j : ℕ) (later : i<j) (can : bill w i j ≤ B) : Partition B w C i z →
      Partition B w C j (z+C (B-bill w i j))

private theorem pathExists (B : ℕ) (w C : ℕ → ℕ) (j : ℕ) : ∃ z,Partition B w C j z := by
  induction j with
  | zero => exact ⟨0,.nil⟩
  | succ j ih =>
    obtain ⟨z,t⟩:=ih
    have empty : Ioo j (j+1)=∅ := eq_empty_iff_forall_notMem.mpr (fun k h => by
      obtain ⟨l,r⟩:=mem_Ioo.mp h; omega)
    exact ⟨_,.piece _ (by omega) (by simp [bill,empty]) t⟩

/-- **The worst-budget capacity is the least partition charge, even with unequal erasure prices.**
The integer $n$ counts nominal answer bins, $B$ is the remaining erasure
budget, $w$ gives the individual cut prices, and $C$ is the future capacity
for each remaining budget. Minimize the charge over all consecutive
partitions ending at $n$. The empty prefix has capacity zero. The register
is defined before assuming that $C$ decreases with the erasure budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies decision trees. The
priced partition capacity is local. Defined here. -/
noncomputable def capacity (B : ℕ) (w C : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {z | Partition B w C n z}

private theorem attained (B : ℕ) (w C : ℕ → ℕ) (j : ℕ) : Partition B w C j (capacity B w C j) := by
  exact Nat.sInf_mem (s := {z | Partition B w C j z}) (pathExists B w C j)

private theorem below {B w C i z} (t : Partition B w C i z) : capacity B w C i ≤ z := by
  exact Nat.sInf_le (s := {y | Partition B w C i y}) t

private theorem truncate {B w C i z} (anti : Antitone C) (t : Partition B w C i z) (k : ℕ)
    (bound : k ≤ i) : ∃ y ≤ z, Partition B w C k y := by
  induction t with
  | nil =>
    obtain rfl : k=0 := by omega
    exact ⟨0,le_rfl,.nil⟩
  | @piece i z j ij ok t ih =>
    by_cases ki : k ≤ i
    · obtain ⟨y,cheap,p⟩:=ih ki; exact ⟨y,by omega,p⟩
    · have sub : Ioo i k⊆Ioo i j := fun _ hx =>
        mem_Ioo.mpr ⟨(mem_Ioo.mp hx).1,(mem_Ioo.mp hx).2.trans_le bound⟩
      have cost : bill w i k ≤ bill w i j :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      have c:=anti (Nat.sub_le_sub_left cost B)
      exact ⟨_,by omega,.piece _ (by omega) (cost.trans ok) t⟩

/-- **One integer split attains the partition bound and every smaller roster.**
With $n$ bins, natural prices and budget $B$, the future rank capacity is
nonincreasing with the budget left to the adversary. For a proposed number
$M$ of ranks there exists a nondecreasing integer split, starting at zero
and ending at $M$, safe for every affordable individual erasure pattern,
if and only if $M$ does not exceed the partition capacity. In particular
one split works for all patterns, even when different pieces of a minimizing
partition spend the same budget in incompatible ways.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies adaptive comparison
queries. The simultaneous split and dual obstruction are local. Proved here. -/
theorem split (n B M : ℕ) (w C : ℕ → ℕ) (anti : Antitone C) :
    (∃ s : ℕ → ℕ,s 0=0 ∧ Monotone s ∧ s n=M ∧ safe n B w C s) ↔ M ≤ capacity B w C n := by
  constructor
  · rintro ⟨s,zero,_,rfl,ok⟩
    have lim (i z) (path : Partition B w C i z) (le : i ≤ n) : s i ≤ z := by
      induction path with
      | nil => omega
      | piece j ij can p ih =>
        have h:=(localRule n B w C s anti).mp ok _ _ ij le can; have old:=ih (by omega); omega
    exact lim _ _ (attained ..) le_rfl
  · intro size; let f:=capacity B w C
    have mono : Monotone f := by
      intro i j ij; obtain ⟨y,le,p⟩:=truncate anti (attained B w C j) i ij; exact (below p).trans le
    have next (i j : ℕ) (ij : i<j) (ok : bill w i j ≤ B) : f j ≤ f i+C (B-bill w i j) :=
      below (.piece j ij ok (attained B w C i))
    have h0:=below (Partition.nil (B:=B) (w:=w) (C:=C))
    refine ⟨fun j => min M (f j),by simp [f,Nat.eq_zero_of_le_zero h0],
      fun _ _ le => min_le_min_left _ (mono le),min_eq_left size,(localRule n B w C _ anti).mpr ?_⟩
    intro i j ij _ ok; have h:=next i j ij ok; omega

private theorem antiCap (w C : ℕ → ℕ) (anti : Antitone C) (n : ℕ) :
    Antitone (fun B => capacity B w C n) := by
  intro a b ab
  obtain ⟨s,z,m,top,ok⟩:=(split n b _ w C anti).mpr le_rfl
  apply (split n a _ w C anti).mp; refine ⟨s,z,m,top,?_⟩
  intro E cost i j ij jn sub; exact (ok E (cost.trans ab) i j ij jn sub).trans
    (anti (Nat.sub_le_sub_right ab _))

/-- **Successive adaptive batches compose through their entire remaining-budget capacity curves.**
Each round prescribes its number of nominal bins and the prices of the
interior cuts. With no rounds left, at most one hidden rank is distinguishable.
For any finite list of rounds, use the next round's capacity curve as the
continuation of the current round's partition problem. At each transcript a
new split may be chosen; the erasures and their spent cost are visible.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies adaptive queries.
The priced-erasure recursion is local. Defined here. -/
noncomputable def rounds : List (ℕ × (ℕ → ℕ)) → ℕ → ℕ
  | [],_ => 1
  | (n,w)::t,B => capacity B w (rounds t) n

/-- **The recursive capacity is attainable at every budget and no initially larger roster fits.**
There is at least one batch, followed by any finite remaining list. The
roster fits exactly when the first round has a nondecreasing integer split
whose indistinguishable intervals all fit the continuation after the observed
losses. This is equivalent to the roster size being at most the recursive
capacity at its initial budget. The continuation capacity never increases
when more erasure budget is supplied to the adversary.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies answer-dependent
choices. The sharp batch composition is local. Proved here. -/
theorem adaptive (t : List (ℕ × (ℕ → ℕ))) (n B M : ℕ) (w : ℕ → ℕ) :
    Antitone (rounds t) ∧ ((∃ s : ℕ → ℕ,s 0=0 ∧ Monotone s ∧ s n=M ∧ safe n B w (rounds t) s) ↔
      M ≤ rounds ((n,w)::t) B) := by
  have anti (r : List (ℕ × (ℕ → ℕ))) : Antitone (rounds r) := by
    induction r with
    | nil => exact fun _ _ _ => le_rfl
    | cons x xs ih => exact antiCap x.2 (rounds xs) ih x.1
  exact ⟨anti _,split _ _ _ _ _ (anti _)⟩

end ThresholdJam
