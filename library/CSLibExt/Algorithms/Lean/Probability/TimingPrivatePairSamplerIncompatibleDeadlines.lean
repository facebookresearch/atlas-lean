/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Incompatible timing-private deadlines in a fair-bit sampler -/

@[expose] public section
namespace PrivateDeadline
open Finset

/-- **At the second cutoff a sampler can pay a label or read its last fair bit.**
A paid label is fixed without inspecting the remaining bit; a split has an ordered output
for zero and for one. The two outputs may agree, since a sampler is allowed to delay payment.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random-bit
branching. The timed payment nodes are local. Defined here. -/
inductive Half (A : Type*) where | pay (a : A) | bit (a b : A)

/-- **At the first cutoff an unresolved prefix has two levels of random bits left.**
A paid outcome uses neither remaining bit. Otherwise its two successors are the second-cutoff
nodes in bit order. A list of $2^d$ such roots assigns one node to each length-$d$ prefix.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies fair-bit
transitions. The two-deadline sampling tree is local. Defined here. -/
inductive Root (A : Type*) where | pay (a : A) | bit (l r : Half A)

/-- **The first cutoff pays only from an already terminal root.**
A paid root contributes one ticket; a root that reads a bit contributes none at this depth.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random-bit
branching. This ticket register is local. Defined here. -/
def atFirst {A : Type*} : Root A → List A
  | .pay a => [a]
  | .bit _ _ => []
/-- **One further fair bit gives two ordered second-cutoff nodes.**
An early payment is copied to both continuations, so the unused bit cannot change its label.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random-bit
branching. This ticket register is local. Defined here. -/
def expose {A : Type*} : Root A → List (Half A)
  | .pay a => [.pay a,.pay a]
  | .bit l r => [l,r]
/-- **A second-cutoff node contributes a ticket only if it already pays.**
An unresolved pair of last-bit outcomes gives no stopped ticket at the middle resolution.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random-bit
branching. This ticket register is local. Defined here. -/
def atHalf {A : Type*} : Half A → List A
  | .pay a => [a]
  | .bit _ _ => []
/-- **At the terminal resolution both last-bit choices are represented.**
A paid label occurs twice, and a node reading its final bit supplies its two ordered outcomes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random-bit
branching. This ticket register is local. Defined here. -/
def leaves {A : Type*} : Half A → List A
  | .pay a => [a,a]
  | .bit a b => [a,b]

/-- **The three stocks count paid prefixes at their own fair-bit resolutions.**
Take a finite list of first-cutoff roots. The first stock counts immediately paid roots. The
second counts paid one-bit extensions, including both extensions of each root already paid.
The last counts all final two-bit extensions, including the unused suffix bits of paid outputs.
Each element of a stock is the entire output (a pair of labels in the privacy experiment).

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies uniform bit
prefixes. These cumulative joint stocks are local. Defined here. -/
def stocks {A : Type*} (w : List (Root A)) : Multiset A × Multiset A × Multiset A :=
  (↑(w.flatMap atFirst),↑((w.flatMap expose).flatMap atHalf),↑((w.flatMap expose).flatMap leaves))

private def pairs {A : Type*} : List A → List (A × A)
  | a::b::l => (a,b)::pairs l
  | _ => []
private theorem unpair {A : Type*} (w : List A) (ev : w.length % 2 = 0) :
    (pairs w).flatMap (fun p => [p.1,p.2]) = w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => simp at ev
  | cons_cons a b w ih _ => simp only [List.length_cons] at ev; simp [pairs,ih (by omega)]

private def duplicate {A : Type*} (w : List A) := w.flatMap (fun a => [a,a])
private theorem twice {A : Type*} (w : List A) :
    (↑(duplicate w) : Multiset A) = 2 • (w : Multiset A) := by
  classical
  ext x; simp only [Multiset.count_nsmul,Multiset.coe_count]
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (a::a::duplicate w).count x = 2 * (a::w).count x
    simp only [List.count_cons,ih]; split_ifs <;> omega

private theorem one {A : Type*} (w : List (Half A)) :
    2 • (↑(w.flatMap atHalf) : Multiset A) ≤ ↑(w.flatMap leaves) := by
  classical
  apply Multiset.le_iff_count.mpr; intro x; simp only [Multiset.count_nsmul,Multiset.coe_count]
  induction w with
  | nil => simp
  | cons a w ih => cases a with
    | pay a =>
      simp only [List.flatMap_cons,atHalf,leaves,List.cons_append,List.nil_append,List.count_cons]
      split_ifs <;> omega
    | bit a b =>
      simp only [List.flatMap_cons,atHalf,leaves,List.cons_append,List.nil_append,List.count_cons]
      split_ifs <;> omega

private theorem top {A : Type*} (w : List (Root A)) :
    2 • (↑(w.flatMap atFirst) : Multiset A) ≤ ↑((w.flatMap expose).flatMap atHalf) := by
  classical
  apply Multiset.le_iff_count.mpr; intro x; simp only [Multiset.count_nsmul,Multiset.coe_count]
  induction w with
  | nil => simp
  | cons a w ih => cases a with
    | pay a =>
      simp only [List.flatMap_cons,atFirst,expose,atHalf,List.cons_append,List.nil_append,
        List.count_cons]; split_ifs <;> omega
    | bit a b =>
      simp only [List.flatMap_cons,atFirst,expose,List.nil_append,List.cons_append,
        List.count_append]; omega

private theorem uniformSize {A : Type*} (w : List (Root A)) :
    (stocks w).2.2.card = 4 * w.length := by
  have h (p : Half A) : (leaves p).length = 2 := by cases p <;> rfl
  have r (p : Root A) : ((expose p).flatMap leaves).length = 4 := by cases p with
    | pay => rfl
    | bit a b => simp [expose,h]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [stocks,Multiset.coe_card] at ih ⊢
    simp only [List.flatMap_cons,List.flatMap_append,List.length_append,r,ih,List.length_cons,
      Nat.mul_succ]; omega

/-- **Nested doubling characterizes the two paid stocks of one prefix tree.**
At the first deadline $d$ bits have been read. Two more fair bits remain and the prescribed
terminal multiset has $2^{d+2}$ entries. Each of the two earlier multisets counts complete
joint outputs already paid among the equally likely prefixes at its own depth. All three
stocks come from a single tree precisely when doubling the first fits cell by cell under the
second, and doubling the second fits under the terminal stock. The two tests must use the
same middle stock. Equal marginal counts in a paid stock are a separate constraint.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies fair bits. The
coupled prefix realization is local. Proved here. -/
theorem joint {A : Type*} (d : ℕ) (X Y M : Multiset A) (total : M.card = 4 * 2 ^ d) :
    (∃ w : List (Root A), w.length = 2 ^ d ∧ stocks w = (X,Y,M)) ↔ 2 • X ≤ Y ∧ 2 • Y ≤ M := by
  classical
  constructor
  · rintro ⟨w,_,eq⟩; have a:=top w; have b:=one (w.flatMap expose)
    change 2 • (stocks w).1 ≤ (stocks w).2.1 at a; change 2 • (stocks w).2.1 ≤ (stocks w).2.2 at b
    rw [eq] at a b; exact ⟨a,b⟩
  · rintro ⟨small,large⟩
    let N:=Y-2 • X; let L:=M-2 • Y
    have yn : N + 2 • X = Y := Multiset.sub_add_cancel small
    have ml : L + 2 • Y = M := Multiset.sub_add_cancel large
    have sz:=congrArg Multiset.card yn; have outer:=congrArg Multiset.card ml
    simp only [Multiset.card_add,Multiset.card_nsmul] at sz outer
    let ps:=pairs L.toList
    have psok : ps.flatMap (fun e => [e.1,e.2]) = L.toList := unpair _ (by simp; omega)
    let halves:=N.toList.map Half.pay ++ ps.map (fun e => Half.bit e.1 e.2)
    have lenPS (p : List (A × A)) : (p.flatMap (fun e => [e.1,e.2])).length = 2 * p.length := by
      induction p <;> simp_all [Nat.mul_succ,Nat.add_comm]; omega
    have len:=congrArg List.length psok; rw [lenPS,Multiset.length_toList] at len
    have even : halves.length % 2 = 0 := by
      simp only [halves,List.length_append,List.length_map,Multiset.length_toList]; omega
    let hs:=pairs halves; have hsok : hs.flatMap (fun e => [e.1,e.2]) = halves := unpair _ even
    let w:=X.toList.map Root.pay ++ hs.map (fun e => Root.bit e.1 e.2)
    have halvesPaid : halves.flatMap atHalf = N.toList := by
      simp [halves,atHalf,List.flatMap_append,List.flatMap_map]
    have halvesLeaf : halves.flatMap leaves = duplicate N.toList++L.toList := by
      simpa [halves,leaves,duplicate,List.flatMap_append,List.flatMap_map] using
        congrArg (duplicate N.toList ++ ·) psok
    have paid : w.flatMap atFirst = X.toList := by
      simp [w,atFirst,List.flatMap_append,List.flatMap_map]
    have next : w.flatMap expose = (duplicate X.toList).map Half.pay++halves := by
      simp only [w,List.flatMap_append,List.flatMap_map,expose,hsok,duplicate,List.map_flatMap]; rfl
    have mid : (↑((w.flatMap expose).flatMap atHalf) : Multiset A) = Y := by
      rw [next,List.flatMap_append,List.flatMap_map,halvesPaid]
      simp only [atHalf,List.flatMap_singleton',←Multiset.coe_add,twice,Multiset.coe_toList]
      simpa [add_comm] using yn
    have fin : (↑((w.flatMap expose).flatMap leaves) : Multiset A) = M := by
      rw [next,List.flatMap_append,List.flatMap_map,halvesLeaf]
      change (↑(duplicate (duplicate X.toList)++(duplicate N.toList++L.toList)) : Multiset A) = M
      simp only [←Multiset.coe_add,twice,Multiset.coe_toList]; rw [←ml,←yn]; simp [two_nsmul]; abel
    have out : stocks w = (X,Y,M) := by
      exact Prod.ext (by simp only [stocks,paid,Multiset.coe_toList]) (Prod.ext mid fin)
    have size:=uniformSize w; rw [out] at size; exact ⟨w,by dsimp only at size; omega,out⟩


private abbrev Cell := Fin 4 × Fin 4
private abbrev Matrix := Fin 4 → Fin 4 → ℕ
private def table : Matrix := ![![2,1,1,4],![2,5,1,0],![0,0,6,2],![4,2,0,2]]
private def tickets (m : Matrix) : Multiset Cell := ∑ i, ∑ j, Multiset.replicate (m i j) (i,j)
private theorem cell (m : Matrix) (i j : Fin 4) : (tickets m).count (i,j) = m i j := by
  simp only [tickets,Multiset.count_sum',Multiset.count_replicate,Prod.mk.injEq]
  rw [sum_eq_single_of_mem i (mem_univ _)]; · simp
  intro x _ ne; simp [ne]

/-- **A four-by-four joint ticket stock hides the stopping time from either marginal separately.**
At a cutoff, each of the four first labels must have the same paid ticket count and each of
the four second labels must have that same count. Uniform terminal marginals make this the
separate timing-privacy condition at the measured deadline. It need not hold for the joint
output: stopping may favor some pair combinations over others.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies fair-bit prefixes.
The separate marginal readout is local. Defined here. -/
def privateAt (k : ℕ) (S : Multiset (Fin 4 × Fin 4)) :=
  ∀ i, (∑ j, S.count (i,j)) = k ∧ (∑ j, S.count (j,i)) = k

private def balanced (k : ℕ) (m : Matrix) := ∀ i, (∑ j,m i j) = k ∧ (∑ j,m j i) = k
private theorem arithmetic (e f : ℕ) (X Y : Matrix) (early : balanced e X) (mid : balanced f Y)
    (contains : ∀ i j, 2 * X i j ≤ Y i j) (room : ∀ i j, 2 * Y i j ≤ table i j) :
    (e = 0 ∧ f ≤ 3) ∨ (e = 1 ∧ f = 2) := by
  have cap i j : 4 * X i j ≤ table i j := by have p:=contains i j; have q:=room i j; omega
  have rowE i := (early i).1; have rowF i := (mid i).1; have colF i := (mid i).2
  simp only [Fin.sum_univ_four] at rowE rowF colF
  have zero : X 0 3 = e ∧ X 1 1 = e ∧ X 3 0 = e := by
    have a:=cap 0 0; have b:=cap 0 1; have c:=cap 0 2; have d:=cap 1 0
    have g:=cap 1 2; have h:=cap 1 3
    have j:=cap 3 1; have k:=cap 3 2; have l:=cap 3 3
    norm_num [table] at a b c d g h j k l; have A:=rowE 0; have B:=rowE 1; have C:=rowE 3; omega
  have ea:=cap 0 3; have a:=room 0 0; have b:=room 0 1; have c:=room 0 2; have d:=room 0 3
  have g:=room 1 1; have k:=room 1 2; have l:=room 1 3
  norm_num [table] at ea a b c d g k l
  have A:=rowF 0; have B:=rowF 1; have C:=colF 0
  have ca:=contains 0 3; have cb:=contains 1 1; have cc:=contains 3 0; omega

private def perm (f : Fin 4 → Fin 4) : Matrix := fun i j => if f i = j then 1 else 0
private def A : Matrix := perm ![3,1,2,0]
private def Y (f : ℕ) (i j : Fin 4) : ℕ :=
  (if 1 ≤ f then perm id i j else 0) + (if 2 ≤ f then perm ![3,0,2,1] i j else 0)+
    (if 3 ≤ f then A i j else 0)

/-- **A timing-private pair sampler has incompatible optimal deadlines three and four.**
On five fair bits prescribe the terminal counts of the sixteen ordered pairs, in row order,
by $(2,1,1,4),(2,5,1,0),(0,0,6,2),(4,2,0,2)$. Both marginals are uniform. At depths three
and four require the cumulative paid-prefix counts to be constant across rows and columns,
with respective common counts $e$ and $f$. The feasible pairs are exactly $(0,f)$ for
$f=0,1,2,3$ and $(1,2)$. In particular completing four of eight prefixes at the first
deadline forbids the separately optimal twelve of sixteen at the next. These are actual
samplers with one common terminal joint law, not separate rearrangements at the two depths.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random bits. The
incompatible cumulative optima are local. Proved here. -/
theorem frontier (e f : ℕ) :
    let M : Fin 4 → Fin 4 → ℕ := ![![2,1,1,4],![2,5,1,0],![0,0,6,2],![4,2,0,2]]
    (∃ w : List (Root (Fin 4 × Fin 4)), w.length = 8 ∧ privateAt e (stocks w).1 ∧
      privateAt f (stocks w).2.1 ∧ ∀ i j, (stocks w).2.2.count (i,j) = M i j) ↔
      (e = 0 ∧ f ≤ 3) ∨ (e = 1 ∧ f = 2) := by
  intro M
  have size : (tickets table).card = 4 * 2 ^ 3 := by decide
  constructor
  · rintro ⟨w,len,x,y,last⟩
    have h:=top w; have z:=one (w.flatMap expose)
    apply arithmetic e f (fun i j => (stocks w).1.count (i,j))
      (fun i j => (stocks w).2.1.count (i,j)) x y
    · intro i j; simpa only [stocks,Multiset.count_nsmul] using Multiset.le_iff_count.mp h (i,j)
    · intro i j; have q:=Multiset.le_iff_count.mp z (i,j); rw [Multiset.count_nsmul] at q
      change 2 * (stocks w).2.1.count (i,j) ≤ (stocks w).2.2.count (i,j) at q; rwa [last] at q
  · intro possible
    have realize (X Z : Matrix) (ex : balanced e X) (fy : balanced f Z)
        (xy : ∀ i j, 2 * X i j ≤ Z i j) (zm : ∀ i j, 2 * Z i j ≤ table i j) :
        ∃ w : List (Root Cell), w.length = 8 ∧ privateAt e (stocks w).1 ∧
          privateAt f (stocks w).2.1 ∧
          ∀ i j, (stocks w).2.2.count (i,j) = M i j := by
      have comp (a b : Matrix) (h : ∀ i j, 2 * a i j ≤ b i j) : 2 • tickets a ≤ tickets b := by
        apply Multiset.le_iff_count.mpr; rintro ⟨i,j⟩
        simpa only [Multiset.count_nsmul,cell] using h i j
      obtain ⟨w,len,h⟩:=(joint 3 _ _ _ size).mpr ⟨comp _ _ xy,comp _ _ zm⟩
      refine ⟨w,len,?_,?_,?_⟩ <;> rw [h]
      · simpa only [privateAt,balanced,cell] using ex
      · simpa only [privateAt,balanced,cell] using fy
      · exact cell table
    rcases possible with ⟨rfl,le⟩|⟨rfl,rfl⟩
    · apply realize (fun _ _ => 0) (Y f) <;> interval_cases f <;>
        first | (unfold balanced; decide) | decide
    · apply realize A (fun i j => 2 * A i j) <;> first | (unfold balanced; decide) | decide

end PrivateDeadline
