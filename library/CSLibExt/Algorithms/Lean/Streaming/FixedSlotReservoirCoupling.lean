/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Forgetting initial disagreements under common reservoir draws -/

@[expose] public section
namespace SlotCouple
open Finset

/-- **A history draws one index at each arrival from a range growing by one.**
Starting after $m$ positions, the first draw has $m+1$ possible values. Different
histories have equal probability under independent uniform draws at each step.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes computations using
random binary choices. Defined here. -/
abbrev History (m : Nat) : Nat → Type
  | 0 => Unit | n+1 => Fin (m+1) × History (m+1) n

/-- **The finite history domain includes every possible draw sequence exactly once.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the probabilistic
computation setting. Defined here. -/
@[instance_reducible] def domain (m : Nat) : (n : Nat) → Fintype (History m n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := domain (m+1) n; inferInstanceAs (Fintype (Fin (m+1) × History (m+1) n))

/-- **A fixed slot is overwritten precisely when its numerical index is drawn.**
The initial contents and incoming data can be arbitrary; the incoming value at step
$m$ is the same for both copies when histories are coupled.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random choices, not
this fixed-slot update. Defined here. -/
def run {A : Type*} {k : Nat} (data : Nat → A) (m : Nat) :
    (n : Nat) → History m n → (Fin k → A) → Fin k → A
  | 0,_,x => x
  | n+1,(j,h),x => run data (m+1) n h (fun i => if i.val=j.val then data m else x i)

/-- **The draw log lists the selected numerical indices, including out-of-reservoir draws.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the model of choices.
Defined here. -/
def log (m : Nat) : (n : Nat) → History m n → List Nat
  | 0,_ => [] | n+1,(j,h) => j.val::log (m+1) n h

/-- **The coalescence count tracks the number of disagreements still to be overwritten.**
Zero arrivals succeed exactly when none remain. Each step distinguishes hits on a
remaining disagreement from all other draws.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes probabilistic
transitions. Defined here. -/
def count (m : Nat) : Nat → Nat → Nat
  | 0,r => if r=0 then 1 else 0
  | n+1,r => (m+1-r)*count (m+1) n r+r*count (m+1) n (r-1)

/-- **Synchronous fixed-slot reservoirs agree exactly after every differing slot has been hit.**
With $k$ slots and a prefix of size $m$ at least $k$, a specified set of $s$ slots is
never drawn on exactly $\prod_{j=0}^{n-1}(m+j+1-s)$ histories of length $n$. The
recurrence counts the histories of complete agreement using only the initial number
of differing slots. It covers zero slots, no subsequent arrivals and identical starts.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes fair coin choices.
Proved here. -/
theorem coupling {A : Type*} [DecidableEq A] {k m : Nat} (fit : k ≤ m) (n : Nat) (data : Nat → A)
    (x y : Fin k → A) (S : Finset (Fin k)) :
    let _ := domain m n
    (∀ h i,run data m n h x i≠run data m n h y i ↔ x i≠y i ∧ i.val ∉ log m n h) ∧
    (univ.filter (fun h : History m n => ∀ i ∈ S,i.val ∉ log m n h)).card=
      ∏ j ∈ range n,(m+j+1-S.card) ∧
    (univ.filter (fun h : History m n => run data m n h x=run data m n h y)).card=
      count m n (univ.filter (fun i => x i≠y i)).card := by
  classical
  intro _
  let inst (m n) := domain m n
  have path (m n) (h : History m n) (x y : Fin k → A) (i : Fin k) :
      run data m n h x i≠run data m n h y i ↔ x i≠y i ∧ i.val ∉ log m n h := by
    induction n generalizing m x y with
    | zero => simp [run,log]
    | succ n ih => obtain ⟨j,h⟩ := h; rw [run,run,ih]; by_cases e : i.val=j.val <;> simp [log,e]
  let avoid (m n) (S : Finset (Fin k)) := (univ.filter (fun h : History m n =>
    ∀ i ∈ S,i.val ∉ log m n h)).card
  let hit (m n) (S : Finset (Fin k)) := (univ.filter (fun h : History m n =>
    ∀ i ∈ S,i.val ∈ log m n h)).card
  have tally (m n) (f : Fin (m+1) → History (m+1) n → Prop) [DecidablePred (Function.uncurry f)] :
      (univ.filter (Function.uncurry f)).card=∑ j : Fin (m+1),(univ.filter (f j)).card := by
    simp only [card_filter]; rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro h _; by_cases eq : f j h <;> simp [Function.uncurry,eq]
  have calcBoth (m n) (room : k≤m) (S : Finset (Fin k)) :
      avoid m n S=∏ j ∈ range n,(m+j+1-S.card) ∧ hit m n S=count m n S.card := by
    induction n generalizing m S with
    | zero => simp [avoid,hit,log,History,count]; grind
    | succ n ih =>
      let cast (i : Fin k) : Fin (m+1) := ⟨i.val,by omega⟩
      have inj : Function.Injective cast := fun i j e => Fin.ext (congrArg (Fin.val (n:=m+1)) e)
      let T := S.image cast
      have sz : T.card=S.card := card_image_of_injective _ inj
      have missing : (univ.filter (fun j => j ∉ T)).card=m+1-S.card := by
        rw [show univ.filter (fun j => j ∉ T)=univ \ T by ext; simp,
          card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sz]
      have strip (j : Fin (m+1)) (i : Fin k) : i.val=j.val ↔ cast i=j :=
        (Fin.ext_iff (a:=cast i) (b:=j)).symm
      have av (j : Fin (m+1)) (h : History (m+1) n) :
          (∀ i ∈ S,i.val ∉ log m (n+1) (j,h)) ↔ j ∉ T ∧ ∀ i ∈ S,i.val ∉ log (m+1) n h := by
        simp [log,T,strip,mem_image]; grind
      let rest (j : Fin (m+1)) := S.filter (fun i => cast i≠j)
      have hits (j : Fin (m+1)) (h : History (m+1) n) : (∀ i ∈ S,i.val ∈ log m (n+1) (j,h)) ↔
          ∀ i ∈ rest j,i.val ∈ log (m+1) n h := by simp [log,rest,strip]; grind
      have rs (j) : (rest j).card=(if j ∈ T then S.card-1 else S.card) := by
        split_ifs with jm
        · obtain ⟨i,im,rfl⟩ := mem_image.mp jm
          have eq : rest (cast i)=S.erase i := by ext z; simp [rest,inj.eq_iff]; tauto
          rw [eq,card_erase_of_mem im]
        · have eq : rest j=S := by ext i; simp [rest]; grind
          rw [eq]
      have avsum := tally m n (fun j h => ∀ i ∈ S,i.val ∉ log m (n+1) (j,h))
      have hsum := tally m n (fun j h => ∀ i ∈ S,i.val ∈ log m (n+1) (j,h))
      change avoid m (n+1) S=_ at avsum; change hit m (n+1) S=_ at hsum
      constructor
      · rw [avsum,prod_range_succ']; simp only [av]; rw [show (fun j : Nat => m+(j+1)+1-S.card)=
            fun j => (m+1)+j+1-S.card by funext; omega]
        have each (j : Fin (m+1)) : (univ.filter (fun h : History (m+1) n =>
            j ∉ T ∧ ∀ i ∈ S,i.val ∉ log (m+1) n h)).card=if j ∈ T then 0 else avoid (m+1) n S := by
          by_cases jm : j ∈ T <;> simp [jm,avoid]
        simp only [each]; simp [sum_ite,missing,(ih (m+1) (by omega) S).1,mul_comm]
      · rw [hsum]; simp only [hits]; change (∑ j : Fin (m+1),hit (m+1) n (rest j))=_
        simp only [(fun j => (ih (m+1) (by omega) (rest j)).2),rs]
        simp [apply_ite,sum_ite,sz,missing,count,add_comm]
  let D := univ.filter (fun i => x i≠y i)
  obtain ⟨av,_⟩ := calcBoth m n fit S; obtain ⟨_,hD⟩ := calcBoth m n fit D
  refine ⟨fun h i => path m n h x y i,av,?_⟩; rw [←hD]; congr 1; ext h
  simp only [mem_filter,mem_univ,true_and]
  rw [funext_iff]; simp only [D,mem_filter,mem_univ,true_and]; constructor <;> intro eq i
  · intro neq; by_contra no; exact ((path m n h x y i).2 ⟨neq,no⟩) (eq i)
  · by_contra neq; obtain ⟨diff,miss⟩ := (path m n h x y i).1 neq; exact miss (eq i diff)

end SlotCouple
