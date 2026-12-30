/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Sparse middle-element queries beyond connected comparison propagation -/

@[expose] public section
namespace MedianRigidity
variable {I : Type*}

/-- **A triple query returns the index of its middle-ranked name.**
The three query arguments are distinct and their named integer ranks are distinct. Return
zero for the first argument, one for the second and two for the last. Only the middle name
is observed, not the direction of the ordering or the sizes of the intervening gaps.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named queries. The
middle-element read is local. Defined here. -/
def read (p : I → ℤ) (i j k : I) :=
  if p j < p i ∧ p i < p k ∨ p k < p i ∧ p i < p j then 0
  else if p i < p j ∧ p j < p k ∨ p k < p j ∧ p j < p i then 1 else 2

/-- **A comparison sign records whether two rankings order a pair in the same direction.**
The two rank functions have distinct values on distinct names. True indicates an unchanged
pair order and false indicates reversal. The indicator is symmetric when its names differ;
comparisons of a name with itself do not constrain any rank order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies observations on
named inputs. The comparison sign is local. Defined here. -/
def sign (p q : I → ℤ) (i j : I) := decide ((p i < p j) ↔ (q i < q j))

private theorem symm (p q : I → ℤ) (pi : Function.Injective p) (qi : Function.Injective q)
    {i j} (ij : i ≠ j) : sign p q i j = sign p q j i := by
  have x:=pi.ne ij; have y:=qi.ne ij; unfold sign; congr 1; apply propext; omega

private theorem triple (p q : I → ℤ) (pi : Function.Injective p) (qi : Function.Injective q)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    read p i j k = read q i j k ↔ sign p q i j = sign p q j k ∧ sign p q i j = sign p q i k := by
  have a:=pi.ne ij; have b:=pi.ne jk; have c:=pi.ne ik
  have d:=qi.ne ij; have e:=qi.ne jk; have f:=qi.ne ik
  unfold read sign; simp only [decide_eq_decide]; split_ifs <;> grind

private theorem backwards (p q : I → ℤ) (pi : Function.Injective p) (qi : Function.Injective q)
    {i j} (ne : i ≠ j) : sign p (fun i => -q i) i j = !(sign p q i j) := by
  have a:=pi.ne ne; have b:=qi.ne ne; unfold sign
  rw [←decide_not,decide_eq_decide]; dsimp only; omega

/-- **A two-class menu fails precisely when its class pattern is realized by a pair of rankings.**
A menu of triples has three distinct arguments in each query. Color the unordered distinct-name
pairs in two colors, both present. Every measured triangle is monochromatic. Suppose any
symmetric bit table on distinct pairs that is constant across each measured triangle is constant
within each color. Then there are two strict integer rankings, not even equal up to reversal,
with the same menu readings exactly when their comparison signs can realize the prescribed
colors on every distinct pair. No numerical equality between rank values is requested.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies decision queries.
The sparse two-class realizability criterion is local. Proved here. -/
theorem twoClasses (M : I → I → I → Prop) (C : I → I → Bool)
    (valid : ∀ i j k, M i j k → i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (mono : ∀ i j k, M i j k → C i j = C j k ∧ C i j = C i k)
    (both : ∀ b : Bool, ∃ i j, i ≠ j ∧ C i j = b)
    (propagate : ∀ v : I → I → Bool, (∀ i j, i ≠ j → v i j = v j i) →
      (∀ i j k, M i j k → v i j = v j k ∧ v i j = v i k) →
      ∀ i j x y, i ≠ j → x ≠ y → C i j = C x y → v i j = v x y) :
    (∃ p q : I → ℤ, Function.Injective p ∧ Function.Injective q ∧
        (∀ i j k, M i j k → read p i j k = read q i j k) ∧
        (∀ b : Bool, ∃ i j, i ≠ j ∧ sign p q i j = b)) ↔
      ∃ p q : I → ℤ, Function.Injective p ∧ Function.Injective q ∧
        ∀ i j, i ≠ j → sign p q i j = C i j := by
  constructor
  · rintro ⟨p,q,pi,qi,obs,diff⟩; let v:=sign p q
    have same:=propagate v (fun _ _ => symm p q pi qi) (fun i j k m =>
      (triple p q pi qi (valid _ _ _ m).1 (valid _ _ _ m).2.1 (valid _ _ _ m).2.2).mp (obs _ _ _ m))
    obtain ⟨a,b,ab,red⟩:=both true; obtain ⟨c,d,cd,blue⟩:=both false
    have different : v a b ≠ v c d := by
      intro eq
      have flat i j (ij : i ≠ j) : v i j = v a b := by
        cases h:C i j
        · exact (same _ _ _ _ ij cd (h.trans blue.symm)).trans eq.symm
        · exact same _ _ _ _ ij ab (h.trans red.symm)
      obtain ⟨x,y,xy,bad⟩:=diff (!(v a b)); change v x y = !(v a b) at bad
      rw [flat _ _ xy] at bad; cases e:v a b <;> simp [e] at bad
    cases first:v a b
    · refine ⟨p,fun j => -q j,pi,fun _ _ h => qi (neg_inj.mp h),?_⟩
      intro i j ne; rw [backwards p q pi qi ne]; change (!(v i j)) = C i j
      cases col:C i j
      · rw [same _ _ _ _ ne cd (col.trans blue.symm)]
        cases second:v c d <;> first
          | rfl | exact False.elim (different (first.trans second.symm))
      · rw [same _ _ _ _ ne ab (col.trans red.symm),first]; rfl
    · refine ⟨p,q,pi,qi,?_⟩; intro i j ne; change v i j = C i j
      cases col:C i j
      · rw [same _ _ _ _ ne cd (col.trans blue.symm)]
        cases second:v c d <;> first
          | rfl | exact False.elim (different (first.trans second.symm))
      · exact (same _ _ _ _ ne ab (col.trans red.symm)).trans first
  · rintro ⟨p,q,pi,qi,model⟩; refine ⟨p,q,pi,qi,?_,?_⟩
    · intro i j k m; obtain ⟨a,b,c⟩:=valid i j k m; apply (triple p q pi qi a b c).mpr
      simpa only [model i j a,model j k b,model i k c] using mono i j k m
    · intro b; obtain ⟨i,j,ij,col⟩:=both b; exact ⟨i,j,ij,(model i j ij).trans col⟩

/-- **Odd cyclic comparisons can rule out a nonconstant class flip without extra median queries.**
The proposed comparison signs of two strict integer rankings on named alternatives take one
constant value along a closed odd cycle and its opposite on every two-step chord. Every three
consecutive names are distinct, including across the end of the cycle. No such rankings exist.
It suffices to specify consecutive pairs and two-step chords; unmentioned pairs are unrestricted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies comparisons on named
inputs. The cyclic obstruction is local. Proved here. -/
theorem odd (v : ℕ → I) (l : ℕ) (cycle : ∀ t, v (t + (2 * l + 1)) = v t)
    (sep : ∀ t, v t ≠ v (t + 1) ∧ v t ≠ v (t + 2)) (b : Bool) (p q : I → ℤ)
    (pi : Function.Injective p) (qi : Function.Injective q)
    (edges : ∀ t, sign p q (v t) (v (t + 1)) = b) : ¬∀ t, sign p q (v t) (v (t + 2)) = !b := by
  intro chords; let up:=fun t => decide (p (v t) < p (v (t + 1)))
  have alt t : up (t + 1) = !(up t) := by
    have a:=edges t; have c:=edges (t + 1); have z:=chords t
    have p1:=pi.ne (sep t).1; have p2:=pi.ne (sep (t + 1)).1; have p3:=pi.ne (sep t).2
    have q1:=qi.ne (sep t).1; have q2:=qi.ne (sep (t + 1)).1; have q3:=qi.ne (sep t).2
    change decide (p (v (t + 1)) < p (v (t + 2))) = !(decide (p (v t) < p (v (t + 1))))
    rw [←decide_not,decide_eq_decide]
    have step : t + 1 + 1 = t + 2 := by omega
    rw [step] at c p2 q2
    cases bit:b <;> simp only [bit,sign,decide_eq_false_iff_not,decide_eq_true_eq,
      Bool.not_false,Bool.not_true] at a c z <;> omega
  have even n : up (2 * n) = up 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,show 2 * n + 2 = (2 * n + 1) + 1 by omega,alt,alt,ih,Bool.not_not]
  have end' : up (2 * l + 1) = up 0 := by
    dsimp only [up]; rw [show 2 * l + 1 = 0 + (2 * l + 1) by omega,cycle,
      show (0 + (2 * l + 1)) + 1 = 1 + (2 * l + 1) by omega,cycle]
  rw [alt,even] at end'; cases h:up 0 <;> simp [h] at end'


/-- **An eight-name board colors the distinct pairs in two classes.**
Twelve unordered pairs have the first color, including the five edges of a chordless cycle
on names zero through four. All other distinct pairs have the second color. Reading a median
only on monochromatic triangles gives the incomplete experiment on this board.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite queries. The
eight-name board is local. Defined here. -/
def board (i j : Fin 8) :=
  ([(0,1),(0,4),(0,6),(1,2),(1,6),(2,3),
    (2,6),(2,7),(3,4),(3,6),(3,7),(4,6)] : List (Fin 8 × Fin 8)).contains (min i j,max i j)

private abbrev panel (i j k : Fin 8) :=
  i < j ∧ j < k ∧ board i j = board j k ∧ board i j = board i k
private theorem route (v : Fin 8 → Fin 8 → Bool)
    (rev : ∀ i j, i ≠ j → v i j = v j i)
    (align : ∀ i j k, panel i j k → v i j = v j k ∧ v i j = v i k) :
    ∀ i j, i ≠ j → v i j = (if board i j then v 0 1 else v 0 2) := by
  have t016 := align 0 1 6 (by decide)
  have t025 := align 0 2 5 (by decide)
  have t035 := align 0 3 5 (by decide)
  have t046 := align 0 4 6 (by decide)
  have t057 := align 0 5 7 (by decide)
  have t126 := align 1 2 6 (by decide)
  have t135 := align 1 3 5 (by decide)
  have t145 := align 1 4 5 (by decide)
  have t147 := align 1 4 7 (by decide)
  have t157 := align 1 5 7 (by decide)
  have t236 := align 2 3 6 (by decide)
  have t237 := align 2 3 7 (by decide)
  have t245 := align 2 4 5 (by decide)
  have t346 := align 3 4 6 (by decide)
  have t457 := align 4 5 7 (by decide)
  have t567 := align 5 6 7 (by decide)
  have e01 : v 0 1 = v 0 1 := rfl
  have e16 : v 1 6 = v 0 1 := t016.1.symm.trans e01
  have e06 : v 0 6 = v 0 1 := t016.2.symm.trans e01
  have e12 : v 1 2 = v 0 1 := t126.2.trans e16
  have e04 : v 0 4 = v 0 1 := t046.2.trans e06
  have e26 : v 2 6 = v 0 1 := t126.1.symm.trans e12
  have e46 : v 4 6 = v 0 1 := t046.1.symm.trans e04
  have e23 : v 2 3 = v 0 1 := t236.2.trans e26
  have e34 : v 3 4 = v 0 1 := t346.1.trans e46
  have e36 : v 3 6 = v 0 1 := t236.1.symm.trans e23
  have e37 : v 3 7 = v 0 1 := t237.1.symm.trans e23
  have e27 : v 2 7 = v 0 1 := t237.2.symm.trans e23
  have e02 : v 0 2 = v 0 2 := rfl
  have e25 : v 2 5 = v 0 2 := t025.1.symm.trans e02
  have e05 : v 0 5 = v 0 2 := t025.2.symm.trans e02
  have e24 : v 2 4 = v 0 2 := t245.2.trans e25
  have e03 : v 0 3 = v 0 2 := t035.2.trans e05
  have e57 : v 5 7 = v 0 2 := t057.1.symm.trans e05
  have e07 : v 0 7 = v 0 2 := t057.2.symm.trans e05
  have e45 : v 4 5 = v 0 2 := t245.1.symm.trans e24
  have e35 : v 3 5 = v 0 2 := t035.1.symm.trans e03
  have e15 : v 1 5 = v 0 2 := t157.1.trans e57
  have e56 : v 5 6 = v 0 2 := t567.2.trans e57
  have e14 : v 1 4 = v 0 2 := t145.1.trans e45
  have e47 : v 4 7 = v 0 2 := t457.2.symm.trans e45
  have e13 : v 1 3 = v 0 2 := t135.1.trans e35
  have e17 : v 1 7 = v 0 2 := t157.2.symm.trans e15
  have e67 : v 6 7 = v 0 2 := t567.1.symm.trans e56
  have sorted (a b : Fin 8) (lt : a < b) : v a b = (if board a b then v 0 1 else v 0 2) := by
    have which : ∀ a b : Fin 8, a < b →
      (a,b)=(0,1) ∨ (a,b)=(0,2) ∨ (a,b)=(0,3) ∨ (a,b)=(0,4) ∨
      (a,b)=(0,5) ∨ (a,b)=(0,6) ∨ (a,b)=(0,7) ∨ (a,b)=(1,2) ∨
      (a,b)=(1,3) ∨ (a,b)=(1,4) ∨ (a,b)=(1,5) ∨ (a,b)=(1,6) ∨
      (a,b)=(1,7) ∨ (a,b)=(2,3) ∨ (a,b)=(2,4) ∨ (a,b)=(2,5) ∨
      (a,b)=(2,6) ∨ (a,b)=(2,7) ∨ (a,b)=(3,4) ∨ (a,b)=(3,5) ∨
      (a,b)=(3,6) ∨ (a,b)=(3,7) ∨ (a,b)=(4,5) ∨ (a,b)=(4,6) ∨
      (a,b)=(4,7) ∨ (a,b)=(5,6) ∨ (a,b)=(5,7) ∨ (a,b)=(6,7) := by decide
    rcases which a b lt with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e01
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e02
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e03
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e04
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e05
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e06
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e07
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e12
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e13
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e14
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e15
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e16
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e17
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e23
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e24
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e25
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e26
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e27
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e34
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e35
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e36
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e37
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e45
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e46
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e47
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e56
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e57
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj h; exact e67
  intro i j ne; rcases lt_or_gt_of_ne ne with lt|lt
  · exact sorted i j lt
  · rw [rev i j ne,show board i j = board j i by simp [board,min_comm,max_comm]]
    exact sorted j i lt

/-- **Sixteen monochromatic median queries identify every eight-name order up to reversal.**
On the specified eight-name board read precisely the middle name on each increasing triple
whose three pairs have one color. Both pair classes are nonempty, and a comparison bit table
may take different constant values on them without violating any local triangle equation.
Nevertheless two injective integer rankings agreeing on all measured medians must agree on
every distinct-name orientation or reverse every such orientation. Thus the two signals left
unrelated by local comparison propagation cannot vary independently in an actual order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite comparison
queries. The disconnected identifying menu is local. Proved here. -/
theorem eight :
    (∀ b : Bool, ∃ i j : Fin 8, i ≠ j ∧ board i j = b) ∧
    ∀ p q : Fin 8 → ℤ, Function.Injective p → Function.Injective q →
      (∀ i j k, i < j → j < k → board i j = board j k → board i j = board i k →
        read p i j k = read q i j k) →
        ∃ b : Bool, ∀ i j, i ≠ j → sign p q i j = b := by
  have both : ∀ b : Bool, ∃ i j : Fin 8, i ≠ j ∧ board i j = b := by decide
  refine ⟨both,?_⟩; intro p q pi qi obs; by_contra! fail
  have amb : ∀ b : Bool, ∃ i j, i ≠ j ∧ sign p q i j = b := by
    intro b; obtain ⟨i,j,ij,ne⟩:=fail (!b)
    have cancel : ∀ x y : Bool, x≠(!y) → x=y := by decide
    exact ⟨i,j,ij,cancel _ _ ne⟩
  have all:=twoClasses panel board (fun _ _ _ m => ⟨m.1.ne,m.2.1.ne,(m.1.trans m.2.1).ne⟩)
    (fun _ _ _ m => m.2.2) both (fun v rev align i j x y ij xy col => by
      rw [route v rev align i j ij,route v rev align x y xy,col])
  obtain ⟨u,v,ui,vi,law⟩:=all.mp ⟨p,q,pi,qi,fun i j k m => obs i j k m.1 m.2.1 m.2.2.1 m.2.2.2,amb⟩
  let lift:=fun i : Fin 5 => i.castLE (by decide : 5 ≤ 8)
  let seq:=fun t : ℕ => lift (Fin.ofNat 5 t)
  have cycle t : seq (t + (2 * 2 + 1)) = seq t := by
    apply congrArg lift; apply Fin.ext; simp only [Fin.val_ofNat]; omega
  have distinct : ∀ i : Fin 5, lift i ≠ lift (i + 1) ∧ lift i ≠ lift (i + 2) := by decide
  have sides : ∀ i : Fin 5, board (lift i) (lift (i + 1)) = true ∧
      board (lift i) (lift (i + 2)) = false := by decide
  have ds t : seq t ≠ seq (t + 1) ∧ seq t ≠ seq (t + 2) := by
    simpa only [seq,Fin.ofNat_add,Fin.val_one,show (2 : Fin 5).val=2 by decide] using
      distinct (Fin.ofNat 5 t)
  have color t : board (seq t) (seq (t + 1)) = true ∧ board (seq t) (seq (t + 2)) = false := by
    simpa only [seq,Fin.ofNat_add,Fin.val_one,show (2 : Fin 5).val=2 by decide] using
      sides (Fin.ofNat 5 t)
  exact odd seq 2 cycle ds true u v ui vi (fun t => (law _ _ (ds t).1).trans (color t).1)
    (fun t => (law _ _ (ds t).2).trans (color t).2)

end MedianRigidity
