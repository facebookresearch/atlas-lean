/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Split stocks and prescribed spines in an ordered parse -/

@[expose] public section
namespace SpineStock
open Finset

/-- **A depth-first parent record consumes the next pending size before scheduling its children.**
A finite record contains the named size and the chosen split at each visit. The
initial pending list may contain several roots. The children of the chosen rule
are visited in their specified order before the remaining roots. For a full
binary parse the rule is empty at a leaf and lists both child sizes at a fork.
The directed spine child may be listed first when tracing a prescribed spine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parses. The stock trace is local. Defined here. -/
def runs {I A : Type*} (child : I → A → List I) : List I → List (I × A) → Prop
  | P,[] => P=[]
  | [],_::_ => False
  | j::P,(i,a)::s => j=i ∧ runs child (child i a++P) s

/-- **Separate the split records into one chronological queue per parent size.**
For each name retain its splits in visit order, with all repetitions, dropping
records belonging to other sizes. The empty record has all queues empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
named forks. The size-indexed splitting queues are local. Defined here. -/
def queue {I A : Type*} [DecidableEq I] (j : I) : List (I × A) → List A
  | [] => []
  | (i,a)::l => if j=i then a::queue j l else queue j l

private def weight {I A : Type*} [Fintype I] (q : I → List A) (f : I → A → Nat) :=
  ∑ i,((q i).map (f i)).sum

private theorem peel {I A : Type*} [Fintype I] [DecidableEq I] (q : I → List A)
    (i : I) (a : A) (s : List A) (atI : q i = a::s) (f : I → A → Nat) :
    weight q f=f i a+weight (Function.update q i s) f := by
  classical
  dsimp [weight]; rw [←sum_erase_add univ (fun i => ((q i).map (f i)).sum) (mem_univ i),
    ←sum_erase_add univ (fun j => (((Function.update q i s) j).map (f j)).sum) (mem_univ i)]
  have same : (∑ j ∈ univ.erase i,(((Function.update q i s) j).map (f j)).sum)=
      ∑ j ∈ univ.erase i,((q j).map (f j)).sum := by
    apply sum_congr rfl; intro j m; rw [Function.update_of_ne (mem_erase.mp m).1]
  rw [same,Function.update_self,atI,List.map_cons,List.sum_cons]; omega

private theorem replay {I A : Type*} [Fintype I] [DecidableEq I] (grade : I → Nat)
    (child : I → A → List I) (P : List I) (q : I → List A)
    (down : ∀ i, ∀ a ∈ q i, ∀ j ∈ child i a, grade j < grade i)
    (balance : ∀ j, (q j).length = P.count j + weight q (fun i a => (child i a).count j)) :
    ∃! w : List (I × A),runs child P w ∧ ∀ i,queue i w=q i := by
  classical
  generalize sz : weight q (fun _ _ => 1)=N
  induction N using Nat.strong_induction_on generalizing q P with
  | ind N ih =>
    cases P with
    | nil =>
      have empty i : q i=[] := by
        by_contra ne; let V:=univ.filter (fun i => q i≠[])
        obtain ⟨j,jm,top⟩:=exists_max_image V grade ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
        have no k a (m : a ∈ q k) : j ∉ child k a := by
          have km : k ∈ V := mem_filter.mpr ⟨mem_univ _,List.ne_nil_of_mem m⟩
          exact fun hit => (top _ km).not_gt (down k a m j hit)
        have w : weight q (fun k a => (child k a).count j)=0 := by
          apply sum_eq_zero; intro k _; apply List.sum_eq_zero_iff.mpr; intro n nm
          obtain ⟨a,m,rfl⟩:=List.mem_map.mp nm; exact List.count_eq_zero.mpr (no _ _ m)
        have b:=balance j; rw [w] at b
        simp only [List.count_nil,zero_add,List.length_eq_zero_iff] at b
        exact (mem_filter.mp jm).2 b
      refine ⟨[],⟨rfl,fun i => (empty i).symm⟩,?_⟩; intro u k; cases u with
      | nil => rfl
      | cons v s => exact False.elim k.1
    | cons i P =>
      have non : q i≠[] := by intro eq; have b:=balance i; rw [eq] at b; simp at b; omega
      obtain ⟨a,s,eq⟩:=List.exists_cons_of_ne_nil non
      let Q:=Function.update q i s
      have inside j : ∀ b ∈ Q j,b ∈ q j := by
        intro b m; by_cases e : j=i
        · subst j; simp [Q] at m; simp [eq,m]
        · simpa [Q,e] using m
      have descend (j : I) (b : A) (m : b ∈ Q j) t := down j b (inside j b m) t
      have bal j : (Q j).length=(child i a++P).count j+
          weight Q (fun i a => (child i a).count j) := by
        have b:=balance j; rw [peel q i a s eq] at b; rw [List.count_append];
        simp only [List.count_cons] at b; by_cases e : i=j
        · subst j; simp [eq,Q] at b ⊢; omega
        · simpa [Q,Ne.symm e,e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b
      have smaller : weight Q (fun _ _ => 1)<N := by rw [←sz,peel q i a s eq]; dsimp only [Q]; omega
      obtain ⟨t,⟨ok,rows⟩,unique⟩:=ih _ smaller (child i a++P) Q descend bal rfl
      refine ⟨(i,a)::t,⟨⟨rfl,ok⟩,?_⟩,?_⟩
      · intro j; simp only [queue,rows]; by_cases e : j=i <;> simp_all [Q]
      · intro w h; cases w with
        | nil => exact False.elim (List.cons_ne_nil _ _ h.1)
        | cons token v =>
          obtain ⟨j,b⟩:=token; obtain ⟨⟨rfl,vok⟩,hh⟩:=h; have head:=hh i
          simp only [queue,ite_true,eq,List.cons.injEq] at head
          obtain ⟨rfl,tail⟩:=head; congr 1; apply unique; refine ⟨vok,?_⟩; intro j
          by_cases e : j=i; · simpa [Q,e] using (show queue i v=s from tail)
          simpa [queue,e,Q] using hh j

/-- **The number of split-labelled forest records with a fixed split inventory factors by size.**
The initial ordered list of pending root sizes and every finite split stock are
fixed. There are finitely many size names; the available splits go strictly
down a natural size ranking. At each size the number of parent records equals
pending roots plus child slots created by the whole stock. A permitted menu
may restrict the visit-ordered permutation of each size's stock independently.
Then the number of actual completed depth-first records is the product of the
numbers of permitted *distinct* permutations, even with repeated splits and
empty menus. With no restriction one takes all distinct permutations per size.
This counts bare shapes only when the shape and the fixed roots determine the split
labels. The fixed traversal order does not count different expansion schedules.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered parses. The stock-conditioned completion count is local. Proved here. -/
theorem census {I A : Type*} [Fintype I] [DecidableEq I] (grade : I → Nat)
    (child : I → A → List I) (P : List I) (stock : I → List A)
    (down : ∀ i, ∀ a ∈ stock i, ∀ j ∈ child i a, grade j < grade i)
    (balance : ∀ j, (stock j).length = P.count j +
      ∑ i, ((stock i).map (fun a => (child i a).count j)).sum)
    (menu : I → Finset (List A)) (legal : ∀ i, ∀ l ∈ menu i, l.Perm (stock i)) :
    ∃ W : Finset (List (I × A)), (∀ w,w ∈ W ↔ runs child P w ∧ ∀ i,queue i w ∈ menu i) ∧
      W.card=∏ i,(menu i).card := by
  classical
  let M:=Fintype.piFinset menu
  have build (q : I → List A) (m : q ∈ M) : ∃! w, runs child P w ∧ ∀ i,queue i w=q i := by
    have perm i:=legal i (q i) (Fintype.mem_piFinset.mp m i)
    apply replay grade child P q
    · intro i a am j jm; exact down i a ((perm i).mem_iff.mp am) j jm
    · intro j; rw [(perm j).length_eq,balance]; congr 1
      apply sum_congr rfl; intro i _; exact (((perm i).map _).sum_eq).symm
  let f:=fun q => if m : q ∈ M then Classical.choose (build q m) else []
  have spec q (m : q ∈ M) : runs child P (f q) ∧ ∀ i,queue i (f q)=q i := by
    simpa only [f,m,↓reduceDIte] using (Classical.choose_spec (build q m)).1
  refine ⟨M.image f,?_,?_⟩
  · intro w; constructor
    · rintro mw; obtain ⟨q,m,rfl⟩:=mem_image.mp mw
      exact ⟨(spec q m).1,fun i => (spec q m).2 i ▸ Fintype.mem_piFinset.mp m i⟩
    · rintro ⟨valid,h⟩; let q:=fun i => queue i w; have m : q ∈ M := Fintype.mem_piFinset.mpr h
      exact mem_image.mpr ⟨q,m,(build q m).unique (spec q m) ⟨valid,fun _ => rfl⟩⟩
  · have inj : Set.InjOn f ↑M := by
      intro a am b bm e; funext i
      exact ((spec a am).2 i).symm.trans ((congrArg (queue i) e).trans ((spec b bm).2 i))
    rw [Finset.card_image_of_injOn inj,Fintype.card_piFinset]

private def choices {A : Type*} [DecidableEq A] (l : List A) := l.permutations.toFinset

private theorem marked {A : Type*} [DecidableEq A] (l : List A) (a : A) :
    ((choices l).filter (fun s => s.head?=some a)).card*l.length=(choices l).card*l.count a := by
  classical
  let Q:=choices l; let W:=Q.filter (fun s => s.head?=some a)
  have member s : s ∈ Q ↔ s.Perm l := by simp [Q,choices,List.mem_permutations]
  have countAt (v : List A) : (∑ k : Fin v.length,if v[k.val]?=some a then 1 else 0)=v.count a := by
    induction v with
    | nil => simp
    | cons b v ih =>
      change (∑ k : Fin (v.length+1),if (b::v)[k.val]?=some a then 1 else 0)=_
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero,List.getElem?_cons_zero,Option.some.injEq,
        Fin.val_succ,List.getElem?_cons_succ,ih,List.count_cons]
      by_cases q : b=a <;> simp [q,add_comm]
  have card (k : Fin l.length) : (Q.filter (fun v => v[k.val]?=some a)).card=W.card := by
    let back:=fun (v : List A) => v.rotate (l.length-k.val)
    apply Finset.card_bij' (fun v _ => v.rotate k.val) (fun v _ => back v)
    · intro v vm; obtain ⟨m,h⟩:=mem_filter.mp vm; have p:=(member v).mp m
      exact mem_filter.mpr ⟨(member _).2 ((v.rotate_perm _).trans p),
        (List.head?_rotate (show k.val<v.length by rw [p.length_eq]; exact k.isLt)).trans h⟩
    · intro v vm; obtain ⟨m,h⟩:=mem_filter.mp vm; have p:=(member v).mp m
      refine mem_filter.mpr ⟨(member _).2 (((v.rotate_perm _)).trans p),?_⟩
      rw [←List.head?_rotate (by simp [back,p.length_eq]),show (back v).rotate k.val=v by
        dsimp [back]
        rw [List.rotate_rotate,Nat.sub_add_cancel k.isLt.le,←p.length_eq,List.rotate_length]]
      exact h
    · intro v vm; have p:=(member v).mp (mem_filter.mp vm).1
      dsimp [back]
      rw [List.rotate_rotate,Nat.add_sub_of_le k.isLt.le,←p.length_eq,List.rotate_length]
    · intro v vm; have p:=(member v).mp (mem_filter.mp vm).1
      dsimp [back]
      rw [List.rotate_rotate,Nat.sub_add_cancel k.isLt.le,←p.length_eq,List.rotate_length]
  have e : (∑ k : Fin l.length, W.card)=∑ v ∈ Q,l.count a := by
    calc _ = ∑ k : Fin l.length, (Q.filter (fun s => s[k.val]?=some a)).card :=
               sum_congr rfl (fun k _ => (card k).symm)
         _ = _ := by
            simp only [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro v m
            have p:=(member v).mp m; have sz:=p.length_eq; rw [←p.count_eq a,←sz]; exact countAt v
  simpa [Q,W,Nat.mul_comm] using e

/-- **A spine that visits each size only once samples its split stock in exact proportions.**
Use a finite set of sizes with finite stocks of child splits, nonempty ordered
forests or an empty forest, strict descent at every possible child, and the
parent-slot balance at each size. Restrict the first split in each of a chosen
set of sizes to one named value. This measures a directed root-to-leaf spine when
the prescribed spine starts at the first pending root, follows first children, and
is generated by the successive prescribed splits. Strict descent prevents a second
visit on that spine to one of its sizes. The cross-multiplied count multiplies
the observed stock multiplicities at the constrained sizes; all unrestricted
levels cancel. Repeated copies are not artificially distinguished. The first
record condition fails if its stock is empty or lacks the named split.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered full parses. The conditional finite spine law is local. Proved here. -/
theorem spine {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A] (grade : I → Nat)
    (child : I → A → List I) (P : List I) (stock : I → List A)
    (down : ∀ i, ∀ a ∈ stock i, ∀ j ∈ child i a, grade j < grade i)
    (balance : ∀ j, (stock j).length = P.count j +
      ∑ i, ((stock i).map (fun a => (child i a).count j)).sum)
    (D : Finset I) (a : I → A) :
    ∃ W : Finset (List (I × A)), (∀ w,w ∈ W ↔ runs child P w ∧ ∀ i,(queue i w).Perm (stock i)) ∧
      ((W.filter (fun w => ∀ i ∈ D,(queue i w).head?=some (a i))).card * ∏ i ∈ D,(stock i).length)=
        W.card * ∏ i ∈ D,(stock i).count (a i) := by
  classical
  let M:=fun i => choices (stock i)
  let H:=fun i => (M i).filter (fun l => l.head?=some (a i))
  let U:=fun i => if i ∈ D then H i else M i
  have m i s : s ∈ M i ↔ s.Perm (stock i) := by simp [M,choices,List.mem_permutations]
  have fit i l : l ∈ U i ↔ l.Perm (stock i) ∧ (i ∈ D → l.head?=some (a i)) := by
    by_cases z : i ∈ D <;> simp [U,H,z,m]
  obtain ⟨W,full,sz⟩:=census grade child P stock down balance M (fun i s mem => (m i s).mp mem)
  obtain ⟨V,good,count⟩:=census grade child P stock down balance U
    (fun i s mem => ((fit i s).mp mem).1)
  have select : W.filter (fun w => ∀ i ∈ D,(queue i w).head?=some (a i))=V := by
    ext w; rw [mem_filter,full,good]; simp only [m,fit]; constructor <;> grind
  refine ⟨W,fun w => by simpa only [m] using full w,?_⟩; rw [select,sz,count]
  have limited (f : I → Nat) : (∏ i ∈ D,f i)=∏ i,if i ∈ D then f i else 1 := by simp
  rw [limited,limited,←prod_mul_distrib,←prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases z : i ∈ D
  · simpa only [U,z,ite_true,H,M] using marked (stock i) (a i)
  · simp [U,z]

end SpineStock
