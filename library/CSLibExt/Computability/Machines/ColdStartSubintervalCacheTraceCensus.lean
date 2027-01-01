/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! # Anonymous subinterval surveys of a least-recently-used tape-block cache -/

@[expose] public section
namespace CacheAtlas
open Finset

/-- **The cache keeps the time of the most recent visit to each resident name.**
For a request stream indexed from zero, a cache of natural capacity c starts
empty at the left boundary L. Just before time n its list is in most-recent
order. On an access put the current time first, remove the old entry with
this name, and truncate to capacity. No name is resident before the reset;
zero capacity is allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape cells. The timestamp cache is local. Defined here. -/
def cache {A : Type*} [DecidableEq A] (c : Nat) (w : Nat → A) (L : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if n<L then [] else (n::(cache c w L n).filter (fun i => w i != w n)).take c

private theorem before {A : Type*} [DecidableEq A] (c : Nat) (w : Nat → A) (L n : Nat) :
    (∀ i ∈ cache c w L n, i<n) ∧ (cache c w L n).Pairwise (·>·) ∧
    (cache c w L n).Pairwise (fun i j => w i≠w j) := by
  induction n with
  | zero => simp [cache]
  | succ n ih =>
    rw [cache]; split_ifs; · simp
    constructor
    · intro i im; rcases List.mem_cons.mp (List.mem_of_mem_take im) with rfl|m; · omega
      exact (ih.1 i (List.mem_filter.mp m).1).trans (by omega)
    constructor
    · apply List.Pairwise.take; apply List.pairwise_cons.mpr
      exact ⟨fun i m => ih.1 i (List.mem_filter.mp m).1,ih.2.1.filter _⟩
    · apply List.Pairwise.take; apply List.pairwise_cons.mpr
      exact ⟨fun i m => (bne_iff_ne.mp (List.mem_filter.mp m).2).symm,ih.2.2.filter _⟩

private theorem trim (Q : List Nat) (desc : Q.Pairwise (· > ·)) (L c : Nat) :
    (Q.take c).filter (fun i => decide (L ≤ i))=(Q.filter (fun i => decide (L ≤ i))).take c := by
  induction Q generalizing c with
  | nil => simp
  | cons a Q ih =>
    obtain ⟨top,order⟩:=List.pairwise_cons.mp desc; cases c with
    | zero => simp
    | succ c =>
      by_cases hi : L≤a
      · simp [hi,ih order]
      · have none (s : List Nat) (sub : ∀ i ∈ s,i ∈ Q) : s.filter (fun i => decide (L ≤ i))=[] := by
          apply List.filter_eq_nil_iff.mpr; intro i m; have t:=top i (sub i m); simp; omega
        simp [hi,none Q (fun _ m => m),none (Q.take c) (fun _ m => List.mem_of_mem_take m)]

private theorem reset {A : Type*} [DecidableEq A] (c : Nat) (w : Nat → A) (L n : Nat) :
    cache c w L n=(cache c w 0 n).filter (fun i => decide (L ≤ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inv:=before c w 0 n
    rw [cache,cache]; simp only [Nat.not_lt_zero,ite_false]
    have desc : (n::(cache c w 0 n).filter (fun i => w i != w n)).Pairwise (·>·) :=
      List.pairwise_cons.mpr ⟨fun i m => inv.1 i (List.mem_filter.mp m).1,inv.2.1.filter _⟩
    rw [trim _ desc]; split_ifs with lt
    · have empty :
          ((cache c w 0 n).filter (fun i => w i != w n)).filter (fun i => decide (L ≤ i))=[] := by
        apply List.filter_eq_nil_iff.mpr; intro i m; have low:=inv.1 i (List.mem_filter.mp m).1
        simp; omega
      simp [show ¬L≤n by omega,empty]
    · simp [show L≤n by omega,ih,List.filter_comm (fun i => decide (L ≤ i)) (fun i => w i != w n)]

/-- **Report the number of hits on a cold replay of the indicated half-open interval.**
Use a finite-capacity least-recently-used cache and count the resident prior
timestamps bearing the requested name at each visit from the left boundary
through the step before the right boundary. A resident name has one timestamp
only, so every hit contributes one. An empty or reversed interval reports zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
tape cells and head moves only. The named requests and the cold-interval reports are
defined here. -/
def hits {A : Type*} [DecidableEq A] (c : Nat) (w : Nat → A) (L : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => hits c w L j+((cache c w L j).toFinset.filter (fun i => w i=w j)).card

/-- **A mixed unit difference of four cold reports reads the precise prior time of a hit.**
At any natural capacity, compare two left boundaries L and L plus one and
two right boundaries j and j plus one. The difference of the two successive
hit increments is one exactly when the zero-start cache at j still has the
visit L and both visits have the same name. Otherwise it is zero. The table
therefore distinguishes a pointed hit from a miss, without seeing the label
and without calling every miss the first-ever appearance of its label. All
indices are natural and the comparison includes zero capacity.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape cells and head moves only. The named requests are defined here, and the
interval-to-timestamp inverse is proved here. -/
theorem point {A : Type*} [DecidableEq A] (c : Nat) (w : Nat → A) (L j : Nat) :
    hits c w L (j+1)+hits c w (L+1) j = hits c w L j+hits c w (L+1) (j+1)+
      (if L ∈ cache c w 0 j ∧ w L=w j then 1 else 0) := by
  classical
  let U:=(cache c w 0 j).toFinset.filter (fun i => w i=w j)
  let S:=fun l => U.filter (fun i => l ≤ i)
  have eq l : ((cache c w l j).toFinset.filter (fun i => w i=w j))=S l := by
    rw [reset c w l j]; ext i; simp [S,U,and_left_comm,and_comm]
  rw [hits,hits,eq,eq]
  by_cases m : L ∈ U
  · have new : S L=insert L (S (L+1)) := by ext i; simp [S]; grind
    have no : L ∉ S (L+1) := by simp [S]
    have hit : L ∈ cache c w 0 j ∧ w L=w j := by simpa [U] using m
    rw [new,card_insert_of_notMem no,ite_eq_left hit]; omega
  · have same : S L=S (L+1) := by ext i; simp [S]; grind
    have miss : ¬(L ∈ cache c w 0 j ∧ w L=w j) := by simpa [U] using m
    rw [same,ite_eq_right miss]; omega

/-- **A pointer removes one old timestamp; a miss removes none before truncation.**
Given the current finite recency list, insert the current time at the front,
omit the indicated previous occurrence if one was supplied, and keep the
first c entries. This timestamp operation is independent of block names.
A pointer outside the list is not a valid hit.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
tape cells and head moves only. The anonymous update is defined here. -/
def advance (c j : ℕ) (Q : List ℕ) (p : Option ℕ) := (j::Q.filter (fun i => some i != p)).take c

/-- **Price a pointer trace by counting the block names available at every miss.**
For a known alphabet of K names and a cache of capacity c, replay the finite
list of optional hit pointers from the given list of resident timestamps,
which are distinct, earlier than the starting time and bear distinct names. A valid hit has one
possible name, an invalid pointer has none, and a miss has K minus the number of current residents.
Multiply these counts through the prescribed suffix; an empty suffix has one realization. A miss
allows every currently nonresident name, including evicted names not since reloaded.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. The pointer-conditioned count is local. Defined here. -/
def ways (K c : ℕ) : ℕ → List ℕ → List (Option ℕ) → ℕ
  | _,_,[] => 1
  | j,Q,p::l => (match p with | none => K-Q.length | some i => if i ∈ Q then 1 else 0)*
      ways K c (j+1) (advance c j Q p) l

private def allowed {A : Type*} (Q : List ℕ) (g : ℕ → A) (p : Option ℕ) (a : A) :=
  (∀ i ∈ Q, g i=a ↔ some i=p) ∧ ∀ i,p=some i → i ∈ Q

/-- **Enumerate named request suffixes giving the prescribed anonymous pointers.**
The finite alphabet is named, the history assigns a name to each timestamp,
and the current cache is a finite list of resident times. On a miss choose a
name different from every resident. On a hit require its time to be resident
and use its name, with no other matching resident. Record the chosen name at
the current time and continue. An empty cache at time zero gives ordinary
cold-start request streams, not merely partitions up to renaming.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape cells and head moves only. The named requests and the pointer replay are defined here. -/
noncomputable def words {A : Type*} [Fintype A] [DecidableEq A] (c : ℕ) :
    ℕ → List ℕ → (ℕ → A) → List (Option ℕ) → Finset (List A)
  | _,_,_,[] => {[]}
  | j,Q,g,p::l => by
    classical
    exact ((univ : Finset A).filter (fun a => (∀ i ∈ Q,g i=a ↔ some i=p) ∧
      ∀ i,p=some i → i ∈ Q)).biUnion
      (fun a => (words c (j+1) (advance c j Q p) (Function.update g j a) l).image (a::·))

/-- **The product of miss choices counts actual named streams, with every timestamp hit forced.**
Use a finite alphabet, natural capacity and finite optional-pointer suffix.
At the starting time all resident times are earlier, the timestamps are
distinct and their assigned names are distinct. The enumeration has precisely
the computed cardinality, even for zero capacity or an impossible pointer.
In particular its positivity is equivalent to a compatible named suffix.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
tape cells and head moves only. The named requests are defined here, and the exact
anonymous-report fiber is proved here. -/
theorem census {A : Type*} [Fintype A] [DecidableEq A] (c j : ℕ) (Q : List ℕ) (g : ℕ → A)
    (early : ∀ i ∈ Q, i < j) (unique : Q.Nodup) (names : (Q.map g).Nodup) (P : List (Option ℕ)) :
    (words c j Q g P).card=ways (Fintype.card A) c j Q P := by
  classical
  induction P generalizing j Q g with
  | nil => simp [words,ways]
  | cons p l ih =>
    let C:=univ.filter (fun a => allowed Q g p a)
    have enum : words c j Q g (p::l)=C.biUnion (fun a =>
        (words c (j+1) (advance c j Q p) (Function.update g j a) l).image (a::·)) := by
      ext xs; rw [words,mem_biUnion,mem_biUnion]; constructor
      · rintro ⟨a,am,h⟩; exact ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp am).2⟩,h⟩
      · rintro ⟨a,am,h⟩; exact ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp am).2⟩,h⟩
    have count' (p : Option ℕ) : (univ.filter (fun a => allowed Q g p a)).card=
        (match p with | none => Fintype.card A-Q.length | some i => if i ∈ Q then 1 else 0) := by
      cases p with
      | none =>
        have eq : univ.filter (fun a => allowed Q g none a)=univ\(Q.map g).toFinset := by
          ext a; simp [allowed]
        rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,
          List.toFinset_card_of_nodup names,List.length_map]
      | some i =>
        by_cases m : i ∈ Q
        · have eq : univ.filter (fun a => allowed Q g (some i) a)={g i} := by
            ext a; rw [mem_filter,mem_singleton]; simp only [mem_univ,true_and]; constructor
            · rintro ⟨h,_⟩; exact ((h i m).mpr rfl).symm
            · rintro rfl; constructor
              · intro k km; simp only [Option.some.injEq]; constructor
                · exact (List.nodup_map_iff_inj_on unique).mp names k km i m
                · rintro rfl; rfl
              · intro k eq; exact Option.some.inj eq ▸ m
          simp [eq,m]
        · have eq : univ.filter (fun a => allowed Q g (some i) a)=∅ := by
            apply eq_empty_iff_forall_notMem.mpr; intro a am
            exact m ((mem_filter.mp am).2.2 i rfl)
          simp [eq,m]
    rw [enum,card_biUnion (by
      intro a am b bm ne; apply disjoint_left.mpr; intro z za zb
      obtain ⟨u,_,rfl⟩:=mem_image.mp za; obtain ⟨v,_,eq⟩:=mem_image.mp zb
      exact ne (List.cons.inj eq).1.symm)]
    have term a (am : a ∈ C) : ((words c (j+1) (advance c j Q p) (Function.update g j a) l).image
        (a::·)).card=ways (Fintype.card A) c (j+1) (advance c j Q p) l := by
      rw [card_image_of_injective _ (fun _ _ eq => (List.cons.inj eq).2)]; apply ih
      · intro k km; rcases List.mem_cons.mp (List.mem_of_mem_take km) with rfl|kq; · omega
        exact (early _ (List.mem_filter.mp kq).1).trans (by omega)
      · apply List.Pairwise.take; apply List.nodup_cons.mpr
        exact ⟨fun jm => (Nat.lt_irrefl j) (early j (List.mem_filter.mp jm).1),unique.filter _⟩
      · dsimp [advance]; rw [List.map_take]; apply List.Pairwise.take
        rw [List.map_cons,Function.update_self]; apply List.nodup_cons.mpr; constructor
        · intro m; obtain ⟨k,km,eq⟩:=List.mem_map.mp m; obtain ⟨kq,kp⟩:=List.mem_filter.mp km
          rw [Function.update_of_ne (early k kq).ne] at eq
          exact (bne_iff_ne.mp kp) (((mem_filter.mp am).2.1 k kq).mp eq)
        · apply (List.nodup_map_iff_inj_on (unique.filter _)).mpr; intro x xm y ym eq
          have xq:=(List.mem_filter.mp xm).1; have yq:=(List.mem_filter.mp ym).1
          rw [Function.update_of_ne (early x xq).ne,Function.update_of_ne (early y yq).ne] at eq
          exact (List.nodup_map_iff_inj_on unique).mp names x xq y yq eq
    rw [sum_congr rfl term,sum_const,nsmul_eq_mul]; dsimp only [C]; rw [count']; rfl

/-- **Check a proposed hit-pointer trace directly against cold-interval readings.**
For every request in the finite trace, compare the four cold-interval reports
at consecutive left and right boundaries. The extra unit must occur exactly
at the reported prior time, or at no left boundary for a miss. The stream is
read starting at a given time, after warming its full cache from time zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed visits. The corner checks for pointer traces are local. Defined here. -/
def corners {A : Type*} [DecidableEq A] (c : ℕ) (w : ℕ → A) : ℕ → List (Option ℕ) → Prop
  | _,[] => True
  | j,p::l => (∀ i,hits c w i (j+1)+hits c w (i+1) j=hits c w i j+hits c w (i+1) (j+1)+
      (if some i=p then 1 else 0)) ∧ corners c w (j+1) l

/-- **The counted replay words are exactly the streams with the specified cold-report differences.**
Use a finite named alphabet and nonnegative capacity, an arbitrary actual
stream, and a finite list of optional hit pointers. Start the replay at the
given time with precisely the resident times of the stream's zero-start
cache and their actual block names; unused entries of the name map do not
matter. The stream's next finite request word is in the enumeration exactly
when all the cold-interval difference tests agree. At time zero this is the
empty initial state. A hit pointer must name a currently resident timestamp,
not a previously evicted occurrence.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape cells and head moves only. The named requests are defined here, and the equivalence with
actual surveys is proved here. -/
theorem readback {A : Type*} [Fintype A] [DecidableEq A] (c j : ℕ) (w g : ℕ → A)
    (agree : ∀ i ∈ cache c w 0 j, g i = w i) (P : List (Option ℕ)) :
    ((List.range' j P.length).map w ∈ words c j (cache c w 0 j) g P) ↔ corners c w j P := by
  classical
  induction P generalizing j g with
  | nil => simp [words,corners]
  | cons p l ih =>
    let Q:=cache c w 0 j
    have first : allowed Q g p (w j) ↔ ∀ i, hits c w i (j+1)+hits c w (i+1) j=
        hits c w i j+hits c w (i+1) (j+1)+(if some i=p then 1 else 0) := by
      have eq i : (hits c w i (j+1)+hits c w (i+1) j=hits c w i j+hits c w (i+1) (j+1)+
          (if some i=p then 1 else 0)) ↔ (some i=p ↔ i ∈ Q ∧ w i=w j) := by
        rw [point c w i j]; by_cases s : some i=p <;> by_cases m : i ∈ Q ∧ w i=w j <;>
          simp [s,m,Q] at *
      simp_rw [eq]; constructor
      · rintro ⟨row,live⟩ i; constructor
        · intro s; have m:=live i s.symm; exact ⟨m,(agree _ m).symm.trans ((row _ m).mpr s)⟩
        · rintro ⟨m,v⟩; exact (row i m).mp ((agree i m).trans v)
      · intro h; refine ⟨?_,fun i s => ((h i).mp s.symm).1⟩
        intro i m; rw [agree i m,h i]; simp [m]
    have replay (h : allowed Q g p (w j)) : advance c j Q p=cache c w 0 (j+1) := by
      rw [cache]; simp only [Nat.not_lt_zero,ite_false]; dsimp [advance]; congr 2
      apply List.filter_congr; intro i m; have cond:=h.1 i m; rw [agree i m] at cond
      by_cases eq : some i=p
      · simp [eq,cond.mpr eq]
      · rw [bne_iff_ne.mpr eq,bne_iff_ne.mpr (fun h => eq (cond.mp h))]
    have state (h : allowed Q g p (w j)) i (m : i ∈ cache c w 0 (j+1)) :
        Function.update g j (w j) i=w i := by
      by_cases eq : i=j; · simp [eq]
      rw [←replay h] at m; obtain a|a:=List.mem_cons.mp (List.mem_of_mem_take m); · contradiction
      rw [Function.update_of_ne eq]; exact agree _ (List.mem_filter.mp a).1
    rw [words,corners]; simp only [List.length_cons,List.range'_succ,List.map_cons,mem_biUnion,
      mem_filter,mem_univ,true_and,mem_image,List.cons.injEq]
    constructor
    · rintro ⟨a,check,rest,rm,eq,word⟩; subst a; subst rest
      refine ⟨first.mp check,?_⟩; apply (ih (j+1) (Function.update g j (w j)) (state check)).mp
      simpa [←replay check] using rm
    · rintro ⟨f,rest⟩; have check:=first.mpr f; refine ⟨w j,check,_,?_,rfl,rfl⟩
      rw [replay check]; exact (ih (j+1) (Function.update g j (w j)) (state check)).mpr rest

/-- **A raw triangular table is fixed by its empty intervals and its finite corner readings.**
Fix a natural trace length n and any two natural-valued tables indexed by
left and right times. Both must vanish on empty and reversed intervals up to
n. They agree everywhere up to n exactly when all their signed mixed unit
differences agree on the triangle, from left boundary zero through the final
request. The equality is written without truncated subtraction. Thus matching
the inferred pointers leaves no unmeasured offset in a cold interval bill.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies sequential addresses. The finite readback boundary test is local. Proved here. -/
theorem grid (n : ℕ) (A B : ℕ → ℕ → ℕ)
    (emptyA : ∀ i j, j ≤ i → i ≤ n → A i j = 0)
    (emptyB : ∀ i j, j ≤ i → i ≤ n → B i j = 0) :
    (∀ i j, i ≤ n → j ≤ n → A i j=B i j) ↔ ∀ i j,i≤j → j<n →
      A i (j+1)+A (i+1) j+B i j+B (i+1) (j+1)=
      B i (j+1)+B (i+1) j+A i j+A (i+1) (j+1) := by
  constructor
  · intro same i j ij jn
    rw [same i (j+1) (by omega) (by omega),same (i+1) j (by omega) (by omega),
      same i j (by omega) (by omega),same (i+1) (j+1) (by omega) (by omega)]
  · intro corner i j im jm
    suffices all : ∀ j≤n,∀ i≤n,A i j=B i j from all j jm i im
    intro k km; induction k with
    | zero => intro i h; rw [emptyA i 0 (by omega) h, emptyB i 0 (by omega) h]
    | succ k ih =>
      have previous:=ih (by omega)
      have on d (bound : d≤k+1) : A (k+1-d) (k+1)=B (k+1-d) (k+1) := by
        induction d with
        | zero => simp [emptyA _ _ le_rfl km,emptyB _ _ le_rfl km]
        | succ d ih =>
          let t:=k+1-(d+1); have rel : t+1=k+1-d := by dsimp [t]; omega
          have eq:=corner t k (by dsimp [t]; omega) (by omega)
          have lower : A (t+1) (k+1)=B (t+1) (k+1) := rel ▸ ih (by omega)
          rw [previous t (by dsimp [t]; omega),previous (t+1) (by dsimp [t]; omega),lower] at eq
          change A t (k+1)=B t (k+1); omega
      intro u un; by_cases lo : u≤k+1
      · simpa [Nat.sub_sub_self lo] using on (k+1-u) (by omega)
      · rw [emptyA u _ (by omega) un,emptyB u _ (by omega) un]

end CacheAtlas
