/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.List.Count
public import MathlibExt.Combinatorics.Words.ParallelPeakErasureDepth
import Mathlib.Tactic

/-! # Factoring the traffic and turn census of a closed half-tape tour -/

@[expose] public section
namespace TurnForest

/-- **A closed unit-step excursion is a sequence of matched outward and return moves.**
A trip moves out one cell, executes its inner tour, returns one cell, then
continues with its remaining trips. The empty tour uses no steps. Thus the
head never crosses left of its starting cell and returns there at the end.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unit head moves on a tape. The matched tour model is local. Defined here. -/
abbrev Tour := PeakRounds.Forest

/-- **List the consecutive outer trips by their nested tours.**
The empty tour has no trip; the finite list is ordered by departure time.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def row : Tour → List Tour
  | .nil => []
  | .pair x s => x::row s
/-- **Wrap each listed tour in one outward move and one return.**
The finite ordered list is concatenated at the starting address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def pack := List.foldr PeakRounds.Forest.pair PeakRounds.Forest.nil
private theorem rows (s : List Tour) : row (pack s)=s := by induction s <;> simp_all [row,pack]
private theorem complete (t : Tour) : pack (row t)=t := by induction t <;> simp_all [row,pack]

/-- **Collect the immediate subtrips of each ground departure.**
There is one list for every outermost trip, including an empty list at a peak.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def layers (t : Tour) := (row t).map row
/-- **Read the number of immediate subtrips of each outer excursion.**
This finite chronological row records zero precisely for an immediate reversal.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def sizes (t : Tour) := (layers t).map List.length
/-- **Strip all ground links and concatenate the higher trips.**
The resulting matched tour starts one level higher, with empty excursions removed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def upper (t : Tour) := pack (layers t).flatten
/-- **Split consecutive child excursions into ordered batches.**
Each natural batch size takes that many remaining excursions, or all that remain.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def pieces (l : List Tour) : List Nat → List (List Tour)
  | [] => []
  | k::ks => l.take k :: pieces (l.drop k) ks
/-- **Reinsert a level of parents into a higher tour.**
For each supplied batch size, wrap the corresponding higher trips into one parent.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def join (l : List Nat) (u : Tour) := pack ((pieces (row u) l).map pack)
private theorem chop (L : List (List Tour)) : pieces L.flatten (L.map List.length)=L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [pieces,ih]
private theorem unwind (t : Tour) : join (sizes t) (upper t)=t := by
  simp only [join,upper,sizes,rows,chop]
  simp [layers,List.map_map,Function.comp_def,complete]
private theorem cut (l : List Tour) (ks : List Nat) (h : ks.sum = l.length) :
    (pieces l ks).flatten=l ∧ (pieces l ks).map List.length=ks := by
  induction ks generalizing l with
  | nil => simp only [List.sum_nil] at h; have e : l=[] := List.length_eq_zero_iff.mp h.symm
           subst l; exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    simp only [List.sum_cons] at h; obtain ⟨tail,ss⟩:=ih (l.drop k) (by simp; omega)
    simp [pieces,tail,ss,show k≤l.length by omega]
private theorem back (l : List Nat) (u : Tour) (h : l.sum = (row u).length) :
    sizes (join l u)=l ∧ upper (join l u)=u := by
  obtain ⟨e,s⟩:=cut _ _ h
  simp [sizes,layers,join,upper,rows,List.map_map,Function.comp_def,e,s,complete]

/-- **A level profile records trips, continuing arrivals, and next-link upcrossings.**
At the lowest remaining link let n be its upcrossing count, p the number of
those arrivals that go on to at least one higher trip, and m the upcrossings
at the next link. Thus n minus p arrivals immediately reverse the head. Strip
this lowest layer before reading the next triple. An empty list of remaining
triples requires the empty residual tour; inconsistent adjacent counts do
not describe a tour.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
head motion. The simultaneous crossing and turn reports are local. Defined here. -/
def fits : List (Nat × Nat × Nat) → Tour → Prop
  | [],t => t=PeakRounds.Forest.nil
  | (n,p,m)::L,t => (row t).length=n ∧ ((sizes t).filter (· != 0)).length=p ∧
      (row (upper t)).length=m ∧ fits L (upper t)

/-- **Enumerate local batches at prescribed crossing and productivity counts.**
Use n chronological entries, p strictly positive entries and total next-link traffic m.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give unit
tape movements. This encoding is local. Defined here. -/
def weak : Nat → Nat → Nat → List (List Nat)
  | 0,p,m => if p=0 ∧ m=0 then [[]] else []
  | n+1,p,m => (List.range (m+1)).flatMap (fun j => if j=0 then (weak n p m).map (0::·)
      else if p=0 then [] else (weak n (p-1) (m-j)).map (j::·))

private theorem degrees n p m : (weak n p m).Nodup ∧ ∀ k,k ∈ weak n p m ↔
    k.length=n ∧ (k.filter (· != 0)).length=p ∧ k.sum=m := by
  induction n generalizing p m with
  | zero => by_cases a : p=0 <;> by_cases b : m=0 <;> simp [weak,a,b] <;> grind
  | succ n ih =>
    rw [weak]; constructor
    · apply List.nodup_flatMap.mpr; constructor
      · intro i im; split_ifs <;> first | exact List.nodup_nil |
          exact (ih _ _).1.map (fun _ _ h => (List.cons.inj h).2)
      · apply List.nodup_range.imp_of_mem
        intro i j im jm ne; apply List.disjoint_left.mpr; intro a h k
        dsimp [Function.onFun] at *; split_ifs at h k <;> simp_all [List.mem_map] <;> grind
    · intro k; cases k with
      | nil =>
        simp only [List.mem_flatMap,List.mem_range,Order.lt_add_one_iff,List.length_nil,
          Nat.right_eq_add,Nat.add_eq_zero_iff,one_ne_zero,and_false,List.filter_nil,List.sum_nil,
          false_and,iff_false,not_exists,not_and]; intro x _; split_ifs <;> simp
      | cons a l =>
        simp only [List.mem_flatMap,List.mem_range,List.length_cons,List.sum_cons,List.filter_cons]
        constructor
        · rintro ⟨j,jm,h⟩; split_ifs at h with z zero
          · subst j; obtain ⟨v,vm,e⟩:=List.mem_map.mp h; cases e; simp [((ih _ _).2 _).mp vm]
          · simp at h
          · obtain ⟨v,vm,e⟩:=List.mem_map.mp h; cases e; obtain ⟨len,pos,sum⟩:=((ih _ _).2 _).mp vm
            simp [z,len,pos]; omega
        · rintro ⟨len,pos,sum⟩; refine ⟨a,by omega,?_⟩; by_cases z : a=0
          · subst a; simp_all
          · have more : p≠0 := by simp [z] at pos; omega
            simp [z,more,ih]; simp [z] at pos; omega

/-- **The per-level factor chooses productive arrivals and allocates all their higher trips.**
Given natural crossing counts n and m on successive links, and p productive
arrivals at the first, choose their positions among the n arrivals. Assign a
positive consecutive batch to each selected position from the m next-link
trips. Zero productive arrivals permit only zero higher traffic. Counts that
cannot be realized give a zero factor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
nearest-neighbor tape moves. The local traffic factor is local. Defined here. -/
def factor (n p m : Nat) := n.choose p *
  (if p=0 then (if m=0 then 1 else 0) else if m=0 then 0 else (m-1).choose (p-1))

private theorem hockey (p m : Nat) : (∑ j ∈ Finset.range m, j.choose p)=m.choose (p+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ m p]; exact Nat.add_comm ..

private theorem ways n p m : (weak n p m).length=factor n p m := by
  induction n generalizing p m with
  | zero => cases p <;> cases m <;> simp [weak,factor]
  | succ n ih =>
    rw [weak,List.length_flatMap]
    rw [←List.sum_toFinset _ List.nodup_range]; simp only [List.toFinset_range]
    rw [Finset.sum_range_succ']; simp only [List.length_map,ite_true,ih]
    cases p with
    | zero => simp [factor]
    | succ p =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,List.length_map,ih]
      have reindex (f : Nat → Nat) :
          (∑ x ∈ Finset.range m, f (m-(x+1)))=∑ x ∈ Finset.range m,f x := by
        simpa [Nat.sub_sub,Nat.add_comm] using Finset.sum_range_reflect f m
      rw [reindex (factor n p)]; cases m with
      | zero => simp [factor]
      | succ m =>
        rw [Finset.sum_range_succ']; cases p with
        | zero => simp [factor,Nat.choose_succ_succ]
        | succ p =>
          simp only [factor,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
          rw [←Finset.mul_sum,hockey,Nat.choose_succ_succ]; simp only [ite_true,mul_zero,add_zero]
          rw [add_mul]

/-- **Enumerate actual closed excursions from the crossing counts and turn counts at every level.**
The finite list starts at the ground link and records its upcrossings, its
productive arrivals and its children's upcrossings. Every listed tour is a
recoverable sequence of nested moves. The ending level has no unreported
upward step. Either impossible local choices or mismatched consecutive rows
make the enumeration empty.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed unit travel. The levelwise constructor is local. Defined here. -/
def tours : List (Nat × Nat × Nat) → List Tour
  | [] => [.nil]
  | (n,p,m)::L => (tours L).flatMap (fun t => if (row t).length=m then
      (weak n p m).map (fun k => join k t) else [])

/-- **Multiply the local turn counts after checking that the recorded levels join.**
Each row gives the number arriving, the number continuing, and the higher
crossing traffic. The last row must leave no higher trips. The empty profile
has multiplicity one, and mismatched consecutive traffic counts give zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
local moves. The compatibility product is local. Defined here. -/
def multiplicity : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | (n,p,m)::L => if (L.head?.map Prod.fst).getD 0=m then factor n p m*multiplicity L else 0

/-- **All consistent levels multiply, even when there are both peaks and continuing arrivals.**
For any finite sequence of natural crossing and productive-arrival counts,
the enumeration is duplicate-free and contains precisely the fitting tours.
If neighboring crossing counts agree, and the final next-link count is zero,
its cardinality is the product of the level factors. A mismatch gives zero,
not an additional order freedom. The empty profile counts the idle tour once.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the tape model. The conditioned multiplicity formula is local. Proved here. -/
theorem census (L : List (Nat × Nat × Nat)) :
    (tours L).Nodup ∧ (∀ t,t ∈ tours L ↔ fits L t) ∧
      (tours L).length=multiplicity L := by
  classical
  induction L with
  | nil => simp [tours,fits,multiplicity]
  | cons e L ih =>
    obtain ⟨n,p,m⟩:=e; let next:=L.head?.map Prod.fst |>.getD 0
    have roots t (mem : t ∈ tours L) : (row t).length=next := by
      have h:=(ih.2.1 t).1 mem; cases L with
      | nil => subst t; rfl
      | cons a L => exact h.1
    have size (t : Tour) : (sizes t).length=(row t).length := by simp [sizes,layers]
    have total (t : Tour) : (sizes t).sum=(row (upper t)).length := by
      simp [sizes,layers,upper,rows,List.length_flatten]
    have injective (u : Tour) (hu : (row u).length=m) :
        Set.InjOn (fun k => join k u) {k | k ∈ weak n p m} := by
      intro a am b bm eq; have ha:=((degrees n p m).2 a).1 am; have hb:=((degrees n p m).2 b).1 bm
      have v:=congrArg sizes eq; rwa [(back a u (ha.2.2.trans hu.symm)).1,
        (back b u (hb.2.2.trans hu.symm)).1] at v
    let atLevel:=fun (u : Tour) => if (row u).length=m then
      (weak n p m).map (fun k => join k u) else []
    have decode t u (h : t ∈ atLevel u) : upper t=u ∧ fits ((n,p,m)::L) t = fits L u := by
      dsimp [atLevel] at h; split_ifs at h with hu
      · obtain ⟨k,km,rfl⟩:=List.mem_map.mp h
        obtain ⟨len,pos,mass⟩:=((degrees n p m).2 k).1 km
        obtain ⟨a,b⟩:=back k u (mass.trans hu.symm); refine ⟨b,?_⟩
        change (((row (join k u)).length=n) ∧ ((sizes (join k u)).filter (· != 0)).length=p ∧
          (row (upper (join k u))).length=m ∧ fits L (upper (join k u))) = fits L u
        rw [←size (join k u),a,b,len,pos,hu]; simp
      · simp at h
    constructor
    · change ((tours L).flatMap atLevel).Nodup
      apply List.nodup_flatMap.mpr; constructor
      · intro u _; dsimp [atLevel]; split_ifs with hu
        · exact List.Nodup.map_on (fun x hx y hy e => injective u hu hx hy e) (degrees n p m).1
        · exact List.nodup_nil
      · apply ih.1.imp_of_mem; intro u v _ _ ne; apply List.disjoint_left.mpr; intro t tu tv
        exact ne ((decode t u tu).1.symm.trans (decode t v tv).1)
    constructor
    · intro t; change t ∈ (tours L).flatMap atLevel ↔ _; rw [List.mem_flatMap]; constructor
      · rintro ⟨u,um,tu⟩; rw [(decode t u tu).2]; exact (ih.2.1 _).1 um
      · rintro ⟨len,pos,mass,f⟩; refine ⟨upper t,(ih.2.1 _).2 f,?_⟩
        dsimp [atLevel]; simp only [mass,ite_true]
        exact List.mem_map.mpr ⟨sizes t,((degrees ..).2 _).2
          ⟨(size _).trans len,pos,(total _).trans mass⟩,unwind _⟩
    · change ((tours L).flatMap atLevel).length=multiplicity ((n,p,m)::L)
      rw [List.length_flatMap]
      have count t (mem : t ∈ tours L) : (atLevel t).length=if next=m then factor n p m else 0 := by
        dsimp [atLevel]; rw [roots t mem]; split_ifs <;> simp [ways]
      rw [List.map_congr_left count]; change ((tours L).map (Function.const _ _)).sum=_
      rw [List.map_const,List.sum_replicate,ih.2.2]; dsimp only [multiplicity, next] at *
      split_ifs <;> simp [mul_comm]

end TurnForest
