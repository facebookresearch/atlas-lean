/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Orientation of adjacent letters after all binary recodings -/

@[expose] public section
namespace CutBigram
variable {I : Type*}

/-- **The directed adjacent-pair bag keeps every transition of a nonempty word.**
The start letter is named separately from a finite tail; loops and repeated
uses of an ordered pair count with full multiplicity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
positions in words. The oriented inventory is local. Defined here. -/
def arcs : I → List I → Multiset (I × I)
  | _,[] => 0 | x,y::l => {(x,y)}+arcs y l

private def stop : I → List I → I
  | x,[] => x | _,y::l => stop y l

private theorem lastStop (v : I) (l : List I) : (v::l).getLast (by simp)=stop v l := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih => exact ih b

private theorem join (x : I) (s l : List I) : arcs x (s++l)=arcs x s+arcs (stop x s) l ∧
    stop x (s++l)=stop (stop x s) l := by
  induction s generalizing x with
  | nil => simp [arcs,stop]
  | cons v s ih => simp only [List.cons_append,arcs,stop,(ih v).1,(ih v).2,add_assoc,and_self]

private theorem size (x : I) (s : List I) : (arcs x s).card=s.length := by
  induction s generalizing x with
  | nil => rfl
  | cons v s ih => simp [arcs,ih,add_comm]

private def margin [DecidableEq I] (x y : I) (D : Multiset (I × I)) :=
  ∀ v,(D.map Prod.fst).count v+(if v=y then 1 else 0)=
    (D.map Prod.snd).count v+(if v=x then 1 else 0)

private theorem degrees [DecidableEq I] (x : I) (s : List I) : margin x (stop x s) (arcs x s) := by
  induction s generalizing x with
  | nil => intro v; rfl
  | cons z s ih =>
    intro v; have old:=ih z v
    simp only [arcs,stop,Multiset.map_add,Multiset.count_add,Multiset.map_singleton,
      Multiset.count_singleton]
    calc _ = (if v=x then 1 else 0)+(((arcs z s).map Prod.fst).count v +
                (if v=stop z s then 1 else 0)) := by ac_rfl
         _ = _ := by rw [old]; ac_rfl

private theorem longest (D : Multiset (I × I)) (x : I) :
    ∃ s, arcs x s ≤ D ∧ ∀ t, arcs x t ≤ D → t.length ≤ s.length := by
  classical
  let A:=(Finset.range (D.card+1)).filter (fun n => ∃ t : List I,t.length=n ∧ arcs x t≤D)
  have m : 0 ∈ A := Finset.mem_filter.mpr ⟨by simp,[],rfl,by simp [arcs]⟩
  obtain ⟨k,km,top⟩:=Finset.exists_max_image A id ⟨0,m⟩
  obtain ⟨s,sk,good⟩:=(Finset.mem_filter.mp km).2; refine ⟨s,good,?_⟩; intro t h
  have l:=(size x t) ▸ Multiset.card_le_card h; rw [sk]; apply top
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t,rfl,h⟩

private theorem finishes [DecidableEq I] {x y : I} {s : List I} {R D : Multiset (I × I)}
    (eq : D = arcs x s + R) (deg : margin x y D)
    (top : ∀ t, arcs x t ≤ D → t.length ≤ s.length) :
    stop x s = y := by
  let v:=stop x s; have blocked (j : I) : (v,j) ∉ R := by
    intro jm; have q:=top (s++[j]) (by
      rw [(join x s [j]).1,eq]; simpa [arcs,v] using Multiset.singleton_le.mpr jm)
    simp at q
  have none : (R.map Prod.fst).count v=0 := by
    apply Multiset.count_eq_zero.mpr; intro m; obtain ⟨⟨a,b⟩,e,rfl⟩:=Multiset.mem_map.mp m
    exact blocked b e
  by_contra ne; have d:=deg v; have p:=degrees x s v
  rw [eq] at d; simp only [Multiset.map_add,Multiset.count_add,none,show v≠y from ne,ite_false] at d
  change _+(if v=v then 1 else 0)=_ at p; simp only [ite_true] at p; omega

private theorem loop [DecidableEq I] (R : Multiset (I × I)) (v j : I) (edge : (v, j) ∈ R)
    (bal : margin v v R) : ∃ t : List I,t≠[] ∧ arcs v t≤R ∧ stop v t=v := by
  obtain ⟨t,le,top⟩:=longest R v; obtain ⟨S,eq⟩:=le_iff_exists_add.mp le
  refine ⟨t,?_,le,finishes eq bal top⟩; intro same; subst t
  have h:=top [j] (by simpa [arcs] using Multiset.singleton_le.mpr edge); simp at h

private theorem insertLoop (x : I) (s : List I) (v : I) (m : v ∈ x::s) (u : List I)
    (endAt : stop v u = v) : ∃ t,
    t.length = s.length + u.length ∧ arcs x t = arcs x s + arcs v u := by
  induction s generalizing x with
  | nil => simp only [List.mem_singleton] at m; subst x; exact ⟨u,by simp,by simp [arcs]⟩
  | cons z s ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨u++z::s,by simp [add_comm],by rw [(join _ _ _).1,endAt,add_comm]⟩
    · obtain ⟨t,l,e⟩:=ih z mem; exact ⟨z::t,by simp [l]; omega,by simp [arcs,e]⟩

private theorem endpoints (x : I) (s : List I) (u v : I) (m : (u, v) ∈ arcs x s) :
    u ∈ x::s ∧ v ∈ x::s := by
  induction s generalizing x with
  | nil => simp [arcs] at m
  | cons z s ih => rcases Multiset.mem_add.mp m with e|e
                   · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Multiset.mem_singleton.mp e); simp
                   · have h:=ih z e; simp only [List.mem_cons] at h ⊢; tauto

private theorem realize [DecidableEq I] (D : Multiset (I × I)) (x y : I) (deg : margin x y D)
    (connected : ∀ A : Set I, x ∈ A → (∀ u v,(u,v) ∈ D → (u ∈ A ↔ v ∈ A)) →
      ∀ u v,(u,v) ∈ D → u ∈ A) : ∃ s, arcs x s=D ∧ stop x s=y := by
  classical
  obtain ⟨s,le,top⟩:=longest D x; obtain ⟨R,eq⟩:=le_iff_exists_add.mp le
  have endAt:=finishes eq deg top
  have equal v : (R.map Prod.fst).count v=(R.map Prod.snd).count v := by
    have a:=deg v; have b:=degrees x s v; rw [endAt] at b; rw [eq] at a
    simp only [Multiset.map_add,Multiset.count_add] at a; omega
  let A:Set I:={i | i ∈ x::s}
  have blocked u v (um : u ∈ A) (edge : (u,v) ∈ R) : False := by
    obtain ⟨t,ne,good,cl⟩:=loop R u v edge (fun i => by rw [equal i])
    obtain ⟨w,sz,e⟩:=insertLoop x s u um t cl
    have h:=top w (by rw [e,eq]; exact add_le_add_right good _)
    have positive : 0<t.length := List.length_pos_iff.mpr ne; omega
  have link u v (m : (u,v) ∈ D) : u ∈ A ↔ v ∈ A := by
    rw [eq,Multiset.mem_add] at m; rcases m with m|m
    · obtain ⟨h,k⟩:=endpoints x s u v m; exact iff_of_true h k
    · constructor
      · intro h; exact False.elim (blocked u v h m)
      · intro h
        have inc:=Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨(u,v),m,rfl⟩ : v ∈ R.map Prod.snd)
        rw [←equal v] at inc; obtain ⟨⟨a,b⟩,mem,e⟩:=Multiset.mem_map.mp (Multiset.count_pos.mp inc)
        change a=v at e; subst a; exact False.elim (blocked v b h mem)
  have empty : R=0 := by
    apply Multiset.eq_zero_of_forall_notMem; rintro ⟨u,v⟩ m
    have used : (u,v) ∈ D := eq ▸ Multiset.mem_add.mpr (Or.inr m)
    exact blocked u v (connected A (List.mem_cons_self ..) link u v used) m
  exact ⟨s,by simpa [empty] using eq.symm,endAt⟩

/-- **Every balanced reorientation of the observed adjacent occurrences is a genuine word.**
Start from any nonempty finite word on an alphabet with decidable equality.
Supply a rival finite directed bag with the same total multiplicity in both
directions for every unordered pair, loops included. It is realized by a word
with the same start and end exactly when its incoming and outgoing counts have
the prescribed endpoint imbalance. The reference word already certifies
connectivity of the common support.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies neighboring occurrences. The orientation inverse is local. Proved here. -/
theorem reorient [DecidableEq I] (x : I) (s : List I) (D : Multiset (I × I))
    (same : ∀ u v, D.count (u, v) + D.count (v, u) =
      (arcs x s).count (u, v) + (arcs x s).count (v, u)) :
    let y := (x::s).getLast (by simp)
    (∃ t, arcs x t=D ∧ (x::t).getLast (by simp)=y) ↔
      ∀ v,(D.map Prod.fst).count v+(if v=y then 1 else 0)=
        (D.map Prod.snd).count v+(if v=x then 1 else 0) := by
  intro y; constructor
  · rintro ⟨t,rfl,endAt⟩; rw [lastStop] at endAt; rw [←endAt]; exact degrees x t
  · intro deg
    have keep u v : (u,v) ∈ D ∨ (v,u) ∈ D ↔ (u,v) ∈ arcs x s ∨ (v,u) ∈ arcs x s := by
      simp only [←Multiset.count_pos]; have :=same u v; omega
    apply (realize D x y deg ?_).imp; · intro t h; simpa [lastStop] using h
    intro A xm link u v m
    have follows a b (e : (a,b) ∈ arcs x s) : a ∈ A ↔ b ∈ A := by
      rcases (keep a b).2 (Or.inl e) with k|k
      · exact link _ _ k
      · exact (link _ _ k).symm
    have visited (a : I) (t : List I) (init : a ∈ A) (sub : arcs a t≤arcs x s) :
        ∀ k ∈ a::t,k ∈ A := by
      induction t generalizing a with
      | nil => simpa using init
      | cons b t ih =>
        have edge : (a,b) ∈ arcs a (b::t) := Multiset.mem_add.mpr (Or.inl (by simp))
        have step:= (follows a b (Multiset.mem_of_le sub edge)).mp init
        intro k km; rcases List.mem_cons.mp km with rfl|km; · exact init
        exact ih b step (le_trans (le_add_self ..) sub) k km
    have reach:=visited x s xm le_rfl u
    rcases (keep u v).1 (Or.inl m) with k|k
    · exact reach (endpoints _ _ _ _ k).1
    · exact reach (endpoints _ _ _ _ k).2

/-- **A binary recoloring reveals only the number of adjacent color changes.**
Give all occurrences of a letter the same bit. Each mixed-color adjacent
pair registers once regardless of direction; loops never register.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
neighboring letters. The recoloring readout is local. Defined here. -/
def changes (c : I → Bool) (D : Multiset (I × I)) : Nat :=
  (D.map (fun e => if c e.1=c e.2 then (0:Nat) else 1)).sum

private theorem more (c : I → Bool) (p : I × I) (s : Multiset (I × I)) :
    changes c (p ::ₘ s)=(if c p.1=c p.2 then 0 else 1)+changes c s := by simp [changes]

private theorem flip [DecidableEq I] (D : Multiset (I × I)) (u v : I) :
    (D.map Prod.swap).count (u,v)=D.count (v,u) := by
  induction D using Multiset.induction with
  | empty => simp
  | cons p D ih => rcases p with ⟨a,b⟩; simp [Multiset.count_cons,ih,Prod.mk.injEq,and_comm]

private theorem margflip [DecidableEq I] (D : Multiset (I × I)) (u : I) :
    ((D.map Prod.swap).map Prod.fst).count u=(D.map Prod.snd).count u ∧
    ((D.map Prod.swap).map Prod.snd).count u=(D.map Prod.fst).count u := by
  simp [Multiset.map_map]

private theorem invariant [DecidableEq I] {D C : Multiset (I × I)}
    (same : ∀ u v, D.count (u, v) + D.count (v, u) = C.count (u, v) + C.count (v, u)) :
    D+D.map Prod.swap=C+C.map Prod.swap := by
  ext ⟨u,v⟩; simp only [Multiset.count_add,flip,same]

private theorem recolor (c : I → Bool) (D : Multiset (I × I)) :
    changes c (D+D.map Prod.swap)=2*changes c D := by
  have eq : changes c (D.map Prod.swap)=changes c D := by
    induction D using Multiset.induction with
    | empty => simp [changes]
    | cons p s ih =>
      rcases p with ⟨u,v⟩; rw [Multiset.map_cons,more,more,ih]; simp [eq_comm]
  change _=_ at eq; dsimp only [changes] at eq ⊢
  rw [Multiset.map_add,Multiset.sum_add,eq]; omega

private theorem separate [DecidableEq I] (D : Multiset (I × I)) (a b : I) (ne : a ≠ b) :
    changes (fun i => decide (i=a)) D + changes (fun i => decide (i=b)) D =
      changes (fun i => decide (i=a ∨ i=b)) D + 2*(D.count (a,b)+D.count (b,a)) := by
  induction D using Multiset.induction with
  | empty => simp [changes]
  | cons p s ih =>
    rcases p with ⟨u,v⟩
    have atom : (if decide (u=a)=decide (v=a) then 0 else 1)+
        (if decide (u=b)=decide (v=b) then 0 else 1) =
        (if decide (u=a ∨ u=b)=decide (v=a ∨ v=b) then 0 else 1)+
        2*((if (a,b)=(u,v) then 1 else 0)+(if (b,a)=(u,v) then 1 else 0)) := by
      by_cases ua : u=a <;> by_cases ub : u=b <;> by_cases va : v=a <;> by_cases vb : v=b <;>
        simp_all [Prod.mk.injEq,eq_comm]
    simp only [more,Multiset.count_cons]; omega

private theorem diagonal [DecidableEq I] (D : Multiset (I × I)) (a : I) :
    (D.map Prod.fst).count a+(D.map Prod.snd).count a =
      changes (fun i => decide (i=a)) D + 2*D.count (a,a) := by
  induction D using Multiset.induction with
  | empty => simp [changes]
  | cons p s ih =>
    rcases p with ⟨u,v⟩
    have atom : (if a=u then 1 else 0)+(if a=v then 1 else 0)=
        (if decide (u=a)=decide (v=a) then 0 else 1)+2*(if (a,a)=(u,v) then 1 else 0) := by
      by_cases au : a=u <;> by_cases av : a=v <;> simp_all [Prod.mk.injEq,eq_comm]
    simp only [Multiset.map_cons,Multiset.count_cons,more]; omega

private theorem incoming [DecidableEq I] (x : I) (s : List I) (v : I) :
    ((arcs x s).map Prod.snd).count v=s.count v := by
  induction s generalizing x with
  | nil => simp [arcs]
  | cons u s ih =>
    rw [arcs,Multiset.map_add,Multiset.count_add,Multiset.map_singleton,Multiset.count_singleton,
      ih u,List.count_cons]; by_cases q : v=u
    · subst u; simp [add_comm]
    · simp [q,Ne.symm q]


/-- **Singleton and two-letter recolorings expose exactly the undirected bigram inventory.**
Compare two nonempty words with the same actual first and last letters, and
the same inventory of each letter. The alphabet may be infinite. It suffices
to count the color changes when a single named letter, or a pair of distinct
named letters, is colored against all the others. Those readings agree exactly
when opposite directed counts have the same sum on each pair, loops included.
Then every binary recoloring agrees.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word positions. The reduction to short recoloring tests is local. Proved here. -/
theorem cuts [DecidableEq I] (x : I) (s t : List I)
    (last : (x::s).getLast (by simp) = (x::t).getLast (by simp))
    (inventory : ∀ v, (x::s).count v = (x::t).count v) :
    let D:=arcs x s
    let C:=arcs x t
    let agree:=fun c => changes c D=changes c C
    (((∀ i,agree (fun z => decide (z=i))) ∧ ∀ i j,i ≠ j → agree (fun z => decide (z=i ∨ z=j))) ↔
      ∀ i j,D.count (i,j)+D.count (j,i)=C.count (i,j)+C.count (j,i)) ∧
      ((∀ c,agree c) ↔ ∀ i j,D.count (i,j)+D.count (j,i)=C.count (i,j)+C.count (j,i)) := by
  intro D C agree; rw [lastStop,lastStop] at last
  have test (single : ∀ i,agree (fun z => decide (z=i)))
      (two : ∀ i j,i ≠ j → agree (fun z => decide (z=i ∨ z=j))) i j :
      D.count (i,j)+D.count (j,i)=C.count (i,j)+C.count (j,i) := by
    by_cases eq : i=j
    · subst j; have a:=degrees x s i; have b:=degrees x t i; rw [last] at a
      change (D.map Prod.fst).count i+_= (D.map Prod.snd).count i+_ at a
      change (C.map Prod.fst).count i+_= (C.map Prod.snd).count i+_ at b
      have k:=inventory i; simp only [List.count_cons] at k
      have incD : (D.map Prod.snd).count i=s.count i := incoming ..
      have incC : (C.map Prod.snd).count i=t.count i := incoming ..
      have read:=single i; dsimp only [agree] at read
      have d:=diagonal D i; have c:=diagonal C i; omega
    · have u:=single i; have v:=single j; have p:=two i j eq; dsimp only [agree] at u v p
      have d:=separate D i j eq; have c:=separate C i j eq; omega
  have all (h : ∀ i j,D.count (i,j)+D.count (j,i)=C.count (i,j)+C.count (j,i)) c : agree c := by
    have h':=congrArg (changes c) (invariant h); rw [recolor,recolor] at h'
    dsimp only [agree]; omega
  exact ⟨⟨fun h => test h.1 h.2,fun h => ⟨fun _ => all h _,fun _ _ _ => all h _⟩⟩,
    ⟨fun h => test (fun _ => h _) (fun _ _ _ => h _),all⟩⟩

private theorem bagBalance [DecidableEq I] {D C : Multiset (I × I)} {x y : I}
    (a : margin x y D) (b : margin x y C)
    (sym : ∀ i j, D.count (i, j) + D.count (j, i) = C.count (i, j) + C.count (j, i)) (v : I) :
    (D.map Prod.fst).count v=(C.map Prod.fst).count v := by
  have sum:=congrArg (fun s : Multiset (I × I) => (s.map Prod.fst).count v) (invariant sym)
  simp only [Multiset.map_add,Multiset.count_add,(margflip D v).1,(margflip C v).1] at sum
  have u:=a v; have w:=b v; omega

private theorem firstVisit [DecidableEq I] (a b v : I) (t : List I) (e : stop v t = a) :
    ∃ l : List I, stop v l=a ∧ arcs v l ≤ arcs v t ∧ (arcs v l).count (a,b)=0 := by
  induction t generalizing v with
  | nil => exact ⟨[],e,le_rfl,rfl⟩
  | cons i t ih =>
    by_cases same : v=a
    · exact ⟨[],same,by simp [arcs],rfl⟩
    · obtain ⟨l,last,le,no⟩:=ih i e
      refine ⟨i::l,last,add_le_add_right le _,?_⟩
      simp [arcs,Ne.symm same,no]

private theorem step [DecidableEq I] {D C : Multiset (I × I)} {x y a b : I}
    (d : margin x y D) (c : margin x y C)
    (sym : ∀ i j, D.count (i, j) + D.count (j, i) = C.count (i, j) + C.count (j, i))
    (lt : D.count (a, b) < C.count (a, b)) :
    ∃ N : Multiset (I × I), margin x y N ∧ (∀ i j,N.count (i,j)+N.count (j,i)=
      D.count (i,j)+D.count (j,i)) ∧ N.count (a,b)=D.count (a,b)+1 ∧
      ∀ i j,D.count (i,j)=C.count (i,j) → N.count (i,j)=D.count (i,j) := by
  classical
  let R:=C-D
  have plus (i j : I) : R.count (i,j)=C.count (i,j)-D.count (i,j) := Multiset.count_sub ..
  have transfer : R.map Prod.swap+(D-R.map Prod.swap)=D := by
    rw [add_comm]; apply Multiset.sub_add_cancel; apply Multiset.le_iff_count.mpr
    rintro ⟨i,j⟩; rw [flip,plus]; have :=sym i j; omega
  have total : C+R.map Prod.swap=D+R := by
    ext ⟨i,j⟩; simp only [Multiset.count_add,flip,plus]; have :=sym i j; omega
  have balanced v : (R.map Prod.fst).count v=(R.map Prod.snd).count v := by
    have m:=congrArg (fun s : Multiset (I × I) => (s.map Prod.fst).count v) total
    simp only [Multiset.map_add,Multiset.count_add,(margflip R v).1] at m
    have :=bagBalance d c sym v; omega
  have pos : (a,b) ∈ R := Multiset.count_pos.mp (by rw [plus]; omega)
  obtain ⟨K,e⟩:=le_iff_exists_add.mp (Multiset.singleton_le.mpr pos)
  have bal : margin b a K := by
    intro v; have h:=balanced v; rw [e] at h
    simp only [Multiset.map_add,Multiset.count_add,Multiset.map_singleton,
      Multiset.count_singleton] at h
    omega
  obtain ⟨t,le,top⟩:=longest K b; obtain ⟨rr,ke⟩:=le_iff_exists_add.mp le
  obtain ⟨u,endAt,small,no⟩:=firstVisit a b b t (finishes ke bal top)
  let cycle:=arcs a (b::u)
  have sc : cycle≤R := by rw [e]; exact add_le_add_right (small.trans le) _
  have one : cycle.count (a,b)=1 := by simp [cycle,arcs,no]
  have none : cycle.count (b,a)=0 := by
    have h:=Multiset.le_iff_count.mp sc (b,a); rw [plus] at h; have :=sym a b; omega
  have cyc v : (cycle.map Prod.fst).count v=(cycle.map Prod.snd).count v := by
    have h:=degrees a (b::u) v; change _+(if v=stop b u then 1 else 0)=_ at h; rw [endAt] at h
    dsimp only [cycle]; omega
  have rem : cycle.map Prod.swap≤D := by
    exact (Multiset.map_le_map (f:=Prod.swap) sc).trans (transfer ▸ Multiset.le_add_right ..)
  obtain ⟨L,ld⟩:=le_iff_exists_add.mp rem
  let N:=cycle+L; refine ⟨N,?_,?_,?_,?_⟩
  · intro v; have h:=d v; rw [ld] at h; dsimp only [N]
    simp only [Multiset.map_add,Multiset.count_add,(margflip cycle v).1,(margflip cycle v).2] at h ⊢
    have :=cyc v; omega
  · intro i j; rw [ld]; simp [N,flip,add_comm,add_left_comm,add_assoc]
  · rw [ld]; simp [N,flip,none,one,add_comm]
  · intro i j fixed; have s:=sym i j; have h:=Multiset.le_iff_count.mp sc (i,j)
    have k:=Multiset.le_iff_count.mp sc (j,i); rw [plus] at h k
    have z : cycle.count (i,j)=0 := by omega
    have zz : cycle.count (j,i)=0 := by omega
    rw [ld]; simp [N,flip,z,zz]

/-- **An oriented bigram count has no missing interior values under protected directions.**
Take two nonempty finite words with identical ends, the same letter inventory
and the same binary recoloring observations. Equivalently, fix the start and
end and take their common undirected bigram multiplicities. For a named
ordered pair, any integer between its counts in the two words is realized by
an actual third word with those observations and endpoints. Simultaneously
preserve every directed count on which the given two words agree. Equal
letters, loops, a one-letter alphabet and zero occurrences are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
word adjacency. The protected count interpolation is local. Proved here. -/
theorem interpolate [DecidableEq I] (x : I) (s t : List I) (a b : I)
    (ends : (x::s).getLast (by simp) = (x::t).getLast (by simp))
    (agree : ∀ i j, (arcs x s).count (i, j) + (arcs x s).count (j, i) =
      (arcs x t).count (i, j) + (arcs x t).count (j, i)) (k : Nat)
    (lo : (arcs x s).count (a, b) ≤ k) (hi : k ≤ (arcs x t).count (a, b)) :
    ∃ u : List I, (x::u).getLast (by simp) = (x::s).getLast (by simp) ∧
      (arcs x u).count (a, b) = k ∧
      (∀ i j, (arcs x u).count (i, j) + (arcs x u).count (j, i) =
        (arcs x s).count (i, j) + (arcs x s).count (j, i)) ∧
      ∀ i j, (arcs x s).count (i, j) = (arcs x t).count (i, j) →
        (arcs x u).count (i, j) = (arcs x s).count (i, j) := by
  let y:=stop x s; have et : stop x t=y := by simpa [lastStop] using ends.symm
  let C:=arcs x t; have c : margin x y C := et ▸ degrees x t
  have climb (j : Nat) (D : Multiset (I × I)) (d : margin x y D)
      (sym : ∀ i r, D.count (i,r)+D.count (r,i)=C.count (i,r)+C.count (r,i))
      (bound : D.count (a,b)+j≤C.count (a,b)) : ∃ N : Multiset (I × I), margin x y N ∧
      (∀ i r,N.count (i,r)+N.count (r,i)=D.count (i,r)+D.count (r,i)) ∧
      N.count (a,b)=D.count (a,b)+j ∧
      ∀ i r,D.count (i,r)=C.count (i,r) → N.count (i,r)=D.count (i,r) := by
    induction j generalizing D with
    | zero => exact ⟨D,d,fun _ _ => rfl,rfl,fun _ _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨M,dm,ss,next,fix⟩:=step d c sym (show D.count (a,b)<C.count (a,b) by omega)
      obtain ⟨N,dn,mm,finish,same⟩:=ih M dm (fun i r => (ss i r).trans (sym i r)) (by omega)
      refine ⟨N,dn,fun i r => (mm i r).trans (ss i r),by omega,?_⟩
      intro i r eq; have z:=fix i r eq; exact (same i r (z.trans eq)).trans z
  obtain ⟨N,nd,pairs,num,fix⟩:=climb (k-(arcs x s).count (a,b)) (arcs x s)
    (degrees x s) agree (by dsimp [C]; omega)
  obtain ⟨u,eq,last⟩:=(reorient x s N pairs).2 (by intro v; rw [lastStop]; exact nd v)
  exact ⟨u,last,eq ▸ (by omega : N.count (a,b)=k),eq ▸ pairs,eq ▸ fix⟩

end CutBigram
