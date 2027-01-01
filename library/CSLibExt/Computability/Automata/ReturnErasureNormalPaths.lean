/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Relation
public import CSLibExt.Computability.Machines.GuessedTapeCellConsistency
import Mathlib.Tactic

/-! # Normal outcomes of erasing closed segments in a state trace -/

@[expose] public section
namespace ReturnErase
open Relation Finset

/-- **A trace follows its recorded directed edges without changing their sources.**
An edge whose recorded source is not the current state makes the trace invalid.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, transitions along a word, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
state runs. Defined here. -/
abbrev follow {Q : Type*} [DecidableEq Q] (p : Q) (w : List (Q × Q)) := CellAudit.check w p

/-- **One erasure removes a nonempty return segment at its actual entry state.**
The remaining edges keep their original order and endpoints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, transitions along a word, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
transitions. Defined here. -/
def One {Q : Type*} [DecidableEq Q] (p : Q) (x y : List (Q × Q)) :=
  ∃ a b c z,x=a++b++c ∧ y=a++c ∧ b≠[] ∧ follow p a=some z ∧ follow z b=some z

private theorem cat {Q : Type*} [DecidableEq Q] (p : Q) (a b : List (Q × Q)) :
    follow p (a++b)=(follow p a).bind (fun q => follow q b) := by
  unfold follow
  induction a generalizing p with
  | nil => rfl
  | cons e a ih => cases e; simp [CellAudit.check,ih]; split_ifs <;> rfl
private theorem consHit {Q : Type*} [DecidableEq Q] {p q : Q} {e : Q × Q} {v} :
    follow p (e::v)=some q ↔ e.1=p ∧ follow e.2 v=some q := by
  cases e; simp [follow, CellAudit.check, eq_comm]
private theorem lastMem {Q : Type*} [DecidableEq Q] {p q : Q} {v} (h : follow p v = some q) :
    q ∈ p::v.map Prod.snd := by
  induction v generalizing p with
  | nil => simpa [follow,CellAudit.check] using h.symm
  | cons e v ih => have m := ih (consHit.mp h).2; simpa using List.mem_cons_of_mem p m
private theorem firstEdge {Q : Type*} {e : Q × Q} {v w} (sub : (e::v).Sublist w) :
    ∃ a b,w=a++e::b ∧ v.Sublist b := by
  induction w with
  | nil => simp at sub
  | cons f w ih =>
    rcases List.sublist_cons_iff.mp sub with h|⟨r,eq,h⟩
    · obtain ⟨a,b,rfl,m⟩ := ih h; exact ⟨f::a,b,rfl,m⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq; exact ⟨[],w,rfl,h⟩

/-- **Exactly the simple paths reading an original edge subsequence are normal outcomes.**
Keep the original initial and final states. Erasing closed segments in any order can
produce every path with those endpoints whose directed edges form a subsequence of
the trace, and no others. Such a path permits no further erasure exactly when its
vertices are distinct. The finite enumeration below compares outcomes as actual edge
words, not as choices of indices. Every two partial histories can be joined again
exactly when there is only one normal outcome.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, transitions along a word, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the state-trace setting. Proved here. -/
theorem outcomes {Q : Type*} [DecidableEq Q] (p q : Q) (w : List (Q × Q))
    (valid : follow p w = some q) :
    let R := ReflTransGen (One p) w
    let N := w.sublists.toFinset.filter (fun v => follow p v=some q ∧ (p::v.map Prod.snd).Nodup)
    (∀ v,R v ↔ v.Sublist w ∧ follow p v=some q) ∧
    (∀ v,v ∈ N ↔ R v ∧ ¬∃ u,One p v u) ∧ N.Nonempty ∧
    (N.card=1 ↔ ∀ x y,R x → R y → ∃ z,ReflTransGen (One p) x z ∧ ReflTransGen (One p) y z) := by
  classical
  intro R N
  have step {p : Q} {x y} (e : One p x y) : y.Sublist x ∧ follow p y=follow p x := by
    obtain ⟨a,b,c,z,rfl,rfl,_,u,v⟩ := e; constructor
    · exact (List.sublist_append_left ..).append_right c
    · simp [cat,u,v]
  have reach {p q : Q} {w v} (h : follow p w=some q) (s : v.Sublist w) (g : follow p v=some q) :
      ReflTransGen (One p) w v := by
    induction v generalizing p w with
    | nil => have eq : p=q := Option.some.inj g; subst q
             by_cases emp : w=[]; · rw [emp]
             exact .single ⟨[],w,[],p,by simp,rfl,emp,rfl,h⟩
    | cons e v ih =>
      obtain ⟨a,b,rfl,ss⟩ := firstEdge s; obtain ⟨ep,tail⟩ := consHit.mp g
      rw [cat,Option.bind_eq_some_iff] at h; obtain ⟨z,pre,ft⟩ := h
      obtain ⟨ez,rem⟩ := consHit.mp ft; have eq : z=p := ez.symm.trans ep; subst z
      have rm : ReflTransGen (One p) (a++e::b) (e::b) := by
        by_cases empty : a=[]; · subst a; exact .refl
        exact .single ⟨[],a,e::b,p,rfl,rfl,empty,rfl,by simpa [ep] using pre⟩
      have grow {s t : List (Q × Q)} (m : ReflTransGen (One e.2) s t) :
          ReflTransGen (One p) (e::s) (e::t) := by
        induction m with
        | refl => rfl
        | tail _ edge prev => obtain ⟨a,b,c,z,rfl,rfl,ne,l,r⟩ := edge
                              exact prev.tail ⟨e::a,b,c,z,rfl,rfl,ne,by simp [follow,CellAudit.check,ep,l],r⟩
      exact rm.trans (grow (ih rem ss tail))
  have criterion (v) : R v ↔ v.Sublist w ∧ follow p v=some q := by
    constructor
    · intro g; induction g with | refl => exact ⟨.refl _,valid⟩ | tail _ e ih =>
        exact ⟨(step e).1.trans ih.1,(step e).2.trans ih.2⟩
    · rintro ⟨s,g⟩; exact reach valid s g
  have irr {p q : Q} (v) (ok : follow p v=some q) : (p::v.map Prod.snd).Nodup ↔ ¬∃ u,One p v u := by
    constructor
    · rintro nd ⟨_,a,b,c,z,rfl,rfl,ne,pre,cyc⟩
      have zm := lastMem pre
      have bj : z ∈ b.map Prod.snd := by
        cases b with | nil => contradiction | cons f b => exact lastMem (consHit.mp cyc).2
      have both : ((p::a.map Prod.snd)++b.map Prod.snd++c.map Prod.snd).Nodup := by simpa using nd
      exact (List.nodup_append.mp (List.nodup_append.mp both).1).2.2 _ zm _ bj rfl
    · intro no; induction v generalizing p with
      | nil => simp
      | cons e v ih =>
        obtain ⟨ep,tail⟩ := consHit.mp ok; apply List.nodup_cons.mpr; constructor
        · intro m
          obtain ⟨f,fm,fe⟩ := List.mem_map.mp (show p ∈ (e::v).map Prod.snd by simpa using m)
          obtain ⟨u,t,split⟩ := List.mem_iff_append.mp fm
          have walk : follow p ((e::v))=some q := consHit.mpr ⟨ep,tail⟩
          rw [split,cat,Option.bind_eq_some_iff] at walk; obtain ⟨z,hz,rest⟩ := walk
          have edge := (consHit.mp rest).1
          apply no; exact ⟨t,[],u++[f],t,p,by simp [split],rfl,by simp,rfl,
            by simp [cat,hz,follow,CellAudit.check,edge,fe]⟩
        · apply ih tail; rintro ⟨u,a,b,c,z,ea,rfl,ne,h,g⟩
          exact no ⟨_,e::a,b,c,z,by simp [ea],rfl,ne,by simp [follow,CellAudit.check,ep,h],g⟩
  have spec (v) : v ∈ N ↔ R v ∧ ¬∃ u,One p v u := by
    rw [criterion]; simp only [N,mem_filter,List.mem_toFinset,List.mem_sublists]; constructor
    · rintro ⟨s,h,d⟩; exact ⟨⟨s,h⟩,(irr v h).1 d⟩
    · rintro ⟨⟨s,h⟩,d⟩; exact ⟨s,h,(irr v h).2 d⟩
  have reduce (x) : ∃ y,ReflTransGen (One p) x y ∧ ¬∃ u,One p y u := by
    induction h : x.length using Nat.strong_induction_on generalizing x with | ind n ih =>
      by_cases m : ∃ v,One p x v
      · obtain ⟨v,e⟩ := m; have lt : v.length<n := by
          obtain ⟨a,b,c,_,rfl,rfl,ne,_,_⟩ := e; simp at h ⊢
          have := List.length_pos_iff.mpr ne; omega
        obtain ⟨y,path,normal⟩ := ih _ lt v rfl; exact ⟨y,(ReflTransGen.single e).trans path,normal⟩
      · exact ⟨x,.refl,m⟩
  obtain ⟨y,g,e⟩ := reduce w; have ym := (spec _).2 ⟨g,e⟩
  refine ⟨criterion,spec,⟨y,ym⟩,?_⟩; constructor
  · intro one u v ru rv; obtain ⟨z,hz⟩ := card_eq_one.mp one
    obtain ⟨a,ua,na⟩ := reduce u; obtain ⟨b,vb,nb⟩ := reduce v
    have am := (spec _).2 ⟨ru.trans ua,na⟩; have bm := (spec _).2 ⟨rv.trans vb,nb⟩
    rw [hz,mem_singleton] at am bm; exact ⟨z,am ▸ ua,bm ▸ vb⟩
  · intro meet; apply card_eq_one.mpr; refine ⟨y,?_⟩; ext u; rw [mem_singleton]; constructor
    · intro um; obtain ⟨ru,no⟩ := (spec _).1 um; obtain ⟨z,uz,yz⟩ := meet u y ru g
      have nz {v z} (m : ¬∃ b,One p v b) (h : ReflTransGen (One p) v z) : v=z := by
        rcases h.cases_head with eq|⟨b,h,_⟩; · exact eq
        exact (m ⟨b,h⟩).elim
      exact (nz no uz).trans (nz e yz).symm
    · rintro rfl; exact ym

end ReturnErase
