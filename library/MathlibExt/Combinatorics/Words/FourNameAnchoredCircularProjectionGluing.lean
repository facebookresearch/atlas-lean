/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Unregistered rotations of gap words between repeated anchors -/

@[expose] public section
namespace AnchorGlue
open Finset Function

/-- **A gap projection retains the chosen names in each gap in their original linear order.**
The distinguished anchor occurrences are not ordinary names. A circular word is unrolled as
successive lists of ordinary letters, one after each anchor. Empty lists and repeated names
are allowed, and projection never deletes an anchor or merges its adjacent gaps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered subsequences. The anchor-preserving projection is local. Defined here. -/
def project {I : Type*} [DecidableEq I] (S : Finset I) (W : ℕ → List I) (i : ℕ) :=
  (W i).filter (fun x => decide (x ∈ S))

private def step {A : Type*} (x : ℕ → A) : ℕ → A := fun i => x (i + 1)
private theorem adv {A : Type*} (x : ℕ → A) (k i : ℕ) : (step^[k] x) i = x (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; change step^[k] x (i + 1) = _; rw [ih]; congr 1; omega

private theorem rotation {A : Type*} (x : ℕ → A) (n : ℕ) (pos : 0 < n)
    (lap : ∀ i, x (i + n) = x i) :
    ∃ p : ℕ, 0 < p ∧ ∀ a b, (∀ i, x (i + a) = x (i + b)) ↔ a ≡ b [MOD p] := by
  have cyc : IsPeriodicPt step n x := by funext i; rw [adv,lap]
  let p:=minimalPeriod step x; have pp : 0 < p := cyc.minimalPeriod_pos pos
  refine ⟨p,pp,?_⟩; intro a b
  have ea : step^[a % p] x = step^[a] x := iterate_mod_minimalPeriod_eq
  have eb : step^[b % p] x = step^[b] x := iterate_mod_minimalPeriod_eq
  have eq : step^[a] x = step^[b] x ↔ a % p = b % p := by
    rw [←ea,←eb]
    exact iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ pp) (Nat.mod_lt _ pp)
  constructor
  · intro obs; exact eq.mp (funext (fun i => by simp only [adv]; exact obs i))
  · intro phase i; simpa only [adv] using congrFun (eq.mpr phase) i

private theorem dist (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a.lcm b).gcd c = (a.gcd c).lcm (b.gcd c) := by
  have hab:=Nat.lcm_pos ha hb
  have ac:=Nat.gcd_pos_of_pos_left c ha; have bc:=Nat.gcd_pos_of_pos_left c hb
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left c hab).ne' (Nat.lcm_pos ac bc).ne'
  rw [Nat.factorization_gcd hab.ne' hc.ne',Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm ac.ne' bc.ne',Nat.factorization_gcd ha.ne' hc.ne',
    Nat.factorization_gcd hb.ne' hc.ne']
  ext q; change min (max (a.factorization q) (b.factorization q)) (c.factorization q) = _
  change _ = max (min (a.factorization q) (c.factorization q))
    (min (b.factorization q) (c.factorization q)); omega

private abbrev spec (x : ℕ) (p : ℕ × ℕ) := x ≡ p.2 [MOD p.1]
private abbrev compat (p q : ℕ × ℕ) := p.2 ≡ q.2 [MOD p.1.gcd q.1]
private theorem crt (l : List (ℕ × ℕ)) (pos : ∀ p ∈ l, 0 < p.1)
    (cl : ∀ p ∈ l, ∀ q ∈ l, compat p q) :
    ∃ s : ℕ × ℕ, 0 < s.1 ∧ (∀ p ∈ l, p.1 ∣ s.1 ∧ spec s.2 p) ∧
      ∀ q, 0 < q.1 → (∀ p ∈ l, compat p q) → compat s q := by
  induction l with
  | nil => exact ⟨(1,0),by decide,by simp,fun _ _ _ => by
      simpa only [compat,Nat.gcd_one_left] using Nat.modEq_one⟩
  | cons p l ih =>
    obtain ⟨s,sp,old,test⟩:=ih (fun q h => pos q (List.mem_cons_of_mem _ h))
      (fun q h r g => cl q (List.mem_cons_of_mem _ h) r (List.mem_cons_of_mem _ g))
    have pp:=pos p List.mem_cons_self
    have fit:=test p pp (fun q h => cl q (List.mem_cons_of_mem _ h) _ List.mem_cons_self)
    let x:=Nat.chineseRemainder' fit; refine ⟨(s.1.lcm p.1,x.val),Nat.lcm_pos sp pp,?_,?_⟩
    · intro r h; rcases List.mem_cons.mp h with rfl|t
      · exact ⟨Nat.dvd_lcm_right ..,x.property.2⟩
      · obtain ⟨dv,md⟩:=old _ t
        exact ⟨dv.trans (Nat.dvd_lcm_left ..),(x.property.1.of_dvd dv).trans md⟩
    · intro q qp all; change x.val ≡ q.2 [MOD (s.1.lcm p.1).gcd q.1]
      rw [dist _ _ _ sp pp qp,←Nat.modEq_and_modEq_iff_modEq_lcm]
      exact ⟨(x.property.1.of_dvd (Nat.gcd_dvd_left ..)).trans
        (test q qp (fun r h => all r (List.mem_cons_of_mem _ h))),
        (x.property.2.of_dvd (Nat.gcd_dvd_left ..)).trans (all p List.mem_cons_self)⟩

private theorem more {I : Type*} [DecidableEq I] (S T : Finset I) (st : S ⊆ T) (u v : List I)
    (eq : u.filter (fun x => decide (x ∈ T)) = v.filter (fun x => decide (x ∈ T))) :
    u.filter (fun x => decide (x ∈ S)) = v.filter (fun x => decide (x ∈ S)) := by
  have h:=congrArg (List.filter (fun x => decide (x ∈ S))) eq
  have forOne x : (decide (x ∈ S) && decide (x ∈ T)) = decide (x ∈ S) := by
    by_cases s : x ∈ S
    · simp [s,st s]
    · simp [s]
  simpa only [List.filter_filter,forOne] using h

private theorem linearWord {I : Type*} [DecidableEq I] (u v : List I)
    (read : ∀ a b : I, u.filter (fun x => decide (x ∈ ({a,b} : Finset I)))=
      v.filter (fun x => decide (x ∈ ({a,b} : Finset I)))) : u = v := by
  induction u generalizing v with
  | nil => cases v with
           | nil => rfl
           | cons b v => have h:=read b b; simp at h
  | cons a u ih => cases v with
    | nil => have h:=read a a; simp at h
    | cons b v =>
      have h:=read a b; simp only [List.filter_cons,mem_insert,mem_singleton] at h
      have eq : a = b := by simpa using congrArg List.head? h
      subst b; apply congrArg (a :: ·); apply ih; intro c d
      have z:=read c d
      by_cases yes : a ∈ ({c,d}:Finset I) <;> simpa only [List.filter_cons,yes,decide_true,
        decide_false,Bool.true_eq,Bool.false_eq_true,true_and,↓reduceIte,List.cons.injEq] using z

/-- **Four-name projections with separate rotations force a common full-word rotation.**
Two cyclic words have a common positive number of anchors and a finite alphabet of ordinary
names. The first sequence of finite gaps repeats after that many indices; the second
may even be supplied as an arbitrary stream. The stated period need not be least.
Each projection keeps all anchors.
Suppose that for every set of at most four ordinary names, the two projected sequences agree
after a rotation chosen separately for that set. Then one anchor rotation aligns every gap
as an entire ordered list. The converse holds with the same rotation in every observation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered strings. The common-rotation rigidity is local. Proved here. -/
theorem four {I : Type*} [Finite I] [DecidableEq I] (W V : ℕ → List I) (n : ℕ) (pos : 0 < n)
    (pw : ∀ i, W (i + n) = W i) :
    (∀ S : Finset I, S.card ≤ 4 → ∃ t : ℕ, ∀ i, project S W (i + t) = project S V i) ↔
      ∃ t : ℕ, ∀ i, W (i + t) = V i := by
  classical
  let _:=Fintype.ofFinite I
  constructor
  · intro localRead; let pair:=fun p : I × I => ({p.1,p.2} : Finset I)
    have narrow p : (pair p).card ≤ 2 := card_le_two
    have first p := localRead (pair p) (by have z:=narrow p; omega)
    choose off matchAt using first
    have per (p : I × I) := rotation (project (pair p) W) n pos (fun i => by simp [project,pw])
    choose m mp res using per
    let rule := fun p : I × I => (m p,off p)
    have equal p q : ∃ t, spec t (rule p) ∧ spec t (rule q) := by
      let T:=pair p ∪ pair q
      have size : T.card ≤ 4 := le_trans (card_union_le ..)
        (Nat.add_le_add (narrow _) (narrow _))
      obtain ⟨t,ok⟩:=localRead T size
      have transfer (v) (sub : pair v ⊆ T) : spec t (rule v) := by
        apply (res _ _ _).mp; intro i; rw [matchAt]; exact more _ _ sub _ _ (ok i)
      exact ⟨t,transfer p subset_union_left,transfer q subset_union_right⟩
    let l:=(univ : Finset (I × I)).toList.map rule
    have origin {q} (h : q ∈ l) : ∃ p, q = rule p := by simpa [l,eq_comm] using h
    obtain ⟨s,_,all,_⟩:=crt l (fun q h => by obtain ⟨p,rfl⟩:=origin h; exact mp p) (by
      intro p hp q hq; obtain ⟨a,rfl⟩:=origin hp; obtain ⟨b,rfl⟩:=origin hq
      obtain ⟨t,ta,tb⟩:=equal a b
      exact (ta.of_dvd (Nat.gcd_dvd_left ..)).symm.trans (tb.of_dvd (Nat.gcd_dvd_right ..)))
    refine ⟨s.2,fun i => linearWord _ _ ?_⟩; intro a b
    let p:=(a,b); have mem : rule p ∈ l := List.mem_map.mpr ⟨p,by simp,rfl⟩
    have m:= (all (rule p) mem).2
    exact ((res p _ _).mpr m i).trans (matchAt p i)
  · rintro ⟨t,h⟩ S _; exact ⟨t,fun i => by simp [project,h]⟩

/-- **Three ordinary names can fail to align two anchors on a four-name alphabet.**
Two anchors enclose four-letter gaps. The two words in the statement differ by the order of
one disjoint pair of names in each gap. Every projection to at most three ordinary names can
be aligned by exchanging the anchors or keeping them, yet neither rotation aligns both full
gaps. The anchor itself is not counted in the three-name limit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies subsequences. The incompatible two-anchor example is local. Proved here. -/
theorem sharp :
    let W := fun i : Fin 2 => if i = 0 then ([0,1,2,3] : List (Fin 4)) else [1,0,3,2]
    let V := fun i : Fin 2 => if i = 0 then ([0,1,3,2] : List (Fin 4)) else [1,0,2,3]
    (∀ S : Finset (Fin 4), S.card ≤ 3 → ∃ t : Fin 2, ∀ i,
      (W (i + t)).filter (fun x => decide (x ∈ S)) = (V i).filter (fun x => decide (x ∈ S))) ∧
      ¬∃ t : Fin 2, ∀ i, W (i + t) = V i := by decide

end AnchorGlue
