/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # An idempotent letter commuting with a permutation clock -/

@[expose] public section
namespace ClockRetraction
open Finset Function

/-- **A phase assignment gives a destination at every clock state.**
Each input has an orbit name and a nonnegative offset from its chosen origin.
For an assignment of one destination to each origin, the destination at an
input of offset k is the assigned state advanced by k ticks. The clock and
its origins need not be ordered relative to any names on other orbits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The phase-table register is local. Defined here. -/
def table {I C : Type*} (s : I → I) (c : I → C) (offset : I → ℕ) (a : C → I) (i : I) :=
  (s^[offset i]) (a (c i))

/-- **One phase per source orbit determines every commuting idempotent letter.**
Use a permutation clock on named states. Each orbit has a named origin of
offset zero, a return length and a name unchanged under the clock. Every
state is reached from its origin at its listed offset, the clock increments
offsets modulo the return length, and the origin returns after that length.
An input has a specified finite destination menu. A letter commutes with
the clock, is idempotent and obeys every menu exactly when it has a unique
phase assignment with the following properties: each assigned phase returns
after the corresponding source length, every used target origin is assigned
to itself, and every advanced destination is in its input menu. Empty menus
are allowed. The return lengths need not be common across source orbits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter actions. The constrained phase criterion is local. Proved here. -/
theorem codec {I C : Type*} (s : Equiv.Perm I) (c : I → C) (r : C → I) (k : I → ℕ) (n : C → ℕ)
    (key : ∀ j, c (r j) = j) (zero : ∀ j, k (r j) = 0) (stay : ∀ i, c (s i) = c i)
    (step : ∀ i, k (s i) = (k i + 1) % n (c i)) (position : ∀ i, (s^[k i]) (r (c i)) = i)
    (closed : ∀ j, IsPeriodicPt s (n j) (r j)) (M : I → Finset I) (f : I → I) :
    (Function.Commute f (s : I → I) ∧ (∀ i,f (f i)=f i) ∧ ∀ i,f i ∈ M i) ↔
      ∃! a : C → I,f=table s c k a ∧ (∀ j,IsPeriodicPt s (n j) (a j)) ∧
        (∀ j,a (c (a j))=r (c (a j))) ∧ ∀ i,table s c k a i ∈ M i := by
  have root (a : C → I) j : table s c k a (r j)=a j := by simp [table,key,zero]
  constructor
  · rintro ⟨comm,idem,menu⟩; let a:=f ∘ r
    have fit : f=table s c k a := by
      funext i; change f i=(s^[k i]) (f (r (c i)))
      rw [←comm.iterate_right (k i) _,position]
    refine ⟨a,⟨fit,?_,?_,fun i => (fit ▸ menu) i⟩,?_⟩
    · intro j; change (s^[n j]) (f (r j))=f (r j)
      rw [←comm.iterate_right (n j) _]; exact congrArg f (closed j)
    · intro j; let x:=a j; change f (r (c x))=r (c x)
      apply s.injective.iterate (k x); rw [←comm.iterate_right (k x) _,position]
      exact idem (r j)
    · intro b hb; funext j; exact (root b j).symm.trans (congrFun hb.1.symm (r j))
  · rintro ⟨a,⟨rfl,period,fixed,menu⟩,_⟩
    have comm : Function.Commute (table s c k a) (s : I → I) := by
      intro i; change (s^[k (s i)]) (a (c (s i)))=s ((s^[k i]) (a (c i)))
      rw [step,stay,(period _).iterate_mod_apply,iterate_succ_apply']
    refine ⟨comm,?_,menu⟩; intro i; let x:=a (c i)
    have fx : table s c k a x=x := by change (s^[k x]) (a (c x))=x; rw [fixed (c i),position]
    change table s c k a ((s^[k i]) x)=(s^[k i]) x; rw [comm.iterate_right,fx]

/-- **Per-state loads of a commuting letter are constant on every output orbit.**
On a finite roster let the clock be a permutation and let the proposed
letter commute with it. Any two output states related by a nonnegative
number of clock ticks have the same number of named preimages. No
idempotence, injectivity of the proposed letter or positivity of the loads
is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state maps. This load register is used for the constrained letters. Proved here. -/
theorem uniform {I : Type*} [Fintype I] [DecidableEq I] (s : Equiv.Perm I) (f : I → I)
    (comm : Function.Commute f (s : I → I)) (t : ℕ) (i : I) :
    (univ.filter (fun x => f x=i)).card=(univ.filter (fun x => f x=(s^[t]) i)).card := by
  classical
  let h:=((s : I → I)^[t]); have bij : Bijective h := s.bijective.iterate t
  apply card_bij (fun x _ => h x)
  · intro x xm; exact mem_filter.mpr ⟨mem_univ _,(comm.iterate_right t x).trans
      (congrArg h (mem_filter.mp xm).2)⟩
  · intro x _ y _ eq; exact bij.1 eq
  · intro y ym; obtain ⟨x,rfl⟩:=bij.2 y; refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    apply bij.1; exact (comm.iterate_right t x).symm.trans (mem_filter.mp ym).2

/-- **Orbit capacities are exactly the constraints on a commuting letter's preimage loads.**
Use finite state and orbit sets. Each name has an origin with that name and
each state is reached from its own named origin at a specified clock time.
The clock is a permutation, the letter commutes with it, and a given
assignment sends every state on one source orbit to the same target orbit.
Prescribe one natural load per target state, common within its named orbit.
All named loads hold exactly when each target population times its requested
per-state load equals the sum of the populations of the source orbits
assigned there. Empty preimages and unused target orbits are permitted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies transition tables. The orbit load constraints are local. Proved here. -/
theorem loads {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (s : Equiv.Perm I) (c : I → C) (r : C → I) (k : I → ℕ) (key : ∀ j, c (r j) = j)
    (position : ∀ i, (s^[k i]) (r (c i)) = i) (f : I → I) (comm : Function.Commute f (s : I → I))
    (g : C → C) (maps : ∀ i, c (f i) = g (c i)) (want : C → ℕ) :
    let size:=fun j => (univ.filter (fun x => c x=j)).card
    (∀ i,(univ.filter (fun x => f x=i)).card=want (c i)) ↔
      ∀ j,(∑ a ∈ univ.filter (fun a => g a=j),size a)=size j*want j := by
  classical
  intro size; let fiber:=fun i => (univ.filter (fun x => f x=i)).card
  have same i : fiber (r (c i))=fiber i := by
    simpa [fiber,position] using uniform s f comm (k i) (r (c i))
  have count j : (∑ a ∈ univ.filter (fun a => g a=j),size a)=size j*fiber (r j) := by
    let R:=univ.filter (fun x => c x=j); let A:=univ.filter (fun a => g a=j)
    have e1:=sum_card_fiberwise_eq_card_filter (univ : Finset I) A c
    have e2:=sum_card_fiberwise_eq_card_filter (univ : Finset I) R f
    have eq : univ.filter (fun i => c i ∈ A)=univ.filter (fun i => f i ∈ R) := by
      ext i; simp [R,A,maps]
    rw [←eq,←e1] at e2
    have const (i : I) (im : i ∈ R) : fiber i=fiber (r j) := by
      have t:=same i; rw [(mem_filter.mp im).2] at t; exact t.symm
    have e : (∑ i ∈ R,fiber i)=R.card*fiber (r j) := sum_const_nat const
    exact e2.symm.trans e
  constructor
  · intro h j; rw [count]; have v:=h (r j); rw [key] at v; rw [show fiber (r j)=want j from v]
  · intro h i; rw [←show fiber i=(univ.filter (fun x => f x=i)).card by rfl,←same i]
    have e:=h (c i); rw [count] at e
    have pos : 0<size (c i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact Nat.eq_of_mul_eq_mul_left pos e

/-- **The exact number of reset letters is a sum of independent phase products.**
Use a finite permutation clock with finitely many named orbits. Each origin
has its own name and offset zero; its listed period returns it to itself.
The clock preserves names, increments offsets modulo that period, and each
state lies at its given offset from its named origin. Each input has a finite
destination menu. The requested natural load is per output state and common
within each orbit. For each assignment of target orbits, its contribution
is zero unless it is idempotent and the total assigned source population at
each target equals that target's size times its requested load. Otherwise
its contribution is the product of the counts of eligible origin images.
An image must belong to the assigned target, return after the source period,
obey every advanced input menu and equal its own origin on a fixed orbit.
The sum counts distinct named letters, including when a menu is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite letter tables. The load and phase census is local. Proved here. -/
theorem census {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (s : Equiv.Perm I) (c : I → C) (r : C → I) (k : I → ℕ) (n : C → ℕ)
    (key : ∀ j, c (r j) = j) (zero : ∀ j, k (r j) = 0) (stay : ∀ i, c (s i) = c i)
    (step : ∀ i, k (s i) = (k i + 1) % n (c i)) (position : ∀ i, (s^[k i]) (r (c i)) = i)
    (closed : ∀ j, IsPeriodicPt s (n j) (r j)) (M : I → Finset I) (want : C → ℕ) :
    open scoped Classical in
    let size:=fun j => (univ.filter (fun x => c x=j)).card
    let good:=fun (g : C → C) => (∀ j,g (g j)=g j) ∧
      ∀ j,(∑ a ∈ univ.filter (fun a => g a=j),size a)=size j*want j
    let phase:=fun (g : C → C) j => univ.filter (fun x => c x=g j ∧ IsPeriodicPt s (n j) x ∧
      (g j=j → x=r j) ∧ ∀ i,c i=j → (s^[k i]) x ∈ M i)
    (univ.filter (fun f : I → I => (Function.Commute f (s : I → I) ∧ (∀ i,f (f i)=f i) ∧
      ∀ i,f i ∈ M i) ∧ ∀ i,(univ.filter (fun x => f x=i)).card=want (c i))).card=
      ∑ g : C → C,if good g then ∏ j,(phase g j).card else 0 := by
  classical
  intro size good phase; let tag:=fun (f : I → I) j => c (f (r j))
  let A:=univ.filter (fun f : I → I => (Function.Commute f (s : I → I) ∧ (∀ i,f (f i)=f i) ∧
      ∀ i,f i ∈ M i) ∧ ∀ i,(univ.filter (fun x => f x=i)).card=want (c i))
  change A.card=_
  have root (a : C → I) j : table s c k a (r j)=a j := by simp [table,key,zero]
  have inj : Injective (table s c k) := by
    intro a b eq; funext j; rw [←root a j,←root b j,eq]
  have st t i : c ((s^[t]) i)=c i := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply',stay,ih]
  have part g : A.filter (fun f => tag f=g)=
      if good g then (Fintype.piFinset (phase g)).image (table s c k) else ∅ := by
    ext f; rw [mem_filter]; constructor
    · rintro ⟨m,tg⟩; obtain ⟨law,load⟩:=(mem_filter.mp m).2
      obtain ⟨a,⟨fit,per,fixed,allow⟩,_⟩:=
        (codec s c r k n key zero stay step position closed M f).mp law
      have own j : c (a j)=g j := by simpa [tag,fit,root] using congrFun tg j
      have maps i : c (f i)=g (c i) := by rw [fit,table,st,own]
      have idem j : g (g j)=g j := by have h:=fixed j; rw [own] at h; rw [←own,h,key]
      have valid : good g := ⟨idem,(loads s c r k key position f law.1 g maps want).mp load⟩
      rw [ite_eq_left valid,mem_image]; refine ⟨a,Fintype.mem_piFinset.mpr ?_,fit.symm⟩
      intro j; apply mem_filter.mpr; refine ⟨mem_univ _,own j,per j,?_,?_⟩
      · intro eq; simpa only [own,eq] using fixed j
      · intro i eq; simpa only [table,eq] using allow i
    · split_ifs with valid; swap; · simp
      rintro im; obtain ⟨a,am,rfl⟩:=mem_image.mp im
      have how j := (mem_filter.mp (Fintype.mem_piFinset.mp am j)).2
      have own j : c (a j)=g j := (how j).1
      have maps i : c (table s c k a i)=g (c i) := by rw [table,st,own]
      have law := (codec s c r k n key zero stay step position closed M (table s c k a)).mpr (by
        refine ⟨a,⟨rfl,fun j => (how j).2.1,?_,fun i => (how (c i)).2.2.2 i rfl⟩,?_⟩
        · intro j; rw [own]; exact (how (g j)).2.2.1 (valid.1 j)
        · intro b h; exact (inj h.1).symm)
      have quota:=(loads s c r k key position _ law.1 g maps want).mpr valid.2
      refine ⟨mem_filter.mpr ⟨mem_univ _,law,quota⟩,?_⟩
      funext j; exact (congrArg c (root a j)).trans (own j)
  have total:=sum_card_fiberwise_eq_card_filter A (univ : Finset (C → C)) tag
  simp only [mem_univ,filter_true_of_mem (fun _ _ => True.intro)] at total
  rw [←total]; apply sum_congr rfl; intro g _; rw [part]
  split_ifs <;> simp [card_image_of_injective _ inj,Fintype.card_piFinset]

end ClockRetraction
