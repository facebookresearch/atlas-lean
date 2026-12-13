/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # A single exceptional ticket set for several observed parse frontiers -/

@[expose] public section
namespace FrontierLoss
open Finset

/-- **A cumulative frontier register records which tickets have already stopped.**
At each named node and in each family, record a subset of the $N$ tickets
numbered from zero. Its size is the supplied cumulative count. Along every
parent-to-child link the stopped set can only grow. On a parse, terminal
counts of $N$ make every ticket stop somewhere on every root-to-leaf path;
the first stopped nodes give its frontier. At the root the cumulative count
is its own stop count, and at a child the increase is its stop count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parses. The cumulative ticket register is local. Defined here. -/
def register {H X : Type*} (N : ℕ) (down : X → X → Prop) (m : H → X → ℕ)
    (A : H → X → Finset ℕ) := (∀ h x,A h x ⊆ range N ∧ (A h x).card=m h x) ∧
      ∀ h x y,down x y → A h x ⊆ A h y

/-- **One ticket set witnesses every requested refinement in every branch.**
There are $N$ tickets. Some comparisons are required at the named nodes:
if a fine family is already stopped there, the specified coarse family must
already be stopped there as well. A fit at $K$ realizes all supplied counts
and has a common set of exactly $K$ tickets satisfying every comparison.
The remaining tickets still have valid frontiers, but need not refine.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tree frontiers as stops on parse paths. The common-ticket fit is local. Defined here. -/
def fit {H X : Type*} (N K : ℕ) (down : X → X → Prop) (m : H → X → ℕ)
    (want : H → H → X → Prop) := ∃ A G,register N down m A ∧ G ⊆ range N ∧ G.card=K ∧
      ∀ h k x,want h k x → A h x ∩ G ⊆ A k x

private def band (k g b : ℕ) := range g ∪ Ico k (k+b)

private theorem bandCount (k g b : ℕ) (low : g ≤ k) : (band k g b).card=g+b := by
  have dis : Disjoint (range g) (Ico k (k+b)) := disjoint_left.mpr (by
    intro i ig it; have h:=mem_range.mp ig; have t:=(mem_Ico.mp it).1; omega)
  simp [band,card_union_of_disjoint dis]

private theorem bandSub {k g b G B : ℕ} (gg : g ≤ G) (bb : b ≤ B) : band k g b ⊆ band k G B := by
  intro i h; simp only [band,mem_union,mem_range,mem_Ico] at h ⊢; omega

private theorem labels {H X : Type*} (N K : ℕ) (le : K ≤ N) (down : X → X → Prop)
    (m : H → X → ℕ) (mono : ∀ h x y, down x y → m h x ≤ m h y) (want : H → H → X → Prop) :
    fit N K down m want ↔ ∃ g : H → X → ℕ,
      (∀ h x,m h x-(N-K) ≤ g h x ∧ g h x ≤ min K (m h x)) ∧
      (∀ h x y,down x y → g h x ≤ g h y ∧ g h y ≤ g h x+(m h y-m h x)) ∧
      (∀ h k x,want h k x → g h x ≤ g k x) := by
  classical
  constructor
  · rintro ⟨A,G,reg,gu,sz,comp⟩; let g:=fun h x => (A h x∩G).card
    have rem h x : (A h x\G).card+g h x=m h x := (card_sdiff_add_card_inter ..).trans (reg.1 h x).2
    refine ⟨g,?_,?_,?_⟩
    · intro h x; have sub:=sdiff_subset_sdiff (reg.1 h x).1 (show G ⊆ G from Subset.rfl)
      have r:=card_le_card sub; rw [card_sdiff_of_subset gu,card_range,sz] at r
      have a:=card_le_card (inter_subset_left (s₂:=G) (s₁:=A h x)); rw [(reg.1 h x).2] at a
      have b:=card_le_card (inter_subset_right (s₂:=G) (s₁:=A h x)); rw [sz] at b
      have t:=rem h x; exact ⟨by omega,le_min b a⟩
    · intro h x y xy; have sub:=reg.2 h x y xy
      have a:=card_le_card (sdiff_subset_sdiff sub (show G ⊆ G from Subset.rfl))
      have l:=rem h x; have r:=rem h y; have k:=mono h x y xy
      exact ⟨card_le_card (inter_subset_inter_right sub),by omega⟩
    · intro h k x w; apply card_le_card; intro i m'
      exact mem_inter.mpr ⟨comp h k x w m',(mem_inter.mp m').2⟩
  · rintro ⟨g,lims,tree,edges⟩; let A:=fun h x => band K (g h x) (m h x-g h x)
    have sub : range K ⊆ range N := fun _ m => mem_range.mpr ((mem_range.mp m).trans_le le)
    refine ⟨A,range K,⟨?_,?_⟩,sub,card_range K,?_⟩
    · intro h x; obtain ⟨lo,hi⟩:=lims h x; refine ⟨?_,?_⟩
      · intro i im; dsimp [A,band] at im; simp only [mem_union,mem_range,mem_Ico] at im
        apply mem_range.mpr; omega
      · exact (bandCount _ _ _ (hi.trans (min_le_left ..))).trans (by omega)
    · intro h x y xy; obtain ⟨a,b⟩:=tree h x y xy; have l:=lims h x; have r:=lims h y
      have z:=mono h x y xy; exact bandSub a (by omega)
    · intro h k x want' i im; have e:=edges h k x want'; dsimp [A,band] at *
      simp only [mem_union,mem_inter,mem_range,mem_Ico] at im ⊢; omega

/-- **A ticket-capacity path adds nonnegative tolls across finitely many allowed steps.**
The endpoints are sites and each permitted directed step has a natural toll.
A zero-step path returns to the same site at cost zero. The total charge is
the sum over the successive steps; repeated sites are permitted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies paths in a parse. The augmented ticket-capacity paths are local. Defined here. -/
inductive Route {V : Type*} (step : V → V → ℕ → Prop) : V → V → ℕ → Prop where
  | stay (v) : Route step v v 0
  | add {a b c p q} : Route step a b p → step b c q → Route step a c (p+q)

private theorem potentials {V : Type*} (step : V → V → ℕ → Prop) (lo hi : V → ℕ) :
    (∃ f : V → ℕ,(∀ x,lo x ≤ f x ∧ f x ≤ hi x) ∧ ∀ x y k,step x y k → f y ≤ f x+k) ↔
    ∀ x y k,Route step x y k → lo y ≤ hi x+k := by
  classical
  constructor
  · rintro ⟨f,lim,edge⟩ x y k path
    have grow : f y ≤ f x+k := by
      induction path with
      | stay => omega
      | add _ st ih => have h:=edge _ _ _ st; omega
    have l:=lim y; have h:=lim x; omega
  · intro ok
    let possible:=fun (y : V) t => ∃ x k,Route step x y k ∧ hi x+k=t
    have wit y : ∃ t,possible y t := ⟨hi y,y,0,.stay y,by omega⟩
    let f:=fun x => Nat.find (wit x)
    have spec x : possible x (f x) := Nat.find_spec (wit x)
    refine ⟨f,fun x => ?_,?_⟩
    · obtain ⟨v,k,route,eq⟩:=spec x
      exact ⟨eq ▸ ok v x k route,Nat.find_min' (wit x) ⟨x,0,.stay x,by omega⟩⟩
    · intro x y c st; obtain ⟨v,k,route,eq⟩:=spec x
      exact Nat.find_min' (wit y) ⟨v,k+c,.add route st,by omega⟩

/-- **The obstructing paths may alternate parse edges and zero-cost interfamily comparisons.**
Sites pair a family with a node. Downward within one family the toll is
the increase in its prescribed cumulative stop count; the opposite step
costs zero. A required fine-to-coarse refinement at a node supplies a zero
toll from the coarse site to the fine one. These are the only allowed steps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse edges. The comparison graph of stop budgets is local. Defined here. -/
inductive Step {H X : Type*} (down : X → X → Prop) (m : H → X → ℕ) (want : H → H → X → Prop) :
    H × X → H × X → ℕ → Prop where
  | child (h x y) : down x y → Step down m want (h,x) (h,y) (m h y-m h x)
  | parent (h x y) : down x y → Step down m want (h,y) (h,x) 0
  | compare (h k x) : want h k x → Step down m want (k,x) (h,x) 0

/-- **Capacity paths give the exact common loss budget for all prescribed refinement tests.**
There are $N$ tickets; retain $K ≤ N$ on which no test fails. The prescribed
cumulative counts are natural and never decrease down a parse edge. On a
parse, terminal counts of $N$ give complete frontiers. Tests can vary from node to
node and may link the families in chains. A joint fit exists exactly when,
for every capacity path, the ending count minus the allowed $N-K$ losses
(floored at zero) does not exceed the starting count capped by $K$ plus
the path toll. This tests every possible loss budget without having to add
independent failure charges across branches or pairs of families. The same
retained tickets pass everywhere in an attaining fit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse trees. The cross-family obstruction and realization are local. Proved
here. -/
theorem obstruction {H X : Type*} (N K : ℕ) (kk : K ≤ N) (down : X → X → Prop) (m : H → X → ℕ)
    (mono : ∀ h x y, down x y → m h x ≤ m h y) (want : H → H → X → Prop) :
    fit N K down m want ↔ ∀ a b k,Route (Step down m want) a b k →
      m b.1 b.2-(N-K) ≤ min K (m a.1 a.2)+k := by
  rw [labels N K kk down m mono want,←potentials (Step down m want)
    (fun v => m v.1 v.2-(N-K)) (fun v => min K (m v.1 v.2))]
  constructor
  · rintro ⟨g,lim,tr,cm⟩; refine ⟨fun v => g v.1 v.2,fun v => lim ..,?_⟩
    intro x y c st; cases st with
    | child h x y e => exact (tr h x y e).2
    | parent h x y e => simpa using (tr h x y e).1
    | compare h k x e => simpa using cm h k x e
  · rintro ⟨g,lim,ed⟩; exact ⟨fun h x => g (h,x),fun h x => lim (h,x),
      fun h x y e => ⟨by simpa using ed _ _ _ (.parent h x y e),ed _ _ _ (.child h x y e)⟩,
      fun h k x e => by simpa using ed _ _ _ (.compare h k x e)⟩

/-- **The largest transported count deficit is the attained minimum number of sacrificed tickets.**
The cumulative inventories are nondecreasing along every parent-to-child
edge and at most the common population $N$. With all prescribed interfamily
comparisons imposed, form the nonnegative end count minus the start count
and toll of each capacity path, using zero for a negative difference.
Include zero even if there are no sites. There is a largest such deficit.
A population with exactly $D$ tickets excused, for $0≤D≤N$, exists if and
only if $D$ is at least that largest deficit. If the minimum is positive,
one path witnesses it. Other branches and family pairs require no extra
excused tickets. Terminal counts of $N$ give complete parse frontiers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse paths. The sharp simultaneous loss and its witness are local. Proved here. -/
theorem minimum {H X : Type*} (N : ℕ) (down : X → X → Prop) (m : H → X → ℕ)
    (mono : ∀ h x y, down x y → m h x ≤ m h y) (cap : ∀ h x, m h x ≤ N) (want : H → H → X → Prop) :
    ∃ d ≤ N,(d=0 ∨ ∃ a b k,Route (Step down m want) a b k ∧ d=m b.1 b.2-(m a.1 a.2+k)) ∧
      ∀ D ≤ N,(fit N (N-D) down m want ↔ d≤D) := by
  classical
  let seen:=fun d => d=0 ∨ ∃ a b k,Route (Step down m want) a b k ∧ d=m b.1 b.2-(m a.1 a.2+k)
  let S:=(range (N+1)).filter seen
  have z : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩
  let d:=S.max' ⟨0,z⟩; have dm : d ∈ S := max'_mem ..
  obtain ⟨low,why⟩:=mem_filter.mp dm; have ub:=mem_range.mp low
  refine ⟨d,by omega,why,fun D DL => ?_⟩
  rw [obstruction N (N-D) (by omega) down m mono want]
  constructor
  · intro all; rcases why with eq|⟨a,b,k,path,eq⟩; · omega
    have w:=all a b k path; omega
  · intro ok a b k path
    let diff:=m b.1 b.2-(m a.1 a.2+k); have cp:=cap b.1 b.2
    have mem : diff ∈ S := mem_filter.mpr ⟨mem_range.mpr (by dsimp [diff]; omega),
      Or.inr ⟨a,b,k,path,rfl⟩⟩
    have mx : diff≤d := le_max' _ _ mem; dsimp [diff] at mx; omega

end FrontierLoss
