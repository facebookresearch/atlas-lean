/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! # Covering timed tape requests by speed-one trajectories -/

@[expose] public section
namespace HeadCover
open Finset

/-- **A head track can move at most one cell per clock tick, including waiting in place.**
Clocks and addresses are integers; only finitely many request clocks will be prescribed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, timed positions of a tape head, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
timed tape positions. The optional wait is local. The equivalence is proved here. -/
private theorem track_iff (f : Int → Int) :
    LipschitzWith 1 f ↔ ∀ s t, |f s - f t| ≤ |s - t| := by
  simp only [lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul, Int.dist_eq]
  constructor <;> intro h s t <;> exact_mod_cast h s t

/-- **A head cover assigns every timed point to a track visiting it at the indicated clock.**
There is no restriction on initial positions or on different heads sharing a cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, timed positions of a tape head, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The fleet requirement is local. Defined here. -/
def Serves {I : Type*} (time addr : I → Int) (k : Nat) :=
  ∃ f : Fin k → Int → Int,(∀ j,LipschitzWith 1 (f j)) ∧ ∀ i,∃ j,f j (time i)=addr i

/-- **The minimum fleet equals the largest family of pairwise incompatible timed reads.**
A pair is incompatible when its spatial separation exceeds its clock separation. Such
pairs orient transitively from left to right; repeated positions and repeated clocks
need no special perturbation. The result constructs integer tracks at every clock,
not merely an assignment of requests to pairwise compatible classes.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, timed positions of a tape head, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
head speed. The covering and obstruction equality is local. Proved here. -/
theorem cover {I : Type*} [Fintype I] [DecidableEq I] (time addr : I → Int) :
    let far := fun i j => addr i+|time i-time j| < addr j
    let chains := univ.powerset.filter (fun S : Finset I =>
      ∀ i ∈ S,∀ j ∈ S,i≠j → far i j ∨ far j i)
    IsLeast {k | Serves time addr k} (chains.sup Finset.card) := by
  classical
  intro far chains; let K := chains.sup Finset.card
  have tri (x y z : Int) : |x-z| ≤ |x-y|+|y-z| := by
    simpa using abs_sub_le x y z
  have trans {i j l} (h : far i j) (g : far j l) : far i l := by
    dsimp [far] at *; linarith [tri (time i) (time j) (time l)]
  have irr (i) : ¬far i i := by simp [far]
  let prev (i : I) := chains.filter (fun S => ∀ j ∈ S,far j i)
  let rank (i : I) := (prev i).sup Finset.card
  have existsTop (i) : ∃ S ∈ prev i,S.card=rank i := by
    have e : ∅ ∈ prev i := by simp [prev,chains]
    exact (exists_mem_eq_sup _ ⟨_,e⟩ _).imp
      (fun S h => ⟨h.1,h.2.symm⟩)
  have extend (i) {S} (h : S ∈ prev i) : insert i S ∈ chains ∧ i ∉ S := by
    obtain ⟨m,p⟩ := mem_filter.mp h; have ord := (mem_filter.mp m).2
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩,fun im => irr i (p i im)⟩
    intro x xm y ym ne; rcases mem_insert.mp xm with rfl|x' <;> rcases mem_insert.mp ym with rfl|y'
    · contradiction
    · exact Or.inr (p _ y')
    · exact Or.inl (p _ x')
    · exact ord _ x' _ y' ne
  have rises {i j} (h : far i j) : rank i < rank j := by
    obtain ⟨S,sm,e⟩ := existsTop i; obtain ⟨valid,no⟩ := extend i sm
    have mem' : insert i S ∈ prev j := mem_filter.mpr ⟨valid,by
      intro x xm; rcases mem_insert.mp xm with rfl|m
      · exact h
      · exact trans ((mem_filter.mp sm).2 _ m) h⟩
    have k := le_sup (f:=Finset.card) mem'; rw [card_insert_of_notMem no,e] at k; exact k
  have lim (i) : rank i < K := by
    obtain ⟨S,sm,e⟩ := existsTop i; obtain ⟨m,no⟩ := extend i sm
    have k := le_sup (f:=Finset.card) m; rw [card_insert_of_notMem no,e] at k; exact k
  constructor
  · let color (i : I) : Fin K := ⟨rank i,lim i⟩
    let C (j : Fin K) := univ.filter (fun i => color i=j)
    let f (j : Fin K) (t : Int) := if e : (C j).Nonempty then
      (C j).sup' e (fun i => addr i-|time i-t|) else 0
    refine ⟨f,?_,?_⟩
    · intro j; apply (track_iff _).mpr; intro s t; by_cases e : (C j).Nonempty
      · have bound (u v : Int) : f j u ≤ f j v+|u-v| := by
          simp only [f,dite_eq_left e]; apply sup'_le; intro i im
          have one := le_sup' (fun i => addr i-|time i-v|) im
          linarith [tri (time i) u v]
        exact abs_le.mpr ⟨by have := bound t s; rw [abs_sub_comm t s] at this; omega,
          by have := bound s t; omega⟩
      · simp [f,e]
    · intro i; let j := color i; have im : i ∈ C j := by simp [C,j]
      have non : (C j).Nonempty := ⟨i,im⟩
      refine ⟨j,le_antisymm ?_ ?_⟩
      · simp only [f,dite_eq_left non]
        apply sup'_le; intro l lm
        have same : rank l=rank i := congrArg Fin.val (mem_filter.mp lm).2
        have no : ¬far i l := fun h => (rises h).ne same.symm
        dsimp [far] at no; rw [abs_sub_comm (time l) (time i)]; omega
      · have le := le_sup' (fun l => addr l-|time l-time i|) im; simp only [f,dite_eq_left non]
        simpa only [sub_self,abs_zero,sub_zero] using le
  · intro k ⟨f,step,covered⟩; apply Finset.sup_le; intro S sm
    let pick (i : I) := (covered i).choose
    have ok (i) : f (pick i) (time i)=addr i := (covered i).choose_spec
    have inj : Set.InjOn pick S := by
      intro i im j jm eq; by_contra ne
      have g := (track_iff _).mp (step (pick i)) (time i) (time j)
      rw [ok i,eq,ok j] at g
      have sides := abs_le.mp g
      rcases (mem_filter.mp sm).2 _ im _ jm ne with a|a
      · dsimp [far] at a; omega
      · dsimp [far] at a; rw [abs_sub_comm (time j) (time i)] at a; omega
    simpa using card_le_card_of_injOn pick (t:=univ) (fun _ _ => mem_univ _) inj

end HeadCover
