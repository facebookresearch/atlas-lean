/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Computability.Distributed.RendezvousBroadcast
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Rendezvous–broadcast system tests

The RB-template of Figure 2 of the source: states `r`, `p`, `q` (here `0`, `1`, `2`), each labeled
by its own name, with `r` initial; one rendezvous action `a` with two participants, with the edges
`r --a₁--> p`, `p --a₁--> p` and `r --a₂--> q`; and a broadcast edge from every state to `r`.

* It is an RB-template, and in the system with one process no broadcast leads from the
  configuration `r` to the configuration `p`.
* The empty run of the system with one process gives the one-letter execution `r`, which is a
  finite execution of `fig2^∞`; the one-letter word `p` is not one.
* In the run of the system with three processes that consists of one rendezvous of processes `1`
  and `2`, the execution of process `0` is the one-letter word `r` and that of process `1` is
  `r p`.
* In the run of the system with three processes in which process `0` takes no part in a first
  rendezvous, of processes `1` and `2`, and then takes `a₂` in a rendezvous with process `1`, the
  execution of process `0` is `r q`.
* The run of the system with one process that broadcasts forever gives the infinite execution
  `r r r ⋯`, which is an infinite execution of `fig2^∞`.
-/

namespace CSLibExtTest.Distributed.RendezvousBroadcast

open Cslib Cslib.Distributed.RendezvousBroadcast ProcessTemplate

/-- The RB-template of Figure 2 of the source, with `r = 0`, `p = 1` and `q = 2`. -/
abbrev fig2 : ProcessTemplate (Fin 3) (Fin 3) Unit where
  k := 2
  one_le_k := by norm_num
  arity _ := 2
  one_le_arity _ := by norm_num
  arity_le _ := le_rfl
  init := {0}
  edge := ⟨fun s l s' ↦ match l with
    | .broadcast => s' = 0
    | .rdz _ j => (s = 0 ∧ j = 0 ∧ s' = 1) ∨ (s = 1 ∧ j = 0 ∧ s' = 1) ∨ (s = 0 ∧ j = 1 ∧ s' = 2)⟩
  label s := {s}

/-- It is an RB-template: every state has a broadcast edge to `r`. -/
example : fig2.IsRBTemplate := fun _ ↦ ⟨0, by simp⟩

/-- A broadcast cannot lead the process of the system with one process from `r` to `p`. -/
example : ¬ (fig2.system 1).Tr (fun _ ↦ 0) .broadcast (fun _ ↦ 1) := by
  intro h
  have h0 := h 0
  simp at h0

/-! ## A run without transitions -/

/-- The empty run of the system with one process, which stays at `r`. -/
def emptyRun : fig2.Run 1 where
  length := 0
  conf _ _ := 0
  label _ := .broadcast
  conf_zero_mem _ := by simp
  step m hm := by
    exact absurd (ENat.natCast_lt_natCast.mp (hm : (m : ℕ∞) < ((0 : ℕ) : ℕ∞)))
      (Nat.not_lt_zero m)

/-- Its execution is the one-letter word `r`. -/
theorem emptyRun_execution : emptyRun.execution 0 = .inl [{0}] := by
  have hset : {m : ℕ | (m : ℕ∞) < emptyRun.length ∧
      (0 : Fin 1) ∈ (emptyRun.label m).participants} = ∅ := by
    ext m
    simp only [emptyRun, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hm
    exact absurd (ENat.natCast_lt_natCast.mp (hm : (m : ℕ∞) < ((0 : ℕ) : ℕ∞)))
      (Nat.not_lt_zero m)
  rw [Run.execution]
  split_ifs with hfin
  · congr 1
    have hcard : hfin.toFinset.card = 0 := by simp [hset]
    rw [List.cons_eq_cons]
    refine ⟨by simp [emptyRun], List.eq_nil_of_length_eq_zero ?_⟩
    rw [List.length_ofFn, hcard]
  · exact absurd (hset ▸ Set.finite_empty) hfin

/-- The one-letter word `r` is a finite execution of `fig2^∞`. -/
example : [({0} : Set (Fin 3))] ∈ fig2.finiteExecutions :=
  ⟨1, one_pos, emptyRun, emptyRun_execution⟩

-- Every run starts with every process at `r`.
/-- The one-letter word `p` is not a finite execution of `fig2^∞`. -/
example : [({1} : Set (Fin 3))] ∉ fig2.finiteExecutions := by
  rintro ⟨n, hn, ρ, hρ⟩
  have h0 : ρ.conf 0 ⟨0, hn⟩ = 0 := ρ.conf_zero_mem ⟨0, hn⟩
  rw [Run.execution] at hρ
  split_ifs at hρ with hfin
  · simp only [Sum.inl.injEq, List.cons_eq_cons] at hρ
    have h := hρ.1
    rw [h0] at h
    exact absurd (Set.singleton_eq_singleton_iff.mp h) (by decide)

/-! ## A rendezvous -/

/-- The processes `1` and `2` of the system with three processes, in this order. -/
def pair : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩

/-- The run of the system with three processes in which processes `1` and `2` rendezvous: process
`1` moves along `a₁` to `p` and process `2` along `a₂` to `q`, while process `0` stays at `r`. -/
def rendezvousRun : fig2.Run 3 where
  length := 1
  conf m := if m = 0 then fun _ ↦ 0 else ![0, 1, 2]
  label _ := .rendezvous () pair
  conf_zero_mem _ := by simp
  step m hm := by
    have hm0 : m = 0 := by
      have := ENat.natCast_lt_natCast.mp (hm : (m : ℕ∞) < ((1 : ℕ) : ℕ∞))
      omega
    subst hm0
    refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases j <;> simp [pair, Function.Embedding.coeFn_mk]
    · fin_cases i
      · rfl
      · exact absurd ⟨0, rfl⟩ hi
      · exact absurd ⟨1, rfl⟩ hi

/-- In the rendezvous run, the execution of process `0` is the one-letter word `r`. -/
example : rendezvousRun.execution 0 = .inl [{0}] := by
  have hset : {m : ℕ | (m : ℕ∞) < rendezvousRun.length ∧
      (0 : Fin 3) ∈ (rendezvousRun.label m).participants} = ∅ := by
    ext m
    simp only [rendezvousRun, GlobalLabel.participants, Set.mem_ofPred_eq, Set.mem_range,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨j, hj⟩
    fin_cases j <;> simp [pair, Function.Embedding.coeFn_mk] at hj
  rw [Run.execution]
  split_ifs with hfin
  · congr 1
    have hcard : hfin.toFinset.card = 0 := by simp [hset]
    rw [List.cons_eq_cons]
    refine ⟨by simp [rendezvousRun], List.eq_nil_of_length_eq_zero ?_⟩
    rw [List.length_ofFn, hcard]
  · exact absurd (hset ▸ Set.finite_empty) hfin

/-- In the rendezvous run, the execution of process `1` is the word `r p`. -/
example : rendezvousRun.execution 1 = .inl [{0}, {1}] := by
  have hset : {m : ℕ | (m : ℕ∞) < rendezvousRun.length ∧
      (1 : Fin 3) ∈ (rendezvousRun.label m).participants} = {0} := by
    ext m
    simp only [rendezvousRun, GlobalLabel.participants, Set.mem_ofPred_eq, Set.mem_range,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, -⟩
      have := ENat.natCast_lt_natCast.mp (hm : (m : ℕ∞) < ((1 : ℕ) : ℕ∞))
      omega
    · rintro rfl
      exact ⟨(ENat.natCast_lt_natCast.mpr Nat.zero_lt_one : ((0 : ℕ) : ℕ∞) < ((1 : ℕ) : ℕ∞)), 0,
        rfl⟩
  rw [Run.execution]
  split_ifs with hfin
  · congr 1
    have hcard : hfin.toFinset.card = 1 := by simp [hset]
    rw [List.cons_eq_cons]
    refine ⟨by simp [rendezvousRun], ?_⟩
    apply List.ext_get
    · rw [List.length_ofFn, hcard]
      rfl
    · intro j h₁ _
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hj : j = 0 := by
        rw [List.length_ofFn, hcard] at h₁
        omega
      subst hj
      simp [rendezvousRun]
  · exact absurd (hset ▸ Set.finite_singleton 0) hfin

/-! ## A rendezvous after a gap -/

/-- The processes `1` and `0` of the system with three processes, in this order. -/
def pair' : Fin 2 ↪ Fin 3 := ⟨![1, 0], by decide⟩

/-- The run of the system with three processes that first takes the rendezvous of `rendezvousRun`
and then a rendezvous of processes `1` and `0`, in which process `1` moves along `a₁` from `p` to
`p` and process `0` along `a₂` from `r` to `q`. -/
def gapRun : fig2.Run 3 where
  length := 2
  conf m := if m = 0 then fun _ ↦ 0 else if m = 1 then ![0, 1, 2] else ![2, 1, 2]
  label m := if m = 0 then .rendezvous () pair else .rendezvous () pair'
  conf_zero_mem _ := by simp
  step m hm := by
    have hm2 : m < 2 := ENat.natCast_lt_natCast.mp (hm : (m : ℕ∞) < ((2 : ℕ) : ℕ∞))
    interval_cases m
    · refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j <;> simp [pair, Function.Embedding.coeFn_mk]
      · fin_cases i
        · rfl
        · exact absurd ⟨0, rfl⟩ hi
        · exact absurd ⟨1, rfl⟩ hi
    · refine ⟨fun j ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases j <;> simp [pair', Function.Embedding.coeFn_mk]
      · fin_cases i
        · exact absurd ⟨1, rfl⟩ hi
        · exact absurd ⟨0, rfl⟩ hi
        · rfl

/-- In `gapRun`, the execution of process `0` is the word `r q`. -/
example : gapRun.execution 0 = .inl [{0}, {2}] := by
  have hset : {m : ℕ | (m : ℕ∞) < gapRun.length ∧
      (0 : Fin 3) ∈ (gapRun.label m).participants} = {1} := by
    ext m
    simp only [gapRun, GlobalLabel.participants, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm, hpart⟩
      have hm2 : m < 2 := ENat.natCast_lt_natCast.mp (hm : (m : ℕ∞) < ((2 : ℕ) : ℕ∞))
      interval_cases m
      · simp only [↓reduceIte, Set.mem_range] at hpart
        obtain ⟨j, hj⟩ := hpart
        fin_cases j <;> simp [pair, Function.Embedding.coeFn_mk] at hj
      · rfl
    · rintro rfl
      refine ⟨ENat.natCast_lt_natCast.mpr (by norm_num), ?_⟩
      simp only [one_ne_zero, ↓reduceIte, Set.mem_range]
      exact ⟨1, rfl⟩
  have hnth : Nat.nth (fun m : ℕ ↦ (m : ℕ∞) < gapRun.length ∧
      (0 : Fin 3) ∈ (gapRun.label m).participants) 0 = 1 := by
    rw [Nat.nth_zero, hset, csInf_singleton]
  rw [Run.execution]
  split_ifs with hfin
  · congr 1
    have hcard : hfin.toFinset.card = 1 := by simp [hset]
    rw [List.cons_eq_cons]
    refine ⟨by simp [gapRun], ?_⟩
    apply List.ext_get
    · rw [List.length_ofFn, hcard]
      rfl
    · intro j h₁ _
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hj : j = 0 := by
        rw [List.length_ofFn, hcard] at h₁
        omega
      subst hj
      rw [hnth]
      simp [gapRun]
  · exact absurd (hset ▸ Set.finite_singleton 1) hfin

/-! ## A run that broadcasts forever -/

/-- The infinite run of the system with one process in which every global transition is a
broadcast from `r` back to `r`. -/
def broadcastRun : fig2.Run 1 where
  length := ⊤
  conf _ _ := 0
  label _ := .broadcast
  conf_zero_mem _ := by simp
  step _ _ _ := by simp

/-- Its execution is the infinite word `r r r ⋯`. -/
theorem broadcastRun_execution : broadcastRun.execution 0 = .inr ⟨fun _ ↦ {0}⟩ := by
  have hp : (fun m : ℕ ↦ (m : ℕ∞) < broadcastRun.length ∧
      (0 : Fin 1) ∈ (broadcastRun.label m).participants) = fun _ ↦ True := by
    funext m
    simp [broadcastRun, GlobalLabel.participants]
  have hinf : ¬ {m : ℕ | (m : ℕ∞) < broadcastRun.length ∧
      (0 : Fin 1) ∈ (broadcastRun.label m).participants}.Finite := by
    rw [show {m : ℕ | (m : ℕ∞) < broadcastRun.length ∧
      (0 : Fin 1) ∈ (broadcastRun.label m).participants} = Set.univ from
        Set.eq_univ_of_forall fun m ↦ by simp [broadcastRun, GlobalLabel.participants]]
    exact Set.infinite_univ
  rw [Run.execution]
  split_ifs with hfin
  · exact absurd hfin hinf
  · congr 2
    funext j
    split_ifs <;> simp [broadcastRun]

/-- The infinite word `r r r ⋯` is an infinite execution of `fig2^∞`. -/
example : (⟨fun _ ↦ {0}⟩ : ωSequence (Set (Fin 3))) ∈ fig2.infiniteExecutions :=
  ⟨1, one_pos, broadcastRun, broadcastRun_execution⟩

end CSLibExtTest.Distributed.RendezvousBroadcast
