/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ConfigurationGraph

/-! Tests for `CSLibExt.Computability.Complexity.ConfigurationGraph`, run on the empty input with
the space bound `2`. A deterministic machine with one work tape writes `true`, moves its work head
right and halts: the cells a configuration uses, the edge out of the start configuration, a halted
vertex and a running vertex at the edge of the space budget, both of out-degree zero, the out-degree
bound of a deterministic machine and the branching bound `1`. A nondeterministic machine that may
write either symbol has branching bound `2`, which its start vertex attains. -/

namespace CSLibExtTest.Computability.Complexity.ConfigurationGraph

open Cslib.Complexity.ConfigurationGraph Turing

/-- In state `false`, write `b`, move the work head right and enter state `true`; in state `true`,
halt. -/
private def writeAction (b q : Bool) : Action 1 Bool Bool :=
  if q then ⟨0, fun _ => (none, 0), none, none⟩
  else ⟨0, fun _ => (some (some b), 1), none, some true⟩

/-- The deterministic machine that performs `writeAction true` whatever it reads. -/
private def writeRight : MultiTapeTM 1 Bool Bool :=
  .ofTr false fun q _ _ => writeAction true q

/-- The nondeterministic machine that performs `writeAction b`, for either `b`, whatever it
reads. -/
private def writeEither : MultiTapeNTM 1 Bool Bool where
  q₀ := false
  Tr q _ _ a := ∃ b, a = writeAction b q

/-- The configuration on the empty input with the input head on position `1`, the work head on cell
`p`, the work tape blank except for `o` on cell `0`, and state `q`. -/
private def cfgAt (q : Option Bool) (o : Option Bool) (p : ℤ) : Configuration 1 Bool Bool 0 :=
  (1, ⟨q, fun _ z => if z = 0 then o else none, fun _ => p⟩)

/-- The configuration `cfgAt q o p` with `p ∈ {0, 1}` uses the two cells `0` and `1`. -/
private theorem usesAtMost_cfgAt {q o : Option Bool} {p : ℤ} (hp : 0 ≤ p ∧ p ≤ 1) :
    UsesAtMost (cfgAt q o p) 2 :=
  ⟨fun _ => 0, fun _ => 1, by simp, fun _ => ⟨by simp, by simpa [cfgAt] using hp,
    fun z hz => by by_cases h : z = 0 <;> simp_all [cfgAt]⟩⟩

/-- The configuration on the empty input in state `false`, with a blank work tape and every head on
its start cell, from which every successor is a step of `writeAction b false` for some `b`. -/
private def startCfg : Cfg 1 Bool Bool [] := ⟨some false, 1, fun _ _ => none, fun _ => 0, []⟩

/-- The step of `writeAction b false` from `startCfg` reaches `cfgAt (some true) (some b) 1`. -/
private theorem core_apply_startCfg (b : Bool) :
    ((writeAction b false).apply startCfg).core = cfgAt (some true) (some b) 1 := by
  simp only [startCfg, cfgAt, Cfg.core, Cfg.storage, writeAction, Action.apply,
    Bool.false_eq_true, ite_false, moveInputPos_zero, Prod.mk.injEq, Storage.mk.injEq, true_and]
  refine ⟨funext fun _ => funext fun z => ?_, funext fun _ => rfl⟩
  by_cases hz : z = 0 <;> simp [hz, Function.update]

/-- A work head on cell `1` puts cells `0` and `1` in use: such a configuration does not use at
most one cell. -/
example (q o : Option Bool) : ¬UsesAtMost (cfgAt q o 1) 1 := by
  rintro ⟨a, b, hsum, h⟩
  obtain ⟨h0, h1, -⟩ := h 0
  simp only [cfgAt, Finset.mem_Icc] at h0 h1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.card_Icc] at hsum
  omega

/-- The start configuration of `writeRight` on the empty input is `cfgAt (some false) none 0`. -/
example : startConfiguration writeRight.toMultiTapeNTM [] = cfgAt (some false) none 0 := by
  simp only [startConfiguration, MultiTapeNTM.initCfg, Cfg.init, cfgAt, Cfg.core, Cfg.storage]
  refine Prod.ext rfl (Storage.ext rfl (funext fun _ => funext fun z => ?_) rfl)
  by_cases hz : z = 0 <;> simp [hz]

/-- In the configuration graph of `writeRight` for the space bound `2`, the start configuration has
an edge to the configuration with `true` on cell `0`, the work head on cell `1` and state `true`. -/
example : (configGraph writeRight.toMultiTapeNTM (fun _ => 2) []).Adj
    ⟨cfgAt (some false) none 0, usesAtMost_cfgAt (by simp)⟩
    ⟨cfgAt (some true) (some true) 1, usesAtMost_cfgAt (by simp)⟩ := by
  refine ⟨startCfg, (writeAction true false).apply startCfg, ?_, core_apply_startCfg true,
    ⟨by simp [startCfg, Cfg.Halted], ⟨writeAction true false, rfl, rfl⟩⟩⟩
  simp only [startCfg, cfgAt, Cfg.core, Cfg.storage]
  refine Prod.ext rfl (Storage.ext rfl (funext fun _ => funext fun z => ?_) rfl)
  by_cases hz : z = 0 <;> simp [hz]

/-- The halted vertex `cfgAt none (some true) 1` has out-degree zero. -/
example : {C' | (configGraph writeRight.toMultiTapeNTM (fun _ => 2) []).Adj
    ⟨cfgAt none (some true) 1, usesAtMost_cfgAt (by simp)⟩ C'}.encard = 0 :=
  encard_adj_eq_zero_of_halted writeRight.toMultiTapeNTM (fun _ => 2) [] rfl

/-- The running vertex `cfgAt (some false) none 1`, which `writeRight` never reaches, has
out-degree zero: its successor puts its work head on cell `2`, so it uses three cells. -/
example : {C' | (configGraph writeRight.toMultiTapeNTM (fun _ => 2) []).Adj
    ⟨cfgAt (some false) none 1, usesAtMost_cfgAt (by simp)⟩ C'}.encard = 0 := by
  refine Set.encard_eq_zero.mpr (Set.eq_empty_of_forall_notMem fun C' ⟨c, c', hc, hc', h⟩ => ?_)
  obtain ⟨a, b, hsum, hab⟩ := C'.2
  obtain ⟨h0, h2, -⟩ := hab 0
  obtain ⟨hrun, hstep⟩ := h
  -- the step from `c` performs `writeAction true false`, moving the work head to cell `2`
  have hq : c.state = some false := congrArg (fun C => C.2.state) hc
  have hpos : c.workTapePos 0 = 1 := congrArg (fun C => C.2.workTapePos 0) hc
  rw [MultiTapeNTM.Step, hq] at hstep
  obtain ⟨act, hact, rfl⟩ := hstep
  have hact : act = writeAction true false := hact.symm
  subst hact
  have hpos' : C'.1.2.workTapePos 0 = 2 := by
    rw [← hc']
    simp [Cfg.core, Cfg.storage, Action.apply, writeAction, hpos]
  rw [hpos'] at h2
  simp only [Finset.mem_Icc] at h0 h2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.card_Icc] at hsum
  omega

/-- Every vertex of the configuration graph of the deterministic machine `writeRight` has
out-degree at most one (`encard_adj_le_one`). -/
example (C : Vertex 1 Bool Bool 0 2) :
    {C' | (configGraph writeRight.toMultiTapeNTM (fun _ => 2) []).Adj C C'}.encard ≤ 1 :=
  encard_adj_le_one writeRight.deterministic (fun _ => 2) [] C

/-- The branching bound of `writeRight` is one. -/
example : branchingBound writeRight.toMultiTapeNTM = 1 := by
  have h : ∀ q (σ : Option Bool) (τ : Fin 1 → Option Bool),
      {a | writeRight.toMultiTapeNTM.Tr q σ τ a} = {writeAction true q} := fun q σ τ => by
    ext a
    exact eq_comm
  simp only [branchingBound, h, Set.encard_singleton, iSup_const]

/-- The two actions of `writeEither` in state `false` differ. -/
private theorem writeAction_true_ne_false : writeAction true false ≠ writeAction false false := by
  intro h
  have := congrArg (fun a : Action 1 Bool Bool => (a.workTapes 0).1) h
  simp [writeAction] at this

/-- The branching bound of the nondeterministic machine `writeEither` is two: two actions in state
`false`, one in state `true`. -/
private theorem branchingBound_writeEither : branchingBound writeEither = 2 := by
  have h : ∀ q (σ : Option Bool) (τ : Fin 1 → Option Bool),
      {a | writeEither.Tr q σ τ a} = {writeAction true q, writeAction false q} :=
    fun q σ τ => by
      ext a
      simp only [writeEither, Set.mem_insert_iff, Set.mem_singleton_iff]
      change (∃ b, a = writeAction b q) ↔ _
      exact ⟨fun ⟨b, hb⟩ => by cases b <;> simp [hb], fun h => h.elim (⟨true, ·⟩) (⟨false, ·⟩)⟩
  refine le_antisymm (iSup₂_le fun q σ => iSup_le fun τ => ?_) ?_
  · rw [h]
    exact (Set.encard_insert_le _ _).trans (by simp; norm_num)
  · refine le_iSup₂_of_le false none (le_iSup_of_le (fun _ => none) ?_)
    rw [h, Set.encard_pair writeAction_true_ne_false]

/-- In the configuration graph of `writeEither` for the space bound `2`, the start configuration
has out-degree two, its branching bound: it has an edge to the configuration with `b` on cell `0`,
the work head on cell `1` and state `true`, for either `b`. -/
example : {C' | (configGraph writeEither (fun _ => 2) []).Adj
    ⟨cfgAt (some false) none 0, usesAtMost_cfgAt (by simp)⟩ C'}.encard = 2 := by
  have hadj : ∀ b, (configGraph writeEither (fun _ => 2) []).Adj
      ⟨cfgAt (some false) none 0, usesAtMost_cfgAt (by simp)⟩
      ⟨cfgAt (some true) (some b) 1, usesAtMost_cfgAt (by simp)⟩ := fun b => by
    refine ⟨startCfg, (writeAction b false).apply startCfg, ?_, core_apply_startCfg b,
      ⟨by simp [startCfg, Cfg.Halted], ⟨writeAction b false, ⟨b, rfl⟩, rfl⟩⟩⟩
    simp only [startCfg, cfgAt, Cfg.core, Cfg.storage]
    refine Prod.ext rfl (Storage.ext rfl (funext fun _ => funext fun z => ?_) rfl)
    by_cases hz : z = 0 <;> simp [hz]
  have hne : (⟨cfgAt (some true) (some true) 1, usesAtMost_cfgAt (by simp)⟩ :
      Vertex 1 Bool Bool 0 2) ≠ ⟨cfgAt (some true) (some false) 1, usesAtMost_cfgAt (by simp)⟩ := by
    intro h
    have := congrArg (fun C : Vertex 1 Bool Bool 0 2 => C.1.2.workTapes 0 0) h
    simp [cfgAt] at this
  refine le_antisymm ?_ ?_
  · exact (encard_adj_le_branchingBound writeEither (fun _ => 2) [] _).trans
      branchingBound_writeEither.le
  · rw [← Set.encard_pair hne]
    exact Set.encard_le_encard (Set.insert_subset (hadj true) (Set.singleton_subset_iff.mpr
      (hadj false)))

end CSLibExtTest.Computability.Complexity.ConfigurationGraph
