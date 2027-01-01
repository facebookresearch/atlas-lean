/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.SymmetricGameNetwork

public section

/-!
# Tests for symmetric game networks

A one-player network in which the observation relation identifies a reachable state `t` with an
unreachable state `t'` at which only `y` is available. Realisability looks only at histories of
the game, so the strategy that plays `x` after the history `s t` is realisable, and the positive
existence problem from `s` has a positive answer. The tests use only the public interface of the
module.
-/

set_option autoImplicit false

open Cslib.GameTheory.SymmetricGameNetwork Cslib.GameTheory.ConcurrentTerminalReward

namespace CSLibExtTest.GameTheory.SymmetricGameNetwork

/-- The states of the test network. -/
inductive St | s | t | t' | u
  deriving DecidableEq

/-- The actions of the test network. -/
inductive Ac | x | y
  deriving DecidableEq

/-- Only `y` is available at `t'`; both actions are available elsewhere. -/
def allowF : St → Set Ac
  | .t' => {Ac.y}
  | _ => Set.univ

/-- `s` goes to `t`; at `t`, `x` leads to `u` and `y` stays; `t'` and `u` are absorbing. -/
def tabF : St → Ac → St
  | .s, _ => .t
  | .t, .x => .u
  | .t, .y => .t
  | .t', _ => .t'
  | .u, _ => .u

/-- The observation classes: `t` and `t'` look alike. -/
def cls : St → ℕ
  | .s => 0
  | .t => 1
  | .t' => 1
  | .u => 2

/-- The action `y` is available everywhere. -/
theorem y_mem_allowF (a : St) : Ac.y ∈ allowF a := by
  cases a <;> simp [allowF]

/-- The test network: one player, who wants to reach `u`. -/
def G : GameNetwork 1 St Ac where
  allow := allowF
  allow_nonempty a := ⟨Ac.y, y_mem_allowF a⟩
  tab := tabF
  obs _ := ⟨fun c d ↦ cls (c 0) = cls (d 0), ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩⟩
  objective _ := {ρ | ∃ m, ρ m 0 = St.u}
  objective_closed := by
    rintro i ρ ρ' ⟨m, hm⟩ h
    refine ⟨m, ?_⟩
    have h1 : cls (ρ m 0) = cls (ρ' m 0) := h m
    rw [hm] at h1
    cases h2 : ρ' m 0 <;> simp_all [cls]

/-- The configuration in which the player is in state `a`. -/
def cfg (a : St) : Fin 1 → St := fun _ ↦ a

open Classical in
/-- The winning strategy: `x` after the sequence `s t`, and `y` after every other sequence. -/
noncomputable def strat (i : Fin 1) : G.Strategy i where
  toFun h := if h.val = [cfg .s, cfg .t] then .x else .y
  mem_allow h := by
    rcases h with ⟨l, hl⟩
    by_cases hh : l = [cfg .s, cfg .t]
    · subst hh
      simp [G, allowF, cfg]
    · simp only [hh, ↓reduceIte]
      exact y_mem_allowF _

/-- Indistinguishability in the test network is symmetric. -/
theorem histEquiv_symm {h h' : StateHistory (Fin 1 → St)} (he : G.HistEquiv 0 h h') :
    G.HistEquiv 0 h' h :=
  (GameNetwork.histEquiv_iff G 0 h' h).2
    (((GameNetwork.histEquiv_iff G 0 h h').1 he).flip.imp fun _ _ hab ↦ hab.symm)

/-- A history indistinguishable from the history `s t` is the history `s t`: the state `t'` is
not reachable from `s`. -/
theorem eq_st_of_histEquiv {h h' : StateHistory (Fin 1 → St)} (hh' : G.IsHistory h')
    (he : G.HistEquiv 0 h h') (hst : h.val = [cfg .s, cfg .t]) :
    h'.val = [cfg .s, cfg .t] := by
  rw [GameNetwork.histEquiv_iff, hst] at he
  rw [GameNetwork.isHistory_iff] at hh'
  rcases h' with ⟨l, hl⟩
  simp only at he hh' ⊢
  obtain ⟨c0, u, h0, he1, rfl⟩ := List.forall₂_cons_left_iff.1 he
  obtain ⟨c1, u', h1, he2, rfl⟩ := List.forall₂_cons_left_iff.1 he1
  rw [List.forall₂_nil_left_iff] at he2
  subst he2
  have hc0 : c0 0 = St.s := by
    have : cls St.s = cls (c0 0) := h0
    cases hc : c0 0 <;> simp_all [cls]
  obtain ⟨a, -, hnext⟩ := List.isChain_pair.1 hh'
  have hc1 : c1 0 = St.t := by
    rw [← hnext, GameNetwork.next_apply, hc0]
    rfl
  have e0 : c0 = cfg .s := funext fun j ↦ by rw [Subsingleton.elim j 0, hc0]; rfl
  have e1 : c1 = cfg .t := funext fun j ↦ by rw [Subsingleton.elim j 0, hc1]; rfl
  rw [e0, e1]

/-- The winning strategy is realisable: it plays `x` only after the history `s t`. -/
theorem strat_realisable (i : Fin 1) : G.IsRealisable (strat i) := by
  rw [GameNetwork.isRealisable_iff]
  intro h h' hh hh' he
  obtain rfl : i = 0 := Subsingleton.elim i 0
  show (if h.val = [cfg .s, cfg .t] then Ac.x else Ac.y) =
    (if h'.val = [cfg .s, cfg .t] then Ac.x else Ac.y)
  by_cases h1 : h.val = [cfg .s, cfg .t]
  · simp [h1, eq_st_of_histEquiv hh' he h1]
  · have h2 : ¬ h'.val = [cfg .s, cfg .t] :=
      fun h2 ↦ h1 (eq_st_of_histEquiv hh (histEquiv_symm he) h2)
    simp [h1, h2]

/-- The outcome of the winning profile from `s` starts at `s`. -/
example : G.outcome strat (cfg .s) 0 = cfg .s :=
  GameNetwork.outcome_zero G strat (cfg .s)

/-- The outcome of the winning profile from `s` is in `u` at time `2`. -/
theorem outcome_two : G.outcome strat (cfg .s) 2 0 = St.u := by
  have h1 : G.outcome strat (cfg .s) 1 = cfg .t := by
    have e := GameNetwork.outcome_succ G strat (cfg .s) 0
    rw [GameNetwork.outcome_zero] at e
    refine e.trans (funext fun j ↦ ?_)
    rw [GameNetwork.next_apply]
    rfl
  have hh1 : (G.outcomeHistory strat (cfg .s) 1).val = [cfg .s, cfg .t] := by
    have e := GameNetwork.outcomeHistory_succ G strat (cfg .s) 0
    rw [GameNetwork.outcomeHistory_zero] at e
    refine e.trans ?_
    rw [show G.outcome strat (cfg .s) (0 + 1) = cfg .t from h1]
    rfl
  have e := GameNetwork.outcome_succ G strat (cfg .s) 1
  rw [h1] at e
  refine (congrFun e 0).trans ?_
  rw [GameNetwork.next_apply]
  show tabF St.t (if (G.outcomeHistory strat (cfg .s) 1).val = [cfg .s, cfg .t] then Ac.x
    else Ac.y) = St.u
  simp [hh1, tabF]

/-- The positive existence problem from `s` has a positive answer: the profile that plays `x`
after the history `s t` is a realisable profile under which the only player wins. -/
theorem positive_existence : G.ConstrainedExistence (cfg .s) ∅ Set.univ := by
  have hwin : ∀ i, G.Wins i strat (cfg .s) :=
    fun i ↦ (GameNetwork.wins_iff G i strat (cfg .s)).2 ⟨2, outcome_two⟩
  refine (GameNetwork.constrainedExistence_iff G (cfg .s) ∅ Set.univ).2
    ⟨strat, (GameNetwork.isNashEquilibriumFrom_iff G strat (cfg .s)).2
      ⟨(GameNetwork.isRealisableProfile_iff G strat).2 fun i ↦ strat_realisable i,
        fun i hi ↦ absurd (hwin i) hi⟩,
      fun i hi ↦ absurd hi (Set.notMem_empty i), fun i _ ↦ hwin i⟩

end CSLibExtTest.GameTheory.SymmetricGameNetwork
