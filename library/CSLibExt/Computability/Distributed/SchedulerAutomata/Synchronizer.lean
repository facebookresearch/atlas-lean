/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Flooding
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Synchronous runs simulated under weak fairness

A synchronizer lets machines without a common clock simulate synchronous rounds. Every vertex keeps
its current state, its previous state and a clock modulo three. It makes its next move only when no
neighbor is behind it; then all neighbors are in the same round or one round ahead, and the clocks
tell which of their two states to read. Local times of adjacent vertices differ by at most one
(`Clocks`), and under weak fairness all of them tend to infinity.

## Main results

* `Decides.liberal_of_synchronous`, `FlagDecides.liberal_of_synchronous`: what is decided under
  synchronous selection is decided under liberal selection and weak fairness.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type} {M : DistMachine Λ} {G : LabeledGraph Λ}

/-! ## Local clocks modulo three -/

/-- The clocks `clk`, with values modulo three, show local times `τ` that differ by at most one
along every edge of `G`: a vertex at local time `n` shows `c₀ + n`. -/
structure Clocks (G : LabeledGraph Λ) (c₀ : ZMod 3) (τ : G.graph.V → ℕ)
    (clk : G.graph.V → ZMod 3) : Prop where
  /-- The local time of a neighbor of `v` is at most one more than that of `v`. -/
  lip : ∀ v w, G.graph.G.Adj v w → τ w ≤ τ v + 1
  /-- The clock of `v` shows its local time, counted modulo three from `c₀`. -/
  clk_eq : ∀ v, clk v = c₀ + τ v

/-- Modulo three, `a + 1` differs from `a`. -/
theorem zmod3_ne_add_one (a : ZMod 3) : a + 1 ≠ a := by revert a; decide

/-- Modulo three, `a + 1` differs from `a - 1`. -/
theorem zmod3_add_one_ne_sub_one (a : ZMod 3) : a + 1 ≠ a - 1 := by revert a; decide

/-- Let the clocks `clk` show the local times `τ` as in `Clocks`. If no neighbor of `v` shows the
clock value just before that of `v`, then every neighbor of `v` agrees with `v` in local time and
clock value, or is one ahead of `v` in both. -/
theorem Clocks.of_free {c₀ : ZMod 3} {τ : G.graph.V → ℕ} {clk : G.graph.V → ZMod 3}
    (h : Clocks G c₀ τ clk)
    {v : G.graph.V} (hv : ∀ w, G.graph.G.Adj v w → clk w ≠ clk v - 1) {w : G.graph.V}
    (hw : G.graph.G.Adj v w) :
    (τ w = τ v ∧ clk w = clk v) ∨ (τ w = τ v + 1 ∧ clk w = clk v + 1) := by
  have h1 := h.lip v w hw
  have h2 := h.lip w v hw.symm
  have h3 : τ v ≠ τ w + 1 := by
    intro h3
    apply hv w hw
    rw [h.clk_eq v, h.clk_eq w, h3]
    push_cast
    ring
  rcases (by omega : τ w = τ v ∨ τ w = τ v + 1) with h4 | h4
  · exact Or.inl ⟨h4, by rw [h.clk_eq, h.clk_eq, h4]⟩
  · exact Or.inr ⟨h4, by rw [h.clk_eq, h.clk_eq, h4]; push_cast; ring⟩

/-- Let the clocks `clk` show the local times `τ` as in `Clocks`. If no neighbor of `v` has a
smaller local time than `v`, then no neighbor of `v` shows the clock value just before that of
`v`. -/
theorem Clocks.free_of_le {c₀ : ZMod 3} {τ : G.graph.V → ℕ} {clk : G.graph.V → ZMod 3}
    (h : Clocks G c₀ τ clk) {v : G.graph.V} (hv : ∀ w, G.graph.G.Adj v w → τ v ≤ τ w) :
    ∀ w, G.graph.G.Adj v w → clk w ≠ clk v - 1 := by
  intro w hw hc
  have h1 := h.lip v w hw
  have h2 := hv w hw
  rw [h.clk_eq v, h.clk_eq w] at hc
  rcases (by omega : τ w = τ v ∨ τ w = τ v + 1) with h3 | h3
  · rw [h3] at hc
    exact zmod3_ne_add_one (c₀ + (τ v : ZMod 3) - 1) (by rw [sub_add_cancel]; exact hc)
  · rw [h3] at hc
    push_cast at hc
    rw [← add_assoc] at hc
    exact zmod3_add_one_ne_sub_one _ hc

open Classical in
/-- Let the clocks `clk` show the local times `τ` as in `Clocks`, and let no vertex of the set `A`
have a neighbor that shows the clock value just before its own. If all vertices of `A` advance
their local times and their clocks by one, the new clocks show the new local times as in `Clocks`,
with the same `c₀`. -/
theorem Clocks.advance {c₀ : ZMod 3} {τ : G.graph.V → ℕ} {clk : G.graph.V → ZMod 3}
    (h : Clocks G c₀ τ clk)
    (A : Set G.graph.V) (hA : ∀ v ∈ A, ∀ w, G.graph.G.Adj v w → clk w ≠ clk v - 1) :
    Clocks G c₀ (fun v => if v ∈ A then τ v + 1 else τ v)
      (fun v => if v ∈ A then clk v + 1 else clk v) := by
  constructor
  · intro v w hvw
    have h1 := h.lip v w hvw
    by_cases hw : w ∈ A
    · have h2 := h.of_free (hA w hw) hvw.symm
      by_cases hv : v ∈ A <;> simp only [hv, hw, ite_true, ite_false] <;> omega
    · by_cases hv : v ∈ A <;> simp only [hv, hw, ite_true, ite_false] <;> omega
  · intro v
    by_cases hv : v ∈ A <;> simp [hv, h.clk_eq v, add_assoc]

/-! ## The synchronizer -/

/-- The state shown at clock value `c` by a triple of current state, previous state and clock. -/
private def readAt {Q : Type} (c : ZMod 3) (x : Q × Q × ZMod 3) : Q :=
  if x.2.2 = c then x.1 else x.2.1

open Classical in
/-- The synchronizer of `M`: each vertex keeps its current and its previous state and a clock
modulo three, and makes its next move once no neighbor is behind it. -/
private noncomputable abbrev synchronizer (M : DistMachine Λ) : DistMachine Λ where
  Q := M.Q × M.Q × ZMod 3
  finite := inferInstance
  β := M.β
  βpos := M.βpos
  init l := (M.init l, M.init l, 0)
  trans x N :=
    if Sees N (fun y => y.2.2 = x.2.2 - 1) then x
    else (M.trans x.1 (pushCount (readAt x.2.2) N), x.1, x.2.2 + 1)
  accept := {x | x.1 ∈ M.accept}
  reject := {x | x.1 ∈ M.reject}
  disjoint := Set.disjoint_left.2 fun _ h h' => Set.disjoint_left.1 M.disjoint h h'

/-- The vertex `v` waits for a slower neighbor. -/
private def Behind (C : G.graph.V → (synchronizer M).Q) (v : G.graph.V) : Prop :=
  ∃ w, G.graph.G.Adj v w ∧ (C w).2.2 = (C v).2.2 - 1

private theorem sees_behind_iff {C : G.graph.V → (synchronizer M).Q} {v : G.graph.V} :
    Sees (neighborCount (synchronizer M) G C v) (fun y => y.2.2 = (C v).2.2 - 1) ↔
      Behind C v := sees_iff

private theorem synchronizer_step_of_behind {C : G.graph.V → (synchronizer M).Q} {S : Set G.graph.V}
    {v : G.graph.V} (hv : Behind C v) : step (synchronizer M) G C S v = C v := by
  by_cases hS : v ∈ S
  · rw [step_of_mem hS]
    exact ite_eq_left (sees_behind_iff.2 hv)
  · exact step_of_notMem hS

private theorem synchronizer_step_of_not_behind {C : G.graph.V → (synchronizer M).Q}
    {S : Set G.graph.V} {v : G.graph.V} (hS : v ∈ S) (hv : ¬ Behind C v) {D : G.graph.V → M.Q}
    (hD : ∀ w, G.graph.G.Adj v w → readAt (C v).2.2 (C w) = D w) :
    step (synchronizer M) G C S v =
      (M.trans (C v).1 (neighborCount M G D v), (C v).1, (C v).2.2 + 1) := by
  have h1 : pushCount (readAt (C v).2.2) (neighborCount (synchronizer M) G C v) =
      neighborCount M G D v :=
    funext fun q => Fin.ext (pushCount_neighborCount (synchronizer M) hD q)
  rw [step_of_mem hS, ← h1]
  exact ite_eq_right fun h => hv (sees_behind_iff.1 h)

section Run

variable (σ : ℕ → Set G.graph.V)

open Classical in
/-- The number of moves of the simulated machine made by each vertex. -/
private noncomputable def localTime (M : DistMachine Λ) (G : LabeledGraph Λ)
    (σ : ℕ → Set G.graph.V) : ℕ → G.graph.V → ℕ
  | 0 => fun _ => 0
  | i + 1 => fun v =>
    if v ∈ {v | v ∈ σ i ∧ ¬ Behind (run (synchronizer M) G σ i) v}
    then localTime M G σ i v + 1 else localTime M G σ i v

private theorem localTime_mono {i j : ℕ} (hij : i ≤ j) (v : G.graph.V) :
    localTime M G σ i v ≤ localTime M G σ j v := by
  classical
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => simp only [localTime]; split_ifs <;> omega

private theorem localTime_succ_le (i : ℕ) (v : G.graph.V) :
    localTime M G σ (i + 1) v ≤ localTime M G σ i v + 1 := by
  classical
  simp only [localTime]; split_ifs <;> omega

/-- The synchronizer keeps the synchronous run at the local times. -/
private theorem synchronizer_inv (i : ℕ) :
    Clocks G 0 (localTime M G σ i) (fun v => (run (synchronizer M) G σ i v).2.2) ∧
    (∀ v, (run (synchronizer M) G σ i v).1 = run M G (fun _ => Set.univ) (localTime M G σ i v) v) ∧
    ∀ v, 1 ≤ localTime M G σ i v → (run (synchronizer M) G σ i v).2.1 =
      run M G (fun _ => Set.univ) (localTime M G σ i v - 1) v := by
  classical
  induction i with
  | zero =>
    refine ⟨⟨fun v w _ => by simp [localTime], fun v => ?_⟩, fun v => rfl, fun v hv => ?_⟩
    · simp [localTime, run_zero, initConfig]
    · simp [localTime] at hv
  | succ i ih =>
    obtain ⟨hclk, hcur, hprev⟩ := ih
    set C := run (synchronizer M) G σ i with hC
    let A : Set G.graph.V := {v | v ∈ σ i ∧ ¬ Behind C v}
    have hfree : ∀ v ∈ A, ∀ w, G.graph.G.Adj v w → (C w).2.2 ≠ (C v).2.2 - 1 :=
      fun v (hv : v ∈ A) w hw h => hv.2 ⟨w, hw, h⟩
    have hread : ∀ v ∈ A, ∀ w, G.graph.G.Adj v w → readAt (C v).2.2 (C w) =
        run M G (fun _ => Set.univ) (localTime M G σ i v) w := by
      intro v hv w hw
      rcases hclk.of_free (hfree v hv) hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [readAt, ite_eq_left h2, hcur w, h1]
      · rw [readAt, ite_eq_right (by rw [h2]; exact zmod3_ne_add_one _), hprev w (by omega), h1]
        simp
    have hstep : ∀ v ∈ A, run (synchronizer M) G σ (i + 1) v =
        (run M G (fun _ => Set.univ) (localTime M G σ i v + 1) v, (C v).1, (C v).2.2 + 1) := by
      intro v hv
      rw [run_succ, ← hC, synchronizer_step_of_not_behind hv.1 hv.2 (hread v hv), hcur v, run_succ,
        step_of_mem (Set.mem_univ v)]
    have hstay : ∀ v, v ∉ A → run (synchronizer M) G σ (i + 1) v = C v := by
      intro v hv
      rw [run_succ, ← hC]
      by_cases hvS : v ∈ σ i
      · exact synchronizer_step_of_behind (by by_contra h; exact hv ⟨hvS, h⟩)
      · exact step_of_notMem hvS
    have htime : ∀ v, localTime M G σ (i + 1) v =
        if v ∈ A then localTime M G σ i v + 1 else localTime M G σ i v := fun v => rfl
    refine ⟨?_, fun v => ?_, fun v hv => ?_⟩
    · have h1 : (fun v => (run (synchronizer M) G σ (i + 1) v).2.2) =
          fun v => if v ∈ A then (C v).2.2 + 1 else (C v).2.2 := by
        funext v
        by_cases hv : v ∈ A
        · rw [hstep v hv, ite_eq_left hv]
        · rw [hstay v hv, ite_eq_right hv]
      rw [h1, show localTime M G σ (i + 1) = _ from funext htime]
      convert hclk.advance A hfree
    · by_cases hv : v ∈ A
      · rw [hstep v hv, htime, ite_eq_left hv]
      · rw [hstay v hv, htime, ite_eq_right hv, hcur v]
    · by_cases hvA : v ∈ A
      · rw [hstep v hvA, htime, ite_eq_left hvA]
        exact hcur v
      · rw [htime, ite_eq_right hvA] at hv ⊢
        rw [hstay v hvA, hprev v hv]

variable {σ}

/-- Under weak fairness every local time tends to infinity. -/
private theorem localTime_unbounded (hσ : ∀ v n, ∃ i ≥ n, v ∈ σ i) (n : ℕ) :
    ∃ I, ∀ i ≥ I, ∀ v, n ≤ localTime M G σ i v := by
  classical
  induction n with
  | zero => exact ⟨0, fun i _ v => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨I, hI⟩ := ih
    have key : ∀ v, ∃ J, ∀ i ≥ J, n + 1 ≤ localTime M G σ i v := by
      intro v
      obtain ⟨j, hj, hv⟩ := hσ v I
      refine ⟨j + 1, fun i hi => le_trans ?_ (localTime_mono σ hi v)⟩
      by_cases hn : n + 1 ≤ localTime M G σ j v
      · exact hn.trans (localTime_mono σ (Nat.le_succ j) v)
      · have hvn : localTime M G σ j v = n := le_antisymm (by omega) (hI j hj v)
        have hfree : ¬ Behind (run (synchronizer M) G σ j) v := by
          rintro ⟨w, hw, hc⟩
          exact (synchronizer_inv (M := M) σ j).1.free_of_le
            (fun u _ => by rw [hvn]; exact hI j hj u) w hw hc
        have : v ∈ {v | v ∈ σ j ∧ ¬ Behind (run (synchronizer M) G σ j) v} := ⟨hv, hfree⟩
        simp only [localTime, ite_eq_left this, hvn, le_refl]
    choose J hJ using key
    have := Fintype.ofFinite G.graph.V
    exact ⟨Finset.univ.sup J, fun i hi v =>
      hJ v i ((Finset.le_sup (Finset.mem_univ v)).trans hi)⟩

private theorem synchronizer_eventuallyIn (hσ : ∀ v n, ∃ i ≥ n, v ∈ σ i) {Y : Set M.Q}
    (h : EventuallyIn (run M G fun _ => Set.univ) Y) :
    EventuallyIn (run (synchronizer M) G σ) {x | x.1 ∈ Y} := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨I, hI⟩ := localTime_unbounded (M := M) hσ n
  refine ⟨I, fun i hi v => ?_⟩
  change (run (synchronizer M) G σ i v).1 ∈ Y
  rw [(synchronizer_inv σ i).2.1 v]
  exact hn _ (hI i hi v) v

private theorem synchronizer_visits (hσ : ∀ v n, ∃ i ≥ n, v ∈ σ i) {Y : Set M.Q} :
    Visits (run (synchronizer M) G σ) {x | x.1 ∈ Y} ↔ Visits (run M G fun _ => Set.univ) Y := by
  classical
  constructor
  · rintro ⟨i, v, hv⟩
    exact ⟨localTime M G σ i v, v, by rw [← (synchronizer_inv σ i).2.1 v]; exact hv⟩
  · rintro ⟨n, v, hv⟩
    obtain ⟨I, hI⟩ := localTime_unbounded (M := M) hσ n
    have hex : ∃ i, n ≤ localTime M G σ i v := ⟨I, hI I le_rfl v⟩
    have h1 := Nat.find_spec hex
    have h2 : localTime M G σ (Nat.find hex) v = n := by
      refine le_antisymm ?_ h1
      rcases hk : Nat.find hex with _ | k
      · exact Nat.zero_le _
      · have h3 := Nat.find_min hex (by omega : k < Nat.find hex)
        have h4 := localTime_succ_le (M := M) σ k v
        omega
    refine ⟨Nat.find hex, v, ?_⟩
    change (run (synchronizer M) G σ (Nat.find hex) v).1 ∈ Y
    rw [(synchronizer_inv σ _).2.1 v, h2]
    exact hv

end Run

/-- Under synchronous selection, a permitted schedule always selects all vertices. -/
theorem fair_synchronous {f : FairnessMode} {V : Type} {σ : ℕ → Set V}
    (hσ : σ ∈ fairSchedules SelectionMode.synchronous f V) : σ = fun _ => Set.univ :=
  funext fun i => fair_permitted hσ i

/-- The schedule that always selects all vertices is permitted by synchronous selection and either
fairness mode. -/
theorem univ_mem_fair (f : FairnessMode) (V : Type) :
    (fun _ => Set.univ) ∈ fairSchedules SelectionMode.synchronous f V := by
  cases f
  · exact ⟨fun v => by simpa using Set.infinite_univ, fun _ => rfl⟩
  · refine ⟨fun _ => rfl, fun n T hT => ?_⟩
    have : {j : ℕ | ∀ i : Fin (n + 1), (Set.univ : Set V) = T i} = Set.univ :=
      Set.eq_univ_of_forall fun j i => (hT i).symm
    rw [this]
    exact Set.infinite_univ

/-- **From synchronous to liberal selection, stable consensus.** What a machine decides under
synchronous selection, a machine with the same counting bound decides under liberal selection and
weak fairness. -/
theorem Decides.liberal_of_synchronous {f : FairnessMode} {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.synchronous f L) :
    ∃ M' : DistMachine Λ, M'.β = M.β ∧ Decides M' SelectionMode.liberal FairnessMode.weak L :=
  ⟨synchronizer M, rfl, fun G =>
    ⟨fun hG _ hσ => synchronizer_eventuallyIn (fun v n => fair_exists_ge hσ v n)
        ((h G).1 hG _ (univ_mem_fair f _)),
      fun hG _ hσ => synchronizer_eventuallyIn (fun v n => fair_exists_ge hσ v n)
        ((h G).2 hG _ (univ_mem_fair f _))⟩⟩

/-- **From synchronous to liberal selection, by flags.** What a machine decides by flags under
synchronous selection, a machine with the same counting bound decides by flags under liberal
selection and weak fairness. -/
theorem FlagDecides.liberal_of_synchronous {f : FairnessMode} {Ya Yr : Set M.Q}
    {L : Set (LabeledGraph Λ)} (h : FlagDecides M Ya Yr SelectionMode.synchronous f L) :
    ∃ (M' : DistMachine Λ) (Ya' Yr' : Set M'.Q), M'.β = M.β ∧
      FlagDecides M' Ya' Yr' SelectionMode.liberal FairnessMode.weak L := by
  refine ⟨synchronizer M, {x | x.1 ∈ Ya}, {x | x.1 ∈ Yr}, rfl, fun G =>
    ⟨fun hG σ hσ => ?_, fun hG σ hσ => ?_⟩⟩
  · have hσ' := fun v n => fair_exists_ge hσ v n
    rw [synchronizer_visits hσ', synchronizer_visits hσ']
    exact (h G).1 hG _ (univ_mem_fair f _)
  · have hσ' := fun v n => fair_exists_ge hσ v n
    rw [synchronizer_visits hσ', synchronizer_visits hσ']
    exact (h G).2 hG _ (univ_mem_fair f _)

end Cslib.DistributedAutomataSchedulers
