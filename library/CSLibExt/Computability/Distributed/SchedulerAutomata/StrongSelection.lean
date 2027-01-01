/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Synchronizer
import Mathlib.Tactic

/-!
# Liberal and exclusive selection under strong fairness

Under strong fairness liberal and exclusive selection simulate each other.

* Liberal selection simulates exclusive selection with a flag at every vertex: a vertex first raises
  its flag, and next moves if no neighbor has raised one. Vertices that move at the same time are
  then pairwise nonadjacent, so they could have moved one after the other.
* Exclusive selection simulates liberal selection with a lazy synchronizer: in every round each
  vertex either makes a move of the simulated machine or skips the round, and the schedule decides
  which. Every configuration is then a cut through a run of the simulated machine under liberal
  selection, and every liberal step can be played by exclusive selections.

By `strong_eventuallyIn_iff` it is enough to compare what is reachable.

## Main results

* `Decides.liberal_of_exclusive`, `Decides.exclusive_of_liberal`: the two simulations.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type} {M : DistMachine Λ} {G : LabeledGraph Λ} {s : SelectionMode}
  {f : FairnessMode}

/-- On a graph of the language, a halting machine never reaches a rejecting state. -/
private theorem Decides.reach_notMem_reject {L : Set (LabeledGraph Λ)} (hM : IsHaltingAcceptance M)
    (h : Decides M s f L) (hG : G ∈ L) {C : G.graph.V → M.Q}
    (hC : Reach s M G (initConfig M G) C) (v : G.graph.V) : C v ∉ M.reject := by
  intro hv
  obtain ⟨σ, hσ, i, rfl⟩ := hC.exists_strong_run
  exact ((h.flagDecides hM G).1 hG σ (strong_mem_fair hσ)).2 ⟨i, v, hv⟩

/-- On a graph outside the language, a halting machine never reaches an accepting state. -/
private theorem Decides.reach_notMem_accept {L : Set (LabeledGraph Λ)} (hM : IsHaltingAcceptance M)
    (h : Decides M s f L) (hG : G ∉ L) {C : G.graph.V → M.Q}
    (hC : Reach s M G (initConfig M G) C) (v : G.graph.V) : C v ∉ M.accept := by
  intro hv
  obtain ⟨σ, hσ, i, rfl⟩ := hC.exists_strong_run
  exact ((h.flagDecides hM G).2 hG σ (strong_mem_fair hσ)).2 ⟨i, v, hv⟩

/-- A machine `M'` whose states carry states of `M` through a map `φ` decides what `M` decides, if
its runs end up in `φ ⁻¹' Y` whenever those of `M` end up in `Y`, and if at every vertex it shows
only states that `M` can reach there. With halting acceptance the verdict is then flooded. -/
private theorem Decides.of_simulation {M' : DistMachine Λ} {s' : SelectionMode}
    {f' : FairnessMode} (hs' : s' ≠ SelectionMode.synchronous) (φ : M'.Q → M.Q)
    (hβ : M'.β = M.β) (hacc : M'.accept = φ ⁻¹' M.accept) (hrej : M'.reject = φ ⁻¹' M.reject)
    (hev : ∀ (G : LabeledGraph Λ) (Y : Set M.Q),
      (∀ σ ∈ fairSchedules s f G.graph.V, EventuallyIn (run M G σ) Y) →
        ∀ σ ∈ fairSchedules s' f' G.graph.V, EventuallyIn (run M' G σ) (φ ⁻¹' Y))
    (hreach : ∀ (G : LabeledGraph Λ), ∀ σ ∈ fairSchedules s' f' G.graph.V, ∀ i v,
      ∃ C, Reach s M G (initConfig M G) C ∧ φ (run M' G σ i v) = C v)
    {a : AcceptanceMode} (ha : MeetsAcceptance a M) {L : Set (LabeledGraph Λ)}
    (h : Decides M s f L) :
    ∃ M'' : DistMachine Λ, M''.β = M.β ∧ MeetsAcceptance a M'' ∧ Decides M'' s' f' L := by
  cases a
  · have hflag : FlagDecides M' (φ ⁻¹' M.accept) (φ ⁻¹' M.reject) s' f' L := by
      refine fun G => ⟨fun hG σ hσ => ⟨(hev G _ ((h G).1 hG) σ hσ).visits, ?_⟩,
        fun hG σ hσ => ⟨(hev G _ ((h G).2 hG) σ hσ).visits, ?_⟩⟩
      · rintro ⟨i, v, hv⟩
        obtain ⟨C, hC, hCv⟩ := hreach G σ hσ i v
        exact h.reach_notMem_reject ha hG hC v (hCv ▸ hv)
      · rintro ⟨i, v, hv⟩
        obtain ⟨C, hC, hCv⟩ := hreach G σ hσ i v
        exact h.reach_notMem_accept ha hG hC v (hCv ▸ hv)
    obtain ⟨M'', h₁, h₂, h₃⟩ := hflag.exists_halting hs'
    exact ⟨M'', h₁.trans hβ, h₂, h₃⟩
  · refine ⟨M', hβ, trivial, fun G => ⟨fun hG σ hσ => ?_, fun hG σ hσ => ?_⟩⟩
    · rw [hacc]; exact hev G _ ((h G).1 hG) σ hσ
    · rw [hrej]; exact hev G _ ((h G).2 hG) σ hσ

/-! ## The flag machine -/

open Classical in
/-- The machine `M` with a flag at each vertex: a vertex first raises its flag, and then, when no
neighbor has raised one, makes its move; in any case it lowers its flag. -/
private noncomputable abbrev flagged (M : DistMachine Λ) : DistMachine Λ where
  Q := M.Q × Bool
  finite := inferInstance
  β := M.β
  βpos := M.βpos
  init l := (M.init l, false)
  trans x N :=
    if x.2 then
      if Sees N (fun y => y.2 = true) then (x.1, false)
      else (M.trans x.1 (pushCount Prod.fst N), false)
    else (x.1, true)
  accept := Prod.fst ⁻¹' M.accept
  reject := Prod.fst ⁻¹' M.reject
  disjoint := M.disjoint.preimage _

/-- The vertices of `S` that make a move of `M`: they have a flag and no neighbor with one. -/
private def movers (C : G.graph.V → M.Q × Bool) (S : Set G.graph.V) : Set G.graph.V :=
  {v | v ∈ S ∧ (C v).2 = true ∧ ¬ ∃ w, G.graph.G.Adj v w ∧ (C w).2 = true}

private theorem flagged_step (C : G.graph.V → (flagged M).Q) (S : Set G.graph.V) (v : G.graph.V) :
    (step (flagged M) G C S v).1 = step M G (fun w => (C w).1) (movers C S) v ∧
    (v ∈ S → (step (flagged M) G C S v).2 = !(C v).2) ∧
    (v ∉ S → (step (flagged M) G C S v).2 = (C v).2) := by
  classical
  have hsees : Sees (neighborCount (flagged M) G C v) (fun y => y.2 = true) ↔
      ∃ w, G.graph.G.Adj v w ∧ (C w).2 = true := sees_iff
  have hpush : pushCount Prod.fst (neighborCount (flagged M) G C v) =
      neighborCount M G (fun w => (C w).1) v :=
    funext fun q => Fin.ext (pushCount_neighborCount (flagged M) (fun _ _ => rfl) q)
  by_cases hS : v ∈ S
  · rw [step_of_mem hS]
    by_cases hf : (C v).2 = true
    · by_cases hn : ∃ w, G.graph.G.Adj v w ∧ (C w).2 = true
      · rw [step_of_notMem fun h : v ∈ movers C S => h.2.2 hn]
        simp [hf, hsees.2 hn, hS]
      · rw [step_of_mem (show v ∈ movers C S from ⟨hS, hf, hn⟩), ← hpush]
        simp [hf, mt hsees.1 hn, hS]
    · rw [step_of_notMem fun h : v ∈ movers C S => hf h.2.1]
      simp [hf, hS]
  · rw [step_of_notMem hS, step_of_notMem fun h : v ∈ movers C S => hS h.1]
    exact ⟨rfl, fun h => absurd h hS, fun _ => rfl⟩

private theorem flagged_reach {C D : G.graph.V → (flagged M).Q}
    (h : Reach SelectionMode.liberal (flagged M) G C D) :
    Reach SelectionMode.exclusive M G (fun v => (C v).1) (fun v => (D v).1) := by
  induction h with
  | refl => exact Reach.refl _
  | @tail D E _ h ih =>
    obtain ⟨S, -, rfl⟩ := h
    refine ih.trans ?_
    rw [show (fun v => (step (flagged M) G D S v).1) =
      step M G (fun w => (D w).1) (movers D S) from funext fun v => (flagged_step D S v).1]
    exact reach_exclusive_of_indep _ _ fun v hv w hw hvw => hv.2.2 ⟨w, hvw, hw.2.1⟩

/-- All flags can be lowered. -/
private theorem flagged_lower (C : G.graph.V → (flagged M).Q) :
    ∃ D : G.graph.V → M.Q, Reach SelectionMode.liberal (flagged M) G C (fun v => (D v, false)) := by
  let S : Set G.graph.V := {v | (C v).2 = true}
  refine ⟨fun v => (step (flagged M) G C S v).1, ?_⟩
  have h : (fun v => ((step (flagged M) G C S v).1, false)) = step (flagged M) G C S := by
    funext v
    refine Prod.ext rfl ?_
    by_cases hv : v ∈ S
    · rw [(flagged_step C S v).2.1 hv, show (C v).2 = true from hv]; rfl
    · rw [(flagged_step C S v).2.2 hv]
      exact (Bool.eq_false_iff.2 hv).symm
  rw [h]
  exact reach_step (show Permitted SelectionMode.liberal S from trivial) C

private theorem flagged_simulates {C D : G.graph.V → M.Q}
    (h : Reach SelectionMode.exclusive M G C D) :
    Reach SelectionMode.liberal (flagged M) G (fun v => (C v, false)) (fun v => (D v, false)) := by
  classical
  induction h with
  | refl => exact Reach.refl _
  | @tail D E _ h ih =>
    obtain ⟨S, ⟨u, rfl⟩, rfl⟩ := h
    refine ih.trans ?_
    set C₀ : G.graph.V → (flagged M).Q := fun v => (D v, false) with hC₀
    set C₁ := step (flagged M) G C₀ {u} with hC₁
    have h1 : ∀ v, C₁ v = (D v, decide (v = u)) := by
      intro v
      obtain ⟨h1, h2, h3⟩ := flagged_step C₀ {u} v
      have h4 : v ∉ movers C₀ {u} := fun h => by simpa [hC₀] using h.2.1
      refine Prod.ext (by rw [hC₁, h1, step_of_notMem h4]) ?_
      by_cases hv : v = u
      · rw [hC₁, h2 hv]; simp [hC₀, hv]
      · rw [hC₁, h3 hv]; simp [hC₀, hv]
    have h2 : (fun v => (step M G D {u} v, false)) = step (flagged M) G C₁ {u} := by
      funext v
      obtain ⟨h4, h5, h6⟩ := flagged_step C₁ {u} v
      have h7 : movers C₁ {u} = {u} := by
        ext w
        constructor
        · exact fun h => h.1
        · rintro rfl
          refine ⟨rfl, by rw [h1]; simp, ?_⟩
          rintro ⟨x, hx, hx'⟩
          rw [h1] at hx'
          have : x = w := by simpa using hx'
          exact hx.ne this.symm
      refine Prod.ext ?_ ?_
      · rw [h4, h7, show (fun w => (C₁ w).1) = D from funext fun w => by rw [h1]]
      · by_cases hv : v = u
        · rw [h5 hv, h1]; simp [hv]
        · rw [h6 hv, h1]; simp [hv]
    rw [h2]
    exact (reach_step (show Permitted SelectionMode.liberal {u} from trivial) C₀).trans
      (reach_step (show Permitted SelectionMode.liberal {u} from trivial) C₁)

private theorem flagged_eventuallyIn {Y : Set M.Q}
    (h : ∀ σ ∈ fairSchedules SelectionMode.exclusive FairnessMode.strong G.graph.V,
      EventuallyIn (run M G σ) Y) :
    ∀ σ ∈ fairSchedules SelectionMode.liberal FairnessMode.strong G.graph.V,
      EventuallyIn (run (flagged M) G σ) (Prod.fst ⁻¹' Y) := by
  rw [strong_eventuallyIn_iff] at h ⊢
  intro C hC
  obtain ⟨D, hD⟩ := flagged_lower C
  obtain ⟨E, hE, hstab⟩ := h D (flagged_reach (hC.trans hD))
  exact ⟨fun v => (E v, false), hD.trans (flagged_simulates hE),
    fun F hF v => hstab _ (flagged_reach hF) v⟩

private theorem flagged_reachable (σ : ℕ → Set G.graph.V) (i : ℕ) (v : G.graph.V) :
    ∃ C, Reach SelectionMode.exclusive M G (initConfig M G) C ∧
      (run (flagged M) G σ i v).1 = C v :=
  ⟨fun v => (run (flagged M) G σ i v).1,
    flagged_reach (C := initConfig (flagged M) G) (D := run (flagged M) G σ i)
      (reach_run (s := SelectionMode.liberal) (fun _ => trivial) (Nat.zero_le i)), rfl⟩

/-- **From exclusive to liberal selection.** What a machine decides under exclusive selection and
strong fairness, a machine with the same counting bound and the same acceptance parameter decides
under liberal selection and strong fairness. -/
theorem Decides.liberal_of_exclusive {a : AcceptanceMode} (ha : MeetsAcceptance a M)
    {L : Set (LabeledGraph Λ)} (h : Decides M SelectionMode.exclusive FairnessMode.strong L) :
    ∃ M' : DistMachine Λ, M'.β = M.β ∧ MeetsAcceptance a M' ∧
      Decides M' SelectionMode.liberal FairnessMode.strong L :=
  Decides.of_simulation (M' := flagged M) (by simp) Prod.fst rfl rfl rfl
    (fun _ _ => flagged_eventuallyIn) (fun _ σ _ i v => flagged_reachable σ i v) ha h

/-! ## The lazy synchronizer -/

private theorem step_singleton [DecidableEq G.graph.V] (C : G.graph.V → M.Q) (v : G.graph.V) :
    step M G C {v} = Function.update C v (M.trans (C v) (neighborCount M G C v)) := by
  funext u
  by_cases hu : u = v
  · subst hu
    rw [step_of_mem (Set.mem_singleton u), Function.update_self]
  · rw [step_of_notMem hu, Function.update_of_ne hu]

/-- The state shown at clock value `c` by a tuple of current state, previous state, clock and
choice bit. -/
private def lazyRead {Q : Type} (c : ZMod 3) (x : Q × Q × ZMod 3 × Bool) : Q :=
  if x.2.2.1 = c then x.1 else x.2.1

open Classical in
/-- The lazy synchronizer of `M`: a synchronizer in which each vertex, before each round, chooses
whether to move or to stay. A vertex whose neighbors all show its own clock value first sets its
choice bit, and then moves; a vertex without choice bit that sees a neighbor one round ahead
skips the round. -/
private noncomputable abbrev lazySynchronizer (M : DistMachine Λ) : DistMachine Λ where
  Q := M.Q × M.Q × ZMod 3 × Bool
  finite := inferInstance
  β := M.β
  βpos := M.βpos
  init l := (M.init l, M.init l, 0, false)
  trans x N :=
    if Sees N (fun y => y.2.2.1 = x.2.2.1 - 1) then x
    else if x.2.2.2 then
      (M.trans x.1 (pushCount (lazyRead x.2.2.1) N), x.1, x.2.2.1 + 1, false)
    else if Sees N (fun y => y.2.2.1 = x.2.2.1 + 1) then (x.1, x.1, x.2.2.1 + 1, false)
    else (x.1, x.2.1, x.2.2.1, true)
  accept := Prod.fst ⁻¹' M.accept
  reject := Prod.fst ⁻¹' M.reject
  disjoint := M.disjoint.preimage _

/-- The vertex `v` waits for a slower neighbor. -/
private def Waits (C : G.graph.V → (lazySynchronizer M).Q) (v : G.graph.V) : Prop :=
  ∃ w, G.graph.G.Adj v w ∧ (C w).2.2.1 = (C v).2.2.1 - 1

/-- The vertex `v` sees a neighbor one round ahead. -/
private def SeesAhead (C : G.graph.V → (lazySynchronizer M).Q) (v : G.graph.V) : Prop :=
  ∃ w, G.graph.G.Adj v w ∧ (C w).2.2.1 = (C v).2.2.1 + 1

section LazySteps

variable [DecidableEq G.graph.V] {C : G.graph.V → M.Q × M.Q × ZMod 3 × Bool} {v : G.graph.V}

omit [DecidableEq G.graph.V] in
private theorem lazy_step_waits (h : Waits C v) : step (lazySynchronizer M) G C {v} = C := by
  classical
  have hs : Sees (neighborCount (lazySynchronizer M) G C v)
      (fun y => y.2.2.1 = (C v).2.2.1 - 1) := sees_iff.2 h
  rw [step_singleton]
  simp only [hs, ite_true, Function.update_eq_self]

private theorem lazy_step_active (h : ¬ Waits C v) (hb : (C v).2.2.2 = true) :
    step (lazySynchronizer M) G C {v} = Function.update C v
      (M.trans (C v).1 (neighborCount M G (fun w => lazyRead (C v).2.2.1 (C w)) v),
        (C v).1, (C v).2.2.1 + 1, false) := by
  have hs : ¬ Sees (neighborCount (lazySynchronizer M) G C v)
      (fun y => y.2.2.1 = (C v).2.2.1 - 1) := fun h' => h (sees_iff.1 h')
  have hp : pushCount (lazyRead (C v).2.2.1) (neighborCount (lazySynchronizer M) G C v) =
      neighborCount M G (fun w => lazyRead (C v).2.2.1 (C w)) v :=
    funext fun q => Fin.ext (pushCount_neighborCount (lazySynchronizer M) (fun _ _ => rfl) q)
  rw [step_singleton]
  simp only [hs, hb, ite_true, ite_false, hp]

private theorem lazy_step_idle (h : ¬ Waits C v) (hb : (C v).2.2.2 = false) (ha : SeesAhead C v) :
    step (lazySynchronizer M) G C {v} = Function.update C v
      ((C v).1, (C v).1, (C v).2.2.1 + 1, false) := by
  have hs : ¬ Sees (neighborCount (lazySynchronizer M) G C v)
      (fun y => y.2.2.1 = (C v).2.2.1 - 1) := fun h' => h (sees_iff.1 h')
  have hs' : Sees (neighborCount (lazySynchronizer M) G C v)
      (fun y => y.2.2.1 = (C v).2.2.1 + 1) := sees_iff.2 ha
  rw [step_singleton]
  simp only [hs, hb, hs', ite_true, ite_false, Bool.false_eq_true]

private theorem lazy_step_raise (h : ¬ Waits C v) (hb : (C v).2.2.2 = false)
    (ha : ¬ SeesAhead C v) :
    step (lazySynchronizer M) G C {v} = Function.update C v
      ((C v).1, (C v).2.1, (C v).2.2.1, true) := by
  have hs : ¬ Sees (neighborCount (lazySynchronizer M) G C v)
      (fun y => y.2.2.1 = (C v).2.2.1 - 1) := fun h' => h (sees_iff.1 h')
  have hs' : ¬ Sees (neighborCount (lazySynchronizer M) G C v)
      (fun y => y.2.2.1 = (C v).2.2.1 + 1) := fun h' => ha (sees_iff.1 h')
  rw [step_singleton]
  simp only [hs, hb, hs', ite_false, Bool.false_eq_true]

end LazySteps

/-! ## Soundness: every configuration is a cut through a run of the simulated machine -/

/-- Runs whose selections agree below the local times agree up to the local times. -/
private theorem runFrom_local {D₀ : G.graph.V → M.Q} {S S' : ℕ → Set G.graph.V} {τ : G.graph.V → ℕ}
    (hlip : ∀ v w, G.graph.G.Adj v w → τ w ≤ τ v + 1)
    (hS : ∀ t u, t < τ u → (u ∈ S t ↔ u ∈ S' t)) (t : ℕ) :
    ∀ u, t ≤ τ u → runFrom M G D₀ S t u = runFrom M G D₀ S' t u := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro u hu
    have h1 := ih u (by omega)
    have h2 : ∀ w, G.graph.G.Adj u w → runFrom M G D₀ S t w = runFrom M G D₀ S' t w := by
      intro w hw
      have := hlip w u hw.symm
      exact ih w (by omega)
    rw [runFrom_succ, runFrom_succ]
    by_cases hm : u ∈ S t
    · rw [step_of_mem hm, step_of_mem ((hS t u hu).1 hm), h1, neighborCount_congr h2]
    · rw [step_of_notMem hm, step_of_notMem fun h => hm ((hS t u hu).2 h), h1]

/-- The configuration `C` of the lazy synchronizer shows, at the local times `τ`, the run of `M`
from `D₀` under the selections `S`. -/
private structure Cut (M : DistMachine Λ) (G : LabeledGraph Λ) (D₀ : G.graph.V → M.Q) (c₀ : ZMod 3)
    (S : ℕ → Set G.graph.V) (τ : G.graph.V → ℕ) (C : G.graph.V → (lazySynchronizer M).Q) :
    Prop where
  clocks : Clocks G c₀ τ (fun v => (C v).2.2.1)
  cur : ∀ v, (C v).1 = runFrom M G D₀ S (τ v) v
  prev : ∀ v, 1 ≤ τ v → (C v).2.1 = runFrom M G D₀ S (τ v - 1) v

section Cut

variable [DecidableEq G.graph.V] {D₀ : G.graph.V → M.Q} {c₀ : ZMod 3} {S : ℕ → Set G.graph.V}
  {τ : G.graph.V → ℕ} {C : G.graph.V → M.Q × M.Q × ZMod 3 × Bool} {v : G.graph.V}

private theorem Cut.raise (h : Cut M G D₀ c₀ S τ C) (v : G.graph.V) (b : Bool) :
    Cut M G D₀ c₀ S τ (Function.update C v ((C v).1, (C v).2.1, (C v).2.2.1, b)) := by
  have h1 : ∀ u, (Function.update C v ((C v).1, (C v).2.1, (C v).2.2.1, b) u).1 = (C u).1 ∧
      (Function.update C v ((C v).1, (C v).2.1, (C v).2.2.1, b) u).2.1 = (C u).2.1 ∧
      (Function.update C v ((C v).1, (C v).2.1, (C v).2.2.1, b) u).2.2.1 = (C u).2.2.1 := by
    intro u
    by_cases hu : u = v
    · subst hu; simp
    · simp [Function.update_of_ne hu]
  refine ⟨?_, fun u => ?_, fun u hu => ?_⟩
  · rw [show (fun u => (Function.update C v ((C v).1, (C v).2.1, (C v).2.2.1, b) u).2.2.1) =
      fun u => (C u).2.2.1 from funext fun u => (h1 u).2.2]
    exact h.clocks
  · rw [(h1 u).1, h.cur u]
  · rw [(h1 u).2.1, h.prev u hu]

private theorem Cut.commit (h : Cut M G D₀ c₀ S τ C) (hw : ¬ Waits C v) (active : Bool) :
    ∃ S', Cut M G D₀ c₀ S' (Function.update τ v (τ v + 1)) (Function.update C v
      (if active then M.trans (C v).1
          (neighborCount M G (fun w => lazyRead (C v).2.2.1 (C w)) v) else (C v).1,
        (C v).1, (C v).2.2.1 + 1, false)) := by
  classical
  set x : (lazySynchronizer M).Q := (if active then M.trans (C v).1
    (neighborCount M G (fun w => lazyRead (C v).2.2.1 (C w)) v) else (C v).1,
      (C v).1, (C v).2.2.1 + 1, false) with hx
  have hfree : ∀ w, G.graph.G.Adj v w → (C w).2.2.1 ≠ (C v).2.2.1 - 1 :=
    fun w hvw hc => hw ⟨w, hvw, hc⟩
  let S' : ℕ → Set G.graph.V := fun t =>
    if t = τ v then (if active then insert v (S t) else S t \ {v}) else S t
  have hloc : ∀ t u, t ≤ τ u → runFrom M G D₀ S t u = runFrom M G D₀ S' t u := by
    refine runFrom_local h.clocks.lip fun t u htu => ?_
    by_cases ht : t = τ v
    · have huv : u ≠ v := by rintro rfl; omega
      cases active <;> simp [S', ht, huv]
    · simp [S', ht]
  have hnbr : ∀ w, G.graph.G.Adj v w →
      lazyRead (C v).2.2.1 (C w) = runFrom M G D₀ S' (τ v) w := by
    intro w hvw
    rcases h.clocks.of_free hfree hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [lazyRead, ite_eq_left h2, h.cur w, h1]
      exact hloc _ _ h1.ge
    · rw [lazyRead, ite_eq_right (by rw [h2]; exact zmod3_ne_add_one _), h.prev w (by omega), h1,
        Nat.add_sub_cancel]
      exact hloc _ _ (by omega)
  refine ⟨S', ?_, fun u => ?_, fun u hu => ?_⟩
  · have h1 := h.clocks.advance {v} (by rintro _ rfl; exact hfree)
    have h2 : (fun u => (Function.update C v x u).2.2.1) =
        fun u => if u ∈ ({v} : Set G.graph.V) then (C u).2.2.1 + 1 else (C u).2.2.1 := by
      funext u
      by_cases hu : u = v
      · subst hu; simp [hx]
      · simp [hu]
    have h3 : Function.update τ v (τ v + 1) =
        fun u => if u ∈ ({v} : Set G.graph.V) then τ u + 1 else τ u := by
      funext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    rw [h2, h3]
    convert h1
  · by_cases hu : u = v
    · subst hu
      rw [Function.update_self, Function.update_self, runFrom_succ, hx]
      cases active
      · rw [step_of_notMem (by simp [S']), ← hloc _ _ le_rfl, ← h.cur u]
        rfl
      · rw [step_of_mem (by simp [S']), ← hloc _ _ le_rfl, ← h.cur u,
          ← neighborCount_congr hnbr]
        rfl
    · rw [Function.update_of_ne hu, Function.update_of_ne hu, h.cur u]
      exact hloc _ _ le_rfl
  · by_cases huv : u = v
    · subst huv
      rw [Function.update_self, Function.update_self, Nat.add_sub_cancel, ← hloc _ _ le_rfl,
        ← h.cur u]
    · rw [Function.update_of_ne huv] at hu ⊢
      rw [Function.update_of_ne huv, h.prev u hu]
      exact hloc _ _ (by omega)

omit [DecidableEq G.graph.V] in
private theorem Cut.step (h : Cut M G D₀ c₀ S τ C) (v : G.graph.V) :
    ∃ S' τ', Cut M G D₀ c₀ S' τ' (step (lazySynchronizer M) G C {v}) := by
  classical
  by_cases hw : Waits C v
  · rw [lazy_step_waits hw]; exact ⟨S, τ, h⟩
  · cases hb : (C v).2.2.2
    · by_cases ha : SeesAhead C v
      · rw [lazy_step_idle hw hb ha]
        obtain ⟨S', hS'⟩ := h.commit hw false
        exact ⟨S', _, hS'⟩
      · rw [lazy_step_raise hw hb ha]
        exact ⟨S, τ, h.raise v true⟩
    · rw [lazy_step_active hw hb]
      obtain ⟨S', hS'⟩ := h.commit hw true
      exact ⟨S', _, hS'⟩

omit [DecidableEq G.graph.V] in
private theorem Cut.reach (h : Cut M G D₀ c₀ S τ C) {E : G.graph.V → (lazySynchronizer M).Q}
    (hE : Reach SelectionMode.exclusive (lazySynchronizer M) G C E) :
    ∃ S' τ', Cut M G D₀ c₀ S' τ' E := by
  induction hE with
  | refl => exact ⟨S, τ, h⟩
  | tail _ hstep ih =>
    obtain ⟨S', τ', h'⟩ := ih
    obtain ⟨T, ⟨v, rfl⟩, rfl⟩ := hstep
    exact h'.step v

/-- A vertex that waits for nobody can finish its round. -/
private theorem Cut.advance (h : Cut M G D₀ c₀ S τ C) (hw : ¬ Waits C v) :
    ∃ S' E, Reach SelectionMode.exclusive (lazySynchronizer M) G C E ∧
      Cut M G D₀ c₀ S' (Function.update τ v (τ v + 1)) E ∧ (E v).2.2.2 = false ∧
      ∀ u ≠ v, E u = C u := by
  have hall : ∀ C : G.graph.V → (lazySynchronizer M).Q,
      Reach SelectionMode.exclusive (lazySynchronizer M) G C
        (Cslib.DistributedAutomataSchedulers.step (lazySynchronizer M) G C {v}) :=
    fun C => reach_step (show Permitted SelectionMode.exclusive {v} from ⟨v, rfl⟩) C
  have hactive : ∀ C : G.graph.V → (lazySynchronizer M).Q, Cut M G D₀ c₀ S τ C → ¬ Waits C v →
      (C v).2.2.2 = true → ∃ S' E, Reach SelectionMode.exclusive (lazySynchronizer M) G C E ∧
      Cut M G D₀ c₀ S' (Function.update τ v (τ v + 1)) E ∧ (E v).2.2.2 = false ∧
      ∀ u ≠ v, E u = C u := by
    intro C h hw hb
    obtain ⟨S', hS'⟩ := h.commit hw true
    refine ⟨S', _, hall C, ?_, ?_, ?_⟩
    · rw [lazy_step_active hw hb]; exact hS'
    · rw [lazy_step_active hw hb]; simp
    · intro u hu
      rw [lazy_step_active hw hb, Function.update_of_ne hu]
  cases hb : (C v).2.2.2
  · by_cases ha : SeesAhead C v
    · obtain ⟨S', hS'⟩ := h.commit hw false
      refine ⟨S', _, hall C, ?_, ?_, ?_⟩
      · rw [lazy_step_idle hw hb ha]; exact hS'
      · rw [lazy_step_idle hw hb ha]; simp
      · intro u hu
        rw [lazy_step_idle hw hb ha, Function.update_of_ne hu]
    · have hr := lazy_step_raise hw hb ha
      set C₁ := Cslib.DistributedAutomataSchedulers.step (lazySynchronizer M) G C {v} with hC₁
      have hv : C₁ v = ((C v).1, (C v).2.1, (C v).2.2.1, true) := by rw [hr]; simp
      have hu : ∀ u ≠ v, C₁ u = C u := fun u hu => by rw [hr, Function.update_of_ne hu]
      have hw₁ : ¬ Waits C₁ v := by
        rintro ⟨w, hvw, hc⟩
        rw [hv, hu w hvw.ne'] at hc
        exact hw ⟨w, hvw, hc⟩
      obtain ⟨S', E, h1, h2, h3, h4⟩ :=
        hactive C₁ (by rw [hr]; exact h.raise v true) hw₁ (by rw [hv])
      exact ⟨S', E, (hall C).trans h1, h2, h3, fun u hu' => (h4 u hu').trans (hu u hu')⟩
  · exact hactive C h hw hb

end Cut

/-! ## Completeness: every step of the simulated machine can be played -/

/-- The configuration in which all vertices show the clock value `c` and no choice bit. -/
private def flat (D p : G.graph.V → M.Q) (c : ZMod 3) : G.graph.V → (lazySynchronizer M).Q :=
  fun v => (D v, p v, c, false)

/-- All vertices can be brought to the same local time. -/
private theorem Cut.flatten {D₀ : G.graph.V → M.Q} {c₀ : ZMod 3} {S : ℕ → Set G.graph.V}
    {τ : G.graph.V → ℕ} {C : G.graph.V → (lazySynchronizer M).Q} (h : Cut M G D₀ c₀ S τ C) :
    ∃ D p c, Reach SelectionMode.liberal M G D₀ D ∧
      Reach SelectionMode.exclusive (lazySynchronizer M) G C (flat D p c) := by
  classical
  have := Fintype.ofFinite G.graph.V
  let T := Finset.univ.sup τ + 1
  have hT : ∀ v, τ v < T := fun v => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))
  suffices key : ∀ n, ∀ S τ C, Cut M G D₀ c₀ S τ C →
      (∀ v, τ v ≤ T ∧ (τ v = T → (C v).2.2.2 = false)) → ∑ v, (T - τ v) = n →
      ∃ D p c, Reach SelectionMode.liberal M G D₀ D ∧
        Reach SelectionMode.exclusive (lazySynchronizer M) G C (flat D p c) from
    key _ S τ C h (fun v => ⟨(hT v).le, fun h => absurd h (hT v).ne⟩) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S τ C h hbd hsum
    obtain ⟨v, hv⟩ := Finite.exists_min τ
    by_cases hvT : τ v = T
    · have hall : ∀ u, τ u = T := fun u => le_antisymm (hbd u).1 (hvT ▸ hv u)
      refine ⟨runFrom M G D₀ S T, fun u => (C u).2.1, c₀ + T,
        reach_runFrom (s := SelectionMode.liberal) (fun _ => trivial) _ _, ?_⟩
      have hC : C = flat (runFrom M G D₀ S T) (fun u => (C u).2.1) (c₀ + T) := by
        funext u
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
        · rw [h.cur u, hall u]; rfl
        · have := h.clocks.clk_eq u
          rw [hall u] at this
          exact this
        · exact (hbd u).2 (hall u)
      rw [← hC]
      exact Reach.refl _
    · have hw : ¬ Waits C v := by
        rintro ⟨w, hvw, hc⟩
        exact h.clocks.free_of_le (fun w _ => hv w) w hvw hc
      have hlt : τ v < T := lt_of_le_of_ne (hbd v).1 hvT
      obtain ⟨S', E, hreach, hcut, hbit, hne⟩ := h.advance hw
      obtain ⟨D, p, c, hD, hE⟩ := ih (∑ u, (T - Function.update τ v (τ v + 1) u)) (by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases hu : u = v
          · subst hu; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hu]
        · rw [Function.update_self]; omega) S' _ E hcut (fun u => by
          by_cases hu : u = v
          · subst hu; rw [Function.update_self]; exact ⟨hlt, fun _ => hbit⟩
          · rw [Function.update_of_ne hu, hne u hu]; exact hbd u) rfl
      exact ⟨D, p, c, hD, hreach.trans hE⟩

/-- One liberal step of `M` from a flat configuration. -/
private theorem lazy_simulates_step (D p : G.graph.V → M.Q) (c : ZMod 3) (A : Set G.graph.V) :
    ∃ p' c', Reach SelectionMode.exclusive (lazySynchronizer M) G (flat D p c)
      (flat (step M G D A) p' c') := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨p, c, by rw [step_empty]; exact Reach.refl _⟩
  have hall : ∀ (C : G.graph.V → (lazySynchronizer M).Q) (v : G.graph.V),
      Reach SelectionMode.exclusive (lazySynchronizer M) G C
        (step (lazySynchronizer M) G C {v}) :=
    fun C v => reach_step (show Permitted SelectionMode.exclusive {v} from ⟨v, rfl⟩) C
  -- the vertices of `A` set their choice bits
  let raised : Set G.graph.V → G.graph.V → (lazySynchronizer M).Q :=
    fun B v => (D v, p v, c, decide (v ∈ B))
  have h1 : ∀ B : Set G.graph.V,
      Reach SelectionMode.exclusive (lazySynchronizer M) G (flat D p c) (raised B) := by
    intro B
    induction B, B.toFinite using Set.Finite.induction_on with
    | empty =>
      rw [show raised ∅ = flat D p c from funext fun v => by simp [raised, flat]]
      exact Reach.refl _
    | @insert v B hv _ ih =>
      refine ih.trans ?_
      have hstep : step (lazySynchronizer M) G (raised B) {v} = raised (insert v B) := by
        rw [lazy_step_raise]
        · funext u
          by_cases hu : u = v
          · subst hu; simp [raised]
          · simp [raised, hu]
        · rintro ⟨w, -, hc⟩
          exact zmod3_ne_add_one (c - 1) (by rw [sub_add_cancel]; exact hc)
        · simp [raised, hv]
        · rintro ⟨w, -, hc⟩
          exact zmod3_ne_add_one c hc.symm
      rw [← hstep]
      exact hall _ v
  -- the vertices finish the round, one after the other
  let mid : Set G.graph.V → G.graph.V → (lazySynchronizer M).Q :=
    fun K v => if v ∈ K then (step M G D A v, D v, c + 1, false)
      else (D v, p v, c, decide (v ∈ A))
  have h2 : ∀ (K : Set G.graph.V) (v : G.graph.V), v ∉ K →
      (v ∈ A ∨ ∃ w ∈ K, G.graph.G.Adj v w) →
      Reach SelectionMode.exclusive (lazySynchronizer M) G (mid K) (mid (insert v K)) := by
    intro K v hv hvA
    have hmv : mid K v = (D v, p v, c, decide (v ∈ A)) := by simp [mid, hv]
    have hw : ¬ Waits (mid K) v := by
      rintro ⟨w, -, hc⟩
      rw [hmv] at hc
      by_cases hwK : w ∈ K
      · simp only [mid, hwK, ite_true] at hc
        exact zmod3_add_one_ne_sub_one c hc
      · simp only [mid, hwK, ite_false] at hc
        exact zmod3_ne_add_one (c - 1) (by rw [sub_add_cancel]; exact hc)
    have hread : ∀ w, lazyRead c (mid K w) = D w := by
      intro w
      by_cases hwK : w ∈ K
      · simp [mid, hwK, lazyRead]
      · simp [mid, hwK, lazyRead]
    have hfin : ∀ q, q = step M G D A v →
        Function.update (mid K) v (q, D v, c + 1, false) = mid (insert v K) := by
      rintro q rfl
      funext u
      by_cases hu : u = v
      · subst hu; simp [mid]
      · simp [mid, hu]
    have hstep : step (lazySynchronizer M) G (mid K) {v} = mid (insert v K) := by
      by_cases hmem : v ∈ A
      · rw [lazy_step_active hw (by rw [hmv]; simp [hmem]), hmv]
        refine hfin _ ?_
        rw [step_of_mem hmem]
        simp only [hread]
      · obtain ⟨w, hwK, hvw⟩ := hvA.resolve_left hmem
        rw [lazy_step_idle hw (by rw [hmv]; simp [hmem])
          ⟨w, hvw, by rw [hmv]; simp [mid, hwK]⟩, hmv]
        exact hfin _ (step_of_notMem hmem).symm
    rw [← hstep]
    exact hall _ v
  have h3 : ∀ K ⊆ A, Reach SelectionMode.exclusive (lazySynchronizer M) G (mid ∅) (mid K) := by
    intro K
    induction K, K.toFinite using Set.Finite.induction_on with
    | empty => exact fun _ => Reach.refl _
    | @insert v K hv _ ih =>
      intro hK
      exact (ih fun u hu => hK (Set.mem_insert_of_mem v hu)).trans
        (h2 K v hv (Or.inl (hK (Set.mem_insert v K))))
  have h4 : Reach SelectionMode.exclusive (lazySynchronizer M) G (mid A) (mid Set.univ) := by
    obtain ⟨K, ⟨hAK, hK⟩, hmax⟩ := (Set.toFinite {K : Set G.graph.V | A ⊆ K ∧
      Reach SelectionMode.exclusive (lazySynchronizer M) G (mid A) (mid K)}).exists_maximal
        ⟨A, subset_rfl, Reach.refl _⟩
    by_cases hu : K = Set.univ
    · rw [← hu]; exact hK
    · exfalso
      obtain ⟨a, ha⟩ := hA
      obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hu
      obtain ⟨w, hw, v, hv, hwv⟩ :=
        G.connected.preconnected.exists_adj_of_mem_of_notMem (hAK ha) hz
      have h5 := hmax (y := insert v K) ⟨hAK.trans (Set.subset_insert v K),
        hK.trans (h2 K v hv (Or.inr ⟨w, hw, hwv.symm⟩))⟩ (Set.subset_insert v K)
      exact hv (h5 (Set.mem_insert v K))
  refine ⟨D, c + 1, (h1 A).trans ?_⟩
  rw [show raised A = mid ∅ from funext fun v => by simp [raised, mid],
    show flat (step M G D A) D (c + 1) = mid Set.univ from funext fun v => by simp [flat, mid]]
  exact (h3 A subset_rfl).trans h4

private theorem lazy_simulates {D E : G.graph.V → M.Q} (h : Reach SelectionMode.liberal M G D E)
    (p : G.graph.V → M.Q) (c : ZMod 3) :
    ∃ p' c', Reach SelectionMode.exclusive (lazySynchronizer M) G (flat D p c) (flat E p' c') := by
  induction h with
  | refl => exact ⟨p, c, Reach.refl _⟩
  | tail _ h ih =>
    obtain ⟨p', c', h'⟩ := ih
    obtain ⟨A, -, rfl⟩ := h
    obtain ⟨p'', c'', h''⟩ := lazy_simulates_step _ p' c' A
    exact ⟨p'', c'', h'.trans h''⟩

private theorem cut_flat (D p : G.graph.V → M.Q) (c : ZMod 3) :
    Cut M G D c (fun _ => ∅) (fun _ => 0) (flat D p c) :=
  ⟨⟨fun _ _ _ => by simp, fun _ => by simp [flat]⟩, fun _ => rfl, fun _ h => by simp at h⟩

private theorem lazy_reach_cur {D p : G.graph.V → M.Q} {c : ZMod 3}
    {E : G.graph.V → (lazySynchronizer M).Q}
    (hE : Reach SelectionMode.exclusive (lazySynchronizer M) G (flat D p c) E) (v : G.graph.V) :
    ∃ F, Reach SelectionMode.liberal M G D F ∧ (E v).1 = F v := by
  classical
  obtain ⟨S, τ, h⟩ := (cut_flat D p c).reach hE
  exact ⟨_, reach_runFrom (s := SelectionMode.liberal) (fun _ => trivial) _ _, h.cur v⟩

private theorem lazy_eventuallyIn {Y : Set M.Q}
    (h : ∀ σ ∈ fairSchedules SelectionMode.liberal FairnessMode.strong G.graph.V,
      EventuallyIn (run M G σ) Y) :
    ∀ σ ∈ fairSchedules SelectionMode.exclusive FairnessMode.strong G.graph.V,
      EventuallyIn (run (lazySynchronizer M) G σ) (Prod.fst ⁻¹' Y) := by
  classical
  rw [strong_eventuallyIn_iff] at h ⊢
  intro C hC
  have hC' : Reach SelectionMode.exclusive (lazySynchronizer M) G
      (flat (initConfig M G) (initConfig M G) 0) C := hC
  obtain ⟨S, τ, hcut⟩ := (cut_flat _ _ _).reach hC'
  obtain ⟨D, p, c, hD, hflat⟩ := hcut.flatten
  obtain ⟨E, hE, hstab⟩ := h D hD
  obtain ⟨p', c', hsim⟩ := lazy_simulates hE p c
  refine ⟨_, hflat.trans hsim, fun F hF v => ?_⟩
  obtain ⟨F', hF', hv⟩ := lazy_reach_cur hF v
  change (F v).1 ∈ Y
  rw [hv]
  exact hstab _ hF' v

private theorem lazy_reachable {σ : ℕ → Set G.graph.V}
    (hσ : ∀ i, Permitted SelectionMode.exclusive (σ i)) (i : ℕ) (v : G.graph.V) :
    ∃ C, Reach SelectionMode.liberal M G (initConfig M G) C ∧
      (run (lazySynchronizer M) G σ i v).1 = C v :=
  lazy_reach_cur (p := initConfig M G) (c := 0) (reach_run hσ (Nat.zero_le i)) v

/-- **From liberal to exclusive selection.** What a machine decides under liberal selection and
strong fairness, a machine with the same counting bound and the same acceptance parameter decides
under exclusive selection and strong fairness. -/
theorem Decides.exclusive_of_liberal {a : AcceptanceMode} (ha : MeetsAcceptance a M)
    {L : Set (LabeledGraph Λ)} (h : Decides M SelectionMode.liberal FairnessMode.strong L) :
    ∃ M' : DistMachine Λ, M'.β = M.β ∧ MeetsAcceptance a M' ∧
      Decides M' SelectionMode.exclusive FairnessMode.strong L :=
  Decides.of_simulation (M' := lazySynchronizer M) (by simp) Prod.fst rfl rfl rfl
    (fun _ _ => lazy_eventuallyIn) (fun _ _ hσ i v => lazy_reachable (fair_permitted hσ) i v) ha h

end Cslib.DistributedAutomataSchedulers
