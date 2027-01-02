/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Defs
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic

/-!
# Runs of distributed machines under the permitted schedules

A run of a distributed machine on a labeled graph is determined by its sequence of selections. This
module writes steps and runs as functions of the selections (`step`, `run`), collects the schedules
that a selection mode and a fairness mode permit (`fairSchedules`), and describes the classes of
distributed automata by machines alone.

## Main results

* `exists_strong_prefix`: every finite sequence of permitted selections begins a strongly fair
  schedule.
* `mem_classPower_iff`: a class contains a language exactly when a machine meeting its detection and
  acceptance parameters decides the language under the permitted schedules.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type}

/-- The vertex type of a labeled graph is finite. -/
instance instFiniteVertices (G : LabeledGraph Λ) : Finite G.graph.V := G.graph.fin

/-- The state type of a distributed machine is finite. -/
instance instFiniteStates (M : DistMachine Λ) : Finite M.Q := M.finite

/-- A labeled graph has at least one vertex, since it is connected. -/
instance instNonemptyVertices (G : LabeledGraph Λ) : Nonempty G.graph.V := G.connected.nonempty

/-! ## Steps and runs as functions -/

open Classical in
/-- The configuration reached from the configuration `C` in one step in which exactly the vertices
of `S` move: a vertex of `S` moves to the transition of its state and neighborhood count, and every
other vertex keeps its state. -/
noncomputable def step (M : DistMachine Λ) (G : LabeledGraph Λ) (C : G.graph.V → M.Q)
    (S : Set G.graph.V) : G.graph.V → M.Q :=
  fun v => if v ∈ S then M.trans (C v) (neighborCount M G C v) else C v

/-- The sequence of configurations that starts from `C` and whose step number `i` moves the vertices
of `σ i`. -/
noncomputable def runFrom (M : DistMachine Λ) (G : LabeledGraph Λ) (C : G.graph.V → M.Q)
    (σ : ℕ → Set G.graph.V) : ℕ → G.graph.V → M.Q
  | 0 => C
  | i + 1 => step M G (runFrom M G C σ i) (σ i)

/-- The initial configuration: every vertex is in the initial state of its label. -/
def initConfig (M : DistMachine Λ) (G : LabeledGraph Λ) : G.graph.V → M.Q :=
  fun v => M.init (G.labeling v)

/-- The run of `M` on `G` from the initial configuration under the sequence of selections `σ`. -/
noncomputable def run (M : DistMachine Λ) (G : LabeledGraph Λ) (σ : ℕ → Set G.graph.V) :
    ℕ → G.graph.V → M.Q :=
  runFrom M G (initConfig M G) σ

section Steps

variable {M : DistMachine Λ} {G : LabeledGraph Λ}

/-- In a step under the selection `S`, a vertex of `S` moves to the transition of its state and
neighborhood count. -/
theorem step_of_mem {C : G.graph.V → M.Q} {S : Set G.graph.V} {v : G.graph.V} (h : v ∈ S) :
    step M G C S v = M.trans (C v) (neighborCount M G C v) := by
  simp [step, h]

/-- In a step under the selection `S`, a vertex outside `S` keeps its state. -/
theorem step_of_notMem {C : G.graph.V → M.Q} {S : Set G.graph.V} {v : G.graph.V} (h : v ∉ S) :
    step M G C S v = C v := by
  simp [step, h]

private theorem stepsTo_iff {C D : G.graph.V → M.Q} {S : Set G.graph.V} :
    StepsTo M G C D S ↔ D = step M G C S := by
  constructor
  · rintro ⟨h1, h2⟩
    funext v
    by_cases hv : v ∈ S
    · rw [h1 v hv, step_of_mem hv]
    · rw [h2 v hv, step_of_notMem hv]
  · rintro rfl
    exact ⟨fun v hv => step_of_mem hv, fun v hv => step_of_notMem hv⟩

/-- A run from the configuration `C` starts at `C`. -/
@[simp] theorem runFrom_zero (C : G.graph.V → M.Q) (σ : ℕ → Set G.graph.V) :
    runFrom M G C σ 0 = C := rfl

/-- A run from the configuration `C` goes from time `i` to time `i + 1` by the step in which the
vertices of `σ i` move. -/
theorem runFrom_succ (C : G.graph.V → M.Q) (σ : ℕ → Set G.graph.V) (i : ℕ) :
    runFrom M G C σ (i + 1) = step M G (runFrom M G C σ i) (σ i) := rfl

/-- The run of `M` on `G` starts at the initial configuration. -/
theorem run_zero (σ : ℕ → Set G.graph.V) : run M G σ 0 = initConfig M G := rfl

/-- The run of `M` on `G` goes from time `i` to time `i + 1` by the step in which the vertices of
`σ i` move. -/
theorem run_succ (σ : ℕ → Set G.graph.V) (i : ℕ) :
    run M G σ (i + 1) = step M G (run M G σ i) (σ i) := rfl

/-- A run of `i + j` steps from `C` is a run of `i` steps from `C`, followed by a run of `j` steps
from the configuration reached, under the selections from time `i` on. -/
theorem runFrom_add (C : G.graph.V → M.Q) (σ : ℕ → Set G.graph.V) (i j : ℕ) :
    runFrom M G C σ (i + j) = runFrom M G (runFrom M G C σ i) (fun k => σ (i + k)) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, runFrom_succ, ih, runFrom_succ]

/-- If two sequences of selections agree before time `n`, the runs from `C` under them are in the
same configuration at time `n`. -/
theorem runFrom_congr {C : G.graph.V → M.Q} {σ τ : ℕ → Set G.graph.V} {n : ℕ}
    (h : ∀ i < n, σ i = τ i) : runFrom M G C σ n = runFrom M G C τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runFrom_succ, runFrom_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n n.lt_succ_self]

/-- If two sequences of selections agree before time `n`, the runs of `M` on `G` under them are in
the same configuration at time `n`. -/
theorem run_congr {σ τ : ℕ → Set G.graph.V} {n : ℕ} (h : ∀ i < n, σ i = τ i) :
    run M G σ n = run M G τ n :=
  runFrom_congr h

private theorem inducedBy_iff {ρ : ℕ → G.graph.V → M.Q} {σ : ℕ → Set G.graph.V} :
    InducedBy M G ρ σ ↔ ρ = run M G σ := by
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    funext i
    induction i with
    | zero => exact funext h0
    | succ i ih => rw [stepsTo_iff.1 (h i), ih, run_succ]
  · rintro rfl
    exact ⟨⟨fun v => rfl, fun i => ⟨σ i, stepsTo_iff.2 rfl⟩⟩, fun i => stepsTo_iff.2 rfl⟩

end Steps

/-! ## Permitted selections and fair schedules -/

/-- The selections permitted by a selection mode: only the set of all vertices when synchronous, all
sets when liberal, and exactly the singletons when exclusive. -/
def Permitted (s : SelectionMode) {V : Type} (S : Set V) : Prop :=
  match s with
  | SelectionMode.synchronous => S = Set.univ
  | SelectionMode.liberal => True
  | SelectionMode.exclusive => ∃ v, S = {v}

/-- The schedules on the vertex type `V` permitted by a selection mode and a fairness mode. All
selections are permitted ones; under weak fairness every vertex is selected infinitely often, and
under strong fairness every nonempty finite sequence of permitted selections occurs infinitely often
as a block of consecutive selections. -/
def fairSchedules (s : SelectionMode) (f : FairnessMode) (V : Type) : Set (ℕ → Set V) :=
  match f with
  | FairnessMode.weak => {σ | (∀ v, Set.Infinite {i | v ∈ σ i}) ∧ ∀ i, Permitted s (σ i)}
  | FairnessMode.strong => {σ | (∀ i, Permitted s (σ i)) ∧
      ∀ (n : ℕ) (T : Fin (n + 1) → Set V), (∀ i, Permitted s (T i)) →
        Set.Infinite {j | ∀ i, σ (j + i.val) = T i}}

/-- Every vertex belongs to a selection permitted by the selection mode `s`. -/
theorem exists_permitted_mem (s : SelectionMode) {V : Type} (v : V) :
    ∃ S : Set V, Permitted s S ∧ v ∈ S := by
  cases s
  · exact ⟨Set.univ, rfl, trivial⟩
  · exact ⟨Set.univ, trivial, trivial⟩
  · exact ⟨{v}, ⟨v, rfl⟩, rfl⟩

/-- Every selection of a schedule permitted by the selection mode `s` and the fairness mode `f` is
itself permitted by `s`. -/
theorem fair_permitted {s : SelectionMode} {f : FairnessMode} {V : Type} {σ : ℕ → Set V}
    (h : σ ∈ fairSchedules s f V) (i : ℕ) : Permitted s (σ i) := by
  cases f
  · exact h.2 i
  · exact h.1 i

private theorem fair_infinite {s : SelectionMode} {f : FairnessMode} {V : Type} {σ : ℕ → Set V}
    (h : σ ∈ fairSchedules s f V) (v : V) : Set.Infinite {i | v ∈ σ i} := by
  cases f
  · exact h.1 v
  · obtain ⟨S, hS, hv⟩ := exists_permitted_mem s v
    refine (h.2 0 (fun _ => S) fun _ => hS).mono fun j hj => ?_
    have := hj 0
    simp only [Fin.val_zero, Nat.add_zero] at this
    simpa [this] using hv

/-- A schedule permitted by a selection mode and any fairness mode is permitted by the same
selection mode and weak fairness. -/
theorem fair_weak {s : SelectionMode} {f : FairnessMode} {V : Type} {σ : ℕ → Set V}
    (h : σ ∈ fairSchedules s f V) : σ ∈ fairSchedules s FairnessMode.weak V :=
  ⟨fair_infinite h, fair_permitted h⟩

/-- A permitted schedule selects every vertex at arbitrarily late times. -/
theorem fair_exists_ge {s : SelectionMode} {f : FairnessMode} {V : Type} {σ : ℕ → Set V}
    (h : σ ∈ fairSchedules s f V) (v : V) (n : ℕ) : ∃ i ≥ n, v ∈ σ i := by
  obtain ⟨i, hi, hn⟩ := (fair_infinite h v).exists_gt n
  exact ⟨i, hn.le, hi⟩

/-- On a finite nonempty set of vertices, every finite sequence of permitted selections is the
beginning of a strongly fair schedule. -/
theorem exists_strong_prefix (s : SelectionMode) {V : Type} [Finite V] [Nonempty V]
    (w : ℕ → Set V) (n : ℕ) (hw : ∀ i < n, Permitted s (w i)) :
    ∃ σ ∈ fairSchedules s FairnessMode.strong V, ∀ i < n, σ i = w i := by
  classical
  let A : Type := {S : Set V // Permitted s S}
  obtain ⟨S₀, hS₀, -⟩ := exists_permitted_mem s (Classical.arbitrary V)
  let a₀ : A := ⟨S₀, hS₀⟩
  have : Countable A := Finite.to_countable
  have : Nonempty (List A) := ⟨[]⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (List A)
  let e : ℕ → List A := fun k => g k.unpair.1
  let τ : ℕ → A := fun i => (e i.sqrt).getD (i - i.sqrt * i.sqrt) a₀
  refine ⟨fun i => if i < n then w i else (τ i).1, ⟨fun i => ?_, fun m T hT => ?_⟩,
    fun i hi => by simp [hi]⟩
  · by_cases hi : i < n
    · simpa [hi] using hw i hi
    · simpa [hi] using (τ i).2
  · obtain ⟨c, hc⟩ := hg (List.ofFn fun i => (⟨T i, hT i⟩ : A))
    have key : ∀ k : ℕ, n ≤ k → m ≤ k → e k = List.ofFn (fun i => (⟨T i, hT i⟩ : A)) →
        k * k ∈ {j | ∀ i : Fin (m + 1),
          (fun i => if i < n then w i else (τ i).1) (j + i.val) = T i} := by
      intro k hnk hmk hek i
      have hi : i.val ≤ k + k := by have := i.2; omega
      have hlt : ¬ (k * k + i.val < n) := by nlinarith
      have hsq : (k * k + i.val).sqrt = k := Nat.sqrt_add_eq k hi
      simp only [hlt, ite_false, τ, hsq, hek, Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, -List.ofFn_succ, Nat.lt_succ_iff.1 i.2]
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    let k := Nat.pair c (max B (max n m) + 1)
    have hk : max B (max n m) + 1 ≤ k := Nat.right_le_pair _ _
    have hBk : B + 1 ≤ k := by omega
    have hmem := key k (by omega) (by omega)
      (by simp only [e, k, Nat.unpair_pair]; exact hc)
    have := hB hmem
    nlinarith

/-- On a finite nonempty set of vertices, every selection mode and fairness mode permit some
schedule. -/
theorem fair_nonempty (s : SelectionMode) (f : FairnessMode) (V : Type) [Finite V] [Nonempty V] :
    (fairSchedules s f V).Nonempty := by
  obtain ⟨σ, hσ, -⟩ := exists_strong_prefix s (V := V) (fun _ => ∅) 0 (by simp)
  cases f
  · exact ⟨σ, fair_weak hσ⟩
  · exact ⟨σ, hσ⟩

/-! ## Classes through machines -/

/-- From some time on, every vertex is always in a state of `Y`. -/
def EventuallyIn {V Q : Type} (r : ℕ → V → Q) (Y : Set Q) : Prop :=
  ∃ I, ∀ i ≥ I, ∀ v, r i v ∈ Y

/-- Some vertex is at some time in a state of `Y`. -/
def Visits {V Q : Type} (r : ℕ → V → Q) (Y : Set Q) : Prop :=
  ∃ i v, r i v ∈ Y

/-- The machine meets the detection parameter `d`: its counting bound is `1` for existence detection
and above `1` for counting detection. -/
def MeetsDetection (d : Detection) (M : DistMachine Λ) : Prop :=
  match d with
  | Detection.existence => IsExistenceDetection M
  | Detection.counting => IsCountingDetection M

/-- The machine meets the acceptance parameter `a`: its accepting and rejecting states are absorbing
for halting acceptance; stable consensus requires nothing. -/
def MeetsAcceptance (a : AcceptanceMode) (M : DistMachine Λ) : Prop :=
  match a with
  | AcceptanceMode.halting => IsHaltingAcceptance M
  | AcceptanceMode.stable => True

/-- The machine `M` decides the language `L` under the selection mode `s` and the fairness mode `f`:
every run under a permitted schedule accepts on the graphs of `L`, and rejects on all other
graphs. -/
def Decides (M : DistMachine Λ) (s : SelectionMode) (f : FairnessMode)
    (L : Set (LabeledGraph Λ)) : Prop :=
  ∀ G : LabeledGraph Λ,
    (G ∈ L → ∀ σ ∈ fairSchedules s f G.graph.V, EventuallyIn (run M G σ) M.accept) ∧
    (G ∉ L → ∀ σ ∈ fairSchedules s f G.graph.V, EventuallyIn (run M G σ) M.reject)

private theorem EventuallyIn.inter {V Q : Type} [Nonempty V] {r : ℕ → V → Q} {Y Z : Set Q}
    (h : EventuallyIn r Y) (h' : EventuallyIn r Z) : ∃ q, q ∈ Y ∧ q ∈ Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := h'
  let v : V := Classical.arbitrary V
  exact ⟨r (max I J) v, hI _ (le_max_left _ _) v, hJ _ (le_max_right _ _) v⟩

/-- If there is a vertex, a run whose vertices are from some time on always in states of `Y` visits
`Y`. -/
theorem EventuallyIn.visits {V Q : Type} [Nonempty V] {r : ℕ → V → Q} {Y : Set Q}
    (h : EventuallyIn r Y) : Visits r Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, Classical.arbitrary V, hI I le_rfl _⟩

private theorem not_eventuallyIn_both {M : DistMachine Λ} {G : LabeledGraph Λ}
    {r : ℕ → G.graph.V → M.Q} (h : EventuallyIn r M.accept) (h' : EventuallyIn r M.reject) :
    False := by
  obtain ⟨q, hq, hq'⟩ := h.inter h'
  exact Set.disjoint_left.1 M.disjoint hq hq'

/-- The scheduler with a given selection mode and fairness mode. -/
private def modeScheduler (Λ : Type) (s : SelectionMode) (f : FairnessMode) : Scheduler Λ where
  select _ := {S | Permitted s S}
  fair G := fairSchedules s f G.graph.V
  covers _ v := exists_permitted_mem s v
  fairSchedules _ _ hσ := ⟨fair_infinite hσ, fair_permitted hσ⟩

private theorem modeScheduler_select (s : SelectionMode) (f : FairnessMode) :
    match s with
      | SelectionMode.synchronous => IsSynchronous (modeScheduler Λ s f)
      | SelectionMode.liberal => IsLiberal (modeScheduler Λ s f)
      | SelectionMode.exclusive => IsExclusive (modeScheduler Λ s f) := by
  cases s <;> intro G <;> rfl

private theorem modeScheduler_fair (s : SelectionMode) (f : FairnessMode) :
    match f with
      | FairnessMode.weak => IsWeaklyFair (modeScheduler Λ s f)
      | FairnessMode.strong => IsStronglyFair (modeScheduler Λ s f) := by
  cases f <;> intro G <;> rfl

private theorem select_eq {s : SelectionMode} {A : Scheduler Λ}
    (h : match s with
      | SelectionMode.synchronous => IsSynchronous A
      | SelectionMode.liberal => IsLiberal A
      | SelectionMode.exclusive => IsExclusive A) (G : LabeledGraph Λ) :
    A.select G = {S | Permitted s S} := by
  cases s
  · rw [show A.select G = {Set.univ} from h G]; rfl
  · rw [show A.select G = Set.univ from h G]; rfl
  · rw [show A.select G = {S | ∃ v, S = {v}} from h G]; rfl

private theorem fair_eq {s : SelectionMode} {f : FairnessMode} {A : Scheduler Λ}
    (h : match s with
      | SelectionMode.synchronous => IsSynchronous A
      | SelectionMode.liberal => IsLiberal A
      | SelectionMode.exclusive => IsExclusive A)
    (h' : match f with
      | FairnessMode.weak => IsWeaklyFair A
      | FairnessMode.strong => IsStronglyFair A) (G : LabeledGraph Λ) :
    A.fair G = fairSchedules s f G.graph.V := by
  have hs := select_eq h G
  cases f
  · rw [show A.fair G = _ from h' G, hs]; rfl
  · rw [show A.fair G = _ from h' G]
    simp only [IsStronglyFairSchedule, hs]; rfl

private theorem isFairRun_iff {M : DistMachine Λ} {A : Scheduler Λ} {s : SelectionMode}
    {f : FairnessMode} {G : LabeledGraph Λ} (h : A.fair G = fairSchedules s f G.graph.V)
    (ρ : ℕ → G.graph.V → M.Q) :
    IsFairRun M A G ρ ↔ ∃ σ ∈ fairSchedules s f G.graph.V, ρ = run M G σ := by
  simp only [IsFairRun, h, inducedBy_iff]

/-- **Classes through machines.** The class `P` contains a language exactly when some machine that
meets the detection and acceptance parameters of `P` decides it under the selection mode and the
fairness mode of `P`: the scheduler and the consistency condition need not be mentioned. -/
theorem mem_classPower_iff {P : ParamQuad} {L : Set (LabeledGraph Λ)} :
    L ∈ classPower P ↔
      ∃ M : DistMachine Λ, MeetsDetection P.det M ∧ MeetsAcceptance P.acc M ∧
        Decides M P.sel P.fair L := by
  constructor
  · rintro ⟨A, ⟨hd, ha, hs, hf⟩, rfl⟩
    refine ⟨A.machine, hd, ha, fun G => ?_⟩
    have hfair := fair_eq hs hf G
    have hrun := isFairRun_iff (M := A.machine) hfair
    refine ⟨fun hG σ hσ => hG _ ((hrun _).2 ⟨σ, hσ, rfl⟩), fun hG σ hσ => ?_⟩
    rcases A.consistent G with h | h
    · exact absurd h hG
    · exact h _ ((hrun _).2 ⟨σ, hσ, rfl⟩)
  · rintro ⟨M, hd, ha, hM⟩
    have hrun : ∀ G : LabeledGraph Λ, ∀ ρ : ℕ → G.graph.V → M.Q,
        IsFairRun M (modeScheduler Λ P.sel P.fair) G ρ ↔
          ∃ σ ∈ fairSchedules P.sel P.fair G.graph.V, ρ = run M G σ :=
      fun G => isFairRun_iff rfl
    refine ⟨⟨M, modeScheduler Λ P.sel P.fair, fun G => ?_⟩,
      ⟨hd, ha, modeScheduler_select _ _, modeScheduler_fair _ _⟩, ?_⟩
    · by_cases hG : G ∈ L
      · left
        rintro ρ hρ
        obtain ⟨σ, hσ, rfl⟩ := (hrun G ρ).1 hρ
        exact (hM G).1 hG σ hσ
      · right
        rintro ρ hρ
        obtain ⟨σ, hσ, rfl⟩ := (hrun G ρ).1 hρ
        exact (hM G).2 hG σ hσ
    · ext G
      constructor
      · intro hG
        by_contra hGL
        obtain ⟨σ, hσ⟩ := fair_nonempty P.sel P.fair G.graph.V
        exact not_eventuallyIn_both (hG _ ((hrun G _).2 ⟨σ, hσ, rfl⟩)) ((hM G).2 hGL σ hσ)
      · intro hG ρ hρ
        obtain ⟨σ, hσ, rfl⟩ := (hrun G ρ).1 hρ
        exact (hM G).1 hG σ hσ

end Cslib.DistributedAutomataSchedulers
