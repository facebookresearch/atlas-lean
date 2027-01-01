/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.SevenClasses
import Mathlib.Tactic

/-!
# Tests for the seven classes of distributed automata

* Steps and runs on a concrete graph: on the star with two leaves, the machine `spread` copies the
  label `true` of the center to the leaves, to all of them when all vertices are selected and to one
  of them when it alone is selected.
* No class is empty: the set of all labeled graphs is decided in each of them. Over the empty
  alphabet there is no labeled graph, so every class contains every language, and the seven classes
  cannot be told apart.
* The weakest class `daf` still decides something: whether the graph is a single vertex.
* The theorem on concrete classes: the seven classes are seven, exclusive selection has the power of
  liberal selection, and `DAf` differs from `DAF`.
* The parity of the number of leaves on concrete stars.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Distributed.SchedulerAutomataTests

open Cslib.DistributedAutomataSchedulersWanted Cslib.DistributedAutomataSchedulers

/-! ## A concrete run -/

open Classical in
/-- A vertex turns to `true` when it sees a neighbor in the state `true`. -/
noncomputable abbrev spread : DistMachine Bool where
  Q := Bool
  finite := inferInstance
  β := 1
  βpos := le_rfl
  init := id
  trans q N := if Sees N (fun p => p = true) then true else q
  accept := {true}
  reject := {false}
  disjoint := by simp

/-- When all vertices are selected, both leaves take the state of the center. -/
example (v : Option (Fin 2)) :
    run spread (labeledStar 2 true false) (fun _ => Set.univ) 1 v = true := by
  rw [run_succ, step_of_mem (Set.mem_univ v), run_zero]
  cases v with
  | none => simp [initConfig]
  | some i =>
    refine ite_eq_left ((sees_iff (M := spread) (P := fun p => p = true)).2 ⟨none, ?_, rfl⟩)
    exact starGraph_none_adj.2 (by simp)

/-- When one leaf is selected, it takes the state of the center, -/
example : run spread (labeledStar 2 true false) (fun _ => {some 0}) 1 (some 0) = true := by
  rw [run_succ, step_of_mem (by simp), run_zero]
  refine ite_eq_left ((sees_iff (M := spread) (P := fun p => p = true)).2 ⟨none, ?_, rfl⟩)
  exact starGraph_none_adj.2 (by simp)

/-- and the other one keeps its state. -/
example : run spread (labeledStar 2 true false) (fun _ => {some 0}) 1 (some 1) = false := by
  rw [run_succ, step_of_notMem (by simp)]
  rfl

/-! ## No class is empty, and the empty alphabet -/

/-- The machine with one state, which accepts. -/
abbrev accepting (Λ : Type) (β : ℕ) (hβ : 1 ≤ β) : DistMachine Λ where
  Q := Unit
  finite := inferInstance
  β := β
  βpos := hβ
  init _ := ()
  trans _ _ := ()
  accept := Set.univ
  reject := ∅
  disjoint := by simp

/-- Every class decides the set of all labeled graphs. -/
theorem univ_mem_classPower (Λ : Type) (P : ParamQuad) :
    (Set.univ : Set (LabeledGraph Λ)) ∈ classPower P := by
  obtain ⟨d, a, s, f⟩ := P
  rw [mem_classPower_iff]
  have key : ∀ β hβ, MeetsDetection d (accepting Λ β hβ) →
      ∃ M : DistMachine Λ, MeetsDetection d M ∧ MeetsAcceptance a M ∧ Decides M s f Set.univ := by
    intro β hβ hd
    refine ⟨accepting Λ β hβ, hd, ?_, fun G =>
      ⟨fun _ σ _ => ⟨0, fun i _ v => Set.mem_univ _⟩, fun h => absurd (Set.mem_univ G) h⟩⟩
    cases a
    · exact fun _ _ _ => rfl
    · trivial
  cases d
  · exact key 1 le_rfl rfl
  · exact key 2 (by norm_num) (by change 1 < 2; norm_num)

/-- Over the empty alphabet all classes have the same power. -/
example (P Q : ParamQuad) : classPower (Λ := Empty) P = classPower (Λ := Empty) Q := by
  have : IsEmpty (LabeledGraph Empty) :=
    ⟨fun G => (G.labeling (Classical.arbitrary G.graph.V)).elim⟩
  have h : ∀ (P : ParamQuad) (L : Set (LabeledGraph Empty)), L ∈ classPower P := by
    intro P L
    rw [show L = Set.univ from Set.eq_univ_of_forall fun G => isEmptyElim G]
    exact univ_mem_classPower Empty P
  ext L
  exact ⟨fun _ => h Q L, fun _ => h P L⟩

/-! ## The class `daf` on single vertices -/

open Classical in
/-- A vertex looks once whether it has a neighbor, and remembers the answer. -/
noncomputable abbrev lookAround : DistMachine Unit where
  Q := Option Bool
  finite := inferInstance
  β := 1
  βpos := le_rfl
  init _ := none
  trans x N := match x with
    | none => if Sees N (fun _ => True) then some false else some true
    | some b => some b
  accept := ∅
  reject := ∅
  disjoint := disjoint_bot_left

/-- The one-vertex graphs are decided with halting acceptance, existence detection and weak
fairness. -/
example : {G : LabeledGraph Unit | ∀ v w, ¬ G.graph.G.Adj v w} ∈
    classPower (liberalQuad Detection.existence AcceptanceMode.halting FairnessMode.weak) := by
  classical
  have hflag : FlagDecides lookAround {some true} {some false} SelectionMode.liberal
      FairnessMode.weak {G | ∀ v w, ¬ G.graph.G.Adj v w} := by
    intro G
    have hstep : ∀ (C : G.graph.V → lookAround.Q) (S : Set G.graph.V) (v : G.graph.V), v ∈ S →
        C v = none → step lookAround G C S v =
          if ∃ w, G.graph.G.Adj v w then some false else some true := by
      intro C S v hv hC
      have h : Sees (neighborCount lookAround G C v) (fun _ => True) ↔
          ∃ w, G.graph.G.Adj v w := (sees_iff (P := fun _ => True)).trans (by simp)
      rw [step_of_mem hv, hC]
      simp only [h]
    have hinv : ∀ (σ : ℕ → Set G.graph.V) i v b, run lookAround G σ i v = some b →
        (b = false ↔ ∃ w, G.graph.G.Adj v w) := by
      intro σ i
      induction i with
      | zero => intro v b hb; cases hb
      | succ i ih =>
        intro v b hb
        rw [run_succ] at hb
        by_cases hv : v ∈ σ i
        · rcases hC : run lookAround G σ i v with _ | b'
          · rw [hstep _ _ _ hv hC] at hb
            split_ifs at hb with h <;> cases hb <;> simp [h]
          · rw [step_of_mem hv, hC] at hb
            exact ih v b (hC.trans hb)
        · rw [step_of_notMem hv] at hb
          exact ih v b hb
    have hvis : ∀ σ ∈ fairSchedules SelectionMode.liberal FairnessMode.weak G.graph.V,
        ∃ i v b, run lookAround G σ i v = some b := by
      intro σ hσ
      let v : G.graph.V := Classical.arbitrary _
      obtain ⟨i, -, hi⟩ := fair_exists_ge hσ v 0
      rcases hC : run lookAround G σ i v with _ | b
      · refine ⟨i + 1, v, ?_⟩
        rw [run_succ, hstep _ _ _ hi hC]
        split_ifs
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨i, v, b, hC⟩
    rcases exists_adj_or G with hG | hG
    · refine ⟨fun h => absurd (hG (Classical.arbitrary _)) (by simpa using h _), fun _ σ hσ => ?_⟩
      obtain ⟨i, v, b, hb⟩ := hvis σ hσ
      refine ⟨⟨i, v, ?_⟩, fun ⟨j, w, hw⟩ => ?_⟩
      · rw [(hinv σ i v b hb).2 (hG v)] at hb; exact hb
      · have := (hinv σ j w true hw).2 (hG w)
        cases this
    · refine ⟨fun _ σ hσ => ?_, fun h => absurd hG h⟩
      obtain ⟨i, v, b, hb⟩ := hvis σ hσ
      refine ⟨⟨i, v, ?_⟩, fun ⟨j, w, hw⟩ => ?_⟩
      · cases b
        · obtain ⟨w, hw⟩ := (hinv σ i v false hb).1 rfl
          exact absurd hw (hG v w)
        · exact hb
      · obtain ⟨u, hu⟩ := (hinv σ j w false hw).1 rfl
        exact absurd hu (hG w u)
  obtain ⟨M, hβ, hM, h⟩ := hflag.exists_halting (by simp)
  exact mem_classPower_iff.2 ⟨M, hβ, hM, h⟩

/-! ## The seven classes -/

/-- The seven classes are seven parameter combinations. -/
example : sevenClassSet.ncard = 7 := by
  unfold sevenClassSet liberalQuad
  repeat rw [Set.ncard_insert_of_notMem (by simp)]
  rw [Set.ncard_singleton]

/-- With counting, stable consensus and weak fairness, exclusive selection has the power of liberal
selection. -/
example : SamePower
    ⟨Detection.counting, AcceptanceMode.stable, SelectionMode.exclusive, FairnessMode.weak⟩
    (liberalQuad Detection.counting AcceptanceMode.stable FairnessMode.weak) :=
  fun _ _ => classPower_weak _ _ _

/-- With counting and stable consensus, strong fairness is not weak fairness. -/
example : ∃ Λ : Type, Finite Λ ∧
    classPower (Λ := Λ) (liberalQuad Detection.counting AcceptanceMode.stable FairnessMode.weak) ≠
      classPower (liberalQuad Detection.counting AcceptanceMode.stable FairnessMode.strong) :=
  distAuto_seven_classes.2 _ _ (by simp [sevenClassSet]) (by simp [sevenClassSet])
    (by simp [liberalQuad])

/-! ## Stars -/

example : labeledStar 4 true false ∈ evenStars := labeledStar_mem_evenStars.2 (by decide)

example : labeledStar 3 true false ∉ evenStars := fun h =>
  absurd (labeledStar_mem_evenStars.1 h) (by decide)

/-- A single vertex is a star with no leaf when it is labeled `true`. -/
example : labeledStar 0 true false ∈ evenStars := labeledStar_mem_evenStars.2 (by decide)

end CSLibExtTest.Computability.Distributed.SchedulerAutomataTests
