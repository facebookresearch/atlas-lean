/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Synchronizer
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic

/-!
# Three languages that separate classes of distributed automata

Each of three graph languages is decided in some class of distributed automata and not in another
one; together they separate most of the seven classes.

* Some vertex has a given label (`someLabel`). Stable consensus floods the graph once the label is
  seen. A halting machine must give up at some time on a triangle without the label, and then so
  does the middle of a long path, however far away the label is.
* Some vertex has two neighbors (`twoNeighbors`). Counting sees this at once, and an edge or a
  single vertex sees that it is the whole graph. Without counting, a synchronous run on the star
  with two leaves looks like one on the star with one leaf.
* Two distinct vertices are not adjacent (`notComplete`). With clocks modulo three that never run
  more than one step ahead of a neighbor, a vertex that sees one neighbor behind it and another
  one ahead of it knows that these two are not adjacent, and strong fairness makes this happen.
  Under weak fairness all cycles look the same, and the triangle is complete.

## Main results

* `someLabel_mem`, `someLabel_notMem`: stable consensus against halting acceptance.
* `twoNeighbors_mem`, `twoNeighbors_notMem`: counting against existence detection.
* `notComplete_mem`, `notComplete_notMem`: strong against weak fairness.
* `Decides.labeledStar_mem`: under weak fairness, stars with many leaves are not separated.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

section Uniform

variable {Λ : Type} {M : DistMachine Λ} {G H : LabeledGraph Λ}

/-! ## Synchronous runs on graphs with few kinds of vertices -/

open Classical in
/-- The synchronous run on a graph whose vertices fall into the kinds `I`: a vertex of kind `i` has
the label `lab i` and `m i` neighbors, all of kind `next i`. -/
private noncomputable def uniformRun (M : DistMachine Λ) {I : Type} (lab : I → Λ) (next : I → I)
    (m : I → ℕ) : ℕ → I → M.Q
  | 0 => fun i => M.init (lab i)
  | t + 1 => fun i => M.trans (uniformRun M lab next m t i) fun q =>
      if q = uniformRun M lab next m t (next i) then
        ⟨min (m i) M.β, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 0

private theorem run_uniform {I : Type} {lab : I → Λ} {next : I → I} {m : I → ℕ} (κ : G.graph.V → I)
    (hlab : ∀ v, G.labeling v = lab (κ v))
    (hnext : ∀ v w, G.graph.G.Adj v w → κ w = next (κ v))
    (hm : ∀ v, min (Set.ncard {w | G.graph.G.Adj v w}) M.β = min (m (κ v)) M.β) (t : ℕ)
    (v : G.graph.V) :
    run M G (fun _ => Set.univ) t v = uniformRun M lab next m t (κ v) := by
  classical
  induction t generalizing v with
  | zero => simp [run_zero, initConfig, uniformRun, hlab v]
  | succ t ih =>
    rw [run_succ, step_of_mem (Set.mem_univ v), ih v, uniformRun]
    congr 1
    funext q
    apply Fin.ext
    change min (Set.ncard {w | G.graph.G.Adj v w ∧
      run M G (fun _ => Set.univ) t w = q}) M.β = _
    by_cases hq : q = uniformRun M lab next m t (next (κ v))
    · rw [ite_eq_left hq]
      change _ = min (m (κ v)) M.β
      rw [← hm v]
      congr 2
      ext w
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by rw [ih w, hnext v w h, hq]⟩
    · rw [ite_eq_right hq]
      have : {w | G.graph.G.Adj v w ∧ run M G (fun _ => Set.univ) t w = q} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, h'⟩
        rw [ih w, hnext v w h] at h'
        exact hq h'.symm
      simp [this]

private theorem univ_mem_fair_liberal (V : Type) :
    (fun _ => Set.univ) ∈ fairSchedules SelectionMode.liberal FairnessMode.weak V :=
  ⟨(univ_mem_fair FairnessMode.weak V).1, fun _ => trivial⟩

/-- Two graphs with the same kinds of vertices are not separated under weak fairness. -/
private theorem Decides.mem_of_uniform {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.liberal FairnessMode.weak L) {I : Type} {lab : I → Λ}
    {next : I → I} {m : I → ℕ} (κ : G.graph.V → I) (κ' : H.graph.V → I)
    (hlab : ∀ v, G.labeling v = lab (κ v)) (hlab' : ∀ v, H.labeling v = lab (κ' v))
    (hnext : ∀ v w, G.graph.G.Adj v w → κ w = next (κ v))
    (hnext' : ∀ v w, H.graph.G.Adj v w → κ' w = next (κ' v))
    (hm : ∀ v, min (Set.ncard {w | G.graph.G.Adj v w}) M.β = min (m (κ v)) M.β)
    (hm' : ∀ v, min (Set.ncard {w | H.graph.G.Adj v w}) M.β = min (m (κ' v)) M.β)
    {v : G.graph.V} {w : H.graph.V} (hvw : κ v = κ' w) (hG : G ∈ L) : H ∈ L := by
  by_contra hH
  obtain ⟨I, hI⟩ := (h G).1 hG _ (univ_mem_fair_liberal _)
  obtain ⟨J, hJ⟩ := (h H).2 hH _ (univ_mem_fair_liberal _)
  have h1 := hI (max I J) (le_max_left _ _) v
  have h2 := hJ (max I J) (le_max_right _ _) w
  rw [run_uniform κ hlab hnext hm, hvw] at h1
  rw [run_uniform κ' hlab' hnext' hm'] at h2
  exact Set.disjoint_left.1 M.disjoint h1 h2

/-! ## Stars and cycles -/

/-- The star with `n` leaves, whose center has the label `a` and whose leaves have the label `b`. -/
abbrev labeledStar (n : ℕ) (a b : Λ) : LabeledGraph Λ where
  graph := { V := Option (Fin n), G := SimpleGraph.starGraph none }
  labeling x := x.elim a fun _ => b
  connected := SimpleGraph.connected_starGraph none

/-- In the star with vertex type `Option (Fin n)` and center `none`, two vertices are adjacent
exactly when one of them is the center and the other one is a leaf. -/
theorem starGraph_none_adj {n : ℕ} {x y : Option (Fin n)} :
    (SimpleGraph.starGraph none).Adj x y ↔ x.isSome ≠ y.isSome := by
  rw [SimpleGraph.starGraph_adj]
  cases x <;> cases y <;> simp

private theorem starGraph_none_ncard {n : ℕ} (x : Option (Fin n)) :
    Set.ncard {y | (SimpleGraph.starGraph none).Adj x y} = if x.isSome then 1 else n := by
  cases x with
  | none =>
    have : {y : Option (Fin n) | (SimpleGraph.starGraph none).Adj none y} = Set.range some := by
      ext y
      refine starGraph_none_adj.trans ?_
      cases y <;> simp
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (Option.some_injective _),
      Set.ncard_univ]
    simp
  | some i =>
    have : {y : Option (Fin n) | (SimpleGraph.starGraph none).Adj (some i) y} = {none} := by
      ext y
      refine starGraph_none_adj.trans ?_
      cases y <;> simp
    rw [this, Set.ncard_singleton]
    simp

/-- **Weak fairness does not count many leaves.** Let a machine decide `L` under liberal selection
and weak fairness. If `L` contains a star whose number of leaves is at least the counting bound of
the machine, then it contains every star with the same labels whose number of leaves is at least
the counting bound. -/
theorem Decides.labeledStar_mem {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.liberal FairnessMode.weak L) {n n' : ℕ} (hn : M.β ≤ n)
    (hn' : M.β ≤ n') (a b : Λ) (hL : labeledStar n a b ∈ L) : labeledStar n' a b ∈ L := by
  have key : ∀ k, M.β ≤ k → ∀ x : (labeledStar k a b).graph.V,
      min (Set.ncard {w | (labeledStar k a b).graph.G.Adj x w}) M.β =
        min (if Option.isSome x then 1 else n) M.β := by
    intro k hk x
    refine (congrArg (min · M.β) (starGraph_none_ncard x)).trans ?_
    split_ifs <;> omega
  refine h.mem_of_uniform (I := Bool) (lab := fun i => if i then b else a) (next := not)
    (m := fun i => if i then 1 else n) (fun x : Option (Fin n) => x.isSome)
    (fun x : Option (Fin n') => x.isSome) ?_ ?_ ?_ ?_ (key n hn) (key n' hn')
    (v := (none : Option (Fin n))) (w := (none : Option (Fin n'))) rfl hL
  · intro v; cases v <;> rfl
  · intro v; cases v <;> rfl
  · intro v w hvw
    have := starGraph_none_adj.1 hvw
    cases v <;> cases w <;> simp_all
  · intro v w hvw
    have := starGraph_none_adj.1 hvw
    cases v <;> cases w <;> simp_all

/-- The cycle with `n + 3` vertices, all labeled `a`. -/
private def labeledCycle (n : ℕ) (a : Λ) : LabeledGraph Λ where
  graph := { V := Fin (n + 3), G := SimpleGraph.cycleGraph (n + 3) }
  labeling _ := a
  connected := SimpleGraph.connected_cycleGraph_add_one

private theorem labeledCycle_ncard {n : ℕ} {a : Λ} (x : Fin (n + 3)) :
    Set.ncard {y | (labeledCycle n a).graph.G.Adj x y} = 2 := by
  have h := SimpleGraph.cycleGraph_degree_three_le (n := n) (v := x)
  rw [← SimpleGraph.card_neighborSet_eq_degree] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  rfl

/-- Under weak fairness, cycles are not separated. -/
private theorem Decides.labeledCycle_mem {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.liberal FairnessMode.weak L) {n n' : ℕ} (a : Λ)
    (hL : labeledCycle n a ∈ L) : labeledCycle n' a ∈ L :=
  h.mem_of_uniform (I := Unit) (lab := fun _ => a) (next := id) (m := fun _ => 2)
    (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x => congrArg (min · M.β) (labeledCycle_ncard x))
    (fun x => congrArg (min · M.β) (labeledCycle_ncard x))
    (v := (0 : Fin (n + 3))) (w := (0 : Fin (n' + 3))) rfl hL

end Uniform

/-! ## A vertex with a given label -/

/-- The labeled graphs, over the alphabet `Bool`, with a vertex labeled `true`. -/
def someLabel : Set (LabeledGraph Bool) := {G | ∃ v, G.labeling v = true}

/-- The machine with counting bound `β` that keeps the labels. -/
private abbrev keepLabel (β : ℕ) (hβ : 1 ≤ β) : DistMachine Bool where
  Q := Bool
  finite := inferInstance
  β := β
  βpos := hβ
  init := id
  trans q _ := q
  accept := ∅
  reject := ∅
  disjoint := disjoint_bot_left

private theorem exists_decides_someLabel (β : ℕ) (hβ : 1 ≤ β) :
    ∃ M : DistMachine Bool, M.β = β ∧
      Decides M SelectionMode.liberal FairnessMode.weak someLabel := by
  have hrun : ∀ (G : LabeledGraph Bool) (σ : ℕ → Set G.graph.V) (i : ℕ),
      run (keepLabel β hβ) G σ i = G.labeling := by
    intro G σ i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_succ, ih]
      funext v
      by_cases hv : v ∈ σ i
      · rw [step_of_mem hv]
      · rw [step_of_notMem hv]
  exact exists_decides_of_visits (M := keepLabel β hβ) (s := SelectionMode.liberal)
    (f := FairnessMode.weak) (Y := {true}) (L := someLabel) (by simp) fun G =>
      ⟨fun ⟨v, hv⟩ σ _ => ⟨0, v, by rw [hrun]; exact hv⟩,
        fun hG σ _ ⟨i, v, hv⟩ => hG ⟨v, by rw [hrun] at hv; exact hv⟩⟩

/-- With stable consensus, liberal selection and weak fairness, the graphs with a vertex labeled
`true` are decided, whatever the detection parameter `d`. -/
theorem someLabel_mem (d : Detection) :
    someLabel ∈ classPower ⟨d, AcceptanceMode.stable, SelectionMode.liberal,
      FairnessMode.weak⟩ := by
  rw [mem_classPower_iff]
  cases d
  · obtain ⟨M, hβ, hM⟩ := exists_decides_someLabel 1 le_rfl
    exact ⟨M, hβ, trivial, hM⟩
  · obtain ⟨M, hβ, hM⟩ := exists_decides_someLabel 2 (by norm_num)
    exact ⟨M, show 1 < M.β by omega, trivial, hM⟩

/-- The path with `2 * T + 3` vertices whose first vertex alone is labeled `true`. -/
private def markedPath (T : ℕ) : LabeledGraph Bool where
  graph := { V := Fin (2 * T + 2 + 1), G := SimpleGraph.pathGraph (2 * T + 2 + 1) }
  labeling i := decide (i = 0)
  connected := SimpleGraph.connected_pathGraph_add_one _

/-- The middle of a long path runs like a triangle. -/
private theorem markedPath_run (M : DistMachine Bool) (T : ℕ) (σ : ℕ → Set (Fin 3)) :
    ∃ (τ : ℕ → Set (markedPath T).graph.V) (v : (markedPath T).graph.V) (w : Fin 3),
      run M (markedPath T) τ T v = run M (labeledCycle 0 false) σ T w := by
  let π : Fin (2 * T + 2 + 1) → Fin 3 := fun i => ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩
  let v : Fin (2 * T + 2 + 1) := ⟨T + 1, by omega⟩
  refine ⟨fun t => π ⁻¹' σ t, v, π v, ?_⟩
  refine run_eq_of_cover_on (M := M) (H := markedPath T) (G := labeledCycle 0 false) (π := π)
    (fun t => {i : Fin (2 * T + 2 + 1) | t < i.val ∧ i.val + t ≤ 2 * T + 2}) ?_ ?_ ?_ T v ?_
  · rintro (i : Fin (2 * T + 2 + 1)) ⟨hi, -⟩
    change decide (i = 0) = false
    rw [decide_eq_false_iff_not]
    rintro rfl
    simp at hi
  · rintro t (i : Fin (2 * T + 2 + 1)) ⟨h1, h2⟩
    have hadj : ∀ j : Fin (2 * T + 2 + 1), (markedPath T).graph.G.Adj i j ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := fun j => SimpleGraph.pathGraph_adj
    have hadj' : ∀ a b : Fin 3, (labeledCycle 0 false).graph.G.Adj a b ↔ a ≠ b := by
      intro a b
      change (SimpleGraph.cycleGraph 3).Adj a b ↔ a ≠ b
      rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]
    refine ⟨⟨by omega, by omega⟩, ⟨fun (j : Fin (2 * T + 2 + 1)) hj => ?_, fun (b : Fin 3) hb => ?_,
      Or.inr ?_⟩, fun (j : Fin (2 * T + 2 + 1)) hj => ?_⟩
    · have hj' := (hadj j).1 hj
      refine (hadj' _ _).2 fun h => ?_
      have := congrArg Fin.val h
      simp only [π] at this
      omega
    · have hb' : i.val % 3 ≠ b.val := fun h => (hadj' _ _).1 hb (Fin.ext h)
      have hb3 := b.2
      by_cases hc : (i.val + 1) % 3 = b.val
      · exact ⟨⟨i.val + 1, by omega⟩, (hadj _).2 (Or.inl rfl), Fin.ext hc⟩
      · exact ⟨⟨i.val - 1, by omega⟩, (hadj _).2 (Or.inr (by simp; omega)),
          Fin.ext (by simp only [π]; omega)⟩
    · intro (j : Fin (2 * T + 2 + 1)) hj (k : Fin (2 * T + 2 + 1)) hk hjk
      have hj' := (hadj j).1 hj
      have hk' := (hadj k).1 hk
      have := congrArg Fin.val hjk
      simp only [π] at this
      exact Fin.ext (by omega)
    · have hj' := (hadj j).1 hj
      exact ⟨by omega, by omega⟩
  · rintro t i -
    exact Iff.rfl
  · exact ⟨by simp [v], by simp [v]; omega⟩

/-- With halting acceptance and liberal selection, not even strong fairness decides the graphs with
a vertex labeled `true`, whatever the detection parameter `d`. -/
theorem someLabel_notMem (d : Detection) :
    someLabel ∉ classPower ⟨d, AcceptanceMode.halting, SelectionMode.liberal,
      FairnessMode.strong⟩ := by
  rw [mem_classPower_iff]
  rintro ⟨M, -, hM, h⟩
  have hflag := h.flagDecides hM
  have hG : labeledCycle 0 false ∉ someLabel := by
    rintro ⟨v, hv⟩
    exact Bool.false_ne_true hv
  obtain ⟨σ, hσ⟩ := fair_nonempty SelectionMode.liberal FairnessMode.strong
    (labeledCycle 0 false).graph.V
  obtain ⟨T, hT⟩ := (h _).2 hG σ hσ
  obtain ⟨τ, v, w, hvw⟩ := markedPath_run M T σ
  refine hflag.notMem_of_run (G := markedPath T) (w := τ) (i := T) (v := v)
    (hvw ▸ hT T le_rfl w) ⟨(0 : Fin (2 * T + 2 + 1)), ?_⟩
  change decide ((0 : Fin (2 * T + 2 + 1)) = 0) = true
  simp

/-! ## A vertex with two neighbors -/

/-- The labeled graphs, over the one-letter alphabet, with a vertex that has two neighbors or
more. -/
def twoNeighbors : Set (LabeledGraph Unit) := {G | ∃ v, 2 ≤ numNeighbors G v}

/-- The states of the machine that measures degrees. -/
private inductive DegreeState
  | start
  | one
  | many
  | few

private instance instFiniteDegreeState : Finite DegreeState :=
  Finite.of_injective
    (fun x : DegreeState => match x with
      | DegreeState.start => (0 : Fin 4)
      | DegreeState.one => 1
      | DegreeState.many => 2
      | DegreeState.few => 3)
    fun x y h => by cases x <;> cases y <;> simp_all

open Classical in
/-- The machine that recognizes a vertex with two neighbors, and an edge or a vertex that is a
whole graph. -/
private noncomputable abbrev degreeMachine : DistMachine Unit where
  Q := DegreeState
  finite := inferInstance
  β := 2
  βpos := by norm_num
  init _ := DegreeState.start
  trans x N := match x with
    | DegreeState.start =>
      if (pushCount (fun _ => ()) N () : ℕ) = 0 then DegreeState.few
      else if (pushCount (fun _ => ()) N () : ℕ) = 1 then DegreeState.one
      else DegreeState.many
    | DegreeState.one =>
      if Sees N (fun y => y = DegreeState.one) then DegreeState.few else DegreeState.one
    | DegreeState.many => DegreeState.many
    | DegreeState.few => DegreeState.few
  accept := ∅
  reject := ∅
  disjoint := disjoint_bot_left

section Degree

variable {G : LabeledGraph Unit}

private theorem degree_push (C : G.graph.V → degreeMachine.Q) (v : G.graph.V) :
    (pushCount (fun _ => ()) (neighborCount degreeMachine G C v) () : ℕ) =
      min (numNeighbors G v) 2 := by
  rw [pushCount_neighborCount degreeMachine (D := fun _ => ()) (fun _ _ => rfl)]
  simp [numNeighbors]

open Classical in
private theorem degree_step_start {C : G.graph.V → degreeMachine.Q} {S : Set G.graph.V}
    {v : G.graph.V} (hv : v ∈ S) (hC : C v = DegreeState.start) :
    step degreeMachine G C S v = if numNeighbors G v = 0 then DegreeState.few
      else if numNeighbors G v = 1 then DegreeState.one else DegreeState.many := by
  rw [step_of_mem hv, hC]
  change (if (pushCount (fun _ => ()) (neighborCount degreeMachine G C v) () : ℕ) = 0
    then DegreeState.few
    else if (pushCount (fun _ => ()) (neighborCount degreeMachine G C v) () : ℕ) = 1
    then DegreeState.one else DegreeState.many) = _
  rw [degree_push]
  have h0 : min (numNeighbors G v) 2 = 0 ↔ numNeighbors G v = 0 := by omega
  have h1 : min (numNeighbors G v) 2 = 1 ↔ numNeighbors G v = 1 := by omega
  simp only [h0, h1]

open Classical in
private theorem degree_step_one {C : G.graph.V → degreeMachine.Q} {S : Set G.graph.V}
    {v : G.graph.V} (hv : v ∈ S) (hC : C v = DegreeState.one) :
    step degreeMachine G C S v = if ∃ w, G.graph.G.Adj v w ∧ C w = DegreeState.one
      then DegreeState.few else DegreeState.one := by
  rw [step_of_mem hv, hC]
  have h : Sees (neighborCount degreeMachine G C v) (fun y => y = DegreeState.one) ↔
      ∃ w, G.graph.G.Adj v w ∧ C w = DegreeState.one := sees_iff
  simp only [h]

/-- What each state says about the degree of its vertex. -/
private theorem degree_inv (σ : ℕ → Set G.graph.V) (i : ℕ) (v : G.graph.V) :
    (run degreeMachine G σ i v = DegreeState.one → numNeighbors G v = 1) ∧
    (run degreeMachine G σ i v = DegreeState.many → 2 ≤ numNeighbors G v) ∧
    (run degreeMachine G σ i v = DegreeState.few →
      numNeighbors G v = 0 ∨
        numNeighbors G v = 1 ∧ ∃ w, G.graph.G.Adj v w ∧ numNeighbors G w = 1) := by
  classical
  induction i generalizing v with
  | zero => simp [run_zero, initConfig]
  | succ i ih =>
    rw [run_succ]
    by_cases hv : v ∈ σ i
    · rcases hs : run degreeMachine G σ i v
      · rw [degree_step_start hv hs]
        split_ifs with h0 h1
        · simp [h0]
        · simp [h1]
        · simp; omega
      · rw [degree_step_one hv hs]
        split_ifs with h
        · obtain ⟨w, hw, hw'⟩ := h
          simp only [false_implies, true_and, forall_const]
          exact Or.inr ⟨(ih v).1 hs, w, hw, (ih w).1 hw'⟩
        · simp [(ih v).1 hs]
      · rw [step_of_mem hv, hs]
        simp [(ih v).2.1 hs]
      · rw [step_of_mem hv, hs]
        simp only [reduceCtorEq, false_implies, true_and, forall_const]
        exact (ih v).2.2 hs
    · rw [step_of_notMem hv]
      exact ih v

/-- A vertex leaves the state `start` when it is first selected. -/
private theorem degree_ne_start {σ : ℕ → Set G.graph.V} {i j : ℕ} {v : G.graph.V} (hv : v ∈ σ i)
    (hij : i < j) : run degreeMachine G σ j v ≠ DegreeState.start := by
  classical
  have hstep : ∀ (C : G.graph.V → degreeMachine.Q) (S : Set G.graph.V),
      C v ≠ DegreeState.start → step degreeMachine G C S v ≠ DegreeState.start := by
    intro C S hC
    by_cases hS : v ∈ S
    · rcases hs : C v
      · exact absurd hs hC
      · rw [degree_step_one hS hs]; split_ifs <;> simp
      · rw [step_of_mem hS, hs]; simp
      · rw [step_of_mem hS, hs]; simp
    · rwa [step_of_notMem hS]
  induction j, hij using Nat.le_induction with
  | base =>
    rw [run_succ]
    by_cases hs : run degreeMachine G σ i v = DegreeState.start
    · rw [degree_step_start hv hs]; split_ifs <;> simp
    · exact hstep _ _ hs
  | succ j _ ih => rw [run_succ]; exact hstep _ _ ih

private theorem degree_flagDecides :
    FlagDecides degreeMachine {DegreeState.many} {DegreeState.few} SelectionMode.liberal
      FairnessMode.weak twoNeighbors := by
  classical
  intro G
  constructor
  · rintro ⟨u, hu⟩ σ hσ
    refine ⟨?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := fair_exists_ge hσ u 0
      refine ⟨i + 1, u, ?_⟩
      have h1 := degree_ne_start hi (Nat.lt_succ_self i)
      have h2 := degree_inv σ (i + 1) u
      change run degreeMachine G σ (i + 1) u = DegreeState.many
      rcases hs : run degreeMachine G σ (i + 1) u
      · exact absurd hs h1
      · have := h2.1 hs; omega
      · rfl
      · rcases h2.2.2 hs with h | ⟨h, -⟩ <;> omega
    · rintro ⟨i, v, hv⟩
      have hall : ∀ v, ∃ w, G.graph.G.Adj v w := by
        rcases exists_adj_or G with h | h
        · exact h
        · obtain ⟨w, hw⟩ := numNeighbors_pos_iff.1 (by omega : 0 < numNeighbors G u)
          exact absurd hw (h u w)
      rcases (degree_inv σ i v).2.2 hv with h | ⟨h, w, hvw, hw⟩
      · have := numNeighbors_pos_iff.2 (hall v); omega
      · by_cases hK : ({v, w} : Set G.graph.V) = Set.univ
        · have : u ∈ ({v, w} : Set G.graph.V) := hK ▸ Set.mem_univ u
          rcases this with rfl | rfl <;> omega
        · obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hK
          obtain ⟨y, hy, x, hx, hyx⟩ := G.connected.preconnected.exists_adj_of_mem_of_notMem
            (Or.inl rfl : v ∈ ({v, w} : Set G.graph.V)) hz
          rcases hy with rfl | rfl
          · exact hx (Or.inr (eq_of_numNeighbors_eq_one h hyx hvw))
          · exact hx (Or.inl (eq_of_numNeighbors_eq_one hw hyx hvw.symm))
  · intro hG σ hσ
    have hdeg : ∀ v, numNeighbors G v < 2 := by
      intro v
      by_contra h
      exact hG ⟨v, by omega⟩
    refine ⟨?_, ?_⟩
    · by_contra hcon
      have hfew : ∀ i v, run degreeMachine G σ i v ≠ DegreeState.few :=
        fun i v h => hcon ⟨i, v, h⟩
      have hone : ∀ v, ∃ I, ∀ i ≥ I, run degreeMachine G σ i v = DegreeState.one := by
        intro v
        obtain ⟨i, -, hi⟩ := fair_exists_ge hσ v 0
        refine ⟨i + 1, fun j hj => ?_⟩
        rcases hs : run degreeMachine G σ j v
        · exact absurd hs (degree_ne_start hi hj)
        · rfl
        · have := (degree_inv σ j v).2.1 hs
          have := hdeg v
          omega
        · exact absurd hs (hfew j v)
      let v : G.graph.V := Classical.arbitrary _
      obtain ⟨I, hI⟩ := hone v
      obtain ⟨w, hw⟩ := numNeighbors_pos_iff.1 (by
        rw [(degree_inv σ I v).1 (hI I le_rfl)]; exact one_pos)
      obtain ⟨J, hJ⟩ := hone w
      obtain ⟨j, hj, hvj⟩ := fair_exists_ge hσ v (max I J)
      refine hfew (j + 1) v ?_
      rw [run_succ, degree_step_one hvj (hI j ((le_max_left _ _).trans hj)), ite_eq_left]
      exact ⟨w, hw, hJ j ((le_max_right _ _).trans hj)⟩
    · rintro ⟨i, v, hv⟩
      have := (degree_inv σ i v).2.1 hv
      have := hdeg v
      omega

end Degree

/-- With counting detection, halting acceptance, liberal selection and weak fairness, the graphs
with a vertex that has two neighbors or more are decided. -/
theorem twoNeighbors_mem :
    twoNeighbors ∈ classPower ⟨Detection.counting, AcceptanceMode.halting, SelectionMode.liberal,
      FairnessMode.weak⟩ := by
  rw [mem_classPower_iff]
  obtain ⟨M, hβ, hM, h⟩ := degree_flagDecides.exists_halting (by simp)
  exact ⟨M, show 1 < M.β by rw [hβ]; norm_num, hM, h⟩

private theorem labeledStar_mem_twoNeighbors {n : ℕ} :
    labeledStar n () () ∈ twoNeighbors ↔ 2 ≤ n := by
  constructor
  · rintro ⟨v, hv⟩
    have h := starGraph_none_ncard (n := n) v
    have hv' : 2 ≤ Set.ncard {y | (SimpleGraph.starGraph none).Adj (v : Option (Fin n)) y} := hv
    rw [h] at hv'
    split_ifs at hv' <;> omega
  · intro hn
    refine ⟨(none : Option (Fin n)), ?_⟩
    change 2 ≤ Set.ncard {y | (SimpleGraph.starGraph none).Adj (none : Option (Fin n)) y}
    rw [starGraph_none_ncard]
    simpa using hn

/-- With existence detection, stable consensus, liberal selection and weak fairness, the graphs with
a vertex that has two neighbors or more are not decided. -/
theorem twoNeighbors_notMem :
    twoNeighbors ∉ classPower ⟨Detection.existence, AcceptanceMode.stable, SelectionMode.liberal,
      FairnessMode.weak⟩ := by
  rw [mem_classPower_iff]
  rintro ⟨M, hβ, -, h⟩
  have hβ' : M.β = 1 := hβ
  have h1 := h.labeledStar_mem (n := 2) (n' := 1) (by omega) (by omega) () ()
    (labeledStar_mem_twoNeighbors.2 le_rfl)
  have := labeledStar_mem_twoNeighbors.1 h1
  omega

/-! ## Graphs that are not complete -/

/-- The labeled graphs, over the one-letter alphabet, with two distinct nonadjacent vertices. -/
def notComplete : Set (LabeledGraph Unit) := {G | ∃ v w, v ≠ w ∧ ¬ G.graph.G.Adj v w}

open Classical in
/-- The machine of clocks modulo three: a vertex advances its clock when no neighbor is behind it,
and turns to `none` when it sees one neighbor behind and another one ahead. -/
private noncomputable abbrev clockMachine : DistMachine Unit where
  Q := Option (ZMod 3)
  finite := inferInstance
  β := 1
  βpos := le_rfl
  init _ := some 0
  trans x N := match x with
    | none => none
    | some c =>
      if Sees N (fun y => y = some (c - 1)) then
        if Sees N (fun y => y = some (c + 1)) then none else some c
      else some (c + 1)
  accept := ∅
  reject := ∅
  disjoint := disjoint_bot_left

section Clock

variable {G : LabeledGraph Unit}

open Classical in
private theorem clock_step {C : G.graph.V → Option (ZMod 3)} {S : Set G.graph.V} {v : G.graph.V}
    (hv : v ∈ S) {c : ZMod 3} (hC : C v = some c) :
    step clockMachine G C S v = if ∃ w, G.graph.G.Adj v w ∧ C w = some (c - 1) then
      if ∃ w, G.graph.G.Adj v w ∧ C w = some (c + 1) then none else some c
      else some (c + 1) := by
  have h1 : Sees (neighborCount clockMachine G C v) (fun y => y = some (c - 1)) ↔
      ∃ w, G.graph.G.Adj v w ∧ C w = some (c - 1) := sees_iff
  have h2 : Sees (neighborCount clockMachine G C v) (fun y => y = some (c + 1)) ↔
      ∃ w, G.graph.G.Adj v w ∧ C w = some (c + 1) := sees_iff
  rw [step_of_mem hv, hC]
  simp only [h1, h2]

/-- On a complete graph the clocks take two consecutive values, and no vertex turns to `none`. -/
private theorem clock_complete (hG : G ∉ notComplete) {C : G.graph.V → Option (ZMod 3)}
    (hC : Reach SelectionMode.liberal clockMachine G (initConfig clockMachine G) C) :
    ∃ x : ZMod 3, ∀ v, C v = some x ∨ C v = some (x + 1) := by
  classical
  have hadj : ∀ v w : G.graph.V, v ≠ w → G.graph.G.Adj v w := by
    intro v w hvw
    by_contra h
    exact hG ⟨v, w, hvw, h⟩
  have hne : ∀ x : ZMod 3, x + 1 ≠ x ∧ x - 1 ≠ x ∧ x - 1 ≠ x + 1 ∧ x + 1 + 1 ≠ x ∧
      x + 1 + 1 ≠ x + 1 ∧ x + 1 - 1 = x := by decide
  induction hC with
  | refl => exact ⟨0, fun v => Or.inl rfl⟩
  | @tail D E _ h ih =>
    obtain ⟨S, -, rfl⟩ := h
    obtain ⟨x, hx⟩ := ih
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne x
    by_cases hA : ∃ a, D a = some x
    · obtain ⟨a, ha⟩ := hA
      refine ⟨x, fun v => ?_⟩
      by_cases hv : v ∈ S
      · rcases hx v with hvx | hvx
        · rw [clock_step hv hvx, ite_eq_right]
          · exact Or.inr rfl
          · rintro ⟨w, -, hw⟩
            rcases hx w with h | h <;> rw [h] at hw
            · exact h2 (Option.some_injective _ hw).symm
            · exact h3 (Option.some_injective _ hw).symm
        · have hav : v ≠ a := by
            rintro rfl
            rw [ha] at hvx
            exact h1 (Option.some_injective _ hvx).symm
          rw [clock_step hv hvx, ite_eq_left ⟨a, hadj v a hav, by rw [ha, h6]⟩, ite_eq_right]
          · exact Or.inr rfl
          · rintro ⟨w, -, hw⟩
            rcases hx w with h | h <;> rw [h] at hw
            · exact h4 (Option.some_injective _ hw).symm
            · exact h5 (Option.some_injective _ hw).symm
      · rw [step_of_notMem hv]; exact hx v
    · have hall : ∀ v, D v = some (x + 1) := fun v =>
        (hx v).resolve_left fun h => hA ⟨v, h⟩
      refine ⟨x + 1, fun v => ?_⟩
      by_cases hv : v ∈ S
      · rw [clock_step hv (hall v), ite_eq_right]
        · exact Or.inr rfl
        · rintro ⟨w, -, hw⟩
          rw [h6] at hw
          exact hA ⟨w, hw⟩
      · rw [step_of_notMem hv]; exact Or.inl (hall v)

/-- The configuration shows clocks with local times. -/
private def Ticking (C : G.graph.V → Option (ZMod 3)) : Prop :=
  ∃ τ clk, Clocks G 0 τ clk ∧ ∀ v, C v = some (clk v)

private theorem clock_ticking {C : G.graph.V → Option (ZMod 3)}
    (hC : Reach SelectionMode.liberal clockMachine G (initConfig clockMachine G) C) :
    (∃ v, C v = none) ∨ Ticking C := by
  classical
  induction hC with
  | refl => exact Or.inr ⟨fun _ => 0, fun _ => 0, ⟨by simp, by simp⟩, fun v => rfl⟩
  | @tail D E _ h ih =>
    obtain ⟨S, -, rfl⟩ := h
    rcases ih with ⟨v, hv⟩ | ⟨τ, clk, hclk, hD⟩
    · refine Or.inl ⟨v, ?_⟩
      by_cases hvS : v ∈ S
      · rw [step_of_mem hvS, hv]
      · rw [step_of_notMem hvS, hv]
    · by_cases hnone : ∃ v, step clockMachine G D S v = none
      · exact Or.inl hnone
      · right
        let A : Set G.graph.V := {v | v ∈ S ∧ ∀ w, G.graph.G.Adj v w → clk w ≠ clk v - 1}
        refine ⟨_, _, hclk.advance A fun v hv => hv.2, fun v => ?_⟩
        by_cases hvS : v ∈ S
        · by_cases hvA : ∀ w, G.graph.G.Adj v w → clk w ≠ clk v - 1
          · rw [clock_step hvS (hD v), ite_eq_right, ite_eq_left (show v ∈ A from ⟨hvS, hvA⟩)]
            rintro ⟨w, hw, hw'⟩
            rw [hD w] at hw'
            exact hvA w hw (Option.some_injective _ hw')
          · rw [ite_eq_right fun h : v ∈ A => hvA h.2]
            push Not at hvA
            obtain ⟨w, hw, hw'⟩ := hvA
            have h1 : step clockMachine G D S v ≠ none := fun h => hnone ⟨v, h⟩
            rw [clock_step hvS (hD v), ite_eq_left ⟨w, hw, by rw [hD w, hw']⟩] at h1 ⊢
            split_ifs at h1 ⊢ with h2
            · exact absurd rfl h1
            · rfl
        · rw [step_of_notMem hvS, ite_eq_right fun h : v ∈ A => hvS h.1, hD v]

/-- Clocks can be brought to the same value. -/
private theorem clock_flatten {C : G.graph.V → Option (ZMod 3)} (hC : Ticking C) :
    ∃ c : ZMod 3, Reach SelectionMode.liberal clockMachine G C fun _ => some c := by
  classical
  have := Fintype.ofFinite G.graph.V
  obtain ⟨τ, clk, hclk, hCv⟩ := hC
  let T := Finset.univ.sup τ
  suffices key : ∀ n, ∀ τ clk C, Clocks G 0 τ clk → (∀ v, C v = some (clk v)) →
      (∀ v, τ v ≤ T) → ∑ v, (T - τ v) = n →
      ∃ c : ZMod 3, Reach SelectionMode.liberal clockMachine G C fun _ => some c from
    key _ τ clk C hclk hCv (fun v => Finset.le_sup (Finset.mem_univ v)) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ clk C hclk hCv hT hsum
    obtain ⟨v, hv⟩ := Finite.exists_min τ
    by_cases hvT : τ v = T
    · refine ⟨T, ?_⟩
      have : C = fun _ => some (T : ZMod 3) := by
        funext u
        rw [hCv u, hclk.clk_eq u, le_antisymm (hT u) (hvT ▸ hv u), zero_add]
      rw [this]
      exact Reach.refl _
    · have hfree := hclk.free_of_le (v := v) fun w _ => hv w
      have hclk' := hclk.advance {v} (by rintro _ rfl; exact hfree)
      have hstep := reach_step (M := clockMachine) (G := G)
        (show Permitted SelectionMode.liberal {v} from trivial) C
      obtain ⟨c, hc⟩ := ih _ (by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · by_cases hu : u ∈ ({v} : Set G.graph.V)
          · rw [ite_eq_left hu]; omega
          · rw [ite_eq_right hu]
        · rw [ite_eq_left (Set.mem_singleton v)]
          have := hT v
          omega) _ _ (step clockMachine G C {v}) hclk' (fun u => by
          by_cases hu : u ∈ ({v} : Set G.graph.V)
          · have huv : u = v := hu
            subst huv
            rw [clock_step (Set.mem_singleton u) (hCv u), ite_eq_right,
              ite_eq_left (Set.mem_singleton u)]
            rintro ⟨w, hw, hw'⟩
            rw [hCv w] at hw'
            exact hfree w hw (Option.some_injective _ hw')
          · rw [step_of_notMem hu, ite_eq_right hu, hCv u]) (fun u => by
          by_cases hu : u ∈ ({v} : Set G.graph.V)
          · have huv : u = v := hu
            subst huv
            rw [ite_eq_left (Set.mem_singleton u)]
            have := hT u
            omega
          · rw [ite_eq_right hu]; exact hT u) rfl
      exact ⟨c, hstep.trans hc⟩

/-- A connected graph that is not complete has two vertices at distance two. -/
private theorem exists_induced_path (hG : G ∈ notComplete) :
    ∃ u v w, G.graph.G.Adj u v ∧ G.graph.G.Adj v w ∧ u ≠ w ∧ ¬ G.graph.G.Adj u w := by
  obtain ⟨u, x, hux, hadj⟩ := hG
  obtain ⟨v, hv, w, hw, hvw⟩ := G.connected.preconnected.exists_adj_of_mem_of_notMem
    (s := {y | y = u ∨ G.graph.G.Adj u y}) (Or.inl rfl) (not_or.2 ⟨hux.symm, hadj⟩)
  have hw' : ¬ (w = u ∨ G.graph.G.Adj u w) := hw
  push Not at hw'
  rcases hv with rfl | hv
  · exact absurd hvw hw'.2
  · exact ⟨u, v, w, hv, hvw, fun h => hw'.1 h.symm, hw'.2⟩

/-- From equal clocks on a graph that is not complete, some vertex can turn to `none`. -/
private theorem clock_visits (hG : G ∈ notComplete) (c : ZMod 3) :
    ∃ D, Reach SelectionMode.liberal clockMachine G (fun _ => some c) D ∧ ∃ v, D v = none := by
  classical
  obtain ⟨u, v, w, huv, hvw, huw, hadj⟩ := exists_induced_path hG
  have hne : ∀ x : ZMod 3, x ≠ x - 1 ∧ x + 1 - 1 = x ∧ x + 1 ≠ x := by decide
  obtain ⟨h1, h2, h3⟩ := hne c
  have hall : ∀ (C : G.graph.V → clockMachine.Q) (S : Set G.graph.V),
      Reach SelectionMode.liberal clockMachine G C (step clockMachine G C S) :=
    fun C S => reach_step (show Permitted SelectionMode.liberal S from trivial) C
  let C₀ : G.graph.V → clockMachine.Q := fun _ => some c
  let C₁ := step clockMachine G C₀ {u}ᶜ
  let C₂ := step clockMachine G C₁ {w}
  have e₁ : ∀ x, x ≠ u → C₁ x = some (c + 1) := by
    intro x hx
    refine (clock_step (C := C₀) (S := {u}ᶜ) hx rfl).trans (ite_eq_right ?_)
    rintro ⟨y, -, hy⟩
    exact h1 (Option.some_injective _ hy)
  have e₁' : C₁ u = some c := step_of_notMem fun h => h rfl
  have e₂ : C₂ w = some (c + 1 + 1) := by
    refine (clock_step (C := C₁) (S := {w}) rfl (e₁ w huw.symm)).trans (ite_eq_right ?_)
    rintro ⟨y, hy, hy'⟩
    have hyu : y ≠ u := by rintro rfl; exact hadj hy.symm
    rw [e₁ y hyu, h2] at hy'
    exact h3 (Option.some_injective _ hy')
  have e₂' : ∀ x, x ≠ w → C₂ x = C₁ x := fun x hx => step_of_notMem hx
  refine ⟨step clockMachine G C₂ {v}, (hall C₀ _).trans ((hall C₁ _).trans (hall C₂ _)), v, ?_⟩
  refine (clock_step (C := C₂) (S := {v}) rfl
    ((e₂' v hvw.ne).trans (e₁ v huv.ne'))).trans ?_
  rw [ite_eq_left ⟨u, huv.symm, by rw [e₂' u huw, e₁', h2]⟩, ite_eq_left ⟨w, hvw, e₂⟩]

end Clock

/-- With existence detection, stable consensus, liberal selection and strong fairness, the graphs
that are not complete are decided. -/
theorem notComplete_mem :
    notComplete ∈ classPower ⟨Detection.existence, AcceptanceMode.stable, SelectionMode.liberal,
      FairnessMode.strong⟩ := by
  rw [mem_classPower_iff]
  obtain ⟨M, hβ, hM⟩ := exists_decides_of_visits (M := clockMachine) (s := SelectionMode.liberal)
    (f := FairnessMode.strong) (Y := {none}) (L := notComplete) (by simp) fun G => by
      refine ⟨fun hG σ hσ => ?_, fun hG σ hσ => ?_⟩
      · let X : Set (G.graph.V → clockMachine.Q) := {D | ∃ v, D v = none}
        have hX : ∀ C, Reach SelectionMode.liberal clockMachine G (run clockMachine G σ 0) C →
            ∃ D ∈ X, Reach SelectionMode.liberal clockMachine G C D := by
          intro C hC
          rcases clock_ticking hC with h | h
          · exact ⟨C, h, Reach.refl _⟩
          · obtain ⟨c, hc⟩ := clock_flatten h
            obtain ⟨D, hD, hv⟩ := clock_visits hG c
            exact ⟨D, hv, hc.trans hD⟩
        obtain ⟨i, -, v, hv⟩ := strong_visits hσ X 0 hX 0
        exact ⟨i, v, hv⟩
      · rintro ⟨i, v, hv⟩
        obtain ⟨x, hx⟩ := clock_complete hG (reach_run (fair_permitted hσ) (Nat.zero_le i))
        have hv' : run clockMachine G σ i v = none := hv
        rcases hx v with h | h <;> rw [hv'] at h <;> simp at h
  exact ⟨M, hβ, trivial, hM⟩

/-- With stable consensus, liberal selection and weak fairness, the graphs that are not complete are
not decided, whatever the detection parameter `d`. -/
theorem notComplete_notMem (d : Detection) :
    notComplete ∉ classPower ⟨d, AcceptanceMode.stable, SelectionMode.liberal,
      FairnessMode.weak⟩ := by
  rw [mem_classPower_iff]
  rintro ⟨M, -, -, h⟩
  have h4 : labeledCycle 1 () ∈ notComplete := by
    refine ⟨(0 : Fin 4), (2 : Fin 4), (by decide : (0 : Fin 4) ≠ 2), ?_⟩
    change ¬ (SimpleGraph.cycleGraph 4).Adj 0 2
    decide
  obtain ⟨v, w, hvw, hadj⟩ := h.labeledCycle_mem (n' := 0) () h4
  refine hadj ?_
  change (SimpleGraph.cycleGraph 3).Adj v w
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact hvw

end Cslib.DistributedAutomataSchedulers
