/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CubicSubgraphDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to CUBIC SUBGRAPH

The theorem `satDec_polyManyOneRed_cubicSubgraph` composes the SAT reduction to 3-COLOR with a
polynomial-time graph construction. Cycles of degree-three vertices carry color selections to
constraint vertices. Two edges from the scaffold leave one edge at each constraint vertex for
a color selection or a local slack gadget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory

private abbrev Slot (ι : Type) := ι × ι × Fin 4

private inductive Node (ι : Type)
  | signal (i j : ι) (c : Fin 3)
  | gate (k : Slot ι)
  | spine (k : Slot ι) (p : Fin 4)
  | hub (k : Slot ι) (b : Bool)
  | slack (k : Slot ι) (p : Fin 5)
  deriving DecidableEq

private def Node.coordinates {ι : Type} : Node ι → ι × ι × Fin 51
  | .signal i j c => (i, j, ⟨c, by omega⟩)
  | .gate (i, j, t) => (i, j, ⟨3 + 12 * t, by omega⟩)
  | .spine (i, j, t) p => (i, j, ⟨4 + 12 * t + p, by omega⟩)
  | .hub (i, j, t) b => (i, j, ⟨8 + 12 * t + b.toNat, by cases b <;> simp <;> omega⟩)
  | .slack (i, j, t) p => (i, j, ⟨10 + 12 * t + p, by omega⟩)

private def Node.map {ι κ : Type} (f : ι → κ) : Node ι → Node κ
  | .signal i j c => .signal (f i) (f j) c
  | .gate (i, j, t) => .gate (f i, f j, t)
  | .spine (i, j, t) p => .spine (f i, f j, t) p
  | .hub (i, j, t) b => .hub (f i, f j, t) b
  | .slack (i, j, t) p => .slack (f i, f j, t) p

private theorem Node.map_injective {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (Node.map f) := by
  intro u v h
  cases u <;> cases v <;> dsimp [Node.map] at h <;>
    simp_all [hf.eq_iff, Prod.ext_iff]

private def cellNodes {ι : Type} (i j : ι) :=
  (List.finRange 3).map (Node.signal i j) ++
    (List.finRange 4).flatMap fun t =>
      [.gate (i, j, t), .hub (i, j, t) false, .hub (i, j, t) true] ++
      (List.finRange 4).map (Node.spine (i, j, t)) ++
      (List.finRange 5).map (Node.slack (i, j, t))

private theorem mem_cellNodes {ι : Type} (i j : ι) (u : Node ι) :
    u ∈ cellNodes i j ↔ u.coordinates.1 = i ∧ u.coordinates.2.1 = j := by
  cases u <;> (try cases_type Bool) <;> simp [cellNodes, Node.coordinates] <;> aesop

private theorem Node.coordinates_injective {ι : Type} :
    Function.Injective (Node.coordinates (ι := ι)) := by
  have tag : ∀ u ∈ cellNodes () (), ∀ v ∈ cellNodes () (),
      (u : Node Unit).coordinates.2.2 = v.coordinates.2.2 → u = v := by decide
  intro u v h
  have hp (x : Node ι) : x.map (fun _ => ()) ∈ cellNodes () () :=
    (mem_cellNodes _ _ _).mpr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have ht (x : Node ι) : (x.map (fun _ => ())).coordinates.2.2 = x.coordinates.2.2 := by
    cases x <;> rfl
  have htag : (u.map (fun _ => ())).coordinates.2.2 =
      (v.map (fun _ => ())).coordinates.2.2 := by
    rw [ht, ht, h]
  have hs := tag _ (hp u) _ (hp v) htag
  have hi := congrArg (fun p => p.1) h
  have hj := congrArg (fun p => p.2.1) h
  cases u <;> cases v <;> simp_all [Node.coordinates, Node.map, Prod.ext_iff]

private noncomputable instance instFintypeNode {ι : Type} [Fintype ι] : Fintype (Node ι) :=
  Fintype.ofInjective Node.coordinates Node.coordinates_injective

local notation "Index" n:arg => Fin (n + 3)

private def nextNat (bound x : ℕ) : ℕ := if x + 1 < bound then x + 1 else 0

private def next {n : ℕ} (x : Index n) : Index n :=
  ⟨nextNat (n + 3) x, by unfold nextNat; split <;> omega⟩

private def prev {n : ℕ} (x : Index n) : Index n :=
  ⟨if x.val = 0 then n + 2 else x.val - 1, by split <;> omega⟩

private theorem next_prev {n : ℕ} (x : Index n) : next (prev x) = x := by
  apply Fin.ext
  simp only [next, prev, nextNat]
  have hx := x.isLt
  split_ifs <;> omega

private theorem prev_next {n : ℕ} (x : Index n) : prev (next x) = x := by
  apply Fin.ext
  have hx := x.isLt
  by_cases h : x.val + 1 < n + 3 <;> simp [prev, next, nextNat, h]
  omega

private theorem next_ne {n : ℕ} (x : Index n) : next x ≠ x := by
  intro h
  have := congrArg Fin.val h
  simp only [next, nextNat] at this
  have hbound := x.isLt
  split_ifs at this <;> omega

private theorem prev_ne_next {n : ℕ} (x : Index n) : prev x ≠ next x := by
  intro h
  have := congrArg Fin.val h
  simp only [next, prev, nextNat] at this
  have hbound := x.isLt
  split_ifs at this <;> omega

private def advance {ι : Type} [Zero ι] [DecidableEq ι] (succ : ι → ι) (k : Slot ι) : Slot ι :=
  if h : k.2.2.val < 3 then (k.1, k.2.1, ⟨k.2.2.val + 1, by omega⟩)
  else if succ k.2.1 = 0 then (succ k.1, 0, 0) else (k.1, succ k.2.1, 0)

private def retreat {n : ℕ} (k : Slot (Index n)) : Slot (Index n) :=
  if k.2.2.val = 0 then
    if k.2.1.val = 0 then (prev k.1, prev 0, 3) else (k.1, prev k.2.1, 3)
  else (k.1, k.2.1, ⟨k.2.2.val - 1, by omega⟩)

private theorem idx_zero {n : ℕ} (i : Index n) : i.val = 0 ↔ i = 0 :=
  ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

private theorem advance_retreat {n : ℕ} (k : Slot (Index n)) :
    advance next (retreat k) = k := by
  rcases k with ⟨i, j, t⟩
  fin_cases t
  · by_cases hj : j = 0
    · subst j
      simp [retreat, advance, next_prev]
    · simp [retreat, advance, hj, next_prev]
  · rfl
  · rfl
  · rfl

private theorem retreat_advance {n : ℕ} (k : Slot (Index n)) :
    retreat (advance next k) = k := by
  rcases k with ⟨i, j, t⟩
  fin_cases t
  · rfl
  · rfl
  · rfl
  · by_cases hj : next j = 0
    · have hj' : prev (0 : Index n) = j := by rw [← hj, prev_next]
      simp [advance, retreat, hj, hj', prev_next]
    · simp [advance, retreat, hj, prev_next]

-- Port 0 selects a color. Port 1 attaches to a binary gate that forces the scaffold.
-- An edge of the source graph sends two ports of the same color to a common gate.
private def destination {ι : Type} [Zero ι] [DecidableEq ι] (A : ι → ι → Bool)
    (i j : ι) (c : Fin 3) : Slot ι :=
  if j = 0 then (i, 0, 3) else if A j i then (j, i, c.castSucc) else (i, j, c.castSucc)

private def choice {ι : Type} [Zero ι] (k : Slot ι) : Prop :=
  k.2.1 = 0 ∧ k.2.2 = 3

-- Subdivide one edge of a complete graph on four vertices. Vertex 0 receives the gate edge.
private def slackEdges : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private def wire {ι : Type} [Zero ι] [DecidableEq ι] (succ : ι → ι) (A : ι → ι → Bool) :
    Node ι → Node ι → Prop
  | .signal i j c, .signal i' j' c' => i = i' ∧ succ j = j' ∧ c = c'
  | .signal i j c, .gate k => destination A i j c = k
  | .spine k p, .spine l q =>
      (k = l ∧ p.val + 1 = q.val) ∨ (advance succ k = l ∧ p = 3 ∧ q = 0)
  | .spine k p, .hub l b => k = l ∧ p.val / 2 = b.toNat
  | .hub k _, .gate l => k = l
  | .slack k p, .slack l q => k = l ∧ ¬choice k ∧ (p, q) ∈ slackEdges
  | .slack k p, .gate l => k = l ∧ ¬choice k ∧ p = 0
  | _, _ => False

private def network {n : ℕ} (A : Index n → Index n → Bool) : SimpleGraph (Node (Index n)) :=
  SimpleGraph.fromRel (wire next A)

private theorem wire_ne {n : ℕ} {A : Index n → Index n → Bool} {u v : Node (Index n)}
    (h : wire next A u v) : u ≠ v := by
  rintro rfl
  cases u with
  | signal i j c => exact next_ne j h.2.1
  | spine k p => rcases h with h | ⟨_, h, h'⟩ <;> omega
  | slack k p => have hne : ∀ a : Fin 5, (a, a) ∉ slackEdges := by decide
                 exact hne p h.2.2
  | gate | hub => exact h

private theorem wire_asymm {n : ℕ} {A : Index n → Index n → Bool} {u v : Node (Index n)}
    (h : wire next A u v) (h' : wire next A v u) : False := by
  cases u <;> cases v <;> try contradiction
  · simp only [wire] at h h'
    exact prev_ne_next _ ((congrArg prev h.2.1).symm.trans (by
      rw [prev_next, h'.2.1]))
  · simp only [wire] at h h'
    rcases h with ⟨_, h⟩ | ⟨_, h, h₁⟩ <;>
      rcases h' with ⟨_, h'⟩ | ⟨_, h', h₂⟩ <;> omega
  · have ha : ∀ p q : Fin 5, (p, q) ∈ slackEdges → (q, p) ∉ slackEdges := by decide
    exact ha _ _ h.2.2 h'.2.2

private theorem adj_network {n : ℕ} {A : Index n → Index n → Bool} {u v : Node (Index n)} :
    (network A).Adj u v ↔ wire next A u v ∨ wire next A v u := by
  change u ≠ v ∧ (_ ∨ _) ↔ _
  exact ⟨And.right, fun h => ⟨h.elim wire_ne (Ne.symm ∘ wire_ne), h⟩⟩

private def spineNear {n : ℕ} (k : Slot (Index n)) (p : Fin 4) : List (Node (Index n)) :=
  ![[.spine (retreat k) 3, .spine k 1, .hub k false],
    [.spine k 0, .spine k 2, .hub k false],
    [.spine k 1, .spine k 3, .hub k true],
    [.spine k 2, .spine (advance next k) 0, .hub k true]] p

private def hubNear {ι : Type} (k : Slot ι) (b : Bool) : List (Node ι) :=
  if b then [.spine k 2, .spine k 3, .gate k] else [.spine k 0, .spine k 1, .gate k]

private def signalNear {n : ℕ} (A : Index n → Index n → Bool) (i j : Index n) (c : Fin 3) :
    List (Node (Index n)) :=
  [.signal i (prev j) c, .signal i (next j) c, .gate (destination A i j c)]

private def slackNear {ι : Type} (k : Slot ι) (p : Fin 5) : List (Node ι) :=
  ![[.slack k 1, .slack k 2, .gate k],
    [.slack k 0, .slack k 3, .slack k 4],
    [.slack k 0, .slack k 3, .slack k 4],
    [.slack k 1, .slack k 2, .slack k 4],
    [.slack k 1, .slack k 2, .slack k 3]] p

private theorem next_eq_iff {n : ℕ} {i j : Index n} : next i = j ↔ i = prev j :=
  ⟨fun h => by rw [← h, prev_next], fun h => by rw [h, next_prev]⟩

private theorem adj_spine {n : ℕ} {A : Index n → Index n → Bool}
    (k : Slot (Index n)) (p : Fin 4) (u : Node (Index n)) :
    (network A).Adj (.spine k p) u ↔ u ∈ spineNear k p := by
  cases u with
  | spine l q =>
    fin_cases p <;> fin_cases q <;>
      simp [adj_network, wire, spineNear, eq_comm]
    grind only [advance_retreat, retreat_advance]
  | hub l b =>
    fin_cases p <;> cases b <;> simp [adj_network, wire, spineNear, eq_comm, Bool.toNat]
  | signal | gate | slack =>
    fin_cases p <;> simp [adj_network, wire, spineNear]

private theorem adj_hub {n : ℕ} {A : Index n → Index n → Bool}
    (k : Slot (Index n)) (b : Bool) (u : Node (Index n)) :
    (network A).Adj (.hub k b) u ↔ u ∈ hubNear k b := by
  cases u with
  | spine l q =>
    fin_cases q <;> cases b <;> simp [adj_network, wire, hubNear, eq_comm, Bool.toNat]
  | signal | gate | hub | slack => cases b <;> simp [adj_network, wire, hubNear, eq_comm]

private theorem adj_signal {n : ℕ} {A : Index n → Index n → Bool}
    (i j : Index n) (c : Fin 3) (u : Node (Index n)) :
    (network A).Adj (.signal i j c) u ↔ u ∈ signalNear A i j c := by
  cases u with
  | signal i' j' c' =>
    simp [adj_network, wire, signalNear, next_eq_iff (i := j') (j := j)]
    tauto
  | gate | hub | spine | slack => simp [adj_network, wire, signalNear, eq_comm]

private theorem adj_slack {n : ℕ} {A : Index n → Index n → Bool}
    (k : Slot (Index n)) (p : Fin 5) (u : Node (Index n)) :
    (network A).Adj (.slack k p) u ↔ ¬choice k ∧ u ∈ slackNear k p := by
  cases u with
  | slack l q =>
    fin_cases p <;> fin_cases q <;>
      first
      | solve | simp [adj_network, wire, slackNear, slackEdges, eq_comm, and_comm]
      | (simp [adj_network, wire, slackNear, slackEdges, eq_comm]; aesop)
  | gate l =>
    fin_cases p <;> simp [adj_network, wire, slackNear, eq_comm]
    aesop
  | signal | hub | spine => fin_cases p <;> simp [adj_network, wire, slackNear]

private theorem adj_gate {n : ℕ} {A : Index n → Index n → Bool} {k : Slot (Index n)}
    {u : Node (Index n)} :
    (network A).Adj (.gate k) u ↔ u = .hub k false ∨ u = .hub k true ∨
      (u = .slack k 0 ∧ ¬choice k) ∨
      ∃ i j c, u = .signal i j c ∧ destination A i j c = k := by
  cases u with
  | hub l b => cases b <;> simp [adj_network, wire, eq_comm]
  | signal i j c => simp [adj_network, wire]
  | gate | spine => simp [adj_network, wire]
  | slack l p =>
    simp only [adj_network, wire, false_or, Node.slack.injEq]
    constructor
    · rintro ⟨rfl, hk, rfl⟩
      simp [hk]
    · rintro (h | h | ⟨⟨rfl, rfl⟩, hk⟩ | ⟨_, _, _, h, _⟩)
      · cases h
      · cases h
      · exact ⟨rfl, hk, rfl⟩
      · cases h

open Classical in
private theorem neighbors_of_list {V : Type} [Fintype V] {G : SimpleGraph V} {v : V}
    {l : List V} (hl : ∀ w, G.Adj v w ↔ w ∈ l) :
    G.neighborFinset v = l.toFinset := by
  ext w
  simpa using hl w

open Classical in
private theorem degree_of_list {V : Type} [Fintype V] {G : SimpleGraph V} {v : V}
    {l : List V} (hl : ∀ w, G.Adj v w ↔ w ∈ l) (hn : l.Nodup) :
    G.degree v = l.length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors_of_list hl,
    List.toFinset_card_of_nodup hn]

open Classical in
private theorem spine_degree {n : ℕ} {A : Index n → Index n → Bool} (k : Slot (Index n))
    (p : Fin 4) : (network A).degree (.spine k p) = 3 := by
  rw [degree_of_list (adj_spine k p)]
  · fin_cases p <;> rfl
  · fin_cases p <;> simp [spineNear]

open Classical in
private theorem hub_degree {n : ℕ} {A : Index n → Index n → Bool} (k : Slot (Index n))
    (b : Bool) : (network A).degree (.hub k b) = 3 := by
  rw [degree_of_list (adj_hub k b)]
  · cases b <;> rfl
  · cases b <;> simp [hubNear]

open Classical in
private theorem signal_degree {n : ℕ} {A : Index n → Index n → Bool} (i j : Index n)
    (c : Fin 3) : (network A).degree (.signal i j c) = 3 := by
  rw [degree_of_list (adj_signal i j c)]
  · rfl
  · simp [signalNear, prev_ne_next]

open Classical in
private theorem slack_degree {n : ℕ} {A : Index n → Index n → Bool} (k : Slot (Index n))
    (p : Fin 5) (hk : ¬choice k) : (network A).degree (.slack k p) = 3 := by
  rw [degree_of_list (fun u => (adj_slack k p u).trans (and_iff_right hk))]
  · fin_cases p <;> rfl
  · fin_cases p <;> simp [slackNear]

private def Used {V : Type} (H : SimpleGraph V) (v : V) : Prop := ∃ w, H.Adj v w

open Classical in
private theorem full {V : Type} [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G)
    (hc : ∀ v, H.degree v = 0 ∨ H.degree v = 3) {v : V}
    (hG : G.degree v = 3) (hv : Used H v) {w : V} (hw : G.Adj v w) : H.Adj v w := by
  have hpos : 0 < H.degree v := (H.degree_pos_iff_exists_adj v).mpr hv
  have heq : H.degree v = 3 := (hc v).resolve_left (Nat.ne_of_gt hpos)
  have hsub : H.neighborFinset v ⊆ G.neighborFinset v := by
    intro u hu
    simpa using hle (by simpa using hu : H.Adj v u)
  have hs := Finset.eq_of_subset_of_card_le hsub (by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      heq, hG])
  have hw' : w ∈ G.neighborFinset v := by simpa using hw
  rw [← hs] at hw'
  simpa using hw'

private theorem used_of_wire {n : ℕ} {A : Index n → Index n → Bool}
    {H : SimpleGraph (Node (Index n))} {u v : Node (Index n)}
    (forward : ∀ w, (network A).Adj u w → H.Adj u w) (h : wire next A u v) : Used H v :=
  ⟨u, (forward _ (adj_network.mpr (Or.inl h))).symm⟩

private theorem next_val {n : ℕ} {i : Index n} (hi : i.val + 1 < n + 3) :
    (next i).val = i.val + 1 := by simp [next, nextNat, hi]

private theorem next_last {n : ℕ} {i : Index n} (hi : i.val = n + 2) : next i = 0 := by
  apply Fin.ext
  have hh : ¬i.val + 1 < n + 3 := by omega
  simp [next, nextNat, hh]

private theorem cycle_all {n : ℕ} (P : Index n → Prop)
    (h : ∀ i, P i ↔ P (next i)) : ∀ i, P i ↔ P 0 := by
  intro i
  induction e : i.val generalizing i with
  | zero =>
    have hi : i = 0 := Fin.ext e
    simp [hi]
  | succ j ih =>
    let k : Index n := ⟨j, by omega⟩
    have hk : next k = i := Fin.ext (by rw [next_val (by dsimp [k]; omega)]; exact e.symm)
    rw [← hk, ← h, ih k rfl]

private theorem slots_all {n : ℕ} (P : Slot (Index n) → Prop)
    (h : ∀ k, P k ↔ P (advance next k)) : ∀ k, P k ↔ P (0, 0, 0) := by
  have row (i j : Index n) (t : Fin 4) : P (i, j, t) ↔ P (i, j, 0) := by
    have h₀ : P (i, j, 0) ↔ P (i, j, 1) := h _
    have h₁ : P (i, j, 1) ↔ P (i, j, 2) := h _
    have h₂ : P (i, j, 2) ↔ P (i, j, 3) := h _
    fin_cases t <;> tauto
  have col (i j : Index n) : P (i, j, 0) ↔ P (i, 0, 0) := by
    induction e : j.val generalizing j with
    | zero =>
      have hj : j = 0 := Fin.ext e
      simp [hj]
    | succ a ih =>
      let l : Index n := ⟨a, by omega⟩
      have hl : next l = j := Fin.ext (by rw [next_val (by dsimp [l]; omega)]; exact e.symm)
      have hj : j ≠ 0 := fun he => by have := (idx_zero j).mpr he; omega
      have ht : advance next (i, l, 3) = (i, j, 0) := by simp [advance, hl, hj]
      have he := h (i, l, 3)
      rw [ht] at he
      exact he.symm.trans ((row i l 3).trans (ih l rfl))
  have hop (i : Index n) : P (i, 0, 0) ↔ P (next i, 0, 0) := by
    let j : Index n := ⟨n + 2, by omega⟩
    have ht : advance next (i, j, 3) = (next i, 0, 0) := by
      simp [advance, next_last (i := j) rfl]
    have he := h (i, j, 3)
    rw [ht] at he
    exact ((row i j 3).trans (col i j)).symm.trans he
  rintro ⟨i, j, t⟩
  exact (row i j t).trans ((col i j).trans (cycle_all _ hop i))

private theorem castSucc_ne_last (c : Fin 3) : c.castSucc ≠ (3 : Fin 4) := by
  intro h
  have he := congrArg Fin.val h
  change c.val = 3 at he
  omega

private theorem port_choice {n : ℕ} {A : Index n → Index n → Bool} {i j l : Index n}
    {c : Fin 3} : destination A i j c = (l, 0, 3) ↔ i = l ∧ j = 0 := by
  by_cases hj : j = 0
  · simp [destination, hj]
  · by_cases hA : A j i <;> simp [destination, hj, hA, castSucc_ne_last]

private theorem anchor_val (n : ℕ) : (1 : Index n).val = 1 := rfl

private theorem anchor_ports {n : ℕ} {A : Index n → Index n → Bool}
    (ha : ∀ i j, A i j → 2 ≤ i.val ∧ i.val < j.val) {i j l : Index n} {c d : Fin 3}
    (h : destination A i j c = (l, 1, d.castSucc)) : i = l ∧ j = 1 ∧ c = d := by
  by_cases hj : j = 0
  · simp only [destination, hj, ite_true] at h
    have he := congrArg Prod.snd (congrArg Prod.snd h)
    exact (castSucc_ne_last d he.symm).elim
  · by_cases hA : A j i
    · have he : j = l ∧ i = 1 := by
        have h' : (j, i, c.castSucc) = (l, 1, d.castSucc) := by
          simpa [destination, hj, hA] using h
        exact ⟨congrArg Prod.fst h', congrArg (fun p => p.2.1) h'⟩
      have hle := (ha _ _ hA).1
      have hlt := (ha _ _ hA).2
      have hi : i.val = 1 := (congrArg Fin.val he.2).trans (anchor_val n)
      omega
    · have h' : (i, j, c.castSucc) = (l, 1, d.castSucc) := by
        simpa [destination, hj, hA] using h
      exact ⟨congrArg Prod.fst h', congrArg (fun p => p.2.1) h',
        Fin.ext (congrArg (fun p => p.2.2.val) h')⟩

private theorem anchor_wire {n : ℕ} {A : Index n → Index n → Bool}
    (ha : ∀ i j, A i j → 2 ≤ i.val ∧ i.val < j.val) (i : Index n) (c : Fin 3) :
    wire next A (.signal i 1 c) (.gate (i, 1, c.castSucc)) := by
  change destination A i 1 c = _
  have h : ¬A 1 i := fun h => by
    have hle := (ha _ _ h).1
    rw [anchor_val] at hle
    omega
  have h₁ : (1 : Index n) ≠ 0 := fun h => by
    have h' := (idx_zero (1 : Index n)).mpr h
    rw [anchor_val] at h'
    omega
  simp [destination, h₁, h]

open Classical in
private theorem outside {V : Type} [Fintype V] {H : SimpleGraph V} {v : V}
    (h : H.degree v = 3) {s : Finset V} (hs : s.card < 3) :
    ∃ u, H.Adj v u ∧ u ∉ s := by
  by_contra! h'
  have hc := Finset.card_le_card (s := H.neighborFinset v) (t := s)
    (fun u hu => h' u (by simpa using hu))
  rw [SimpleGraph.card_neighborFinset_eq_degree, h] at hc
  omega

open Classical in
private theorem unique_third {V : Type} [Fintype V] {H : SimpleGraph V} {v a b : V}
    (h : H.degree v = 3) (ha : H.Adj v a) (hb : H.Adj v b) (hab : a ≠ b) :
    ∃! u, H.Adj v u ∧ u ≠ a ∧ u ≠ b := by
  let s := ((H.neighborFinset v).erase a).erase b
  have ha' : a ∈ H.neighborFinset v := by simpa using ha
  have hb' : b ∈ (H.neighborFinset v).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, by simpa using hb⟩
  have hs : s.card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha',
      SimpleGraph.card_neighborFinset_eq_degree, h]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs
  have hmem (w : V) : w ∈ s ↔ H.Adj v w ∧ w ≠ a ∧ w ≠ b := by simp [s]; tauto
  exact ⟨u, (hmem u).mp (by simp [hu]), fun w hw => by
    simpa [hu] using (hmem w).mpr hw⟩

open Classical in
private theorem recover {n : ℕ} {A : Index n → Index n → Bool}
    (ha : ∀ i j, A i j → 2 ≤ i.val ∧ i.val < j.val)
    {H : SimpleGraph (Node (Index n))} (hle : H ≤ network A)
    (hne : H.edgeSet.Nonempty) (hc : ∀ v, H.degree v = 0 ∨ H.degree v = 3) :
    ∃ color : Index n → Fin 3, ∀ i j, A i j → color i ≠ color j := by
  have deg {v : Node (Index n)} (h : Used H v) : H.degree v = 3 :=
    (hc v).resolve_left (Nat.ne_of_gt ((H.degree_pos_iff_exists_adj v).mpr h))
  have push {u v : Node (Index n)} (hd : (network A).degree u = 3) (hu : Used H u)
      (he : (network A).Adj u v) : Used H v := ⟨u, (full hle hc hd hu he).symm⟩
  have link {u v : Node (Index n)} (hd : (network A).degree u = 3)
      (hd' : (network A).degree v = 3) (he : wire next A u v) : Used H u ↔ Used H v :=
    ⟨fun h => push hd h (adj_network.mpr (Or.inl he)),
      fun h => push hd' h (adj_network.mpr (Or.inr he))⟩
  have row (i : Index n) (c : Fin 3) (j : Index n) :
      Used H (.signal i j c) ↔ Used H (.signal i 0 c) := by
    apply cycle_all (fun j => Used H (.signal i j c)) _ j
    intro j
    exact link (signal_degree i j c) (signal_degree i (next j) c) ⟨rfl, rfl, rfl⟩
  have core (k : Slot (Index n)) (p : Fin 4) :
      Used H (.spine k p) ↔ Used H (.spine k 0) := by
    have a : Used H (.spine k 0) ↔ Used H (.spine k 1) :=
      link (spine_degree k 0) (spine_degree k 1) (Or.inl ⟨rfl, rfl⟩)
    have b : Used H (.spine k 1) ↔ Used H (.spine k 2) :=
      link (spine_degree k 1) (spine_degree k 2) (Or.inl ⟨rfl, rfl⟩)
    have c : Used H (.spine k 2) ↔ Used H (.spine k 3) :=
      link (spine_degree k 2) (spine_degree k 3) (Or.inl ⟨rfl, rfl⟩)
    fin_cases p <;> tauto
  have allcore (k : Slot (Index n)) (p : Fin 4) :
      Used H (.spine k p) ↔ Used H (.spine (0, 0, 0) 0) := by
    refine (core k p).trans (slots_all (fun l => Used H (.spine l 0)) (fun l => ?_) k)
    exact (core l 3).symm.trans (link (spine_degree l 3) (spine_degree _ 0)
      (Or.inr ⟨rfl, rfl, rfl⟩))
  have hub (k : Slot (Index n)) (b : Bool) :
      Used H (.hub k b) ↔ Used H (.spine (0, 0, 0) 0) := by
    cases b
    · exact (link (spine_degree k 0) (hub_degree k false) ⟨rfl, rfl⟩).symm.trans (allcore k 0)
    · exact (link (spine_degree k 2) (hub_degree k true) ⟨rfl, rfl⟩).symm.trans (allcore k 2)
  have signal (i j : Index n) (c : Fin 3) (hu : Used H (.signal i j c)) :
      Used H (.spine (0, 0, 0) 0) := by
    let k : Slot (Index n) := (i, 1, c.castSucc)
    have hg : Used H (.gate k) := used_of_wire
      (fun _ => full hle hc (signal_degree i 1 c) ((row i c 1).mpr ((row i c j).mp hu)))
      (anchor_wire ha i c)
    obtain ⟨u, he, hout⟩ := outside (deg hg) (s := {.slack k 0, .signal i 1 c}) (by simp)
    rcases adj_gate.mp (hle he) with rfl | rfl | ⟨rfl, _⟩ | ⟨a, b, d, rfl, hd⟩
    · exact (hub k false).mp ⟨_, he.symm⟩
    · exact (hub k true).mp ⟨_, he.symm⟩
    · exact (hout (by simp)).elim
    · obtain ⟨rfl, rfl, rfl⟩ := anchor_ports ha hd
      exact (hout (by simp)).elim
  have gate (k : Slot (Index n)) (hu : Used H (.gate k)) :
      Used H (.spine (0, 0, 0) 0) := by
    obtain ⟨u, he, hout⟩ := outside (deg hu) (s := {.slack k 0}) (by simp)
    rcases adj_gate.mp (hle he) with rfl | rfl | ⟨rfl, _⟩ | ⟨i, j, c, rfl, _⟩
    · exact (hub k false).mp ⟨_, he.symm⟩
    · exact (hub k true).mp ⟨_, he.symm⟩
    · exact (hout (by simp)).elim
    · exact signal i j c ⟨_, he.symm⟩
  have active : Used H (.spine (0, 0, 0) 0) := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have he' : H.Adj u v := he
      have hu : Used H u := ⟨v, he'⟩
      cases u with
      | signal i j c => exact signal i j c hu
      | gate k => exact gate k hu
      | hub k b => exact (hub k b).mp hu
      | spine k p => exact (allcore k p).mp hu
      | slack k p =>
        have hk := ((adj_slack k p v).mp (hle he')).1
        have step (a b : Fin 5) (h : .slack k b ∈ slackNear k a) :
            Used H (.slack k a) → Used H (.slack k b) :=
          fun h' => push (slack_degree k a hk) h' ((adj_slack k a _).mpr ⟨hk, h⟩)
        have h₀ : Used H (.slack k 0) := by
          fin_cases p
          · exact hu
          · exact step 1 0 (by simp [slackNear]) hu
          · exact step 2 0 (by simp [slackNear]) hu
          · exact step 1 0 (by simp [slackNear]) (step 3 1 (by simp [slackNear]) hu)
          · exact step 1 0 (by simp [slackNear]) (step 4 1 (by simp [slackNear]) hu)
        exact gate k (used_of_wire (fun _ => full hle hc (slack_degree k 0 hk) h₀)
          ⟨rfl, hk, rfl⟩)
  have third (k : Slot (Index n)) :
      ∃! u, H.Adj (.gate k) u ∧ u ≠ .hub k false ∧ u ≠ .hub k true := by
    have edge (b : Bool) : H.Adj (.gate k) (.hub k b) := by
      have hw : (network A).Adj (.hub k b) (.gate k) := adj_network.mpr (Or.inl rfl)
      exact (full hle hc (hub_degree k b) ((hub k b).mpr active) hw).symm
    exact unique_third (deg ⟨_, edge false⟩) (edge false) (edge true) (by simp)
  have selected {i j : Index n} {c : Fin 3} {k : Slot (Index n)}
      (hd : destination A i j c = k) :
      H.Adj (.gate k) (.signal i j c) ↔ Used H (.signal i 0 c) := by
    constructor
    · exact fun h => (row i c j).mp ⟨_, h.symm⟩
    · intro h
      have hw : (network A).Adj (.signal i j c) (.gate k) := adj_network.mpr (Or.inl hd)
      exact (full hle hc (signal_degree i j c) ((row i c j).mpr h) hw).symm
  have colors (i : Index n) : ∃! c, Used H (.signal i 0 c) := by
    obtain ⟨u, ⟨he, hf, ht⟩, hu⟩ := third (i, 0, 3)
    rcases adj_gate.mp (hle he) with h | h | ⟨_, h⟩ | ⟨a, b, c, rfl, h⟩
    · contradiction
    · contradiction
    · exact (h ⟨rfl, rfl⟩).elim
    · obtain ⟨ha, hb⟩ := port_choice.mp h
      subst a
      subst b
      refine ⟨c, ⟨_, he.symm⟩, fun d hd => ?_⟩
      have eq := hu (.signal i 0 d) ⟨(selected (port_choice.mpr ⟨rfl, rfl⟩)).mpr hd, by simp,
        by simp⟩
      exact (Node.signal.injEq _ _ _ _ _ _).mp eq |>.2.2
  choose color hcolor using fun i => (colors i).exists
  refine ⟨color, fun i j hA heq => ?_⟩
  have hij := ha i j hA
  let k : Slot (Index n) := (i, j, (color i).castSucc)
  have hj : j ≠ 0 := fun h => by have := (idx_zero j).mpr h; omega
  have hi : i ≠ 0 := fun h => by have := (idx_zero i).mpr h; omega
  have hnA : ¬A j i := fun h => by have := (ha j i h).2; omega
  have h₁ : destination A i j (color i) = k := by simp [k, destination, hj, hnA]
  have h₂ : destination A j i (color j) = k := by simp [k, destination, hi, hA, heq]
  obtain ⟨u, _, hu⟩ := third k
  have eq := (hu _ ⟨(selected h₁).mpr (hcolor i), by simp, by simp⟩).trans
    (hu _ ⟨(selected h₂).mpr (hcolor j), by simp, by simp⟩).symm
  exact (Nat.ne_of_lt hij.2) (congrArg Fin.val ((Node.signal.injEq ..).mp eq).1)

private theorem option_unique {n : ℕ} {A : Index n → Index n → Bool}
    {color : Index n → Fin 3} (hc : ∀ i j, A i j → color i ≠ color j)
    {i j a b : Index n} (he : destination A i j (color i) = destination A a b (color a)) :
    i = a ∧ j = b := by
  by_cases hj : j = 0
  · subst j
    have h' : destination A a b (color a) = (i, 0, 3) := by
      simpa [destination] using he.symm
    obtain ⟨hi, hb⟩ := port_choice.mp h'
    exact ⟨hi.symm, hb.symm⟩
  have nz : b ≠ 0 := by
    intro hb
    subst b
    exact hj (port_choice.mp (by simpa [destination] using he)).2
  by_cases hji : A j i <;> by_cases hba : A b a
  · have he' : (j, i, (color i).castSucc) = (b, a, (color a).castSucc) := by
      simpa [destination, hj, nz, hji, hba] using he
    exact ⟨congrArg (fun p => p.2.1) he', congrArg Prod.fst he'⟩
  · have he' : (j, i, (color i).castSucc) = (a, b, (color a).castSucc) := by
      simpa [destination, hj, nz, hji, hba] using he
    have ha : j = a := congrArg Prod.fst he'
    have ec : color i = color a := Fin.ext (congrArg (fun p => p.2.2.val) he')
    exact (hc j i hji ((congrArg color ha).trans ec.symm)).elim
  · have he' : (i, j, (color i).castSucc) = (b, a, (color a).castSucc) := by
      simpa [destination, hj, nz, hji, hba] using he
    have hb : i = b := congrArg Prod.fst he'
    have ec : color i = color a := Fin.ext (congrArg (fun p => p.2.2.val) he')
    exact (hc b a hba ((congrArg color hb).symm.trans ec)).elim
  · have he' : (i, j, (color i).castSucc) = (a, b, (color a).castSucc) := by
      simpa [destination, hj, nz, hji, hba] using he
    exact ⟨congrArg Prod.fst he', congrArg (fun p => p.2.1) he'⟩

private def restrict {V : Type} (G : SimpleGraph V) (on : V → Prop) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ on u ∧ on v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

open Classical in
private theorem realize {n : ℕ} {A : Index n → Index n → Bool}
    (color : Index n → Fin 3) (hc : ∀ i j, A i j → color i ≠ color j) :
    ∃ H : SimpleGraph (Node (Index n)), H ≤ network A ∧ H.edgeSet.Nonempty ∧
      ∀ v, H.degree v = 0 ∨ H.degree v = 3 := by
  let has (k : Slot (Index n)) := ∃ i j, destination A i j (color i) = k
  let on : Node (Index n) → Prop
    | .signal i _ c => c = color i
    | .slack k _ => ¬choice k ∧ ¬has k
    | _ => True
  let H := restrict (network A) on
  have picks (k : Slot (Index n)) : ∃ u : Node (Index n),
      u ≠ .hub k false ∧ u ≠ .hub k true ∧
      ∀ v, H.Adj (.gate k) v ↔ v ∈ [.hub k false, .hub k true, u] := by
    by_cases hh : has k
    · obtain ⟨i, j, he⟩ := hh
      refine ⟨.signal i j (color i), by simp, by simp, fun v => ?_⟩
      change (network A).Adj (.gate k) v ∧ True ∧ on v ↔ _
      simp only [adj_gate, true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl | ⟨rfl, -⟩ | ⟨a, b, c, rfl, e⟩, h⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (h.2 ⟨i, j, he⟩).elim
        · change c = color a at h
          subst c
          obtain ⟨rfl, rfl⟩ := option_unique hc (e.trans he.symm)
          exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, trivial⟩
        · exact ⟨Or.inr (Or.inl rfl), trivial⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, he⟩)), rfl⟩
    · have hk : ¬choice k := by
        rintro ⟨h₁, h₂⟩
        obtain ⟨i, j, t⟩ := k
        change j = 0 at h₁
        change t = 3 at h₂
        subst j
        subst t
        exact hh ⟨i, 0, by simp [destination]⟩
      refine ⟨.slack k 0, by simp, by simp, fun v => ?_⟩
      change (network A).Adj (.gate k) v ∧ True ∧ on v ↔ _
      simp only [adj_gate, true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl | ⟨rfl, _⟩ | ⟨i, j, c, rfl, he⟩, hv⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · change c = color i at hv
          exact (hh ⟨i, j, hv ▸ he⟩).elim
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, trivial⟩
        · exact ⟨Or.inr (Or.inl rfl), trivial⟩
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩)), hk, hh⟩
  have transfer {u : Node (Index n)} (hu : on u) (hn : ∀ v, (network A).Adj u v → on v) :
      H.degree u = (network A).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [SimpleGraph.mem_neighborFinset]
    exact ⟨And.left, fun h => ⟨h, hu, hn v h⟩⟩
  refine ⟨H, fun _ _ h => h.1, ⟨s(.hub (0, 0, 0) false, .gate (0, 0, 0)), ?_⟩, fun u => ?_⟩
  · exact ⟨adj_network.mpr (Or.inl rfl), trivial, trivial⟩
  by_cases hu : on u
  · right
    cases u with
    | gate k =>
      obtain ⟨v, h₁, h₂, hv⟩ := picks k
      rw [degree_of_list hv]
      · rfl
      · simp [Ne.symm h₁, Ne.symm h₂]
    | spine k p =>
      rw [transfer hu _, spine_degree]
      intro v h
      have hm := (adj_spine k p v).mp h
      fin_cases p <;> dsimp [spineNear] at hm <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> trivial
    | hub k b =>
      rw [transfer hu _, hub_degree]
      intro v h
      have hm := (adj_hub k b v).mp h
      cases b <;> dsimp [hubNear] at hm <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> trivial
    | signal i j c =>
      rw [transfer hu _, signal_degree]
      intro v h
      have hm := (adj_signal i j c v).mp h
      simp only [signalNear, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact hu
      · exact hu
      · trivial
    | slack k p =>
      have hk : ¬choice k := hu.1
      rw [transfer hu _, slack_degree k p hk]
      intro v h
      have hm := ((adj_slack k p v).mp h).2
      fin_cases p <;> dsimp [slackNear] at hm <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        rcases hm with rfl | rfl | rfl <;> first | exact hu | trivial
  · left
    exact Nat.eq_zero_of_not_pos (fun h =>
      let ⟨_, he⟩ := (H.degree_pos_iff_exists_adj u).mp h
      hu he.2.1)

private def out {ι : Type} [Zero ι] [DecidableEq ι] (succ : ι → ι) (A : ι → ι → Bool) :
    Node ι → List (Node ι)
  | .signal i j c => [.signal i (succ j) c, .gate (destination A i j c)]
  | .gate _ => []
  | .spine k p => if h : p.val < 3 then
      [.spine k ⟨p.val + 1, by omega⟩, .hub k (decide (2 ≤ p.val))]
    else [.spine (advance succ k) 0, .hub k true]
  | .hub k _ => [.gate k]
  | .slack k p => if k.2.1 = 0 ∧ k.2.2 = 3 then [] else
      ((slackEdges.filter fun e => e.1 == p).map fun e => .slack k e.2) ++
        if p = 0 then [.gate k] else []

private theorem mem_out {ι : Type} [Zero ι] [DecidableEq ι] (succ : ι → ι)
    (A : ι → ι → Bool) (u v : Node ι) : v ∈ out succ A u ↔ wire succ A u v := by
  cases u with
  | spine k p =>
    fin_cases p <;> cases v <;> try solve | simp [out, wire, eq_comm, Bool.toNat]
    all_goals
      rename_i l q
      fin_cases q <;> simp [out, wire, eq_comm]
  | slack k p =>
    by_cases hk : k.2.1 = 0 ∧ k.2.2 = 3
    · cases v <;> simp [out, wire, choice, hk]
    · fin_cases p <;> cases v <;> try solve | simp [out, wire, choice, hk, slackEdges, eq_comm]
      all_goals rename_i l q
      all_goals fin_cases q <;> simp [out, wire, choice, hk, slackEdges, eq_comm]
  | signal | gate | hub => cases v <;> simp [out, wire, eq_comm]

private theorem out_nodup {ι : Type} [Zero ι] [DecidableEq ι] (succ : ι → ι)
    (A : ι → ι → Bool) (u : Node ι) : (out succ A u).Nodup := by
  cases u with
  | spine k p => fin_cases p <;> simp [out]
  | slack k p =>
    by_cases hk : k.2.1 = 0 ∧ k.2.2 = 3
    · simp [out, hk]
    · fin_cases p <;> simp [out, hk, slackEdges]
  | signal | gate | hub => simp [out]

private def fill {ι : Type} (i j : ι) : Node Unit → Node ι
  | .signal _ _ c => .signal i j c
  | .gate (_, _, t) => .gate (i, j, t)
  | .hub (_, _, t) b => .hub (i, j, t) b
  | .spine (_, _, t) p => .spine (i, j, t) p
  | .slack (_, _, t) p => .slack (i, j, t) p

private theorem cellNodes_fill {ι : Type} (i j : ι) :
    (cellNodes (ι := Unit) () ()).map (fill i j) = cellNodes i j := by
  simp [cellNodes, List.map_map, List.map_flatMap, Function.comp_def, fill]

private theorem nodup_cellNodes {ι : Type} (i j : ι) : (cellNodes i j).Nodup := by
  have h : (cellNodes (ι := Unit) () ()).Nodup := by decide
  rw [← cellNodes_fill]
  apply h.map
  intro u v eq
  cases u <;> cases v <;> simp_all [fill, Prod.ext_iff]

private def cells {n : ℕ} : List (Node (Index n)) :=
  ((List.finRange (n + 3)) ×ˢ (List.finRange (n + 3))).flatMap fun (i, j) => cellNodes i j

private theorem cells_complete {n : ℕ} (u : Node (Index n)) : u ∈ cells := by
  exact List.mem_flatMap.mpr ⟨(u.coordinates.1, u.coordinates.2.1),
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, (mem_cellNodes _ _ _).mpr
      ⟨rfl, rfl⟩⟩

private theorem cells_nodup (n : ℕ) : (cells (n := n)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => nodup_cellNodes p.1 p.2, ?_⟩
  apply ((List.nodup_finRange _).product (List.nodup_finRange _)).imp_of_mem
  rintro ⟨i, j⟩ ⟨a, b⟩ _ _ h u hu hv
  obtain ⟨hi, hj⟩ := (mem_cellNodes _ _ u).mp hu
  obtain ⟨ha, hb⟩ := (mem_cellNodes _ _ u).mp hv
  exact h (Prod.ext (hi.symm.trans ha) (hj.symm.trans hb))

private def arcs {n : ℕ} (A : Index n → Index n → Bool) :=
  (cells (n := n)).flatMap fun u => (out next A u).map (u, ·)

private theorem mem_arcs {n : ℕ} {A : Index n → Index n → Bool} {u v : Node (Index n)} :
    (u, v) ∈ arcs A ↔ wire next A u v := by
  simp [arcs, List.mem_flatMap, List.mem_map, cells_complete, mem_out]

private theorem arcs_nodup {n : ℕ} (A : Index n → Index n → Bool) : (arcs A).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun u _ => (out_nodup next A u).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  apply (cells_nodup n).imp_of_mem
  intro a b _ _ h e ha hb
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, _, eq⟩ := List.mem_map.mp hb
  exact h (congrArg Prod.fst eq).symm

/-! ### The canonical graph encoding -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyDecode polyEncode
  polySize polyLengthLe)
open Computability

private def runBits (b : Bool) (k : ℕ) : Bits := List.replicate k b

private def address (i j tag : ℕ) : Bits :=
  runBits false i ++ true :: (runBits false j ++ true :: (runBits false tag ++ [true]))

private def label (u : Node ℕ) : Bits :=
  address u.coordinates.1 u.coordinates.2.1 u.coordinates.2.2.val

private theorem read_run (b z : Bool) (hz : z ≠ b) (k : ℕ) (xs : Bits) :
    (runBits b k ++ z :: xs).takeWhile (· == b) = runBits b k ∧
      ((runBits b k ++ z :: xs).dropWhile (· == b)).tail = xs := by
  induction k with
  | zero => simp [runBits, hz]
  | succ k ih => simpa [runBits, List.replicate_succ] using ih

private theorem address_inj {i j t a b c : ℕ} (h : address i j t = address a b c) :
    i = a ∧ j = b ∧ t = c := by
  have scanEq {i j : ℕ} {x y : Bits} (e : runBits false i ++ true :: x =
      runBits false j ++ true :: y) : i = j ∧ x = y := by
    have h₁ := congrArg (fun s => (s.takeWhile (· == false)).length) e
    have h₂ := congrArg (fun s => (s.dropWhile (· == false)).tail) e
    rw [read_run false true (by decide) i x |>.1, read_run false true (by decide) j y |>.1] at h₁
    rw [read_run false true (by decide) i x |>.2, read_run false true (by decide) j y |>.2] at h₂
    exact ⟨by simpa [runBits] using h₁, h₂⟩
  obtain ⟨hi, h⟩ := scanEq h
  obtain ⟨hj, h⟩ := scanEq h
  exact ⟨hi, hj, (scanEq h).1⟩

private def code {n : ℕ} (u : Node (Index n)) : ℕ :=
  decodeNat (label (u.map Fin.val))

private theorem canonical_word (x : Bits) (h : x.getLast? = some true) :
    bitEncode (decodeNat x) = x := by
  rw [BinaryNatEncoding.bitEncode_nat, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp [Cslib.Complexity.FramedCNF.normalizeNat, h]

private theorem encode_code {n : ℕ} (u : Node (Index n)) :
    bitEncode (code u) = label (u.map Fin.val) := by
  apply canonical_word
  unfold label address
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), ← List.cons_append,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), ← List.cons_append,
    List.getLast?_append_of_ne_nil _ (by decide : [true] ≠ [])]
  rfl

private theorem code_inj {n : ℕ} : Function.Injective (code (n := n)) := by
  intro u v h
  have h' := congrArg (bitEncode (α := ℕ)) h
  rw [encode_code, encode_code] at h'
  obtain ⟨hi, hj, ht⟩ := address_inj h'
  exact Node.map_injective Fin.val_injective (Node.coordinates_injective
    (Prod.ext hi (Prod.ext hj (Fin.ext ht))))

private theorem coordinates_bounded {n : ℕ} (u : Node (Index n)) :
    (u.map Fin.val).coordinates.1 < n + 3 ∧ (u.map Fin.val).coordinates.2.1 < n + 3 := by
  cases u <;> simp [Node.map, Node.coordinates]

private def vertexCount (n : ℕ) : ℕ := 2 ^ (2 * n + 57)

private theorem code_lt {n : ℕ} (u : Node (Index n)) : code u < vertexCount n := by
  unfold vertexCount
  rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, encode_code]
  obtain ⟨hi, hj⟩ := coordinates_bounded u
  have ht := (u.map Fin.val).coordinates.2.2.isLt
  simp only [label, address, runBits, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

private def embedding (n : ℕ) : Node (Index n) ↪ Fin (vertexCount n) :=
  ⟨fun u => ⟨code u, code_lt u⟩, fun _ _ h => code_inj (congrArg Fin.val h)⟩

private def target {n : ℕ} (A : Index n → Index n → Bool) : CubicSubgraphInstance :=
  (vertexCount n, (arcs A).map (Prod.map code code))

private theorem wellFormed_target {n : ℕ} (A : Index n → Index n → Bool) :
    WellFormed (target A) := by
  have inj : Function.Injective (Prod.map (code (n := n)) (code (n := n))) :=
    fun _ _ h => Prod.ext (code_inj (congrArg Prod.fst h)) (code_inj (congrArg Prod.snd h))
  refine ⟨(arcs_nodup A).map inj, fun e he => ?_⟩
  obtain ⟨⟨u, v⟩, hw, rfl⟩ := List.mem_map.mp he
  refine ⟨code_lt u, code_lt v, fun h => wire_ne (mem_arcs.mp hw) (code_inj h), ?_⟩
  intro h
  obtain ⟨⟨a, b⟩, ha, hab⟩ := List.mem_map.mp h
  have eq : (a, b) = (v, u) := inj hab
  rw [eq] at ha
  exact wire_asymm (mem_arcs.mp hw) (mem_arcs.mp ha)

private theorem graph_target {n : ℕ} (A : Index n → Index n → Bool) :
    Graph (target A) = (network A).map (embedding n) := by
  ext a b
  change Fin (vertexCount n) at a b
  change a ≠ b ∧ ((a.val, b.val) ∈ _ ∨ (b.val, a.val) ∈ _) ↔ _
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨_, h | h⟩ <;> obtain ⟨⟨u, v⟩, hw, eq⟩ := List.mem_map.mp h
    · exact ⟨u, v, adj_network.mpr (Or.inl (mem_arcs.mp hw)),
        Fin.ext (congrArg Prod.fst eq), Fin.ext (congrArg Prod.snd eq)⟩
    · exact ⟨v, u, adj_network.mpr (Or.inr (mem_arcs.mp hw)),
        Fin.ext (congrArg Prod.snd eq), Fin.ext (congrArg Prod.fst eq)⟩
  · rintro ⟨u, v, hw, rfl, rfl⟩
    refine ⟨fun h => hw.ne ((embedding n).injective h), ?_⟩
    exact (adj_network.mp hw).elim
      (fun h => Or.inl (List.mem_map_of_mem (mem_arcs.mpr h)))
      (fun h => Or.inr (List.mem_map_of_mem (mem_arcs.mpr h)))

open Classical in
private theorem map_degree_eq {V W : Type} [Fintype V] [Fintype W] (f : V ↪ W)
    (J : SimpleGraph V) (H : SimpleGraph W) (h : J.map f = H) (a : V) :
    H.degree (f a) = J.degree a := by
  subst H
  convert SimpleGraph.degree_map_apply J f a using 1
  congr 1
  apply Subsingleton.elim

open Classical in
private theorem map_degrees {V W : Type} [Fintype V] [Fintype W] (f : V ↪ W)
    (J : SimpleGraph V) (H : SimpleGraph W) (he : J.map f = H)
    (hd : ∀ u, J.degree u = 0 ∨ J.degree u = 3) (a : W) :
    H.degree a = 0 ∨ H.degree a = 3 := by
  by_cases ha : a ∈ Set.range f
  · obtain ⟨u, rfl⟩ := ha
    rw [map_degree_eq f J H he]
    exact hd u
  · left
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨b, hb⟩ := (H.degree_pos_iff_exists_adj a).mp hp
    rw [← he] at hb
    obtain ⟨u, _, _, hu, _⟩ := (SimpleGraph.map_adj ..).mp hb
    exact ha ⟨u, hu⟩

open Classical in
private theorem feasible_target {n : ℕ} {A : Index n → Index n → Bool}
    (ha : ∀ i j, A i j → 2 ≤ i.val ∧ i.val < j.val) :
    CubicSubgraphFeasible (target A) ↔
      ∃ color : Index n → Fin 3, ∀ i j, A i j → color i ≠ color j := by
  let f := embedding n
  constructor
  · rintro ⟨H, hle, hne, hd⟩
    rw [graph_target] at hle
    change SimpleGraph (Fin (vertexCount n)) at H
    let J := H.comap f
    have he : J.map f = H := by
      ext u v
      simp only [SimpleGraph.map_adj, J]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact hab
      · intro hab
        obtain ⟨a, b, _, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp (hle hab)
        exact ⟨a, b, hab, rfl, rfl⟩
    apply recover ha (H := J)
    · intro a b hab
      exact SimpleGraph.map_adj_apply.mp (hle hab)
    · obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
        (SimpleGraph.edgeSet_nonempty.mp hne)
      obtain ⟨a, b, hab, _, _⟩ := (SimpleGraph.map_adj ..).mp (he ▸ huv)
      exact ⟨s(a, b), hab⟩
    · intro a
      have hh := hd (f a)
      change H.degree (f a) = 0 ∨ H.degree (f a) = 3 at hh
      simpa only [map_degree_eq f J H he a] using hh
  · intro h
    obtain ⟨color, hc⟩ := h
    obtain ⟨J, hle, hne, hd⟩ := realize color hc
    refine ⟨J.map f, ?_, ?_, ?_⟩
    · rw [graph_target]
      intro a b hab
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp hab
      exact SimpleGraph.map_adj_apply.mpr (hle huv)
    · obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
        (SimpleGraph.edgeSet_nonempty.mp hne)
      exact ⟨s(f a, f b), SimpleGraph.map_adj_apply.mpr hab⟩
    · exact map_degrees f J _ rfl hd

/-! ### Scanning the source edge list -/

private def edgeWord (i j : ℕ) : Bits :=
  runBits true i ++ false :: (runBits true j ++ [true])

private inductive ScanPhase
  | header | first | second
  deriving DecidableEq

private instance instFiniteScanPhase : Finite ScanPhase :=
  Finite.of_injective (fun
    | ScanPhase.header => (0 : Fin 3)
    | ScanPhase.first => 1
    | ScanPhase.second => 2) (by intro a b h; cases a <;> cases b <;> simp_all)

private def scanEdge : ScanPhase → Bool → ScanPhase × Bits
  | .header, true => (.header, [])
  | .header, false => (.first, [])
  | .first, true => (.first, [true, true])
  | .first, false => (.second, [true, false])
  | .second, true => (.second, [true, true])
  | .second, false => (.first, [true, true, false])

private def edgeFrames (x : Bits) : Bits := scan scanEdge (fun _ => []) .header x

private theorem edgeFrames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeFrames (encodeE n es) = (es.map fun e => delimit (edgeWord e.1 e.2)).flatten := by
  let read (q : ScanPhase) := scan scanEdge (fun _ => []) q
  have step (q : ScanPhase) (m : ℕ) (r : Bits) :
      read q (runBits true m ++ r) =
        (if q = .header then [] else runBits true (2 * m)) ++ read q r := by
    induction m with
    | zero => simp [runBits]
    | succ m ih =>
      cases q <;> simp_all [read, runBits, scan, scanEdge, List.replicate_succ, Nat.mul_succ]
  have encoded (m : ℕ) : (runBits true m).flatMap (fun b => [true, b]) = runBits true (2*m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [runBits, List.replicate_succ, List.flatMap_cons] at ih ⊢
      rw [ih, Nat.mul_succ, Nat.add_comm (2*m), List.replicate_add]
      rfl
  change read .header (runBits true n ++ false :: edgeBits es) = _
  rw [step]
  change read .first (edgeBits es) = _
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he : edgeBits ((u, v) :: es) =
        runBits true u ++ false :: (runBits true v ++ false :: edgeBits es) := by
      simp [edgeBits, runBits]
    rw [he]
    rw [step]
    change runBits true (2*u) ++ ([true, false] ++ read .second
      (runBits true v ++ false :: edgeBits es)) = _
    rw [step]
    change runBits true (2*u) ++ true :: false ::
        (runBits true (2*v) ++ true :: true :: false :: read .first (edgeBits es)) =
      delimit (edgeWord u v) ++ _
    have hd : delimit (edgeWord u v) =
        runBits true (2*u) ++ true :: false ::
          (runBits true (2*v) ++ [true, true, false]) := by
      unfold edgeWord
      rw [FrameMap.delimit_append, encoded]
      change _ ++ true :: false :: delimit (runBits true v ++ [true]) = _
      rw [FrameMap.delimit_append, encoded]
      rfl
    rw [ih, hd]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private def edgeOccurs (x : Bits) (i j : ℕ) : Bool :=
  anyF (fun p q => decide (decodeNat p = decodeNat q)) (edgeWord i j) (edgeFrames x)

private theorem occurs_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) :
    edgeOccurs (encodeE n es) i j ↔ (i, j) ∈ es := by
  have key (a b : ℕ) : bitEncode (decodeNat (edgeWord a b)) = edgeWord a b :=
    canonical_word _ (by
      unfold edgeWord
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), ← List.cons_append,
        List.getLast?_append_of_ne_nil _ (by decide : [true] ≠ [])]
      rfl)
  have inj {a b : ℕ} (h : decodeNat (edgeWord i j) = decodeNat (edgeWord a b)) :
      i = a ∧ j = b := by
    have h' := congrArg (bitEncode (α := ℕ)) h
    rw [key, key] at h'
    have hh := congrArg (fun s => (s.takeWhile (· == true)).length) h'
    change ((runBits true i ++ false :: _).takeWhile (· == true)).length =
      ((runBits true a ++ false :: _).takeWhile (· == true)).length at hh
    rw [(read_run true false (by decide) i _).1, (read_run true false (by decide) a _).1] at hh
    have hi : i = a := by simpa [runBits] using hh
    subst a
    exact ⟨rfl, by simpa [edgeWord, runBits] using congrArg List.length h'⟩
  have hs : edgeFrames (encodeE n es) =
      ((es.map fun e => edgeWord e.1 e.2).map delimit).flatten := by
    simp [edgeFrames_encodeE, List.map_map, Function.comp_def]
  simp only [edgeOccurs, hs, anyF,
    undelimitBlocks_flatten_delimit, List.any_eq_true, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, he, rfl⟩, hh⟩
    obtain ⟨rfl, rfl⟩ := inj hh
    exact he
  · exact fun he => ⟨_, ⟨(i, j), he, rfl⟩, rfl⟩

private def sourceEdge (x : Bits) (i j : ℕ) : Bool :=
  decide (2 ≤ i) && decide (i < j) &&
    (edgeOccurs x (i-2) (j-2) || edgeOccurs x (j-2) (i-2))

private theorem sourceEdge_order (x : Bits) (i j : ℕ) (h : sourceEdge x i j) :
    2 ≤ i ∧ i < j := by
  simp only [sourceEdge, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem coloring_source {n m : ℕ} {es : List (ℕ × ℕ)} (hm : m ≤ n)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
    (∃ color : Index n → Fin 3,
        ∀ i j, sourceEdge (encodeE m es) i.val j.val → color i ≠ color j) ↔
      (edgeGraph m es).Colorable 3 := by
  rw [colorable_iff_exists_colProper hb]
  have e (i j : ℕ) : sourceEdge (encodeE m es) i j ↔
      (2 ≤ i ∧ i < j) ∧ ((i-2, j-2) ∈ es ∨ (j-2, i-2) ∈ es) := by
    simp [sourceEdge, occurs_encodeE]
  constructor
  · rintro ⟨c, hc⟩
    let cv (i : ℕ) : Fin 3 := if h : i + 2 < n + 3 then c ⟨i+2, h⟩ else 0
    refine ⟨cv, ?_⟩
    rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, hne⟩ := hb _ h
    have hi' : i + 2 < n + 3 := by dsimp at hi; omega
    have hj' : j + 2 < n + 3 := by dsimp at hj; omega
    simp only [cv, hi', hj', dite_true]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply hc _ _
      change sourceEdge (encodeE m es) (i+2) (j+2) = true
      exact (e _ _).mpr ⟨⟨by omega, by dsimp at hlt; omega⟩, Or.inl (by simpa)⟩
    · apply Ne.symm
      apply hc _ _
      change sourceEdge (encodeE m es) (j+2) (i+2) = true
      exact (e _ _).mpr ⟨⟨by omega, by dsimp at hlt; omega⟩, Or.inr (by simpa)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c (i.val-2), fun i j h => ?_⟩
    rcases ((e _ _).mp h).2 with h' | h'
    · exact hc _ h'
    · exact (hc _ h').symm

/-! ### Polynomial-time tabulation -/

private theorem polyRawId : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private theorem polyRun {f : Bits → Bits} (hf : IsPolyTime f) (b : Bool) :
    IsPolyTime fun s => runBits b (f s).length := by
  convert hf.comp (polyScan (fun (_ : Unit) _ => ((), [b])) (fun _ => []) ()) using 1
  funext x
  change _ = scan _ _ () (f x)
  induction (f x) <;> simp_all [scan, runBits, List.replicate_succ]

private theorem polyLE {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide ((f x).length ≤ (g x).length) :=
  (polyPair hg hf).comp polyLengthLe

private theorem polyLT {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide ((f x).length < (g x).length) := by
  convert polyNotB (polyLE hg hf) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

-- Each unused ticket reserves enough space for one iteration's output.
private def reserved (q : Polynomial ℕ) (input ticket acc : Bits) : Bits :=
  let m := input.length + 2 * ticket.length + 1
  delimit input ++ (delimit ticket ++ (delimit (runBits false (m * q.eval m)) ++ acc))

private def foldStep (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let payload := afterFrame s
  let ticket := firstFrame payload
  let input := firstFrame s
  let acc := afterFrame (afterFrame payload)
  let proposed := reserved q input ticket.tail (f input ticket.tail.length ++ acc)
  if proposed.length ≤ s.length ∧ ticket ≠ [] then proposed else s

private theorem polyReserved (q : Polynomial ℕ) {x w a : Bits → Bits}
    (hx : IsPolyTime x) (hw : IsPolyTime w) (ha : IsPolyTime a) :
    IsPolyTime fun s => reserved q (x s) (w s) (a s) := by
  have h := (polyPack hw hx).comp (polySize (Polynomial.X * q))
  have hp : IsPolyTime fun s =>
      runBits false (((x s).length + 2 * (w s).length + 1) *
        q.eval ((x s).length + 2 * (w s).length + 1)) := by
    simpa [Function.comp_def, List.length_append, length_delimit, Polynomial.eval_mul,
      runBits, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  exact polyPack hx (polyPack hw (polyPack hp ha))

private theorem polyFoldStep (q : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (foldStep q f) := by
  have hx := polyFirstFrame
  have hw := polyAfterFrame.comp polyFirstFrame
  have ht := hw.comp polyTail
  have hbody := (polyPack ht hx).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hbody
  have hnew := polyReserved q hx ht
    (polyAppend hbody ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
  change IsPolyTime (fun s => foldStep q f s)
  simpa [foldStep, Function.comp_def, List.isEmpty_iff] using
    polyIte (IsPolyTime.combine Bool.and (polyLE hnew polyRawId) (polyNotB (hw.comp polyIsEmpty)))
      hnew polyRawId

private theorem foldStep_run {q : Polynomial ℕ} {f : Bits → ℕ → Bits}
    (hf : ∀ s, (f (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (x w acc : Bits) (steps : ℕ) (hw : w.length ≤ steps) :
    (foldStep q f)^[steps] (reserved q x w acc) =
      reserved q x [] (((List.range w.length).flatMap (f x)) ++ acc) := by
  induction w generalizing steps acc with
  | nil =>
    have hfix : foldStep q f (reserved q x [] acc) = reserved q x [] acc := by
      simp [foldStep, reserved]
    simpa using Function.iterate_fixed hfix steps
  | cons bit w ih =>
    cases steps with
    | zero => simp at hw
    | succ steps =>
      let m := x.length + 2 * w.length + 1
      have hm : (delimit w ++ x).length = m := by simp [m, length_delimit]; omega
      have hlen := hf (delimit w ++ x)
      rw [hm, firstFrame_delimit, afterFrame_delimit] at hlen
      have hreserve : m * q.eval m + (f x w.length).length ≤ (m+2) * q.eval (m+2) := by
        calc
          _ ≤ (m+2) * q.eval m := by
            rw [Nat.add_mul m 2]
            exact Nat.add_le_add_left (by omega) _
          _ ≤ _ := Nat.mul_le_mul_left _ (TM2Composition.eval_mono _ (by omega))
      have hfits : (reserved q x w (f x w.length ++ acc)).length ≤
          (reserved q x (bit :: w) acc).length := by
        unfold reserved
        have eq : x.length + 2 * (bit :: w).length + 1 = m+2 := by simp [m]; omega
        rw [eq]
        change (delimit x ++ (delimit w ++
          (delimit (runBits false (m * q.eval m)) ++ (f x w.length ++ acc)))).length ≤ _
        simp only [List.length_append, length_delimit, runBits, List.length_replicate,
          List.length_cons]
        omega
      have he : foldStep q f (reserved q x (bit :: w) acc) =
          reserved q x w (f x w.length ++ acc) := by
        unfold foldStep
        simp only [reserved, firstFrame_delimit, afterFrame_delimit, List.tail_cons]
        exact ite_eq_left ⟨hfits, List.cons_ne_nil _ _⟩
      rw [Function.iterate_succ_apply, he, ih _ _ (by simpa using hw)]
      simp [List.range_succ]

private theorem polyTabulate {w : Bits → Bits} {f : Bits → ℕ → Bits} (hw : IsPolyTime w)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (w x).length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have hiter := IsPolyTime.iterate (polyFoldStep q hf) 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold foldStep
    dsimp only
    split_ifs <;> omega)
  have ht := (polyReserved q polyRawId hw (polyConst [])).comp hiter
  have h := ht.comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  convert h using 1
  funext x
  simp only [Function.comp_apply, id_eq]
  rw [foldStep_run hq _ _ _ _ (by simp [reserved, length_bitEncode_bits, length_delimit]; omega)]
  simp [reserved]

/-! ### Emitting the graph -/

private theorem polyOccurs {x i j : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime fun s => edgeOccurs (x s) (i s).length (j s).length :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame)
    (polyAppend (polyRun hi true)
      (polyAppend (polyConst [false]) (polyAppend (polyRun hj true) (polyConst [true]))))
    (hx.comp (polyScan scanEdge (fun _ => []) .header))

private theorem polySource {x i j : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime fun s => sourceEdge (x s) (i s).length (j s).length := by
  have tail := polyTail.comp polyTail
  have h₁ := polyOccurs hx (hi.comp tail) (hj.comp tail)
  have h₂ := polyOccurs hx (hj.comp tail) (hi.comp tail)
  have h := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyLE (polyConst [false, false]) hi) (polyLT hi hj))
    (IsPolyTime.combine Bool.or h₁ h₂)
  simpa only [sourceEdge, Function.comp_apply, List.length_tail, Nat.sub_sub, List.length_cons,
    List.length_nil] using h

private def axis (x : Bits) : Bits := [false, false, false] ++ x

private theorem polyAxis : IsPolyTime axis := polyAppend (polyConst [false, false, false]) polyRawId

private def nextWord (x w : Bits) : Bits :=
  if w.length + 1 < x.length + 3 then false :: w else []

private theorem polyNext {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => nextWord (x s) (w s) := by
  convert polyIte (polyLT (polyAppend (polyConst [false]) hw) (hx.comp polyAxis))
      (polyAppend (polyConst [false]) hw) (polyConst []) using 1
  funext s
  have h₁ : ([false] ++ w s).length = (w s).length + 1 := rfl
  have h₂ : (axis (x s)).length = (x s).length + 3 := by simp [axis]
  simp only [nextWord, Function.comp_apply, h₁, h₂, decide_eq_true_eq]
  rfl

private theorem nextWord_length (x w : Bits) :
    (nextWord x w).length = nextNat (x.length + 3) w.length := by
  simp [nextWord, nextNat, apply_ite List.length]

private theorem polyAddress {i j : Bits → Bits} (hi : IsPolyTime i) (hj : IsPolyTime j)
    (tag : ℕ) : IsPolyTime fun s => address (i s).length (j s).length tag :=
  polyAppend (polyRun hi false) (polyAppend (polyConst [true]) (polyAppend (polyRun hj false)
    (polyConst (true :: (runBits false tag ++ [true])))))

private theorem label_fill (u : Node Unit) (i j : ℕ) :
    label (fill i j u) = address i j u.coordinates.2.2.val := by
  cases u <;> rfl

private theorem polySend {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => delimit (delimit (a s) ++ b s) := (polyPack ha hb).comp polyDelimit

private def writeNode (x : Bits) (u : Node ℕ) : Bits :=
  (out (nextNat (x.length + 3)) (sourceEdge x) u).flatMap fun v =>
    delimit (delimit (label u) ++ label v)

private theorem polyWriteNode {x i j : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hj : IsPolyTime j) (u : Node Unit) :
    IsPolyTime fun s => writeNode (x s) (fill (i s).length (j s).length u) := by
  have addr {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) (v : Node Unit) :
      IsPolyTime fun s => label (fill (a s).length (b s).length v) := by
    simpa only [label_fill] using polyAddress ha hb v.coordinates.2.2.val
  have origin := addr hi hj u
  have hn := polyNext hx hj
  have hn' := polyNext hx hi
  have hz := hj.comp polyIsEmpty
  have hz' := hn.comp polyIsEmpty
  have empty := polyConst ([] : Bits)
  have izero : IsPolyTime (fun _ : Bits => ([] : Bits)) := empty
  have emitStatic (vs : List (Node Unit)) : IsPolyTime fun s =>
      vs.flatMap fun v =>
        delimit (delimit (label (fill (i s).length (j s).length u)) ++
          label (fill (i s).length (j s).length v)) := by
    induction vs with
    | nil => exact empty
    | cons v vs ih => exact polyAppend (polySend origin (addr hi hj v)) ih
  cases u with
  | signal a b c =>
    have dest := polyIte hz (addr hi izero (.gate ((), (), 3)))
      (polyIte (polySource hx hj hi) (addr hj hi (.gate ((), (), c.castSucc)))
        (addr hi hj (.gate ((), (), c.castSucc))))
    convert polyAppend (polySend origin (addr hi hn (.signal () () c)))
      (polySend origin dest) using 1
    funext s
    simp only [writeNode, fill, out, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      destination, nextWord_length]
    simp only [Function.comp_apply, List.isEmpty_iff, ← List.length_eq_zero_iff]
    split <;> simp_all
    split <;> rfl
  | gate k => obtain ⟨a, b, t⟩ := k; exact empty
  | hub k b =>
    obtain ⟨a, d, t⟩ := k
    simpa [writeNode, fill, out] using emitStatic [.gate ((), (), t)]
  | spine k p =>
    obtain ⟨a, b, t⟩ := k
    fin_cases p
    · simpa [writeNode, fill, out] using
        emitStatic [.spine ((), (), t) 1, .hub ((), (), t) false]
    · simpa [writeNode, fill, out] using
        emitStatic [.spine ((), (), t) 2, .hub ((), (), t) false]
    · simpa [writeNode, fill, out] using
        emitStatic [.spine ((), (), t) 3, .hub ((), (), t) true]
    · have h : IsPolyTime fun s => label (.spine
          (advance (nextNat ((x s).length + 3)) ((i s).length, (j s).length, t)) 0) := by
        by_cases ht : t.val < 3
        · simpa [advance, ht, fill] using
            addr hi hj (.spine ((), (), ⟨t.val + 1, by omega⟩) 0)
        · convert polyIte hz' (addr hn' izero (.spine ((), (), 0) 0))
            (addr hi hn (.spine ((), (), 0) 0)) using 1
          funext s
          simp only [advance, dite_eq_right ht]
          simp only [Function.comp_apply, List.isEmpty_iff, ← List.length_eq_zero_iff,
            nextWord_length, fill, List.length_nil]
          split <;> rfl
      simpa [writeNode, fill, out] using polyAppend (polySend origin h)
        (polySend origin (addr hi hj (.hub ((), (), t) true)))
  | slack k p =>
    obtain ⟨a, b, t⟩ := k
    let ys := ((slackEdges.filter fun e => e.1 == p).map
      fun e => Node.slack ((), (), t) e.2) ++ if p = 0 then [.gate ((), (), t)] else []
    have hh := emitStatic ys
    by_cases ht : t = 3
    · subst t
      convert polyIte hz empty hh using 1
      funext s
      simp only [writeNode, fill, out, and_true, Function.comp_apply, List.isEmpty_iff,
        ← List.length_eq_zero_iff]
      split <;> simp [ys, List.flatMap_append, List.flatMap_map, apply_ite (List.flatMap _)]
    · simpa [writeNode, fill, out, ht, ys, List.flatMap_append, List.flatMap_map, List.map_map,
        Function.comp_def, apply_ite (List.flatMap _)] using hh

private def writeCell (x : Bits) (i j : ℕ) : Bits :=
  (cellNodes i j).flatMap (writeNode x)

private theorem polyWriteCell {x i j : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime fun s => writeCell (x s) (i s).length (j s).length := by
  have hs (vs : List (Node Unit)) : IsPolyTime fun s =>
      vs.flatMap fun v => writeNode (x s) (fill (i s).length (j s).length v) := by
    induction vs with
    | nil => exact polyConst []
    | cons v vs ih => exact polyAppend (polyWriteNode hx hi hj v) ih
  convert hs (cellNodes () ()) using 1
  funext s
  rw [writeCell, ← cellNodes_fill, List.flatMap_map]

private def writeEdges (x : Bits) : Bits :=
  let indices := List.range (x.length + 3)
  (indices.product indices).flatMap fun ij => writeCell x ij.1 ij.2

private theorem polyWriteEdges : IsPolyTime writeEdges := by
  have h := polyTabulate (f := fun s j => writeCell (afterFrame s) (firstFrame s).length j)
    (polyAfterFrame.comp polyAxis)
    (polyWriteCell (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)
      polyFirstFrame)
  have h' := polyTabulate (f := fun x i =>
      (List.range (x.length+3)).flatMap fun j => writeCell x i j) polyAxis
      (by simpa [axis] using h)
  have he (x : Bits) : (axis x).length = x.length + 3 := by simp [axis]
  change IsPolyTime (fun x => writeEdges x)
  simpa only [writeEdges, List.product, List.flatMap_assoc, List.flatMap_map, he] using h'

private def convertGraph (x : Bits) : Bits :=
  let zeros := runBits false x.length
  delimit (zeros ++ (zeros ++ (runBits false 57 ++ [true]))) ++ writeEdges x

private theorem polyConvertGraph : IsPolyTime convertGraph :=
  let h := polyRun polyRawId false
  polyPack (polyAppend h (polyAppend h (polyConst (runBits false 57 ++ [true])))) polyWriteEdges

private theorem map_out {n : ℕ} (A : ℕ → ℕ → Bool) (u : Node (Index n)) :
    (out next (fun i j => A i.val j.val) u).map (Node.map Fin.val) =
      out (nextNat (n+3)) A (u.map Fin.val) := by
  cases u with
  | signal i j c =>
    simp only [out, Node.map, List.map_cons, List.map_nil, next]
    have h : j = 0 ↔ j.val = 0 := (idx_zero j).symm
    simp only [destination, h]
    split <;> simp
    split <;> rfl
  | gate k => rfl
  | hub k b => rfl
  | spine k p =>
    obtain ⟨i, j, t⟩ := k
    simp only [out, Node.map]
    split
    · rfl
    · simp only [List.map_cons, List.map_nil, advance]
      split
      · rfl
      · have he : next j = 0 ↔ nextNat (n+3) j.val = 0 := (idx_zero (next j)).symm
        simp only [he]
        split <;> rfl
  | slack k p =>
    obtain ⟨i, j, t⟩ := k
    simp only [out, Node.map, ← idx_zero j]
    split
    · rfl
    · rw [List.map_append, List.map_map]
      split <;> rfl

private theorem writeNode_agrees (x : Bits) (u : Node (Index x.length)) :
    writeNode x (u.map Fin.val) =
      (out next (fun i j => sourceEdge x i.val j.val) u).flatMap
        fun v => delimit (delimit (bitEncode (code u)) ++ bitEncode (code v)) := by
  rw [writeNode, ← map_out]
  simp only [List.flatMap_map, encode_code]

private theorem writeEdges_agrees (x : Bits) :
    writeEdges x = bitEncode (target (fun (i j : Index x.length) =>
      sourceEdge x i.val j.val)).2 := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  unfold target
  rw [List.flatMap_map]
  change _ = (arcs _).flatMap fun e =>
    delimit (delimit (bitEncode (code e.1)) ++ bitEncode (code e.2))
  simp only [arcs, cells, List.flatMap_assoc, List.flatMap_map, SProd.sprod, List.product]
  simp only [writeEdges, List.product, List.flatMap_assoc, List.flatMap_map]
  have hr : (List.finRange (x.length + 3)).map Fin.val = List.range (x.length + 3) := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  rw [← hr]
  simp only [List.flatMap_map, writeCell]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro j _
  have he : (cellNodes i j).map (Node.map Fin.val) = cellNodes i.val j.val := by
    rw [← cellNodes_fill, ← cellNodes_fill, List.map_map]
    congr 1
  rw [← he, List.flatMap_map]
  simp only [writeNode_agrees]

private theorem convertGraph_eq (x : Bits) :
    convertGraph x = bitEncode (target (fun (i j : Index x.length) =>
      sourceEdge x i.val j.val)) := by
  rw [convertGraph, writeEdges_agrees]
  rw [show bitEncode (target (fun (i j : Index x.length) =>
    sourceEdge x i.val j.val)) = delimit (bitEncode (vertexCount x.length)) ++ _ from rfl]
  rw [BinaryNatEncoding.bitEncode_nat, vertexCount, Emit3.encodeNat_two_pow]
  simp only [runBits, two_mul, List.replicate_add, List.append_assoc]

private theorem convert_correct (x : Bits) :
    Cslib.CookLevin.satDec x = cubicSubgraphDec (convertGraph (reduceCol x)) := by
  obtain ⟨m, es, h, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, h, convertGraph_eq]
  apply Bool.eq_iff_iff.mpr
  have hb' : ∀ e ∈ es, e.1 < m ∧ e.2 < m := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hm : m ≤ (encodeE m es).length := by simp [encodeE]
  simp only [col3Dec_encodeE_eq_true, true_and, cubicSubgraphDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed_target]
  rw [feasible_target (fun i j => sourceEdge_order _ i.val j.val)]
  rw [and_iff_right hb']
  exact (coloring_source hm hb).symm

/-- **SAT reduces to CUBIC SUBGRAPH.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT32]; Stewart (1994). -/
public theorem satDec_polyManyOneRed_cubicSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cubicSubgraphDec :=
  ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CubicSubgraph
