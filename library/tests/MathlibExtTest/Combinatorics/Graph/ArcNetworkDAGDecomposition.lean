/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.ArcNetworkDAGDecomposition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace ArcNetworkDecompositionTest

private def twoTail (_ : Bool) : Bool := false
private def twoHead (_ : Bool) : Bool := true
private def twoRank (v : Bool) : ℕ := if v then 1 else 0

private theorem parallel_length_one (q : TerminalPath twoTail twoHead) : q.edges.length = 1 := by
  obtain ⟨o, d, l, hs, ht, h, _⟩ := q
  cases l with
  | nil =>
    have hod := h.1 rfl
    subst d
    cases o <;> first | exact False.elim (hs false rfl) | exact False.elim (ht true rfl)
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l => exact absurd (List.isChain_cons_cons.mp h.2.2.1).1 Bool.noConfusion

private def parallelRoute (e : Bool) : TerminalPath twoTail twoHead where
  origin := false
  dest := true
  edges := [e]
  source := fun _ => Bool.noConfusion
  sink := fun _ => Bool.noConfusion
  walk := walk_singleton rfl rfl
  nodup := List.nodup_singleton _

/-- Enumerating the terminal trails of two parallel arcs gives exactly the two distinct
singleton arc lists. Both routes visit the two endpoint vertices without repetition. -/
private theorem parallel_route_inventory :
    ∃ routes : Finset (TerminalPath twoTail twoHead), (∀ p, p ∈ routes) ∧
      routes.image TerminalPath.edges = {[false], [true]} ∧
      ∀ p ∈ routes, (p.origin :: p.edges.map twoHead).Nodup := by
  classical
  let _ := Fintype.ofFinite (TerminalPath twoTail twoHead)
  refine ⟨Finset.univ, Finset.mem_univ, ?_, fun p _ => p.vertices_nodup_of_rank twoRank
    (fun _ => Nat.zero_lt_one)⟩
  ext l
  constructor
  · intro hl
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (parallel_length_one p)
    rw [he]
    cases e <;> simp
  · intro hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;>
      exact Finset.mem_image.mpr ⟨parallelRoute _, Finset.mem_univ _, rfl⟩

/-- On two parallel labeled arcs with loads one and two, every finite family realizing
those loads has at least two members, even if arbitrary real weights are allowed. -/
private theorem parallel_lower_bound {n : ℕ} (p : Fin n → TerminalPath twoTail twoHead)
    (w : Fin n → ℝ)
    (he : edgeVolume (fun i => (p i).edges) w = fun e => if e then 2 else 1) : 2 ≤ n := by
  by_contra! h
  interval_cases n
  · have h₀ := congrFun he false
    norm_num [edgeVolume] at h₀
  · have h₀ := congrFun he false
    have h₁ := congrFun he true
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (parallel_length_one (p 0))
    cases a <;> simp [edgeVolume, ha] at h₀ h₁

/-- On the two parallel labeled arcs, loads one and two have a realization by exactly
two positively weighted terminal paths, attaining the lower bound. -/
private theorem parallel_two : ∃ (p : Fin 2 → TerminalPath twoTail twoHead) (w : Fin 2 → ℝ),
    (∀ i, 0 < w i) ∧ edgeVolume (fun i => (p i).edges) w = fun e => if e then 2 else 1 := by
  let x : Bool → ℝ := fun e => if e then 2 else 1
  have hf : IsTerminalFlow twoTail twoHead x := by
    refine ⟨fun e => ?_, fun v ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    · cases e <;> norm_num [x]
    · cases v <;> contradiction
  obtain ⟨k, p, w, hk, hw, he⟩ := exists_terminalPath_decomposition twoRank
    (tail := twoTail) (head := twoHead) (fun _ => Nat.zero_lt_one) hf
  have bound : k ≤ 2 := hk.trans ((Finset.card_filter_le ..).trans_eq (by decide))
  have lower := parallel_lower_bound p w he
  obtain rfl : k = 2 := le_antisymm bound lower
  exact ⟨p, w, fun i => (hw i).1, he⟩

/-- With no labeled arcs, any real load has an empty decomposition, even when the unique
vertex is both a source and a sink. -/
private theorem empty_arcs (x : Empty → ℝ) :
    ∃ p : Fin 0 → TerminalPath (fun _ : Empty => ()) (fun _ => ()),
      ∃ w : Fin 0 → ℝ, edgeVolume (fun i => (p i).edges) w = x := by
  obtain ⟨k, p, w, hk, _, he⟩ := exists_terminalPath_decomposition (fun _ : Unit => 0)
    (tail := fun _ : Empty => ()) (head := fun _ => ()) (fun e => nomatch e)
    (x := x) ⟨(fun e => nomatch e), (fun _ ⟨e, _⟩ => nomatch e)⟩
  have h : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
  subst k
  exact ⟨p, w, he⟩

/-- A positive loop and a disconnected isolated vertex give a nonnegative balanced load
which no family of arc-simple terminal walks can realize without the strict-rank hypothesis. -/
private theorem disconnected_cycle :
    let endpoint := fun _ : Unit => true
    IsTerminalFlow endpoint endpoint (fun _ => 1) ∧
      ¬∃ (n : ℕ) (p : Fin n → TerminalPath endpoint endpoint) (w : Fin n → ℝ),
        edgeVolume (fun i => (p i).edges) w = (fun _ => 1) := by
  dsimp only
  constructor
  · exact ⟨fun _ => zero_le_one, fun v _ _ => by simp [incidence_mulVec]⟩
  · rintro ⟨n, p, w, he⟩
    have hempty (i : Fin n) : (p i).edges = [] := by
      cases hl : (p i).edges with
      | nil => rfl
      | cons a l =>
        have h := (p i).walk
        rw [hl] at h
        exact False.elim ((p i).source a (arcWalk_tail_head h))
    have h := congrFun he ()
    simp [edgeVolume, hempty] at h

end ArcNetworkDecompositionTest
