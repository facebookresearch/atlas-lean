/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.NonbacktrackingClosedWalk
import Mathlib.Tactic.IntervalCases

open MathlibExt.Geometry.NonbacktrackingClosedWalkWanted

namespace MathlibExt.Geometry.NonbacktrackingClosedWalkTest

-- Exact signature check.
example {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} (w : G.Walk v v)
    (hpos : 0 < w.length)
    (hnb : ∀ i : ℕ, 1 ≤ i → i < w.length → w.getVert (i - 1) ≠ w.getVert (i + 1)) :
    ∃ c : SimpleGraph.Cycle G, c.edges ⊆ w.edges :=
  exists_cycle_edges_subset_of_nonbacktracking w hpos hnb

-- Boundary case: a triangle in K₃ has length 3 and contains a cycle using only its edges.
example :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : G.Walk 0 0 :=
      .cons (show G.Adj 0 1 by decide) (.cons (show G.Adj 1 2 by decide)
        (.cons (show G.Adj 2 0 by decide) .nil))
    ∃ c : SimpleGraph.Cycle G, c.edges ⊆ w.edges ∧ 3 ≤ c.length := by
  intro G w
  have hw : w.length = 3 := by decide
  obtain ⟨c, hsub⟩ := exists_cycle_edges_subset_of_nonbacktracking w (by omega) (by
    intro i hi1 hi2
    rw [hw] at hi2
    interval_cases i <;> decide)
  exact ⟨c, hsub, c.isCycle.three_le_length⟩

-- Non-trivial lasso-like closed walk whose last edge reverses its first edge:
-- 0 - 1 - 2 - 3 - 1 - 0 (interior nonbacktracking holds; wraparound reverses edge 0-1).
example :
    let G : SimpleGraph (Fin 4) := ⊤
    let w : G.Walk 0 0 :=
      .cons (show G.Adj 0 1 by decide) (.cons (show G.Adj 1 2 by decide)
        (.cons (show G.Adj 2 3 by decide) (.cons (show G.Adj 3 1 by decide)
          (.cons (show G.Adj 1 0 by decide) .nil))))
    ∃ c : SimpleGraph.Cycle G, c.edges ⊆ w.edges ∧ s((0 : Fin 4), 1) ∉ c.edges := by
  intro G w
  have hw : w.length = 5 := by decide
  obtain ⟨c, hsub⟩ := exists_cycle_edges_subset_of_nonbacktracking w (by omega) (by
    intro i hi1 hi2
    rw [hw] at hi2
    interval_cases i <;> decide)
  refine ⟨c, hsub, ?_⟩
  intro hmem
  have h0 : (0 : Fin 4) ∈ c.walk.support :=
    SimpleGraph.Walk.fst_mem_support_of_mem_edges c.walk hmem
  have h0_deg : ∀ e ∈ w.edges, (0 : Fin 4) ∈ e → e = s((0 : Fin 4), 1) := by
    intro e he h0e
    simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rfl
    · simp at h0e
    · simp at h0e
    · simp at h0e
    · exact Sym2.eq_swap
  let t := c.walk.takeUntil 0 h0
  let d := c.walk.dropUntil 0 h0
  have hspec : c.walk = t.append d := (SimpleGraph.Walk.take_spec c.walk h0).symm
  let r : G.Walk 0 0 := d.append t
  have hr_sub : r.edges ⊆ c.edges := by
    intro e he
    change e ∈ c.walk.edges
    rw [hspec, SimpleGraph.Walk.edges_append, List.mem_append]
    rw [show r.edges = d.edges ++ t.edges from SimpleGraph.Walk.edges_append d t,
      List.mem_append] at he
    exact he.symm
  have hr_nd : r.edges.Nodup := by
    have hnd : (t.edges ++ d.edges).Nodup := by
      simpa [hspec, SimpleGraph.Walk.edges_append] using c.isCycle.edges_nodup
    rw [List.nodup_append] at hnd
    rw [show r.edges = d.edges ++ t.edges from SimpleGraph.Walk.edges_append d t, List.nodup_append]
    exact ⟨hnd.2.1, hnd.1, fun a ha b hb => hnd.2.2 b hb a ha |> Ne.symm⟩
  have hr_len : 3 ≤ r.length := by
    have hc3 : 3 ≤ c.walk.length := c.isCycle.three_le_length
    have h1 : c.walk.length = t.length + d.length := by
      rw [hspec, SimpleGraph.Walk.length_append]
    have h2 : r.length = d.length + t.length := SimpleGraph.Walk.length_append d t
    omega
  clear_value r
  cases r with
  | nil => simp at hr_len
  | cons h₁ r₁ =>
    rename_i v₁
    have hnd_cons : s((0 : Fin 4), v₁) ∉ r₁.edges := (List.nodup_cons.mp hr_nd).1
    have hrev_pos : 0 < r₁.reverse.length := by
      rw [SimpleGraph.Walk.length_reverse]
      simp at hr_len
      omega
    cases hrev : r₁.reverse with
    | nil => simp [hrev] at hrev_pos
    | cons h₂ r₂ =>
      rename_i v₂
      have he2_r1 : s((0 : Fin 4), v₂) ∈ r₁.edges := by
        have : s((0 : Fin 4), v₂) ∈ r₁.reverse.edges := by simp [hrev]
        simpa [SimpleGraph.Walk.edges_reverse] using this
      have he1_c : s((0 : Fin 4), v₁) ∈ c.edges := hr_sub (by simp)
      have he2_c : s((0 : Fin 4), v₂) ∈ c.edges := hr_sub (by simp [he2_r1])
      have eq1 := h0_deg _ (hsub he1_c) (Sym2.mem_mk_left _ _)
      have eq2 := h0_deg _ (hsub he2_c) (Sym2.mem_mk_left _ _)
      have hsame : s((0 : Fin 4), v₁) = s((0 : Fin 4), v₂) := eq1.trans eq2.symm
      exact hnd_cons (hsame ▸ he2_r1)

-- Sharpness: a backtracking closed walk of length 2 (0 - 1 - 0) contains no cycle.
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : G.Walk 0 0 :=
      .cons (show G.Adj 0 1 by decide) (.cons (show G.Adj 1 0 by decide) .nil)
    ¬ ∃ c : SimpleGraph.Cycle G, c.edges ⊆ w.edges := by
  intro G w ⟨c, hsub⟩
  have h3 : 3 ≤ c.edges.length := by
    simpa [SimpleGraph.Cycle.edges] using c.isCycle.three_le_length
  have hsub' : c.edges.toFinset ⊆ w.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp he))
  have hcard : c.edges.length ≤ w.edges.length := by
    calc c.edges.length = c.edges.toFinset.card :=
          (List.toFinset_card_of_nodup c.isCycle.edges_nodup).symm
      _ ≤ w.edges.toFinset.card := Finset.card_le_card hsub'
      _ ≤ w.edges.length := List.toFinset_card_le w.edges
  have hw2 : w.edges.length = 2 := by decide
  omega

end MathlibExt.Geometry.NonbacktrackingClosedWalkTest
