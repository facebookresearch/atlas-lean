/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.CycleCover

@[expose] public section

namespace MathlibExt.Geometry.NonbacktrackingClosedWalkWanted

private theorem getVert_one_of_mem_edges_of_isPath {V : Type*} {G : SimpleGraph V} {x u v : V}
    (r : G.Walk x v) (hpath : r.IsPath) (hux : G.Adj u x) (hmem : s(u, x) ∈ r.edges) :
    1 ≤ r.length ∧ r.getVert 1 = u := by
  classical
  cases r with
  | nil => simp at hmem
  | cons h₁ r₁ =>
    rename_i y
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨rfl, _⟩
      · exact (hux.ne h1).elim
      · exact ⟨by simp, by simp⟩
    · have hx : x ∈ r₁.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges r₁ htail
      have hnd : (x :: r₁.support).Nodup := hpath.support_nodup
      exact ((List.nodup_cons.mp hnd).1 hx).elim

private theorem exists_cycle_of_not_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hdup : ¬ p.support.Nodup)
    (hnb : ∀ i : ℕ, 1 ≤ i → i < p.length → p.getVert (i - 1) ≠ p.getVert (i + 1)) :
    ∃ c : SimpleGraph.Cycle G, c.edges ⊆ p.edges := by
  classical
  induction p with
  | nil => simp at hdup
  | cons h q ih =>
    rename_i a x b
    by_cases hq : q.support.Nodup
    · have ha : a ∈ q.support := by
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hdup
        by_contra hna
        exact hdup ⟨hna, hq⟩
      let r : G.Walk x a := q.takeUntil a ha
      have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.mk' hq
      have hr_path : r.IsPath := hq_path.takeUntil ha
      have hr_sub : r.edges ⊆ q.edges := SimpleGraph.Walk.edges_takeUntil_subset_edges q ha
      have hnotmem : s(a, x) ∉ r.edges := by
        intro hmem
        obtain ⟨hrlen, hget1⟩ := getVert_one_of_mem_edges_of_isPath r hr_path h hmem
        have hspec : q = r.append (q.dropUntil a ha) := (SimpleGraph.Walk.take_spec q ha).symm
        have hqlen : 1 ≤ q.length := by
          rw [hspec, SimpleGraph.Walk.length_append]
          omega
        have hq1 : q.getVert 1 = a := by
          rw [hspec, SimpleGraph.Walk.getVert_append]
          split_ifs with hlt
          · exact hget1
          · have : r.length = 1 := by omega
            simp [this]
        have hbad := hnb 1 (by omega) (by simp; omega)
        simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero,
          show (1 : ℕ) + 1 = 2 from rfl] at hbad
        change a ≠ q.getVert 1 at hbad
        exact hbad hq1.symm
      have hcyc : (SimpleGraph.Walk.cons h r).IsCycle :=
        ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hr_path.isTrail.edges_nodup⟩⟩,
          by simp⟩, hr_path.support_nodup⟩
      refine ⟨⟨a, SimpleGraph.Walk.cons h r, hcyc⟩, ?_⟩
      intro e he
      simp only [SimpleGraph.Cycle.edges, SimpleGraph.Walk.edges_cons, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (hr_sub he)
    · have hnb' : ∀ i : ℕ, 1 ≤ i → i < q.length →
          q.getVert (i - 1) ≠ q.getVert (i + 1) := by
        intro i hi1 hi2
        have hbad := hnb (i + 1) (by omega) (by simp; omega)
        have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hsub] at hbad
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hbad
      obtain ⟨c, hc⟩ := ih hq hnb'
      exact ⟨c, fun e he => List.mem_cons_of_mem _ (hc he)⟩

/-- A closed walk of positive length in a finite simple graph that never reverses an edge
at an interior step contains a cycle using only edges traversed by the walk. The
nonbacktracking condition does not compare the last edge with the first edge.

Source: G. Evans, *MA32410: Graphs and Networks*, Aberystwyth University, 2025–26,
Definition 3.16 and Theorem 3.17(2), with its proof:
https://users.aber.ac.uk/dfe/MA32410/notes/MA32410_module_notes_2025-26.pdf. -/
@[nolint unusedArguments] -- `[Finite V]` keeps the verbatim wanted signature.
theorem exists_cycle_edges_subset_of_nonbacktracking
    {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} (w : G.Walk v v)
    (hpos : 0 < w.length)
    (hnb : ∀ i : ℕ, 1 ≤ i → i < w.length →
      w.getVert (i - 1) ≠ w.getVert (i + 1)) :
    ∃ c : SimpleGraph.Cycle G, c.edges ⊆ w.edges := by
  cases w with
  | nil => simp at hpos
  | cons h q =>
    have hdup : ¬ (SimpleGraph.Walk.cons h q).support.Nodup := by
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
      intro ⟨hna, _⟩
      exact hna q.end_mem_support
    exact exists_cycle_of_not_nodup (SimpleGraph.Walk.cons h q) hdup hnb

end MathlibExt.Geometry.NonbacktrackingClosedWalkWanted
