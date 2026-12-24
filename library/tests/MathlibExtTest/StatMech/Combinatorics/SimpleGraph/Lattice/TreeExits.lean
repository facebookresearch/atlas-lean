/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Lattice.TreeExits

/-! # Boundary cases for square lattice exits -/

open StatMech.Lattice

-- The empty trail also has even degree at every site.
example (u : Site 2) :
    jce_ClosedContour (SimpleGraph.Walk.nil : (hypercubicLattice 2).Walk u u).edges.toFinset :=
  closedContour_of_isTrail (by simp)

-- If only one slot remains between the paired exits, the reverse must be in it.
example (f e d : Dart) (p : (hypercubicLattice 2).Walk e.head e.tail) (hp : p.IsPath)
    (he : s(e.tail, e.head) ∉ p.edges) (hd : s(d.tail, d.head) ∉ p.edges) (hne : e ≠ d)
    (h : [f, e, d, f.rev].IsChain (fun a b => dartFace a = dartFace b.rev)) : e.rev = d := by
  simpa using rev_mem_between_exits (f := f) (e := e) (l := []) (r := [d]) h
    (by simp [hne]) hp.isTrail he (by simpa using hd)

-- Splicing at the sole exit replaces it by all three other directions at the new site.
example (d : Dart) : ∃ l : List Dart, l.length = 3 ∧ l.Nodup ∧
    l.IsChain (fun a b => dartFace a = dartFace b.rev) ∧
    ∀ e : Dart, e ∈ l ↔ e.tail = d.head ∧ e ≠ d.rev := by
  obtain ⟨a, b, c, hn, hm, hc⟩ := exists_exit_order d.rev
  obtain ⟨hd, ht⟩ := List.nodup_cons.mp hn
  refine ⟨[a, b, c], rfl, ht, splice_exit_order (l := []) (r := []) (by simp) hc, ?_⟩
  intro e
  rw [← Dart.rev_tail, ← hm, List.mem_cons]
  grind

-- A one-edge tree has six exits. Both orientations of its edge disappear.
example (d : Dart) : ∃ L : List Dart, ExitBoundary {d.head, d.tail} L ∧ L.length = 6 ∧
    d ∉ L ∧ d.rev ∉ L := by
  obtain ⟨L, h, hlen⟩ := exists_singleton_exitBoundary d.tail
  have hd : d.head ∉ ({d.tail} : Finset (Site 2)) := by simpa using d.adj.ne.symm
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (h.outside d (by simp) hd)
  obtain ⟨t, ht, hm, hs⟩ := h.attach hd
  have hn := h.nodup
  rw [List.nodup_append, List.nodup_cons] at hn
  have h₁ : d ∉ l := fun hh => hn.2.2 d hh d (by simp) rfl
  have h₂ : d.rev ∉ l ++ d :: r := fun hh => hd (h.source d.rev hh)
  simp only [List.mem_append, List.mem_cons, not_or] at h₂
  refine ⟨_, hs, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  · simp [h₁, hn.2.1.1, hm, d.adj.ne]
  · simp [h₂.1, h₂.2.2, hm]
