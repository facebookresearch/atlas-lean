/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import MathlibExt.GraphTheory.HamiltonianBook.Drawing
import MathlibExt.GraphTheory.HamiltonianBook.Chords

/-!
# Planarity and two pages for Hamiltonian graphs

For a finite planar graph, read a Hamiltonian cycle periodically. Dropping its last vertex gives an
equivalence from the positions in one period to the vertices. The drawing obtained
by `MetaMathlibExt.FiveColor.drawing_of_planar` then allows us to color each edge
by the parity of a ray count. The singleton convention is handled separately.
-/

namespace MathlibExt.GraphTheory.HamiltonianBook

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private theorem book_of_cycle {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle)
    (h : G.IsPlanar) : BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2 := by
  let _ := hp.finite
  let _ := Fintype.ofFinite V
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨D⟩ := MetaMathlibExt.FiveColor.drawing_of_planar h
  let n := p.length
  have hn : 0 < n := Fintype.card_pos.trans_eq hp.length_eq.symm
  let f := fun t : ℕ => p.getVert (t % n)
  let e := hp.isHamiltonian_dropLast.getVertEquiv
  let pos := fun v => (e.symm v).val
  have len : p.dropLast.support.length = n := by
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_dropLast]
    exact Nat.sub_add_cancel hn
  have bound (v : V) : pos v < n := (e.symm v).isLt.trans_eq len
  have base (i : Fin p.dropLast.support.length) : e i = p.getVert i.val :=
    SimpleGraph.Walk.getVert_dropLast (i.isLt.trans_eq len)
  have index (i : ℕ) : pos (f i) = i % n := by
    let j : Fin p.dropLast.support.length := ⟨i % n, (Nat.mod_lt i hn).trans_eq len.symm⟩
    have he : f i = e j := (base j).symm
    simp only [pos, he, Equiv.symm_apply_apply, j]
  have step (i : ℕ) : G.Adj (f i) (f (i + 1)) := by
    have hi := Nat.mod_lt i hn
    have hadj := p.adj_getVert_succ hi
    unfold f
    rw [← Nat.mod_add_mod i n 1]
    rcases (show i % n + 1 ≤ n from hi).eq_or_lt with he | he
    · rw [he, Nat.mod_self, p.getVert_zero]
      rw [he, show n = p.length from rfl, p.getVert_length] at hadj
      exact hadj
    · rwa [Nat.mod_eq_of_lt he]
  refine MetaMathlibExt.FiveColor.HamiltonianBook.book_of_circuit D f pos index step
    (fun i => by simp only [f, Nat.add_mod_left]) bound ?_
  intro v
  rw [show f (pos v) = p.getVert (pos v) by simp [f, Nat.mod_eq_of_lt (bound v)]]
  exact (base (e.symm v)).symm.trans (e.apply_symm_apply v)

/-- For a finite Hamiltonian simple graph, straight-line planarity is equivalent
to having a two-page book embedding. This includes the one-vertex graph. -/
public theorem planar_iff_book [Fintype V] (h : G.IsHamiltonian) :
    G.IsPlanar ↔ BookThicknessOfSubdivisionsWanted.HasBookEmbedding G 2 := by
  refine ⟨fun hp => ?_, planar_of_book⟩
  by_cases h₁ : Fintype.card V = 1
  · have := Fintype.card_le_one_iff_subsingleton.mp h₁.le
    refine ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim .., fun _ => 0, ?_⟩
    rintro _ _ ⟨a, b, _, _, _, _, hn, _⟩
    exact (hn (Subsingleton.elim a b)).elim
  · obtain ⟨_, _, hc⟩ := h h₁
    exact book_of_cycle hc hp

end MathlibExt.GraphTheory.HamiltonianBook
