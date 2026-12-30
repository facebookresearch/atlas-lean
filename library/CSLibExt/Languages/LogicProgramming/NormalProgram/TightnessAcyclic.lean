/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Tightness

/-!
# Tightness and acyclic positive dependencies

A finite ground normal program is tight, that is, one natural-valued level mapping puts every
positive body atom of every rule strictly below the rule's head, exactly when its positive
dependency graph, with an edge from the head of each rule to each atom of its positive body, has no
directed cycle (`tightness_iff_isAcyclic`).

## Conventions

* The graph is any finite directed graph on the atoms with exactly these edges.

## References

* [V. Lifschitz, *Foundations of Logic Programming* (Section 3.2, p. 26, the definition before
  Proposition 3.5)][lifschitz1999flp] (not read; unverified).
* [E. Erdem and V. Lifschitz, *Tight Logic Programs* (Section 5, p. 7)][erdem2003tight] (not read;
  unverified).
-/

public section

namespace Cslib.LogicProgramming.NormalProgram

open Cslib.Algorithms.Lean

/-- **Tightness is equivalent to acyclicity of positive dependencies.** Let $P$ be a finite ground
normal program over a type $\alpha$ of atoms, and let $G$ be a finite directed graph whose vertices
are all the atoms (so $\alpha$ is finite), with an edge from $a$ to $b$ exactly when some rule of
$P$ has head $a$ and $b$ in its positive body; negative body atoms contribute no edges. Then $P$
is tight, that is, it admits a level map $\alpha \to \mathbb{N}$ strictly decreasing along these
edges, if and only if $G$ has no directed cycle.

Sources: [V. Lifschitz, *Foundations of Logic Programming* (Section 3.2, p. 26, the definition
before Proposition 3.5)][lifschitz1999flp] (not read; unverified); [E. Erdem and
V. Lifschitz, *Tight Logic Programs* (Section 5, p. 7)][erdem2003tight] (not read; unverified). -/
public theorem tightness_iff_isAcyclic {α : Type*} (P : NormalProgram α)
    (g : DirectedAdjacency α) (hg : ∀ a b, g.Edge a b ↔ ∃ r ∈ P, r.head = a ∧ b ∈ r.pos) :
    (Wanted.tightness α).1 P ↔ TopologicalSort.IsAcyclic g := by
  rw [(Wanted.tightness α).2 P]
  -- A level mapping strictly decreases along a cycle, which is impossible. Conversely, a
  -- topological order of an acyclic graph gives the level of an atom as the number of atoms from
  -- its position onwards.
  constructor
  · rintro ⟨level, hlevel⟩ ⟨cycle, hne, -, hchain, hclose, -⟩
    have hdec : ∀ a b, g.Edge a b → level b < level a := by
      intro a b hab
      obtain ⟨r, hr, rfl, hb⟩ := (hg a b).1 hab
      exact hlevel r hr b hb
    -- along the cycle the levels strictly decrease, and the closing edge raises them again
    cases cycle with
    | nil => exact hne rfl
    | cons first rest =>
      have hpw : ∀ l : List α, ∀ x, (x :: l).IsChain g.Edge → ∀ y ∈ l, level y < level x := by
        intro l
        induction l with
        | nil => intro x _ y hy; simp at hy
        | cons z l ih =>
          intro x hx y hy
          have hxz : level z < level x := hdec x z (List.isChain_cons_cons.mp hx).1
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxz
          · exact (ih z (List.IsChain.of_cons hx) y hy).trans hxz
      have hlast := hdec _ _ hclose
      rcases List.eq_nil_or_concat rest with rfl | ⟨l, b, rfl⟩
      · simp at hlast
      · have h1 := hpw _ first hchain b (by simp)
        have h2 : level first < level b := by simpa using hlast
        omega
  · intro hacyc
    classical
    let _ : Hashable α := ⟨fun _ => 0⟩
    obtain ⟨order, horder⟩ := TopologicalSort.acyclic_implies_success g hacyc
    refine ⟨fun v => order.length - order.idxOf v, fun r hr a ha => ?_⟩
    have hedge := TopologicalSort.success_edge_forward g order horder r.head a
      ((hg _ _).2 ⟨r, hr, rfl, ha⟩)
    have hmem : a ∈ order :=
      (TopologicalSort.success_coverage g order horder a).2 (g.vertices_complete a)
    have hlt : order.idxOf a < order.length := List.idxOf_lt_length_of_mem hmem
    change order.length - order.idxOf a < order.length - order.idxOf r.head
    omega

end Cslib.LogicProgramming.NormalProgram
