/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Eliminate
public import Mathlib.Order.Bounds.Defs

/-!
# Minimum-cost Roman labeling on a forest

Choose a label in `{0,1,2}` for every original vertex. Every required zero must see a two
across an original edge. The price of any label may depend on the vertex. For the usual
Roman domination number take all vertices as required and charge each label its value.
-/

public section
namespace Cslib.Algorithms.Lean.ForestRoman
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

private def zeroMark (X : Finset V) (v : V) : Mark := if v ∈ X then .need else .settled
private def menu (X : Finset V) (w : V → ℕ → ℕ) (v : V) : List Cell :=
  [(zeroMark X v,w v 0),(.one,w v 1),(.two,w v 2)]
private def rowOf (X : Finset V) (w : V → ℕ → ℕ) (f : V → ℕ) (v : V) : Cell :=
  (if f v = 0 then zeroMark X v else if f v = 1 then .one else .two,w v (f v))

omit [Fintype V] in
private theorem entry {X : Finset V} {w : V → ℕ → ℕ} {v : V} {c : Cell} (m : c ∈ menu X w v) :
    c.1.label ≤ 2 ∧ c.2 = w v c.1.label ∧
    (c.1 = .need ↔ v ∈ X ∧ c.1.label = 0) ∧ (c.1 = .two ↔ c.1.label = 2) := by
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> by_cases h : v ∈ X <;> simp [zeroMark,h,Mark.label]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private theorem decode {X : Finset V} {w : V → ℕ → ℕ} {f : V → Cell}
    (hf : Fits G univ (menu X w) f) :
    G.IsRomanOn (X : Set V) (fun v => (f v).1.label) ∧
      price univ f = ∑ v, w v (f v).1.label := by
  have info (v : V) := entry (hf.1 v (mem_univ _))
  refine ⟨⟨fun v => (info v).1,?_⟩,sum_congr rfl (fun v _ => (info v).2.1)⟩
  intro v hv hz; obtain ⟨u,_,adj,t⟩ := hf.2 v (mem_univ _) ((info v).2.2.1.mpr ⟨hv,hz⟩)
  exact ⟨u,adj,(info u).2.2.2.mp t⟩

omit [DecidableRel G.Adj] in
private theorem encode {X : Finset V} (w : V → ℕ → ℕ) {f : V → ℕ} (ok : G.IsRomanOn (X : Set V) f) :
    Fits G univ (menu X w) (rowOf X w f) ∧ price univ (rowOf X w f) = ∑ v, w v (f v) := by
  have choices (v) : f v = 0 ∨ f v = 1 ∨ f v = 2 := by have := ok.1 v; omega
  have label (v) : (rowOf X w f v).1.label = f v := by
    rcases choices v with h|h|h <;> by_cases m : v ∈ X <;> simp [rowOf,zeroMark,Mark.label,h,m]
  have mem (v) : rowOf X w f v ∈ menu X w v := by
    rcases choices v with h|h|h <;> simp [rowOf,menu,h]
  refine ⟨⟨fun v _ => mem v,?_⟩,rfl⟩; intro v _ hn
  obtain ⟨vx,z⟩ := (entry (mem v)).2.2.1.mp hn
  obtain ⟨u,adj,t⟩ := ok.2 v vx ((label v).symm.trans z)
  exact ⟨u,mem_univ _,adj,(entry (mem u)).2.2.2.mpr ((label u).trans t)⟩

/-- **Optimize a Roman labeling on the actual adjacency graph.** Return the minimum
price and a label function on the original vertex type. The required set specifies which
zero vertices need protection. An empty forest is accepted; a graph with a cycle is not
mistaken for a forest. No rooted ordering or auxiliary labeling is required from the caller.

Source: Roman domination of `(G,X)` in J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong
Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015), [§1, p.
1](https://arxiv.org/pdf/1507.04902v1#page=1); general vertex-label prices and the solver are
given here. -/
def solve (X : Finset V) (w : V → ℕ → ℕ) : Option (ℕ × (V → ℕ)) :=
  (eliminate G (Fintype.card V) univ (menu X w)).map
    (fun f => (price univ f,fun v => (f v).1.label))

/-- **Exact forest recognition, attainment and global minimality.** The result exists
precisely on acyclic graphs. Its original-vertex labeling obeys the Roman rule, its price
is the sum of the specified charges, and no other Roman function has smaller price. In
particular an isolated required vertex cannot be assigned zero by the optimizer.

Source: the objective and required-set definition in J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1); weighted optimality proved here. -/
theorem solve_spec (X : Finset V) (w : V → ℕ → ℕ) :
    ((solve G X w).isSome ↔ G.IsAcyclic) ∧
    ∀ k f, solve G X w = some (k,f) → G.IsRomanOn (X : Set V) f ∧ (∑ v, w v (f v)) = k ∧
      IsLeast {z | ∃ g, G.IsRomanOn (X : Set V) g ∧ (∑ v, w v (g v)) = z} k := by
  let O := menu X w; let run := eliminate G (Fintype.card V) univ O
  obtain ⟨safe,dom⟩ := eliminate_spec G (Fintype.card V) univ O (by simp)
  have ac {r} (h : run = some r) := (G.isAcyclic_iff_leafSubsets).mpr (safe r h).1
  constructor
  · constructor
    · rintro yes; obtain ⟨z,ret⟩ := Option.isSome_iff_exists.mp yes
      obtain ⟨r,h,_⟩ := Option.map_eq_some_iff.mp ret; exact ac h
    · intro forest
      have ones : G.IsRomanOn (X : Set V) (fun _ => 1) := by simp [SimpleGraph.IsRomanOn]
      obtain ⟨r,h,_⟩ := dom (forest.leafSubsets _) _ (encode G w ones).1
      change run = some r at h; unfold solve; change (run.map _).isSome; rw [h]; rfl
  · intro k f ret; obtain ⟨r,h,eq⟩ := Option.map_eq_some_iff.mp ret; cases eq
    obtain ⟨roman,att⟩ := decode G (safe r h).2
    refine ⟨roman,att.symm,⟨_,roman,att.symm⟩,?_⟩; rintro _ ⟨g,legal,rfl⟩
    obtain ⟨choice,cost⟩ := encode G w legal
    obtain ⟨z,ret,le⟩ := dom (safe r h).1 _ choice
    have same := Option.some.inj (h.symm.trans ret); subst z; exact le.trans_eq cost

/-- **Compute the ordinary Roman domination number on a forest.** Return an attaining labeling,
or `none` if the graph contains a cycle. All vertices are required and each pays its label.
This is not minimum independent,
connected or edge domination: no two label-two vertices are required to be independent,
and only zeros require a neighbor of a particular label.

Source: ordinary Roman domination is due to E. J. Cockayne, P. A. Dreyer Jr., S. M. Hedetniemi
and S. T. Hedetniemi, *Roman domination in graphs*, Discrete Mathematics 278 (2004), 11–22 (not
read; unverified). The all-vertices specialization of the `(G, X)` form is in J. D. Alvarado, S.
Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
@[expose] def minimumRoman := solve G univ (fun _ t => t)

end Cslib.Algorithms.Lean.ForestRoman
