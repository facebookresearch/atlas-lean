/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Nowhere dense graph classes

A depth-`d` minor model of a simple graph `H` in a simple graph `G` gives pairwise disjoint branch
sets of vertices of `G`, one for each vertex of `H`, each with a center joined to all of its
vertices by walks of at most `d` edges inside the set, and an edge of `G` between the branch sets
of any two adjacent vertices of `H`. A class of simple graphs is nowhere dense if for every
`d : ℕ` there is `m ≥ 1` such that no member has a depth-`d` minor model of the complete graph on
`m` vertices.

## Main definitions

* `SimpleGraph.DepthMinorModel G H d`: a depth-`d` minor model of `H` in `G`.
* `SimpleGraph.IsNowhereDenseClass C`: the class `C` is nowhere dense.

## Main results

* `SimpleGraph.nonempty_depthMinorModel_zero_iff`: `G` has a depth-`0` minor model of `H` if and
  only if `G` contains a copy of `H`.
* `SimpleGraph.isNowhereDenseClass_iff`: the defining condition of a nowhere dense class.
-/

public section

universe u

namespace SimpleGraph

variable {V W : Type*}

-- A depth-`d` minor model of `H` in `G`: a branch set `B w` of vertices of `G` and a center
-- `c w ∈ B w` for each vertex `w` of `H`, with branch sets of distinct vertices disjoint, every
-- vertex of `B w` joined to `c w` by a walk of at most `d` edges inside `B w`, and an edge of `G`
-- between `B w` and `B w'` for each edge `w w'` of `H`; branch sets may be infinite. It has no
-- docstring, and so no page of its own: the docstring of `SimpleGraph.IsNowhereDenseClass`
-- states it.
@[nolint docBlame]
structure DepthMinorModel (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ) where
  -- The branch set `B w` of a vertex `w` of `H`.
  branch : W → Set V
  -- The center `c w` of the branch set of a vertex `w` of `H`.
  center : W → V
  -- The center `c w` lies in `B w`.
  center_mem : ∀ w, center w ∈ branch w
  -- Branch sets of distinct vertices of `H` are disjoint.
  pairwise_disjoint : Pairwise fun w w' => Disjoint (branch w) (branch w')
  -- Every vertex of `B w` is reached from `c w` by a walk of at most `d` edges inside `B w`.
  exists_walk : ∀ w, ∀ v ∈ branch w, ∃ p : G.Walk (center w) v,
    p.length ≤ d ∧ ∀ x ∈ p.support, x ∈ branch w
  -- Each edge `w w'` of `H` is matched by an edge of `G` between `B w` and `B w'`.
  exists_adj : ∀ ⦃w w' : W⦄, H.Adj w w' → ∃ v ∈ branch w, ∃ v' ∈ branch w', G.Adj v v'

-- The fields of `DepthMinorModel` have no docstrings either, for the same reason.
attribute [nolint docBlame] DepthMinorModel.branch DepthMinorModel.center
  DepthMinorModel.center_mem DepthMinorModel.pairwise_disjoint DepthMinorModel.exists_walk
  DepthMinorModel.exists_adj

/-- Let $\mathcal G$ be a class of simple graphs, given for each type $V$ by the simple graphs on
$V$ that belong to it. Then $\mathcal G$ is *nowhere dense* if for every integer $d\ge 0$ there
is an integer $m\ge 1$ such that no member of $\mathcal G$ has a depth-$d$ minor model of the
complete graph $K_m$. The excluded clique size may depend on $d$ but not on the member, and the
members need not be finite.

A depth-$d$ minor model of a simple graph $H$ in a simple graph $G$ assigns to each vertex $w$ of
$H$ a set $B_w$ of vertices of $G$ and a vertex $c_w\in B_w$ such that branch sets of distinct
vertices of $H$ are disjoint, every vertex of $B_w$ is joined to $c_w$ by a walk in $G$ of at most
$d$ edges inside $B_w$, and for each edge $ww'$ of $H$ some vertex of $B_w$ is adjacent in $G$ to
some vertex of $B_{w'}$.

Encoding a class by a predicate on the simple graphs over each type is introduced here.

Source: ATLAS roadmap `af_929737fdb3e10f4395e99d32`,
which credits [H. Adler and I. Adler, *Interpreting nowhere dense graph classes as a classical
notion of model theory* (§2, definitions of an $r$-minor and of nowhere density around
Fact 1)][adler2014interpreting] (not read; unverified) -/
def IsNowhereDenseClass (C : ∀ V : Type u, SimpleGraph V → Prop) : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 1 ≤ m ∧ ∀ (V : Type u) (G : SimpleGraph V), C V G →
    IsEmpty (G.DepthMinorModel (⊤ : SimpleGraph (Fin m)) d)

-- Unfolds `IsNowhereDenseClass`: for every depth `d` some clique size `m ≥ 1` has no depth-`d`
-- minor model in any member of the class. As an unfolding lemma it has no docstring, and so no
-- page of its own.
theorem isNowhereDenseClass_iff (C : ∀ V : Type u, SimpleGraph V → Prop) :
    IsNowhereDenseClass C ↔ ∀ d : ℕ, ∃ m : ℕ, 1 ≤ m ∧ ∀ (V : Type u) (G : SimpleGraph V),
      C V G → IsEmpty (G.DepthMinorModel (⊤ : SimpleGraph (Fin m)) d) :=
  Iff.rfl

/-- Let $G$ and $H$ be simple graphs. Then $G$ has a depth-$0$ minor model of $H$ if and only if
$G$ contains a copy of $H$, that is, an injective map from the vertices of $H$ to the vertices of
$G$ that sends adjacent vertices to adjacent vertices.

A depth-$d$ minor model of a simple graph $H$ in a simple graph $G$ assigns to each vertex $w$ of
$H$ a set $B_w$ of vertices of $G$ and a vertex $c_w\in B_w$ such that branch sets of distinct
vertices of $H$ are disjoint, every vertex of $B_w$ is joined to $c_w$ by a walk in $G$ of at most
$d$ edges inside $B_w$, and for each edge $ww'$ of $H$ some vertex of $B_w$ is adjacent in $G$ to
some vertex of $B_{w'}$.

Source: ATLAS roadmap `af_929737fdb3e10f4395e99d32`,
which credits [H. Adler and I. Adler, *Interpreting nowhere dense graph classes as a classical
notion of model theory* (§2, definitions of an $r$-minor and of nowhere density around
Fact 1)][adler2014interpreting] (not read; unverified) -/
theorem nonempty_depthMinorModel_zero_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    Nonempty (G.DepthMinorModel H 0) ↔ H ⊑ G := by
  constructor
  · rintro ⟨M⟩
    -- at depth `0` each branch set is the singleton of its center
    have hsingle : ∀ w, ∀ v ∈ M.branch w, v = M.center w := by
      intro w v hv
      obtain ⟨p, hp, -⟩ := M.exists_walk w v hv
      exact (Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)).symm
    refine ⟨⟨⟨M.center, fun {w w'} hww' => ?_⟩, fun w w' h => ?_⟩⟩
    · obtain ⟨v, hv, v', hv', hvv'⟩ := M.exists_adj hww'
      rwa [hsingle w v hv, hsingle w' v' hv'] at hvv'
    · by_contra hne
      have h' : M.center w = M.center w' := h
      refine Set.disjoint_left.mp (M.pairwise_disjoint hne) (M.center_mem w) ?_
      rw [h']
      exact M.center_mem w'
  · rintro ⟨f⟩
    refine ⟨{
      branch := fun w => {f w},
      center := f,
      center_mem := fun w => rfl,
      pairwise_disjoint := fun w w' hne => ?_,
      exists_walk := fun w v hv => by
        rw [Set.mem_singleton_iff.mp hv]
        exact ⟨Walk.nil, by simp⟩,
      exists_adj := fun w w' hww' => ⟨f w, rfl, f w', rfl, f.toHom.map_adj hww'⟩ }⟩
    exact Set.disjoint_singleton.mpr fun h => hne (f.injective h)

end SimpleGraph
