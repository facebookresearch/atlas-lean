/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.EliminationCompletion
import Mathlib.Data.Finset.Max

/-! # Distance layers from a bounded perfect elimination ranking -/

namespace PlanarQueueNumber.BoundedElimination

open SimpleGraph

-- The remaining rank range; a move to a later vertex decreases it.
@[expose] public noncomputable def fuel {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) (v : V) : ℕ := Finset.univ.sup E.rank - E.rank v

-- Increasing elimination rank strictly decreases the remaining range.
public theorem fuel_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (E : BoundedElimination G
    k)
    {u v : V} (h : E.rank u < E.rank v) : E.fuel v < E.fuel u := by
  have hb : E.rank v ≤ Finset.univ.sup E.rank := Finset.le_sup (Finset.mem_univ v)
  unfold fuel; omega

-- A highest-ranked later neighbor satisfying $P$, or the vertex itself if there is none.
@[expose] public noncomputable def latest {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) (P : V → V → Prop) (v : V) : V := by
  classical
  let S := Finset.univ.filter fun w => G.Adj v w ∧ E.rank v < E.rank w ∧ P v w
  exact if h : S.Nonempty then (S.exists_max_image E.rank h).choose else v

-- When a qualifying later neighbor exists, the chosen neighbor is one and its rank dominates that
-- of every qualifying neighbor.
public theorem latest_of_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) {P : V → V → Prop} {v w : V} (he : G.Adj v w)
    (hlt : E.rank v < E.rank w) (hP : P v w) :
    G.Adj v (E.latest P v) ∧ E.rank v < E.rank (E.latest P v) ∧ P v (E.latest P v) ∧
      E.rank w ≤ E.rank (E.latest P v) := by
  classical
  let S := Finset.univ.filter fun z => G.Adj v z ∧ E.rank v < E.rank z ∧ P v z
  have hw : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hlt,hP⟩
  have hn : S.Nonempty := ⟨w,hw⟩
  have hc := (S.exists_max_image E.rank hn).choose_spec
  have h := (Finset.mem_filter.mp hc.1).2
  have eq : E.latest P v = (S.exists_max_image E.rank hn).choose := by
    unfold latest; exact dite_eq_left hn
  rw [eq]; exact ⟨h.1,h.2.1,h.2.2,hc.2 w hw⟩

-- A nontrivial step to the chosen neighbor goes to a qualifying later neighbor.
public theorem latest_step {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {P : V → V → Prop} {v : V} (hn : E.latest P v ≠ v) :
    G.Adj v (E.latest P v) ∧ E.rank v < E.rank (E.latest P v) ∧ P v (E.latest P v) := by
  classical
  let S := Finset.univ.filter fun z => G.Adj v z ∧ E.rank v < E.rank z ∧ P v z
  by_cases h : S.Nonempty
  · obtain ⟨w,hw⟩ := h
    obtain ⟨he,hr,hP⟩ := (Finset.mem_filter.mp hw).2
    have hq := E.latest_of_neighbor he hr hP
    exact ⟨hq.1,hq.2.1,hq.2.2.1⟩
  · exact (hn (by unfold latest; exact dite_eq_right h)).elim

/-- **Highest later neighbor.** The upward neighbor of largest elimination rank (a sink maps to
itself). -/
public noncomputable abbrev upper {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) (v : V) : V := E.latest (fun _ _ => True) v

open Classical in
/-- **Elimination layer.** The number of highest-rank neighbor steps to a sink. -/
@[expose] public noncomputable def layer {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) (v : V) : ℕ :=
  if _h : E.upper v = v then 0 else E.layer (E.upper v) + 1
termination_by E.fuel v
decreasing_by exact E.fuel_lt (E.latest_step _h).2.1

-- A positive-layer vertex has a later neighbor in the preceding layer.
public theorem upper_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {v : V} (hp : 0 < E.layer v) : G.Adj v (E.upper v) ∧ E.rank v < E.rank (E.upper v) ∧
      E.layer (E.upper v) + 1 = E.layer v := by
  by_cases he : E.upper v = v
  · rw [layer] at hp; simp [he] at hp
  · have hn := E.latest_step he
    exact ⟨hn.1,hn.2.1,by conv_rhs => rw [layer, dite_eq_right he]⟩

/-- **Layer span of an edge.** On every edge directed toward greater elimination rank the layer
stays unchanged or drops by one. In particular every edge spans at most one layer. -/
public theorem layers_of_later_edge {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) {x y : V} (h : G.Adj x y) (hr : E.rank x < E.rank y) :
    E.layer y ≤ E.layer x ∧ E.layer x ≤ E.layer y + 1 := by
  suffices aux : ∀ n u v, E.fuel u = n → G.Adj u v → E.rank u < E.rank v →
      E.layer v ≤ E.layer u ∧ E.layer u ≤ E.layer v + 1 from aux _ _ _ rfl h hr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hlen huv hlt
    have hh := E.latest_of_neighbor (P := fun _ _ => True) huv hlt True.intro
    change G.Adj u (E.upper u) ∧ E.rank u < E.rank (E.upper u) ∧ True ∧ E.rank v ≤ E.rank
      (E.upper u) at hh
    have ne : E.upper u ≠ u := fun he => hh.1.ne he.symm
    have heq : E.layer u = E.layer (E.upper u) + 1 := by rw [layer, dite_eq_right ne]
    by_cases he : v = E.upper u
    · rw [he]; omega
    · have hmore := lt_of_le_of_ne hh.2.2.2 (E.injective.ne he)
      have hadj := E.clique huv hh.1 hlt hh.2.1 he
      have hrec := ih _ (hlen ▸ E.fuel_lt hlt) _ _ rfl hadj hmore
      omega

-- A vertex with a later neighbor is not in the sink layer.
public theorem layer_pos_of_later {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) {v w : V} (h : G.Adj v w) (hr : E.rank v < E.rank w) : 0 < E.layer
      v := by
  have h' := (E.latest_of_neighbor (P := fun _ _ => True) h hr True.intro).1
  have he : E.upper v ≠ v := h'.ne.symm
  rw [layer, dite_eq_right he]; omega

end PlanarQueueNumber.BoundedElimination
