/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.EliminationLayers

/-! # Bags of a single elimination layer and their parent cliques -/

namespace PlanarQueueNumber.BoundedElimination

open SimpleGraph

-- The latest later neighbor in the same layer, or the vertex itself if there is none.
public noncomputable abbrev nextInLayer {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) (u : V) := E.latest (fun v w => E.layer v = E.layer w) u

open Classical in
/-- **Bag representative.** A bag is identified by its last vertex in the elimination order.
Follow later neighbors inside the current layer until there is none. -/
@[expose] public noncomputable def bag {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k) (v : V) : V :=
  if _h : E.nextInLayer v = v then v else E.bag (E.nextInLayer v)
termination_by E.fuel v
decreasing_by exact E.fuel_lt (E.latest_step _h).2.1

-- A bag representative stays in the same layer and represents itself.
public theorem bag_spec {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (E : BoundedElimination
    G k)
    (v : V) : E.layer (E.bag v) = E.layer v ∧ E.bag (E.bag v) = E.bag v := by
  suffices aux : ∀ n u, E.fuel u = n → E.layer (E.bag u) = E.layer u ∧ E.bag
    (E.bag u) = E.bag u from aux _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen
    by_cases he : E.nextInLayer u = u
    · have h : E.bag u = u := by rw [bag,dite_eq_left he]
      simp [h]
    · have h := E.latest_step he
      have h' : E.bag u = E.bag (E.nextInLayer u) := by rw [bag,dite_eq_right he]
      obtain ⟨hl,hb⟩ := ih _ (hlen ▸ E.fuel_lt h.2.1) _ rfl
      rw [h']; exact ⟨hl.trans h.2.2.symm,hb⟩

/-- **Same-layer edges.** Adjacent vertices in the same layer have the same bag. -/
public theorem same_layer_bag {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {v w : V} (hadj : G.Adj v w) (hL : E.layer v = E.layer w) : E.bag v = E.bag w := by
  have ordered : ∀ n u z, E.fuel u = n → G.Adj u z → E.layer u = E.layer z →
      E.rank u < E.rank z → E.bag u = E.bag z := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u z hlen h hz hlt
      have hh := E.latest_of_neighbor (P := fun x y => E.layer x = E.layer y) h hlt hz
      have step : E.nextInLayer u ≠ u := hh.1.ne.symm
      rw [bag,dite_eq_right step]
      by_cases he : z = E.nextInLayer u
      · rw [he]
      · have link := E.clique h hh.1 hlt hh.2.1 he
        exact (ih _ (hlen ▸ E.fuel_lt hlt) _ _ rfl link (hz.symm.trans hh.2.2.1)
          (lt_of_le_of_ne hh.2.2.2 (E.injective.ne he))).symm
  rcases lt_or_gt_of_ne (E.injective.ne hadj.ne) with h | h
  · exact ordered _ _ _ rfl hadj hL h
  · exact (ordered _ _ _ rfl hadj.symm hL.symm h).symm

-- The endpoint at greater depth is earlier in the perfect elimination order.
public theorem deeper_earlier {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {v p : V} (h : G.Adj v p) (hp : E.layer p < E.layer v) : E.rank v < E.rank p := by
  rcases lt_or_gt_of_ne (E.injective.ne h.ne) with hh | hh
  · exact hh
  · exact (hp.not_ge (E.layers_of_later_edge h.symm hh).1).elim

-- A neighbor in a lower layer remains adjacent all the way to the representative of the higher
-- bag.
public theorem adj_representative {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {v p : V} (h : G.Adj v p) (hp : E.layer p < E.layer v) : G.Adj (E.bag v) p := by
  suffices aux : ∀ n x, E.fuel x = n → G.Adj x p → E.layer p < E.layer x → G.Adj (E.bag x) p from
    aux _ v rfl h hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hxp hL
    by_cases he : E.nextInLayer x = x
    · rwa [bag,dite_eq_left he]
    · have hs := E.latest_step he
      have hne : E.nextInLayer x ≠ p := fun eq => hL.ne ((congrArg E.layer eq).symm.trans
        hs.2.2.symm)
      have link := E.clique hs.1 hxp hs.2.1 (E.deeper_earlier hxp hL) hne
      rw [bag,dite_eq_right he]
      exact ih _ (hx ▸ E.fuel_lt hs.2.1) _ rfl link (hs.2.2 ▸ hL)

/-- **Clique of lower neighbors.** Distinct lower-layer neighbors of a bag form a clique. -/
public theorem parent_clique {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {x y p q : V} (hb : E.bag x = E.bag y) (hxp : G.Adj x p) (hyq : G.Adj y q)
    (hp : E.layer p < E.layer x) (hq : E.layer q < E.layer y) (hne : p ≠ q) : G.Adj p q := by
  have h₁ := E.adj_representative hxp hp
  have h₂ := hb.symm ▸ E.adj_representative hyq hq
  exact E.clique h₁ h₂ (E.deeper_earlier h₁ ((E.bag_spec x).1.symm ▸ hp))
    (E.deeper_earlier h₂ (hb.symm ▸ ((E.bag_spec y).1.symm ▸ hq))) hne

/-- **Parent bag.** Every lower-layer neighbor of a bag has the same parent bag. -/
public theorem parent_bag {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (E : BoundedElimination G k)
    {v p : V} (h : G.Adj v p) (hp : E.layer p < E.layer v) : E.bag p = E.bag (E.upper (E.bag v)) :=
      by
  let b := E.bag v
  have hl : E.layer b = E.layer v := (E.bag_spec v).1
  have h₀ := E.upper_of_pos (v := b) (by omega)
  by_cases he : p = E.upper b
  · rw [he]
  · have h₁ := E.adj_representative h hp
    have h₂ := E.clique h₁ h₀.1 (E.deeper_earlier h₁ (hl.symm ▸ hp)) h₀.2.1 he
    apply E.same_layer_bag h₂
    have near := (E.layers_of_later_edge h (E.deeper_earlier h hp)).2
    have hh := h₀.2.2
    omega

/-- **Width drops inside a bag.** Restricting an elimination order of width $k+1$ to one bag gives
an elimination order of width $k$: the higher endpoint has a further later neighbor in the
preceding layer. -/
public def inBag {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (E : BoundedElimination G
    (k + 1))
    (b : V) : BoundedElimination (G.induce {v | E.bag v = b}) k where
  rank x := E.rank x.val
  injective _ _ he := Subtype.ext (E.injective he)
  clique := fun h₁ h₂ h₃ h₄ hn => E.clique h₁ h₂ h₃ h₄ (fun eq => hn (Subtype.ext eq))
  bound x S hs := by
    classical
    by_cases empty : S.Nonempty
    · obtain ⟨y,hy⟩ := empty
      have h := hs y hy
      have hu := E.upper_of_pos (E.layer_pos_of_later (show G.Adj x.val y.val from h.1) h.2)
      let U := S.image Subtype.val
      have layerEq (z : {v | E.bag v = b}) : E.layer z.val = E.layer b :=
        (E.bag_spec z.val).1.symm.trans (congrArg E.layer z.property)
      have fresh : E.upper x.val ∉ U := by
        rintro he
        obtain ⟨z,_,he⟩ := Finset.mem_image.mp he
        have eq := he ▸ layerEq z
        have eqx := layerEq x
        have hl := hu.2.2
        omega
      have card := E.bound x.val (insert (E.upper x.val) U) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hu.1,hu.2.1⟩
        · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
          exact hs w hw)
      rw [Finset.card_insert_of_notMem fresh,Finset.card_image_of_injective _ Subtype.val_injective]
        at card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp empty]; simp

end PlanarQueueNumber.BoundedElimination
