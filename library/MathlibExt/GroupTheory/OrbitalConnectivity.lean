/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# Primitivity and connected orbital graphs

A transitive action of a finite group on a finite set of at least two points is primitive
exactly when every undirected orbital graph of a pair of distinct points is connected.
-/

open scoped Pointwise
open SimpleGraph

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

private lemma isBlock_reachable (Γ : SimpleGraph X) (x : X)
    (hΓ : ∀ (g : G) ⦃u v : X⦄, Γ.Adj u v → Γ.Adj (g • u) (g • v)) :
    IsBlock G {v | Γ.Reachable x v} := by
  have transport (g : G) {u v : X} (h : Γ.Reachable u v) : Γ.Reachable (g • u) (g • v) :=
    h.map (⟨(g • ·), fun huv ↦ hΓ g huv⟩ : Γ →g Γ)
  -- If u and g • u both lie in the component of x, then so does g • x.
  refine isBlock_iff_smul_eq_of_mem.mpr fun g u hu hgu ↦ ?_
  have hx : Γ.Reachable x (g • x) := hgu.trans (transport g hu).symm
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change Γ.Reachable x (g⁻¹ • v) ↔ Γ.Reachable x v
  constructor
  · intro hv
    exact hx.trans (by simpa using transport g hv)
  · intro hv
    simpa using transport g⁻¹ (hx.symm.trans hv)

private lemma reachable_mem_block {B : Set X} (hB : IsBlock G B) {x y z : X}
    (hx : x ∈ B) (hy : y ∈ B)
    (hz : (fromRel fun u v ↦ (u, v) ∈ orbit G (x, y)).Reachable x z) : z ∈ B := by
  -- Both endpoints of an edge lie in the same translate of B.
  have same_side {p : X × X} (hp : p ∈ orbit G (x, y)) : p.1 ∈ B ↔ p.2 ∈ B := by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hp
    change g • x ∈ B ↔ g • y ∈ B
    constructor
    · intro h
      rw [← hB.smul_eq_of_mem hx h]
      exact Set.smul_mem_smul_set_iff.mpr hy
    · intro h
      rw [← hB.smul_eq_of_mem hy h]
      exact Set.smul_mem_smul_set_iff.mpr hx
  rw [reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact hx
  | tail _ hadj ih =>
    obtain ⟨_, h | h⟩ := (fromRel_adj _ _ _).mp hadj
    · exact (same_side h).mp ih
    · exact (same_side h).mpr ih

/-- Let a finite group $G$ act transitively on a finite set $X$ with at least two points.
The action is primitive if and only if, for every pair of distinct points $x,y$ of $X$,
the undirected graph on $X$ with edges $\{g \cdot x,g \cdot y\}$ for $g \in G$ is connected.
The finiteness and size assumptions specify the finite permutation group setting; neither
implication needs them.

Source: John D. Dixon and Brian Mortimer, *Permutation Groups*, Graduate Texts in Mathematics
163, Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem isPreprimitive_iff_connected_orbital (G X : Type*) [Group G] [MulAction G X]
    [_hG : Finite G] [_hX : Finite X] [_hsize : Nontrivial X] [IsPretransitive G X] :
    IsPreprimitive G X ↔ ∀ x y : X, x ≠ y →
      (fromRel fun u v ↦ (u, v) ∈ orbit G (x, y)).Connected := by
  constructor
  · intro hprim x y hxy
    let Γ := fromRel fun u v ↦ (u, v) ∈ orbit G (x, y)
    have hblock : IsBlock G {v | Γ.Reachable x v} := by
      apply isBlock_reachable
      intro g u v h
      obtain ⟨hne, horb⟩ := (fromRel_adj _ _ _).mp h
      exact ⟨(MulAction.injective g).ne hne,
        horb.imp (mem_orbit_of_mem_orbit g) (mem_orbit_of_mem_orbit g)⟩
    have hadj : Γ.Adj x y := ⟨hxy, Or.inl (mem_orbit_self _)⟩
    refine Γ.connected_iff_exists_forall_reachable.mpr ⟨x, ?_⟩
    rcases hblock.subsingleton_or_eq_univ with hs | hall
    · exact (hxy (hs (Reachable.refl x) hadj.reachable)).elim
    · exact Set.eq_univ_iff_forall.mp hall
  · intro hconn
    refine ⟨fun {B} hB ↦ ?_⟩
    rcases B.subsingleton_or_nontrivial with hs | ⟨x, hx, y, hy, hxy⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun z ↦
        reachable_mem_block hB hx hy (hconn x y hxy x z))

end MulAction
