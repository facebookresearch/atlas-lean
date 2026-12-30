/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Closing two disjoint spanning paths

Two disjoint cross edges join directed spanning paths on their respective vertex sets into a
cycle on the union.
-/

open Finset
namespace SimpleGraph

/-- Hamilton paths spanning two disjoint vertex sets form a cycle on their union when two
cross edges join opposite endpoints. The union must contain at least three vertices. -/
public theorem exists_cycle_of_joined_paths {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (hd : Disjoint A B) (hsize : 3 ≤ (A ∪ B).card)
    {a₁ a₂ : (A : Set V)} {b₁ b₂ : (B : Set V)}
    {p : (G.induce (A : Set V)).Walk a₁ a₂} {q : (G.induce (B : Set V)).Walk b₂ b₁}
    (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) (h₂ : G.Adj a₂.val b₂.val)
    (h₁ : G.Adj b₁.val a₁.val) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.support.toFinset = A ∪ B := by
  let ea := Embedding.induce (G := G) (A : Set V)
  let eb := Embedding.induce (G := G) (B : Set V)
  let P := p.map ea.toHom
  let Q := q.map eb.toHom
  have hP : P.IsPath := hp.isPath.map ea.injective
  have hQ : Q.IsPath := hq.isPath.map eb.injective
  have ha (v : V) : v ∈ P.support ↔ v ∈ A := by
    rw [show P.support = _ from Walk.support_map .., List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.property, fun hv ↦ ⟨⟨v, hv⟩, hp.mem_support _, rfl⟩⟩
  have hb (v : V) : v ∈ Q.support ↔ v ∈ B := by
    rw [show Q.support = _ from Walk.support_map .., List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.property, fun hv ↦ ⟨⟨v, hv⟩, hq.mem_support _, rfl⟩⟩
  let R := (P.concat (show G.Adj (ea.toHom a₂) (eb.toHom b₂) from h₂)).append Q
  have hs : R.support = P.support ++ Q.support := by
    rw [show R.support = _ from Walk.support_append .., Walk.support_concat, List.append_assoc]
    simp only [List.singleton_append, Walk.cons_tail_support]
  have hr : R.IsPath := by
    apply Walk.IsPath.mk'
    rw [hs, List.nodup_append]
    exact ⟨hP.support_nodup, hQ.support_nodup, fun x hx y hy e ↦
      Finset.disjoint_left.mp hd ((ha x).mp hx) (e ▸ (hb y).mp hy)⟩
  have hrset : R.support.toFinset = A ∪ B := by ext x; simp [hs, ha, hb]
  have hrlen : R.length + 1 = (A ∪ B).card := by
    rw [← hrset, List.toFinset_card_of_nodup hr.support_nodup, Walk.length_support]
  let c := R.concat (show G.Adj (eb.toHom b₁) (ea.toHom a₁) from h₁)
  have hc : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    exact ⟨by simpa [c] using hr, by rw [show c.length = _ from Walk.length_concat ..]; omega⟩
  refine ⟨ea.toHom a₁, c, hc, ?_⟩
  rw [← hrset, show c.support = _ from Walk.support_concat .., List.toFinset_append]
  simp

end SimpleGraph
