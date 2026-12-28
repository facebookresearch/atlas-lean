/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FreshEdgeColour
import Mathlib.Tactic.FinCases

/-! Verify that the finite constraint catalogue actually contains every properness,
mixed alternating-cycle and wholly fresh alternating-cycle obstruction. -/

@[expose] public section

namespace FourFiveColouring

namespace FreshEdgeRows

open Finset MidpointPartners ResidualGraph

private theorem order_pair {V : Type*} [DecidableEq V] (a b : V)
    (h : ({a,b} : Finset V).card = 2) : ends {a,b} h = (a,b) ∨ ends {a,b} h = (b,a) := by
  let p := ends {a,b} h
  obtain ⟨neq, eq⟩ := ends_spec ({a,b} : Finset V) h
  have one : p.1 ∈ ({a,b} : Finset V) := eq ▸ mem_insert_self ..
  have two : p.2 ∈ ({a,b} : Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at one two
  change p.1 ≠ p.2 at neq
  rcases one with ha | ha <;> rcases two with hb | hb
  · exact (neq (ha.trans hb.symm)).elim
  · exact Or.inl (Prod.ext ha hb)
  · exact Or.inr (Prod.ext ha hb)
  · exact (neq (ha.trans hb.symm)).elim

private theorem near_shared {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) {a b c : V} (ab : a ≠ b) (ac : a ≠ c)
    (h : {a,c} ∈ U) : {a,c} ∈ near U F {a,b} := by
  have arc : ({a,c} : Finset V) ∈ (nb U a).image (fun y => ({a,y} : Finset V)) := by
    exact mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, ac, h⟩, rfl⟩
  have two := card_pair ab
  rw [near, dite_eq_left two]
  rcases order_pair a b two with eq | eq <;> rw [eq]
  · exact mem_union_left _ (mem_union_left _ arc)
  · exact mem_union_left _ (mem_union_right _ arc)

private theorem near_mixed {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) {F : V → V → Option C} {a b u v : V} {i : C} (ab : a ≠ b)
    (h : {u,v} ∈ U) (ha : F a u = some i) (hb : F b v = some i) : {u,v} ∈ near U F {a,b} := by
  have two := card_pair ab
  rw [near, dite_eq_left two]; apply mem_union_right _ (mem_inter.mpr ⟨h,?_⟩)
  rcases order_pair a b two with eq | eq <;> rw [eq]
  · exact mem_partners.mpr ⟨i, u, v, ha, hb, rfl⟩
  · exact mem_partners.mpr ⟨i, v, u, hb, ha, pair_comm ..⟩

private theorem make_pair {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {U : Finset (Finset V)} {F : V → V → Option C} {S R : Finset V} (ne : S ≠ R)
    (hs : S ∈ U) (hr : R ∈ U) (h : S ∈ near U F R) (h' : R ∈ near U F S) : {S,R} ∈ pairs U F := by
  classical
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hs (singleton_subset_iff.mpr hr),
    card_pair ne⟩, ?_⟩
  intro e he x hx
  obtain ⟨nx, hx⟩ := mem_erase.mp hx
  simp only [mem_insert, mem_singleton] at he hx
  rcases he with rfl | rfl <;> rcases hx with rfl | rfl <;> first | contradiction | assumption

private theorem distinct_edges {V : Type*} [DecidableEq V] {a b c d : V} (h : a ≠ c) (h' : a ≠ d) :
    ({a,b} : Finset V) ≠ {c,d} := by
  intro eq
  have hh : a ∈ ({c,d} : Finset V) := eq ▸ mem_insert_self ..
  simp [h, h'] at hh

/-- **Adjacent residual edges yield a constrained pair.** If $a,b,c$ are distinct and $ab,ac$ are
residual edges, their unordered pair belongs to the family of pair constraints, for any old
assignment.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem adjacent_row {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) {a b c : V} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (h : {a,b} ∈ U) (h' : {a,c} ∈ U) : {{a,b},{a,c}} ∈ pairs U F := by
  apply make_pair _ h h' (near_shared U F ac ab h) (near_shared U F ab ac h')
  rw [pair_comm a b]; exact distinct_edges ab.symm bc

/-- **Equal old connectors yield a constrained pair.** For distinct $a,b,c,d$, suppose the
symmetric old assignment gives the same defined colour to $ac$ and $bd$, and $ab,cd$ are residual.
Then the pair consisting of $ab$ and $cd$ is a pair constraint.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem mixed_row {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) (sym : ∀ x y, F x y = F y x)
    (w : Fin 4 ↪ V) {i : C} (ha : F (w 0) (w 2) = some i) (hb : F (w 1) (w 3) = some i)
    (h : {w 0,w 1} ∈ U) (h' : {w 2,w 3} ∈ U) : {{w 0,w 1},{w 2,w 3}} ∈ pairs U F := by
  refine make_pair (distinct_edges (w.injective.ne (by decide)) (w.injective.ne (by decide))) h h'
    (near_mixed U (w.injective.ne (by decide)) h ((sym _ _).trans ha) ((sym _ _).trans hb))
    (near_mixed U (w.injective.ne (by decide)) h' ha hb)

private theorem through_pair {V : Type*} [Fintype V] [DecidableEq V] (U : Finset (Finset V))
    {a b u v : V} (ab : a ≠ b) (au : a ≠ u) (bv : b ≠ v) (ha : {a,u} ∈ U) (hb : {b,v} ∈ U) :
    oppositeTests a b u v ∈ through U {a,b} := by
  have two := card_pair ab
  rw [through, dite_eq_left two]
  rcases order_pair a b two with eq | eq <;> rw [eq]
  · exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, au, ha⟩,
      mem_filter.mpr ⟨mem_univ _, bv, hb⟩⟩, rfl⟩
  · refine mem_image.mpr ⟨(v,u), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, bv, hb⟩,
      mem_filter.mpr ⟨mem_univ _, au, ha⟩⟩, ?_⟩
    simp [oppositeTests, pair_comm]

/-- **A wholly residual cycle yields a square constraint.** For distinct $a,b,c,d$ with
$ab,cd,ac,bd$ residual, comparing $ab$ with $cd$ and $ac$ with $bd$ gives one of the square
constraints.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem cycle_row {V : Type*} [Fintype V] [DecidableEq V] (U : Finset (Finset V)) (w : Fin 4 ↪ V)
    (h01 : {w 0,w 1} ∈ U) (h23 : {w 2,w 3} ∈ U) (h02 : {w 0,w 2} ∈ U) (h13 : {w 1,w 3} ∈ U) :
    oppositeTests (w 0) (w 1) (w 2) (w 3) ∈ squares U := by
  classical
  let a : Finset (Fin 4) := {0,1}; let b : Finset (Fin 4) := {2,3}
  let c : Finset (Fin 4) := {0,2}; let d : Finset (Fin 4) := {1,3}
  let f := (Finset.mapEmbedding w).toEmbedding
  have ea : f a = {w 0,w 1} := by change a.map w = _; simp [a]
  have eb : f b = {w 2,w 3} := by change b.map w = _; simp [b]
  have ec : f c = {w 0,w 2} := by change c.map w = _; simp [c]
  have ed : f d = {w 1,w 3} := by change d.map w = _; simp [d]
  have first : ({f a,f b} : Finset _) ∈ U.powersetCard 2 := mem_powersetCard.mpr
    ⟨insert_subset (ea ▸ h01) (singleton_subset_iff.mpr (eb ▸ h23)),
      card_pair (f.injective.ne (by decide))⟩
  have second : ({f c,f d} : Finset _) ∈ U.powersetCard 2 := mem_powersetCard.mpr
    ⟨insert_subset (ec ▸ h02) (singleton_subset_iff.mpr (ed ▸ h13)),
      card_pair (f.injective.ne (by decide))⟩
  have ne : ({f a,f b} : Finset _) ≠ {f c,f d} := distinct_edges (f.injective.ne (by decide))
    (f.injective.ne (by decide))
  let Q := oppositeTests (w 0) (w 1) (w 2) (w 3)
  have eq : Q = {{f a,f b},{f c,f d}} := by rw [ea, eb, ec, ed]; rfl
  have union : Q.biUnion id = ({a,b,c,d} : Finset _).map f := by simp [eq, insert_comm]
  have card : (Q.biUnion id).card = 4 := by rw [union, card_map]; decide
  change Q ∈ squares U
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨eq ▸ insert_subset first
    (singleton_subset_iff.mpr second),
    eq ▸ card_pair ne⟩, card, ?_⟩
  intro e he
  rw [union] at he
  obtain ⟨i,hi,rfl⟩ := mem_map.mp he
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [ea]; exact through_pair U (w.injective.ne (by decide)) (w.injective.ne (by decide))
      (w.injective.ne (by decide)) h02 h13
  · rw [eb]; simpa [Q, oppositeTests, pair_comm] using through_pair U
      (w.injective.ne (by decide : (2:Fin 4) ≠ 3))
      (w.injective.ne (by decide : (2:Fin 4) ≠ 0)) (w.injective.ne (by decide : (3:Fin 4) ≠ 1))
      (pair_comm (w 0) (w 2) ▸ h02) (pair_comm (w 1) (w 3) ▸ h13)
  · rw [ec]; simpa [Q, oppositeTests, pair_comm] using through_pair U
      (w.injective.ne (by decide : (0:Fin 4) ≠ 2))
      (w.injective.ne (by decide : (0:Fin 4) ≠ 1)) (w.injective.ne (by decide : (2:Fin 4) ≠ 3))
      h01 h23
  · rw [ed]; simpa [Q, oppositeTests, pair_comm] using through_pair U
      (w.injective.ne (by decide : (1:Fin 4) ≠ 3))
      (w.injective.ne (by decide : (1:Fin 4) ≠ 0)) (w.injective.ne (by decide : (3:Fin 4) ≠ 2))
      (pair_comm (w 0) (w 1) ▸ h01) (pair_comm (w 2) (w 3) ▸ h23)

end FreshEdgeRows

end FourFiveColouring
