/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.PhaseTests
public import MathlibExt.Combinatorics.FourFiveColouring.FreshColourConstraints
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Fresh-colour constraints indexed without orientations. A square is an unordered pair
of disjoint equality tests, not eight separately oriented records. -/

@[expose] public section

namespace FourFiveColouring

namespace FreshEdgeRows

open Finset ResidualGraph MidpointPartners FreshColourConstraints

/-- **Ordering the endpoints for a count.** For a two-element set $e$, choose an ordered pair of
distinct elements whose unordered pair is $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def ends {E : Type*} [DecidableEq E] (e : Finset E) (h : e.card = 2) : E × E :=
  ((card_eq_two.mp h).choose, (card_eq_two.mp h).choose_spec.choose)

/-- **The two recovered endpoints.** For any two-element set $e$, its chosen endpoints $a,b$
satisfy $a\ne b$ and $e=\{a,b\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem ends_spec {E : Type*} [DecidableEq E] (e : Finset E) (h : e.card = 2) :
    (ends e h).1 ≠ (ends e h).2 ∧ e = {(ends e h).1, (ends e h).2} :=
  (card_eq_two.mp h).choose_spec.choose_spec

/-- **Neighbours on the residual graph.** In an edge family $U$ on a finite set of vertices, the
neighbours of $x$ are the vertices $y\ne x$ with $\{x,y\}\in U$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def nb {V : Type*} [Fintype V] [DecidableEq V] (U : Finset (Finset V)) (x : V) :=
  univ.filter fun y => x ≠ y ∧ {x, y} ∈ U

/-- **Residual edges that can form a pair constraint.** For $e=\{a,b\}$ take the union of residual
edges incident to either endpoint with residual partners of $ab$ under the old assignment. For a
set $e$ of size other than two return the empty family.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def near {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) (e : Finset V) : Finset (Finset V) :=
  if h : e.card = 2 then
    let p := ends e h
    ((nb U p.1).image (fun y => {p.1,y}) ∪ (nb U p.2).image (fun y => {p.2,y})) ∪
      (U ∩ partners F p.1 p.2)
  else ∅

/-- **Two opposite-edge tests on four vertices.** For $a,b,u,v$, take the pair of equality tests
comparing $ab$ with $uv$ and comparing $au$ with $bv$. Each edge and each test is unordered.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def oppositeTests {V : Type*} [DecidableEq V] (a b u v : V) : Finset (Finset (Finset V)) :=
  {{{a,b},{u,v}},{{a,u},{b,v}}}

/-- **Candidate square tests through one edge.** For a two-element $e=\{a,b\}$, form the
opposite-edge tests on $a,b,u,v$ for every ordered choice of residual neighbours $u$ of $a$ and
$v$ of $b$. Otherwise take the empty family.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def through {V : Type*} [Fintype V] [DecidableEq V] (U : Finset (Finset V))
    (e : Finset V) : Finset (Finset (Finset (Finset V))) :=
  if h : e.card = 2 then
    let p := ends e h
    ((nb U p.1) ×ˢ (nb U p.2)).image (fun uv => oppositeTests p.1 p.2 uv.1 uv.2)
  else ∅

/-- **Unoriented pairs of constrained fresh edges.** Take the two-element sets $P$ of residual
edges for which, for every $e\in P$, the other edge belongs to the candidate pair neighbourhood of
$e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def pairs {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) :=
  (U.powersetCard 2).filter fun P => ∀ e ∈ P, P.erase e ⊆ near U F e

/-- **Unoriented fresh square constraints.** Choose a set $Q$ of two distinct residual edge pairs
with four distinct edges in their union. Keep $Q$ if it is a candidate square through each of
those four edges.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def squares {V : Type*} [Fintype V] [DecidableEq V] (U : Finset (Finset V)) :=
  ((U.powersetCard 2).powersetCard 2).filter fun Q =>
    (Q.biUnion id).card = 4 ∧ ∀ e ∈ Q.biUnion id, Q ∈ through U e

/-- **Incidence bound for residual pairs.** If each residual degree is at most $d$ and each
endpoint pair has at most $l$ residual partners, at most $2d+l$ distinct pair constraints contain
a specified edge.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem pair_cap {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) {d l : ℕ} (deg : ∀ x, (nb U x).card ≤ d)
    (mix : ∀ x y, (U ∩ partners F x y).card ≤ l) (e : Finset V) :
    ((pairs U F).filter (e ∈ ·)).card ≤ 2 * d + l := by
  classical
  let P := (pairs U F).filter (e ∈ ·)
  have sub : P ⊆ (near U F e).image (fun f => {e, f}) := by
    intro S hs
    obtain ⟨h, he⟩ := mem_filter.mp hs
    obtain ⟨hU, h'⟩ := mem_filter.mp h
    have two := (mem_powersetCard.mp hU).2
    obtain ⟨f, eq⟩ := card_eq_one.mp (show (S.erase e).card = 1 by rw [card_erase_of_mem he, two])
    exact mem_image.mpr ⟨f, h' _ he (eq ▸ mem_singleton_self _), eq ▸ insert_erase he⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  unfold near
  split
  · rename_i h; let p := ends e h
    refine (card_union_le ..).trans (Nat.add_le_add ?_ (mix p.1 p.2))
    refine (card_union_le ..).trans ?_
    exact (Nat.add_le_add (card_image_le.trans (deg p.1)) (card_image_le.trans (deg p.2))).trans_eq
      (by omega)
  · simp

/-- **Incidence bound for residual squares.** If every residual degree is at most $d$, then at
most $d^2$ square constraints contain any specified edge.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem square_cap {V : Type*} [Fintype V] [DecidableEq V] (U : Finset (Finset V)) {d : ℕ}
    (deg : ∀ x, (nb U x).card ≤ d) (e : Finset V) :
    ((squares U).filter (fun Q => e ∈ Q.biUnion id)).card ≤ d ^ 2 := by
  classical
  refine (card_le_card (t := through U e) ?_).trans ?_
  · intro Q h
    obtain ⟨hQ, he⟩ := mem_filter.mp h
    exact (mem_filter.mp hQ).2.2 e he
  · unfold through; split
    · rename_i h
      exact card_image_le.trans ((card_product ..).le.trans ((Nat.mul_le_mul (deg (ends e h).1)
        (deg (ends e h).2)).trans_eq (sq d).symm))
    · simp

end FreshEdgeRows

attribute [inherit_doc FreshEdgeRows.oppositeTests] FreshEdgeRows.oppositeTests.eq_1
attribute [inherit_doc FreshEdgeRows.through] FreshEdgeRows.through.eq_1
attribute [inherit_doc FreshEdgeRows.near] FreshEdgeRows.near.eq_1
attribute [inherit_doc FreshEdgeRows.nb] FreshEdgeRows.nb.eq_1

end FourFiveColouring
