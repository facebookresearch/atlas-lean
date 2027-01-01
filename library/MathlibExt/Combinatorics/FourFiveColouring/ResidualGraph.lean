/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TestTrajectory
public import MathlibExt.Combinatorics.FourFiveColouring.MidpointPartners
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two phases suffice for mixed old/fresh changes: first clear vertex stars, then use the
old-opposite partner lists frozen at the phase boundary as ordinary, fixed covering tests. -/

@[expose] public section

namespace FourFiveColouring

namespace ResidualGraph

open Finset TestCoverage TestTrajectory MidpointPartners OldColouring MarkedTriangleIncidence
open FiniteNibble RequestRows HistoricalEnvelope HistoryUnion unitInterval

/-- **Edges incident to a specified vertex.** For finite $V$ and $v\in V$, take all $\{v,u\}$ with
$u\in V\setminus\{v\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def incident {V : Type*} [Fintype V] [DecidableEq V] (v : V) :=
  (univ.erase v).image (fun u => ({v, u} : Finset V))

/-- **Edge set of a complete simple graph.** The graph edges on the finite vertex set $V$ are all
two-element subsets of $V$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def graphEdges (V : Type*) [Fintype V] := (univ : Finset V).powersetCard 2

/-- **Characterization of a missing old colour.** For $x\ne y$ the colour from a selection $M$ is
absent on $xy$ exactly when the union of the graph-edge sets of the selected labels does not
contain $\{x,y\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem no_colour {V C : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    {x y : V} (ne : x ≠ y) : colour M x y = none ↔ {x, y} ∉ M.biUnion edges := by
  classical
  have eq : ((chart V C).edge M x y).Nonempty ↔ {x, y} ∈ M.biUnion edges := by
    constructor
    · rintro ⟨g, h⟩
      obtain ⟨hm, _, hx, hy⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨g, hm, mem_powersetCard.mpr
        ⟨insert_subset hx (singleton_subset_iff.mpr hy), card_pair ne⟩⟩
    · intro h
      obtain ⟨g, hg, hp⟩ := mem_biUnion.mp h
      have inc := (mem_powersetCard.mp hp).1
      exact ⟨g, mem_filter.mpr ⟨hg, ne, inc (mem_insert_self ..),
        inc (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  unfold colour; split <;> rename_i h
  · simp [eq.mp h]
  · simp [mt eq.mpr h]

private theorem loopless {V C : Type*} [DecidableEq V] [DecidableEq C] (M : Finset
    (Label V C)) (x : V) :
    colour M x x = none := by
  classical
  unfold colour; split
  · rename_i h; obtain ⟨g, hg⟩ := h; exact ((mem_filter.mp hg).2.1 rfl).elim
  · rfl

private theorem continues {V C : Type*} [DecidableEq V] [DecidableEq C] {K M : Finset (Label V C)}
    (sub : K ⊆ M) (hm : Matching (chart V C).support M) {x y : V} {i : C}
    (h : colour K x y = some i) : colour M x y = some i := by
  classical
  unfold colour at h; split at h
  · rename_i p
    obtain ⟨hg, ne, hx, hy⟩ := mem_filter.mp p.choose_spec
    exact of_paints hm (sub hg) ⟨ne, hx, hy, Option.some.inj h⟩
  · contradiction

/-- **Counting missing neighbours by residual degree.** For any selection $M$ on a finite vertex
set, the number of missing neighbours of $x$ in its old colouring equals the number of incident
edges of $x$ left uncovered by $M$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem holes_eq {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] (M : Finset (Label V C))
    (x : V) : (holes (colour M) x).card = (remain (incident x) M).card := by
  classical
  let f (y : V) := ({x, y} : Finset V)
  have eq : (holes (colour M) x).image f = remain (incident x) M := by
    ext S
    constructor
    · intro h; obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨_, hn, hc⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨y, mem_erase.mpr ⟨hn.symm, mem_univ _⟩, rfl⟩,
        (no_colour hn).mp hc⟩
    · intro h; obtain ⟨hi, hm⟩ := mem_sdiff.mp h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
      have hn := (mem_erase.mp hy).1.symm
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hn, (no_colour hn).mpr hm⟩, rfl⟩
  rw [← eq]
  apply (card_image_of_injOn _).symm
  intro y hy z _ heq
  change ({x, y} : Finset V) = {x, z} at heq
  have hz : y ∈ ({x, z} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  exact mem_singleton.mp ((mem_insert.mp hz).resolve_left (mem_filter.mp hy).2.1.symm)

/-- **Terminal partners from an earlier selection.** Let $K\subseteq M$ with $M$ a matching. The
count of terminal residual partners of $xy$ is at most the number of uncovered terminal edges
among the partners frozen at $K$, plus twice the sum of the uncovered degrees at $x$ and $y$ at
$K$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem terminal {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {K M : Finset (Label V C)} (sub : K ⊆ M) (hm : Matching (chart V C).support M) (x y : V) :
    let residual := remain (graphEdges V) M
    (residual ∩ partners (colour M) x y).card ≤
      (remain (graphEdges V ∩ partners (colour K) x y) M).card +
        2 * ((remain (incident x) K).card + (remain (incident y) K).card) := by
  intro residual
  have h := freeze (colour K) (colour M) (fun _ _ _ h => continues sub hm h) (loopless M)
    (degree_le_two hm) x y residual
  rw [holes_eq, holes_eq] at h
  have eq : residual ∩ partners (colour K) x y =
      remain (graphEdges V ∩ partners (colour K) x y) M := by
    ext s; simp only [residual, remain, mem_inter, mem_sdiff]; tauto
  simpa only [eq] using h

end ResidualGraph

attribute [inherit_doc ResidualGraph.graphEdges] ResidualGraph.graphEdges.eq_1

end FourFiveColouring
