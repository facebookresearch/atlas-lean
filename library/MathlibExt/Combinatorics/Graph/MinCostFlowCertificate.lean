/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.MinCostFlow
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Least-walk potentials for minimum-cost flow

A feasible flow with nonnegative residual reduced costs has minimum cost. In the absence of
negative residual cycles the least walk costs from a free starting vertex give such prices.
-/

public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow

open Matrix

variable {V E : Type*} {tail head : E → V} {w : E → ℝ}

private theorem price_bound {π : V → ℝ} (hπ : ∀ a, 0 ≤ w a + π (tail a) - π (head a))
    {s t : V} {p : List E} (hp : IsArcWalk tail head s t p) :
    π t ≤ π s + (p.map w).sum := by
  induction p generalizing s with
  | nil => simp [hp.1 rfl]
  | cons a p ih =>
    obtain ⟨rfl, hr⟩ := walk_cons_pair hp
    rw [List.map_cons, List.sum_cons]
    linarith only [ih hr, hπ a]

-- Minimise over trails first. A repeated final arc closes a walk after its first arrival,
-- so the old prices let us discard that suffix. The new prices then bound all walks.
private theorem least_walk_prices [Finite E] {ρ : V → ℝ}
    (hρ : ∀ a, 0 ≤ w a + ρ (tail a) - ρ (head a)) :
    ∃ π : V → ℝ, (∀ a, 0 ≤ w a + π (tail a) - π (head a)) ∧
      ∀ v, IsLeast {x | ∃ s p, IsArcWalk tail head s v p ∧ (p.map w).sum = x} (π v) := by
  classical
  let := Fintype.ofFinite E
  have best (v : V) : ∃ s p, IsArcWalk tail head s v p ∧ p.Nodup ∧
      ∀ t q, IsArcWalk tail head t v q → q.Nodup → (p.map w).sum ≤ (q.map w).sum := by
    let T := {q : {q : List E // q.Nodup} // ∃ t, IsArcWalk tail head t v q.val}
    let := Fintype.ofFinite T
    have ne : (Finset.univ : Finset T).Nonempty :=
      ⟨⟨⟨[], List.nodup_nil⟩, v, walk_nil⟩, Finset.mem_univ _⟩
    obtain ⟨q, _, hq⟩ := Finset.univ.exists_min_image (fun q : T ↦ (q.val.val.map w).sum) ne
    obtain ⟨s, hs⟩ := q.property
    exact ⟨s, q.val.val, hs, q.val.property, fun t r hr hn ↦
      hq ⟨⟨r, hn⟩, t, hr⟩ (Finset.mem_univ _)⟩
  choose s p hp hn hmin using best
  let π (v : V) := ((p v).map w).sum
  have valid (a : E) : 0 ≤ w a + π (tail a) - π (head a) := by
    by_cases ha : a ∈ p (tail a)
    · obtain ⟨q, r, he⟩ := List.append_of_mem ha
      have hw := hp (tail a)
      have hd := hn (tail a)
      rw [he] at hw hd
      obtain ⟨m, hq, har⟩ := walk_append hw
      obtain ⟨rfl, hr⟩ := walk_cons_pair har
      have htrail : ((q ++ [a]) ++ r).Nodup := by simpa using hd
      have hprefix := hmin (head a) _ _ (walk_snoc hq (a := a) rfl) htrail.of_append_left
      unfold π
      rw [he]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero] at hprefix ⊢
      linarith only [hprefix, price_bound hρ hr, hρ a]
    · have hd : (p (tail a) ++ [a]).Nodup :=
        List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨ha, hn _⟩)
      have h := hmin (head a) _ _ (walk_snoc (hp (tail a)) rfl) hd
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, add_zero] at h
      unfold π
      linarith only [h]
  refine ⟨π, valid, fun v ↦ ⟨⟨s v, p v, hp v, rfl⟩, ?_⟩⟩
  rintro _ ⟨t, q, hq, rfl⟩
  have ht : π t ≤ 0 := by simpa [π] using hmin t t [] walk_nil List.nodup_nil
  exact (price_bound valid hq).trans (add_le_of_nonpos_left ht)

/-- **Reduced-cost optimality certificate for minimum-cost flow.** In a finite directed network
with real arc costs $c$ and bounds $l,u$, let $l \le f \le u$ be a flow whose net outflows
are the prescribed supplies $b$. Each arc has a forward copy of capacity $u-f$ and cost $c$
and a reverse copy of capacity $f-l$ and cost $-c$. Keep only copies of positive capacity.
If vertex prices $\pi$ make $c_f(v,w)+\pi(v)-\pi(w)$ nonnegative for every residual arc
of cost $c_f(v,w)$, then $f$ minimises total cost among flows with the same bounds and
supplies. If all elementary residual cycles have nonnegative cost,
such prices exist with each price equal to the least cost of a residual walk ending there,
starting anywhere, including the empty walk. This is the distance from an extra source with
zero-cost arcs to every vertex.

Source: [A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and
University of Amsterdam, 2017 (§4.6, Proposition 4; §1.3, Theorems 1.9–1.10)][schrijver2017course]
(not read; unverified). -/
theorem residualPotential_certificate [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (b : V → ℝ) (c : E → ℝ) {l u f : E → ℝ}
    (hf : l ≤ f ∧ f ≤ u ∧ (incidenceMatrix tail head) *ᵥ f = -b) :
    (∀ π, IsResidualPotential tail head l u f c π →
      ∀ g, l ≤ g ∧ g ≤ u ∧ (incidenceMatrix tail head) *ᵥ g = -b → c ⬝ᵥ f ≤ c ⬝ᵥ g) ∧
    ((∀ v (p : List (ResidualArc l u f)),
      IsElementaryCycle (ResidualArc.tail tail head) (ResidualArc.head tail head) v p →
        0 ≤ (p.map (ResidualArc.cost c)).sum) →
      ∃ π, IsResidualPotential tail head l u f c π ∧ ∀ v,
        IsLeast {x | ∃ s, ∃ p : List (ResidualArc l u f),
          IsArcWalk (ResidualArc.tail tail head) (ResidualArc.head tail head) s v p ∧
            (p.map (ResidualArc.cost c)).sum = x} (π v)) := by
  refine ⟨fun _ hπ ↦ minimumCost_of_residualPotential hf hπ, fun hc ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_residualPotential_of_no_negative_cycle hc
  exact least_walk_prices hρ

end MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow
