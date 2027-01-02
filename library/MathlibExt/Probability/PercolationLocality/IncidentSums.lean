/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterProcedure

/-! # Summing an incident-edge statistic over its two endpoints -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph
open scoped ENNReal

/-- **Exchange of finite and nonnegative sums.** One index can run over an arbitrary type, with
possibly infinite total weight, and the other over a finite set $S$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem tsum_finset_weights {I J : Type*} (T : Finset J) (f : I → J → ℝ≥0∞) :
    ∑' i, ∑ j ∈ T, f i j = ∑ j ∈ T, ∑' i, f i j := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih => simp only [Finset.sum_insert hj, tsum_add, ih]

/-- **Incidence sum at one vertex.** Summing weights over neighbors whose bond lies in a finite
edge set $F$ gives the sum over that set restricted to bonds touching the given vertex.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem incident_weight_eq {V M : Type*} [DecidableEq V] [AddCommMonoid M] (G : SimpleGraph V)
    [G.LocallyFinite] (T : Finset (Sym2 V)) (hT : ∀ e ∈ T, e ∈ G.edgeSet) (w : Sym2 V → M) (x : V) :
    (∑ y ∈ G.neighborFinset x, if s(x, y) ∈ T then w s(x, y) else 0) =
      ∑ e ∈ T, if x ∈ e then w e else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij (fun y _ => s(x, y))
  · intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, Sym2.mem_mk_left ..⟩
  · intro _ _ _ _ h; exact Sym2.congr_right.mp h
  · intro e he
    obtain ⟨heT, y, rfl⟩ := Finset.mem_filter.mp he
    exact ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hT _ heT), heT⟩, rfl⟩
  · intro _ _; rfl

/-- **Both ends of each bond contribute.** On a locally finite graph $G$, summing the restricted
neighbor weight over all vertices counts every bond in the finite edge set exactly twice.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem sum_all_incident {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (T : Finset (Sym2 V)) (hT : ∀ e ∈ T, e ∈ G.edgeSet) (w : Sym2 V → ℝ≥0∞) :
    (∑' x, ∑ y ∈ G.neighborFinset x, if s(x, y) ∈ T then w s(x, y) else 0) =
      2 * ∑ e ∈ T, w e := by
  simp_rw [incident_weight_eq G T hT w]
  rw [tsum_finset_weights, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [tsum_eq_sum (s := e.toFinset) (fun x hx => ite_eq_right (mt Sym2.mem_toFinset.mpr hx))]
  calc _ = ∑ _x ∈ e.toFinset, w e :=
         Finset.sum_congr rfl (fun _ hx => ite_eq_left (Sym2.mem_toFinset.mp hx))
       _ = _ := by
         rw [Finset.sum_const, nsmul_eq_mul, Sym2.card_toFinset_of_not_isDiag e
           (G.edgeSet_subset_compl_diagSet (hT e he))]; norm_num

/-- **Touching-bond volume from above.** If all degrees are at most $d$, a finite set $K$
touches at most $d|K|$ bonds.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem touching_card_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hd : ∀ x, G.degree x ≤ d) (K : Finset V) : (touching G K).card ≤ d * K.card := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc (∑ x ∈ K, ((G.neighborFinset x).image fun y => s(x, y)).card) ≤ ∑ _ ∈ K, d :=
         Finset.sum_le_sum fun x _ => Finset.card_image_le.trans
           ((G.card_neighborFinset_eq_degree x).trans_le (hd x))
       _ = _ := by simp [Nat.mul_comm]

/-- **Touching-bond volume from below.** If every vertex of $K$ has a neighbor, then $K$
has at most twice as many vertices as incident bonds.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem card_le_twice_touching_of_incident {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (K : Finset V) (hn : ∀ x ∈ K, ∃ y, G.Adj x y) : K.card ≤ 2 * (touching G K).card := by
  classical
  have hsub : K ⊆ (touching G K).biUnion Sym2.toFinset := by
    intro x hx
    obtain ⟨y, hy⟩ := hn x hx
    exact Finset.mem_biUnion.mpr ⟨s(x, y), mem_touching.mpr ⟨hy, x, hx, Sym2.mem_mk_left ..⟩,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩
  calc K.card ≤ ((touching G K).biUnion Sym2.toFinset).card := Finset.card_le_card hsub
       _ ≤ ∑ e ∈ touching G K, e.toFinset.card := Finset.card_biUnion_le
       _ = ∑ _e ∈ touching G K, 2 := Finset.sum_congr rfl (fun e he =>
         Sym2.card_toFinset_of_not_isDiag e (G.edgeSet_subset_compl_diagSet (mem_touching.mp he).1))
       _ = _ := by simp [Nat.mul_comm]

/-- **Touching-bond bound without isolated vertices.** In a graph with no isolated vertices,
every finite set $S$ has at most twice as many vertices as incident bonds.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem card_le_twice_touching {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hn : ∀ x, ∃ y, G.Adj x y) (K : Finset V) : K.card ≤ 2 * (touching G K).card :=
  card_le_twice_touching_of_incident G K (fun x _ => hn x)

end MathlibExt.Probability.PercolationLocality
