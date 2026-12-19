/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.AlgebraicConnectivity
public import MathlibExt.Combinatorics.EndpointMapMultigraph.DartLaplacian
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith

/-!
# Fiedler's vertex-separator inequality

Use the existing weighted algebraic connectivity on the two darts of each simple edge with
weight one half. The resulting Laplacian is exactly the ordinary, unnormalized graph Laplacian.
To bound its second eigenvalue, use a zero-sum test vector vanishing on a separator and taking
two constant values on opposite sides of the separation.
-/

namespace SimpleGraph

open Finset Matrix EndpointMapMultigraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Algebraic connectivity of a simple graph.** For at least two vertices this is the
second-smallest eigenvalue of the unnormalized Laplacian $D-A$. It is set to zero on fewer
than two vertices.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§1.7, p. 22, opening paragraph](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=22), for
graphs of order at least two. The small-order value is a convention, not stated in the source. -/
public noncomputable abbrev algebraicConnectivity : ℝ :=
  EndpointMapMultigraph.algebraicConnectivity (fun d : G.Dart => d.fst)
    (fun d : G.Dart => d.snd) (fun _ => 1 / 2)

private lemma rayleigh {x : V → ℝ} (zero : ∑ v, x v = 0) :
    G.algebraicConnectivity * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [← laplacian_dart_eq_lapMatrix]
  apply algebraicConnectivity_mul_le _ _ (fun _ => by norm_num)
  simpa [dotProduct] using zero

private lemma separator_vector (S : Finset V) (split : ¬(G.induce (S : Set V)ᶜ).Preconnected) :
    ∃ x : V → ℝ, (∑ v, x v) = 0 ∧ 0 < x ⬝ᵥ x ∧ (∀ v, x v = 0 ↔ v ∈ S) ∧
      ∀ v, x v * (G.lapMatrix ℝ *ᵥ x) v = ((G.neighborFinset v ∩ S).card : ℝ) * x v ^ 2 := by
  classical
  let H := G.induce (S : Set V)ᶜ
  obtain ⟨a, b, sep⟩ : ∃ a b, ¬H.Reachable a b := by
    simpa only [Preconnected, not_forall] using split
  let A := univ.filter fun v => ∃ h : v ∉ S, H.Reachable a ⟨v, h⟩
  let B := Sᶜ \ A
  have hA : a.val ∈ A := mem_filter.mpr ⟨mem_univ _, a.2, .refl _⟩
  have hB : b.val ∈ B := mem_sdiff.mpr
    ⟨mem_compl.mpr b.2, fun h => sep (mem_filter.mp h).2.choose_spec⟩
  have dis (v) (hv : v ∈ A) : v ∉ S := (mem_filter.mp hv).2.choose
  have across {u v : V} (hu : u ∉ S) (hv : v ∉ S) (adj : G.Adj u v) : u ∈ A ↔ v ∈ A := by
    have edge : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := adj
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => ⟨hv, h.trans edge.reachable⟩,
      fun ⟨_, h⟩ => ⟨hu, h.trans edge.symm.reachable⟩⟩
  let x (v : V) : ℝ := (if v ∈ A then (B.card : ℝ) else 0) - if v ∈ B then (A.card : ℝ) else 0
  have pa : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, hA⟩
  have pb : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, hB⟩
  have zero (v) : x v = 0 ↔ v ∈ S := by
    by_cases h : v ∈ S
    · simp [x, B, h, show v ∉ A from fun mem => dis v mem h]
    · by_cases ha : v ∈ A <;> simp [x, B, h, ha, pa.ne', pb.ne']
  have same {u v} (hu : u ∉ S) (hv : v ∉ S) (adj : G.Adj u v) : x u = x v := by
    simp only [x, B, mem_sdiff, mem_compl, hu, hv, not_false_eq_true, true_and, across hu hv adj]
  refine ⟨x, ?_, ?_, zero, fun v => ?_⟩
  · simp only [x, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul]; ring
  · apply lt_of_lt_of_le (sq_pos_of_ne_zero (mt (zero a).mp a.2))
    simpa only [sq, dotProduct] using single_le_sum (f := fun v => x v * x v)
      (fun i _ => mul_self_nonneg _) (mem_univ a.val)
  · by_cases hv : v ∈ S
    · simp [(zero v).mpr hv]
    rw [lapMatrix_mulVec_apply']
    have summand (u) (hu : u ∈ G.neighborFinset v) :
        x v - x u = if u ∈ S then x v else 0 := by
      by_cases h : u ∈ S
      · simp [h, (zero u).mpr h]
      · simp [h, same hv h ((mem_neighborFinset _ _ _).mp hu)]
    rw [sum_congr rfl summand, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]; ring

/-- **Fiedler's vertex-separator bound.** In a finite simple graph $G$, if deleting a vertex
set $S$ leaves two vertices in different connected components, the second-smallest eigenvalue
of the unnormalized Laplacian of $G$ is at most $|S|$.

Sources:
- M. Fiedler, *Algebraic connectivity of graphs*, [§4.1, p. 303](https://dml.cz/bitstream/handle/10338.dmlcz/101168/CzechMathJ_23-1973-2_11.pdf#page=7),
  for the bound by vertex connectivity in noncomplete graphs.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
  [§1.7, Proposition 1.7.2, p. 22](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=22),
  for the bound for a given separating set. -/
public theorem algebraicConnectivity_le_card_separator (S : Finset V)
    (sep : ¬ (G.induce (S : Set V)ᶜ).Preconnected) : G.algebraicConnectivity ≤ S.card := by
  obtain ⟨x, zero, pos, _, row⟩ := G.separator_vector S sep
  apply le_of_mul_le_mul_right _ pos
  apply (G.rayleigh zero).trans
  simp only [dotProduct, row, mul_sum, ← sq]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (inter_subset_right (s₁ := G.neighborFinset v) (s₂ := S)))
    (sq_nonneg _)

/-- **Strict separator bound from a missing incident edge.** Suppose removing $S$ leaves two
vertices of a finite simple graph in different components. If some surviving vertex is not
adjacent to some vertex of $S$, then the algebraic connectivity is strictly less than $|S|$.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§1.7, Proposition 1.7.2, p. 22](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=22), for
the non-strict bound. The strict conclusion under the missing-edge hypothesis is not stated
in the source and is proved here. -/
public theorem algebraicConnectivity_lt_card_separator_of_nonadjacent (S : Finset V)
    (sep : ¬ (G.induce (S : Set V)ᶜ).Preconnected) {v s : V}
    (hv : v ∉ S) (hs : s ∈ S) (miss : ¬ G.Adj v s) : G.algebraicConnectivity < S.card := by
  obtain ⟨x, zero, pos, van, row⟩ := G.separator_vector S sep
  apply (mul_lt_mul_iff_left₀ pos).mp
  apply (G.rayleigh zero).trans_lt
  simp only [dotProduct, row, mul_sum, ← sq]
  apply sum_lt_sum
  · exact fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card (inter_subset_right (s₁ := G.neighborFinset i) (s₂ := S)))
      (sq_nonneg _)
  · refine ⟨v, mem_univ _, mul_lt_mul_of_pos_right ?_ (sq_pos_of_ne_zero (mt (van v).mp hv))⟩
    exact_mod_cast card_lt_card ((ssubset_iff_of_subset inter_subset_right).mpr
      ⟨s, hs, fun h => miss ((mem_neighborFinset _ _ _).mp (mem_inter.mp h).1)⟩)

/-- **Vertex connectivity from algebraic connectivity.** For a finite simple graph on $n$
vertices and a natural number $k<n$, if its algebraic connectivity exceeds $k-1$ (real
subtraction), then the graph is $k$-vertex-connected.

Source: A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*,
[§1.7, Proposition 1.7.2, p. 22](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=22), for
the vertex-separator inequality. This integer-threshold formulation is derived here. -/
public theorem isVertexConnected_of_lt_algebraicConnectivity {k : ℕ}
    (kn : k < Fintype.card V) (gap : (k : ℝ) - 1 < G.algebraicConnectivity) :
    G.IsVertexConnected k := by
  classical
  refine ⟨kn, fun S hS => ?_⟩
  have lt : S.card < (univ : Finset V).card := by simpa using hS.trans kn
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card lt
  have : Nonempty ↥(S : Set V)ᶜ := ⟨⟨v, hv⟩⟩
  constructor
  by_contra disc
  have bound := G.algebraicConnectivity_le_card_separator S disc
  have hs : S.card + 1 ≤ k := hS
  have cast : (S.card : ℝ) + 1 ≤ k := by exact_mod_cast hs
  linarith

/-- **Independent sets bound algebraic connectivity.** If a simple graph on $n$ vertices
contains an independent set of size $m\ge2$, its second-smallest Laplacian eigenvalue is at
most $n-m$.

Source: M. Fiedler, *Algebraic connectivity of graphs*, [§3.9, p. 303](https://dml.cz/bitstream/handle/10338.dmlcz/101168/CzechMathJ_23-1973-2_11.pdf#page=7).
The statement here requires at least two independent vertices. -/
public theorem IsIndepSet.algebraicConnectivity_le_compl_card {S : Finset V}
    (ind : G.IsIndepSet (S : Set V)) (size : 2 ≤ S.card) :
    G.algebraicConnectivity ≤ (Fintype.card V - S.card : ℕ) := by
  classical
  rw [← card_compl S]; apply G.algebraicConnectivity_le_card_separator
  rw [coe_compl, compl_compl]
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have eq : G.induce (S : Set V) = ⊥ := by
    apply le_bot_iff.mp; intro u v h; exact False.elim (ind u.2 v.2 (G.ne_of_adj h) h)
  rw [eq]; exact not_preconnected_bot

end SimpleGraph
