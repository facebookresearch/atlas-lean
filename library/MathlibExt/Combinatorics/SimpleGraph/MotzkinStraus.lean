/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motzkin–Straus optimization on the vertex simplex

Moving all mass between two nonadjacent support vertices changes the objective linearly. Choose
the direction that does not decrease it and repeat until the support is a clique. On a clique
the ordered edge sum equals one minus the sum of squared masses. Cauchy–Schwarz gives the
upper bound, which the uniform distribution on a largest clique attains.
-/

namespace SimpleGraph

open Convexity Finset Matrix

variable {V : Type*} [Fintype V]

/-- **Edge mass of a vertex distribution.** On a finite simple graph $G$, nonnegative vertex
weights summing to one give each unordered edge $uv$ weight $x_u x_v$. The total edge mass is
half the adjacency quadratic form, so the two orientations of an edge count only once.

Source: T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
[§1, p. 533](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AC3CC45896B053B75C856F25829CA95C/S0008414X00039493a.pdf/maxima_for_graphs_and_a_new_proof_of_a_theorem_of_turan.pdf#page=1). -/
@[expose] public noncomputable def simplexEdgeMass (G : SimpleGraph V) (p : StdSimplex ℝ V) : ℝ :=
  by classical exact (p.weights ⬝ᵥ G.adjMatrix ℝ *ᵥ p.weights) / 2

-- We may merge a and b without any quadratic term when they are nonadjacent.
open Classical in
private lemma merge (G : SimpleGraph V) (p : StdSimplex ℝ V) {a b : V}
    (ha : a ∈ p.weights.support) (hb : b ∈ p.weights.support) (hab : a ≠ b) (hn : ¬G.Adj a b)
    (hrow : (G.adjMatrix ℝ *ᵥ p.weights) b ≤ (G.adjMatrix ℝ *ᵥ p.weights) a) :
    ∃ q : StdSimplex ℝ V, q.weights.support.card < p.weights.support.card ∧
      G.simplexEdgeMass p ≤ G.simplexEdgeMass q := by
  classical
  let A := G.adjMatrix ℝ
  let x : V → ℝ := p.weights
  let d : V → ℝ := Pi.single a (x b) - Pi.single b (x b)
  have hx (i) : 0 ≤ x i := p.weights_nonneg i
  have pos (i) : 0 ≤ (x + d) i := by
    by_cases hi : i = a
    · subst i; simp [d, hab, Pi.single_eq_of_ne, hx, add_nonneg]
    by_cases hi' : i = b
    · subst i; simp [d, hab.symm, Pi.single_eq_of_ne]
    · simp [d, hi, hi', Pi.single_eq_of_ne, hx]
  have total : ∑ i, (x + d) i = 1 := by
    simp [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, x]
  let q := StdSimplex.ofWeights (x + d) pos total
  have hq : (q.weights : V → ℝ) = x + d := funext fun i => StdSimplex.ofWeights_weights _ _ _ i
  refine ⟨q, ?_, ?_⟩
  · apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    have drop : b ∉ q.weights.support := by
      rw [Finsupp.notMem_support_iff]; change (q.weights : V → ℝ) b = 0
      simp [hq, d, Pi.single_eq_of_ne, hab.symm]
    refine ⟨?_, fun eq => drop (eq ▸ hb)⟩
    intro i hi
    by_cases ia : i = a
    · exact ia ▸ ha
    by_cases ib : i = b
    · exact (drop (ib ▸ hi)).elim
    have hne := Finsupp.mem_support_iff.mp hi
    change (q.weights : V → ℝ) i ≠ 0 at hne
    simpa only [hq, d, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne ia,
      Pi.single_eq_of_ne ib, sub_zero, add_zero, x, Finsupp.mem_support_iff] using hne
  · have hn' : ¬G.Adj b a := fun h => hn h.symm
    have zero : d ⬝ᵥ A *ᵥ d = 0 := by
      simp [d, A, mulVec_sub, sub_dotProduct, mulVec_single, Matrix.col_apply, adjMatrix_apply,
        hn, hn']
    have cross : 0 ≤ d ⬝ᵥ A *ᵥ x := by
      simp only [d, sub_dotProduct, single_dotProduct]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hrow (hx b))
    change (x ⬝ᵥ A *ᵥ x) / 2 ≤ (q.weights ⬝ᵥ A *ᵥ q.weights) / 2
    rw [hq, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, zero,
      (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm (x := x) (y := d)]
    linarith

private lemma clique_reduction (G : SimpleGraph V) (p : StdSimplex ℝ V) :
    ∃ q : StdSimplex ℝ V, G.IsClique q.weights.support ∧
      G.simplexEdgeMass p ≤ G.simplexEdgeMass q := by
  classical
  induction n : p.weights.support.card using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hc : G.IsClique p.weights.support
    · exact ⟨p, hc, le_rfl⟩
    obtain ⟨a, b, hne, hn⟩ := (G.not_isClique_iff).mp hc
    have step : ∃ q : StdSimplex ℝ V, q.weights.support.card < p.weights.support.card ∧
        G.simplexEdgeMass p ≤ G.simplexEdgeMass q := by
      rcases le_total ((G.adjMatrix ℝ *ᵥ p.weights) b) ((G.adjMatrix ℝ *ᵥ p.weights) a) with h | h
      · exact merge G p a.property b.property (Subtype.coe_ne_coe.mpr hne) hn h
      · exact merge G p b.property a.property (Subtype.coe_ne_coe.mpr hne.symm)
          (fun e => hn e.symm) h
    obtain ⟨q, hq, hle⟩ := step
    obtain ⟨u, hu, hqu⟩ := ih _ (n ▸ hq) q rfl
    exact ⟨u, hu, hle.trans hqu⟩

private lemma clique_value (G : SimpleGraph V) (p : StdSimplex ℝ V) (S : Finset V)
    (hc : G.IsClique S) (hs : p.weights.support ⊆ S) :
    G.simplexEdgeMass p = (1 - ∑ i ∈ S, p.weights i ^ 2) / 2 := by
  classical
  let x : V → ℝ := p.weights
  have outside {i : V} (hi : i ∉ S) : x i = 0 := Finsupp.notMem_support_iff.mp (fun h => hi (hs h))
  have mass : ∑ i ∈ S, x i = 1 := by
    rw [sum_subset (subset_univ S) (fun i _ hi => outside hi)]
    exact p.total_of_fintype
  have row (i : V) (hi : i ∈ S) : (G.adjMatrix ℝ *ᵥ x) i = 1 - x i := by
    rw [adjMatrix_mulVec_apply]
    have eq : ∑ j ∈ G.neighborFinset i, x j = ∑ j ∈ S.erase i, x j := by
      symm; apply sum_subset
      · intro j hj
        exact (G.mem_neighborFinset i j).mpr (hc hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      · intro j hj hjs
        apply outside
        intro hjS
        exact hjs (mem_erase.mpr ⟨(G.mem_neighborFinset i j |>.mp hj).ne.symm, hjS⟩)
    rw [eq]; linarith [sum_erase_add S x hi]
  change (∑ i, x i * (G.adjMatrix ℝ *ᵥ x) i) / 2 = _
  rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [outside hi, zero_mul])]
  have eq : ∑ i ∈ S, x i * (G.adjMatrix ℝ *ᵥ x) i = ∑ i ∈ S, (x i - x i ^ 2) := by
    apply sum_congr rfl; intro i hi; rw [row i hi]; ring
  rw [eq, sum_sub_distrib, mass]

private lemma clique_upper [Nonempty V] (G : SimpleGraph V) (p : StdSimplex ℝ V)
    (hc : G.IsClique p.weights.support) : G.simplexEdgeMass p ≤ (1 - (G.cliqueNum : ℝ)⁻¹) / 2 := by
  classical
  let S := p.weights.support
  have mass : ∑ i ∈ S, p.weights i = 1 := p.total
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => p.weights i)
  rw [mass, one_pow] at hcs
  have hs : (S.card : ℝ) ≤ G.cliqueNum := by exact_mod_cast hc.card_le_cliqueNum
  have hpos : 0 < (G.cliqueNum : ℝ) := by exact_mod_cast G.cliqueNum_ne_zero_of_finite.pos
  have hsum := sum_nonneg (s := S) fun i _ => sq_nonneg (p.weights i)
  have hle : (G.cliqueNum : ℝ)⁻¹ ≤ ∑ i ∈ S, p.weights i ^ 2 := by
    rw [← one_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_right hs hsum]
  rw [clique_value G p S hc (by rfl)]
  linarith

/-- **Uniform weights on a clique.** For a nonempty clique $S$ in a finite simple graph,
assign weight $1/|S|$ to each vertex in $S$ and zero elsewhere. Its edge mass is
$(1-1/|S|)/2$.

Source: T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
[proof of Theorem 1, equation (2), p. 533](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AC3CC45896B053B75C856F25829CA95C/S0008414X00039493a.pdf/maxima_for_graphs_and_a_new_proof_of_a_theorem_of_turan.pdf#page=1). -/
public theorem simplexEdgeMass_subBarycenter (G : SimpleGraph V) (S : Finset V) (hc : G.IsClique S)
    (hne : S.Nonempty) :
    G.simplexEdgeMass (StdSimplex.subBarycenter S hne) = (1 - (S.card : ℝ)⁻¹) / 2 := by
  classical
  let p : StdSimplex ℝ V := StdSimplex.subBarycenter S hne
  have hs : p.weights.support ⊆ S := fun i hi ↦ Classical.byContradiction fun h ↦
    Finsupp.mem_support_iff.mp hi (StdSimplex.subBarycenter_weights_apply_eq_zero S hne i h)
  rw [clique_value G p S hc hs]
  have hsum : ∑ i ∈ S, p.weights i ^ 2 = (S.card : ℝ)⁻¹ := by
    have hw (i) (hi : i ∈ S) : p.weights i = (S.card : ℝ)⁻¹ := by
      simp [p, StdSimplex.weights_subBarycenter, Finsupp.single_apply, hi]
    rw [sum_congr rfl (g := fun _ => (S.card : ℝ)⁻¹ ^ 2) (fun i hi => by rw [hw i hi])]
    simp [sq, (Nat.cast_ne_zero.mpr hne.card_pos.ne' : (S.card : ℝ) ≠ 0)]
  rw [hsum]

/-- **Motzkin–Straus clique formula.** In a nonempty finite simple graph with clique number $k$,
the maximum of $\sum_{uv\in E}x_ux_v$ over nonnegative vertex weights summing to one is
$\tfrac12(1-1/k)$, counting each unordered edge once.

Source: T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
[Theorem 1, pp. 533–534](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AC3CC45896B053B75C856F25829CA95C/S0008414X00039493a.pdf/maxima_for_graphs_and_a_new_proof_of_a_theorem_of_turan.pdf#page=1). -/
public theorem isGreatest_simplexEdgeMass [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (Set.range G.simplexEdgeMass) ((1 - (G.cliqueNum : ℝ)⁻¹) / 2) := by
  obtain ⟨S, hc, hs⟩ := G.exists_isNClique_cliqueNum
  have hne : S.Nonempty := card_pos.mp (hs ▸ G.cliqueNum_ne_zero_of_finite.pos)
  refine ⟨⟨StdSimplex.subBarycenter S hne, hs ▸ simplexEdgeMass_subBarycenter G S hc hne⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq, hle⟩ := clique_reduction G p
  exact hle.trans (clique_upper G q hq)

private lemma mass_complement (G : SimpleGraph V) (p : StdSimplex ℝ V) :
    G.simplexEdgeMass p + Gᶜ.simplexEdgeMass p = (1 - ∑ i, p.weights i ^ 2) / 2 := by
  classical
  have htop := clique_value (⊤ : SimpleGraph V) p univ (IsClique.top _) (subset_univ _)
  rw [← htop]
  simp only [simplexEdgeMass, ← add_div, ← dotProduct_add, ← add_mulVec]
  congr 3
  convert! IsCompl.adjMatrix_add_adjMatrix_eq_adjMatrix_completeGraph (G := G) ℝ isCompl_compl
    using 1 <;> ext i j <;> simp [adjMatrix_apply]

/-- **Motzkin–Straus independence formula.** For a nonempty finite simple graph with independence
number $a$, the minimum of $\tfrac12\sum_v x_v^2+\sum_{uv\in E}x_ux_v$ over its vertex
probability simplex is $1/(2a)$. Each unordered edge contributes once.

Source: T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
[corollary to Theorem 1, p. 534](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AC3CC45896B053B75C856F25829CA95C/S0008414X00039493a.pdf/maxima_for_graphs_and_a_new_proof_of_a_theorem_of_turan.pdf#page=2). -/
public theorem isLeast_half_sq_add_simplexEdgeMass [Nonempty V] (G : SimpleGraph V) :
    IsLeast (Set.range fun p : StdSimplex ℝ V => (∑ i, p.weights i ^ 2) / 2 + G.simplexEdgeMass p)
      (1 / (2 * (G.indepNum : ℝ))) := by
  obtain ⟨⟨q, hq⟩, hmax⟩ := Gᶜ.isGreatest_simplexEdgeMass
  rw [cliqueNum_compl] at hq hmax
  simp only [one_div, mul_inv_rev] at *
  refine ⟨⟨q, ?_⟩, ?_⟩
  · linarith [mass_complement G q]
  · rintro _ ⟨p, rfl⟩
    have h := hmax (Set.mem_range_self p)
    linarith [mass_complement G p]

end SimpleGraph
