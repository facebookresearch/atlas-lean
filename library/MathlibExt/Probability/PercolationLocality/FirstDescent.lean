/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceBall
public import MathlibExt.Probability.PercolationLocality.BallBounds

/-! # Reversing a first descent as a half-space crossing -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation

/-- **A reversed first descent stays in an upper half-space.** If an open cluster reaches
weight at most $e^{-t}$ with $t>0$, it contains a vertex $y$ of weight between
$e^{-t}/(d+1)$ and $e^{-t}$ from which the original root is reached using only vertices
of weight at least one relative to $y$. Here $d$ bounds the ambient degrees.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem first_descent_witness {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A)
    (hc : G.Connected) {d : ℕ} (hd : ∀ z, G.degree z ≤ d) (o : V) (ω : Sym2 V → Bool)
    {t : ℝ} (ht : 0 < t) : let D := modularRatio (markedAut G m)
    (∃ z ∈ gcluster G ω o, D o z ≤ Real.exp (-t)) → ∃ y,
      Real.exp (-t)/((d : ℝ)+1) ≤ D o y ∧ Real.exp t ≤ D y o ∧
        o ∈ gcluster (upperGraph G D y) ω y := by
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  have hf := finite_markedAut_suborbit G m hc
  have hself (x : V) : D x x = 1 := div_self (Nat.cast_ne_zero.mpr
    (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (hf x x)))
  have hpos (x y : V) : 0 < D x y := by
    have hC (u v : V) : 0 < ((suborbit Γ u v).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (hf u v)).mpr ⟨v, MulAction.mem_orbit_self _⟩)
    exact div_pos (hC y x) (hC x y)
  change (∃ z ∈ gcluster G ω o, D o z ≤ _) → _
  rintro ⟨z,⟨w⟩,hz⟩
  let S := {v : V | Real.exp (-t) < D o v}
  have ho : o ∈ S := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).trans_eq (hself o).symm
  obtain ⟨u,y,pre,e,_,hu,hy,hpre,_⟩ := split_first_exit w S ho (not_lt_of_ge hz)
  have hy₀ : D o y ≤ Real.exp (-t) := le_of_not_gt hy
  let path := pre.concat e
  have hs (v : V) (hv : v ∈ path.support) : 1 ≤ D y v := by
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hv
    rcases hv with hv | rfl
    · apply le_of_mul_le_mul_left (a := D o y) _ (hpos o y)
      rw [mul_one, modularRatio_mul Γ hf]
      exact hy₀.trans (hpre v hv).le
    · exact (hself _).ge
  have hw : (openSubgraph (upperGraph G D y) ω).Reachable o y := by
    refine ⟨path.transfer _ fun i hi => ?_⟩
    induction i using Sym2.ind with | _ a b =>
      have h : (openSubgraph G ω).Adj a b := path.edges_subset_edgeSet hi
      exact open_upper_adj.mpr ⟨h.2,hs a (path.fst_mem_support_of_mem_edges hi),
        hs b (path.snd_mem_support_of_mem_edges hi),h.1.1⟩
  have hstep : D y u ≤ (d : ℝ)+1 := by
    have h := modularRatio_walk_le G m hc hd (e.2.symm.toWalk) (r := 1) (by simp)
    simpa only [pow_one] using h
  refine ⟨y,(div_le_iff₀ (by positivity)).mpr ?_,?_,hw.symm⟩
  · exact (show Real.exp (-t) < D o u from hu).le.trans
      ((modularRatio_mul Γ hf o y u).symm.le.trans (mul_le_mul_of_nonneg_left hstep (hpos o y).le))
  · have hprod := (modularRatio_mul Γ hf o y o).trans (hself o)
    have hh := mul_le_mul_of_nonneg_right hy₀ (hpos y o).le
    rw [hprod, Real.exp_neg, inv_mul_eq_div] at hh
    exact (one_mul _).symm.trans_le ((le_div_iff₀ (Real.exp_pos t)).mp hh)

end MathlibExt.Probability.PercolationLocality
