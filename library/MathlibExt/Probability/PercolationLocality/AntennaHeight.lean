/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HeavyPeak
public import MathlibExt.Probability.PercolationLocality.HalfSpacePositive

/-! # Reaching a strict height maximum along a finite walk -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory ProductBondPercolation SimpleGraph
open scoped ENNReal

/-- **A high antenna with a strict tip.** For a nonunimodular transitive marked graph and
any bound $a$, one can choose a finite walk from the root whose terminal weight exceeds $a$
and strictly exceeds the weight of every other vertex on the walk.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem exists_high_tip {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A)
    (hc : G.Connected) (ht : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1)
    (o : V) (a : ℝ) : let D := modularRatio (markedAut G m)
    ∃ (u : V) (w : G.Walk o u), a < D o u ∧ ∀ z ∈ w.support, z ≠ u → D o z < D o u := by
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  obtain ⟨v, hv, hr⟩ := exists_upward_neighbor G m hc ht hn o
  let r := D o v
  have h : 1 < r := hr
  have hf := finite_markedAut_suborbit G m hc
  have walk (n : ℕ) : ∃ (u : V) (w : G.Walk o u), D o u = r^n ∧
      ∀ z ∈ w.support, z ≠ u → D o z < D o u := by
    induction n with
    | zero =>
      refine ⟨o, .nil, ?_, fun z hz hn' => (hn' (List.mem_singleton.mp hz)).elim⟩
      exact (div_self (Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem
        (MulAction.mem_orbit_self _) (hf o o)))).trans (pow_zero r).symm
    | succ n ih =>
      obtain ⟨u,w,hp,hw⟩ := ih
      obtain ⟨g,hg⟩ := exists_markedAut_smul G m ht o u
      have hadj : G.Adj u (g • v) := hg ▸ (markedAutIso G m g).map_rel_iff.mpr hv
      have hstep : D u (g • v) = r := hg ▸ modularRatio_smul Γ g o v
      have hnew : D o (g • v) = r^(n+1) := (modularRatio_mul Γ hf o u _).symm.trans
        ((congrArg₂ (· * ·) hp hstep).trans (pow_succ _ _).symm)
      have hinc : D o u < D o (g • v) := by
        rw [hp, hnew, pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans h) _) h
      refine ⟨_, w.concat hadj, hnew, ?_⟩
      intro z hz hn'
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | he
      · rcases eq_or_ne z u with rfl | hne
        · exact hinc
        · exact (hw _ hz hne).trans hinc
      · exact (hn' he).elim
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt a h
  obtain ⟨u,w,hu,hw⟩ := walk n
  exact ⟨u,w,hn'.trans_eq hu.symm,hw⟩

end MathlibExt.Probability.PercolationLocality
