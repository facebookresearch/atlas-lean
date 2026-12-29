/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceConcat
public import MathlibExt.Probability.PercolationLocality.TiltedSusceptibility
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # A uniform exponential crossing bound up to and including critical density -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory Filter StatMech Topology ProductBondPercolation
open scoped NNReal

variable {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A)

private theorem subcritical_halfSpace_le (hc : G.Connected) (hm : MarkTransitive G m) (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) (hlt : (p : ℝ) < criticalProb G) {t : ℝ} (ht : 0 < t) :
    halfSpaceProb G (modularRatio (markedAut G m)) o p hp t ≤ Real.exp (-t) := by
  let D := modularRatio (markedAut G m) (V := V)
  let f := halfSpaceProb G D o p hp
  have htrans : G.IsVertexTransitive := fun x y => by
    obtain ⟨e, he, _⟩ := hm x y
    exact ⟨e, he⟩
  have hs := summable_twoPoint_of_lt_criticalProb G htrans o p hp hlt
  have iter (n : ℕ) : f t ^ (n+1) ≤ f ((n+1 : ℕ) * t) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm _ t]
      exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans
        (halfSpaceProb_mul_le G m hc hm o p hp ht _)
  change f t ≤ _
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos t)]
  by_contra! hg
  let χ := ∑' y, twoPoint G p hp o y
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max χ 1) hg
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  apply hn.not_ge
  apply le_trans _ (le_max_left χ 1)
  calc (f t * Real.exp t) ^ (k+1) = Real.exp ((k+1 : ℕ) * t) * f t ^ (k+1) := by
         rw [mul_pow, Real.exp_nat_mul, mul_comm]
       _ ≤ _ := (mul_le_mul_of_nonneg_left (iter k) (Real.exp_pos _).le).trans
         (exp_mul_halfSpaceProb_le_susceptibility G m hc hm p hp o _ hs)

/-- **The critical half-space crossing bound.** In a connected locally finite countable graph
whose mark-preserving group is transitive, the probability of reaching modular weight at least
$e^t$ in the upper half-space is at most $e^{-t}$ for $t>0$ and every $0\le p\le p_c$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceProb_le_of_le_criticalProb (hc : G.Connected) (hm : MarkTransitive G m) (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) (hle : (p : ℝ) ≤ criticalProb G) {t : ℝ} (ht : 0 < t) :
    halfSpaceProb G (modularRatio (markedAut G m)) o p hp t ≤ Real.exp (-t) := by
  classical
  obtain hlt | heq := hle.lt_or_eq
  · exact subcritical_halfSpace_le G m hc hm o p hp hlt ht
  let D := modularRatio (markedAut G m) (V := V)
  have htrans : G.IsVertexTransitive := fun x y => by
    obtain ⟨e, he, _⟩ := hm x y
    exact ⟨e, he⟩
  have hpos : 0 < (p : ℝ) := heq.symm ▸ (fluxThreshold_eq_criticalProb G htrans o) ▸
    fluxThreshold_pos G o
  apply le_of_tendsto (tendsto_halfSpaceWindow G D o p hp t) (Eventually.of_forall ?_)
  intro F
  let E := halfSpaceWindow G D o t F
  have dep := ih_indicator_dependsOn_of_event (halfSpaceWindow_properties G D o t F).2
  rw [realProb_cylinder_eq_prob p hp E F dep]
  have hcont := (differentiable_realProb_cylinder E F).continuous.continuousAt (x := (p : ℝ))
  apply le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (p : ℝ) ≤ 𝓝 _))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos)] with q hq h0
  have hqp : q < p := hq
  let z : ℝ≥0 := ⟨q, le_of_lt h0⟩
  have hz : z ≤ 1 := hqp.le.trans (show (p : ℝ) ≤ 1 from hp)
  change prob (z : ℝ) (F.restrict '' E) ≤ _
  rw [← realProb_cylinder_eq_prob z hz E F dep]
  apply le_trans _ (subcritical_halfSpace_le G m hc hm o z hz (hqp.trans_eq heq) ht)
  apply measureReal_mono (μ := bernoulliProductMeasure (E := Sym2 V) z hz) _ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨y, hy, hw⟩ := Set.mem_iUnion₂.mp hω
  exact ⟨y, hy, hw.mono inf_le_left⟩

end MathlibExt.Probability.PercolationLocality
