/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ThreeHit
public import MathlibExt.Probability.PercolationLocality.BallBounds
public import MathlibExt.Probability.PercolationLocality.LightLayerDecay

/-! # An unrestricted upper-height tail bound uniform over subcritical graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation Filter Topology
open scoped NNReal

/-- **Quantitative three-root height comparison.** Suppose degrees are at most $d$ and
balls grow at least as $g^k$. Choose two radii locating three roots with pair probabilities
below $\delta$. Write $R=k+l$, $C=(d+1)^R$ and $N=(d+1)^{2R}$. At subcritical density
$p\ge b>0$, the cube of the probability of hitting weight $Ca$, for $a>C$, is at most
$3\delta+N/(ab^N)$. The path can use vertices of any height.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem unrestricted_cube_le {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V)
    {d : ℕ} (hd : ∀ z, G.degree z ≤ d)
    {g : ℝ} (hg : 0 < g) (hv : ∀ r : ℕ, g^r ≤ (({z | G.dist o z ≤ r} : Set V).ncard : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hsub : (p : ℝ) < criticalProb G) {b δ : ℝ} (hb : 0 < b)
    (hbp : b ≤ p) (hδ : 0 < δ) (k l : ℕ) (hk : 1/g^k < δ) (hl : 1/g^l < δ*b^k)
    (a : ℝ) (hlarge : ((d : ℝ)+1)^(k+l) < a) : let N := (d+1)^(k+l+(k+l))
    let D := modularRatio (markedAut G m)
    ((bernoulliProductMeasure p hp).real (unrestrictedHit G D o (((d : ℝ)+1)^(k+l)*a)))^3 ≤
      3*δ + (N : ℝ)/a/b^N := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let R := k+l
  let B := closedWalkBall G o R
  let C := ((d : ℝ)+1)^R
  let N := (d+1)^(R+R)
  let S := {z | a ≤ D o z}
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let P := μ.real (unrestrictedHit G D o (C*a))
  have hT : G.IsVertexTransitive := fun u v => by obtain ⟨e,he,_⟩ := ht u v; exact ⟨e,he⟩
  have hbmem (z : V) : z ∈ B ↔ G.dist o z ≤ R := Set.ext_iff.mp (coe_closedWalkBall G hc o R) z
  have hC : 0 < C := by dsimp [C]; positivity
  have ha : 0 < a := hC.trans hlarge
  have hD (x y : V) : 0 < D x y := by
    have hpos (u v : V) : 0 < ((suborbit Γ u v).ncard : ℝ) := Nat.cast_pos.mpr
      ((Set.ncard_pos (finite_markedAut_suborbit G m hc u v)).mpr ⟨v, MulAction.mem_orbit_self _⟩)
    exact div_pos (hpos y x) (hpos x y)
  have hS (z : V) (hz : z ∈ S) : a ≤ D o z ∧ z ∉ B := by
    refine ⟨hz, fun hin => ?_⟩
    obtain ⟨w, hw⟩ := mem_closedWalkBall.mp hin
    have hl' : w.reverse.length ≤ R := w.length_reverse.trans_le hw
    exact hlarge.not_ge ((show a ≤ D o z from hz).trans
      (modularRatio_walk_le G m hc hd w.reverse hl'))
  have hroot (u : V) (hu : u ∈ B) : P ≤ μ.real (targetHit G S u) := by
    apply (modular_hit_root_eq G m ht o u (C*a) p hp).le.trans
    apply measureReal_mono (μ := μ) _ (measure_ne_top μ _)
    rintro ω ⟨z,hz,hreach⟩
    obtain ⟨w,hw⟩ := mem_closedWalkBall.mp hu
    refine ⟨z,?_,hreach⟩
    apply le_of_mul_le_mul_left (a := D u o) _ (hD u o)
    exact (mul_le_mul_of_nonneg_right (modularRatio_walk_le G m hc hd w hw) ha.le).trans
      (hz.trans_eq (modularRatio_mul Γ (finite_markedAut_suborbit G m hc) u o z).symm)
  obtain ⟨x,y,hx,hy,hox,hoy,hxy⟩ := exists_sparse_triple G hc hT o hg hv p hp hsub.le
    hb hbp hδ hk hl
  have hpo : 0 < p := hb.trans_le hbp
  have htest := three_hit_le G D o x y R a S hS ((hbmem x).mpr hx) ((hbmem y).mpr hy) p hpo hp
  have hprod := mul_le_mul (mul_le_mul (hroot o (mem_closedWalkBall.mpr ⟨.nil,Nat.zero_le _⟩))
    (hroot x ((hbmem x).mpr hx)) measureReal_nonneg measureReal_nonneg)
    (hroot y ((hbmem y).mpr hy)) measureReal_nonneg
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hf := ae_finite_of_summable G p hp o (summable_twoPoint_of_lt_criticalProb G hT o p hp hsub)
  have he := high_encounter_prob_le G m hc ht o R N (fun z => ball_card_le G hd z _) p hp ha hf
  have hpow : b^N ≤ (p : ℝ)^B.sym2.card :=
    (pow_le_pow_of_le_one hb.le (hbp.trans (show (p : ℝ) ≤ 1 from hp))
      (ball_pairs_le G hd o R)).trans
      (pow_le_pow_left₀ hb.le hbp _)
  have hloss := (div_le_div_of_nonneg_right he (pow_nonneg p.2 B.sym2.card)).trans
    (div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg N) ha.le) (pow_pos hb N) hpow)
  change P^3 ≤ 3*δ + (N : ℝ)/a/b^N
  rw [pow_succ, sq]
  exact (hprod.trans htest).trans (add_le_add (by linarith only [hox,hoy,hxy]) hloss)

end MathlibExt.Probability.PercolationLocality
