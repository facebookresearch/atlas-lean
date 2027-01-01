/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceBallLimit
public import MathlibExt.Probability.PercolationLocality.HalfSpaceExponent
public import MathlibExt.Probability.PercolationLocality.LocalModularCocycle

/-! # A finite upper half-space certificate for the upper bound on critical probabilities -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory Filter ProductBondPercolation
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal Topology

variable {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (m : V → V → A)

/-- **Finite witness below exponent one.** At positive density, an exponent strictly below one
on a nonunimodular transitive marked graph yields a height $t\ge1$ and a finite radius where
the probability of crossing that height inside the ball already exceeds $e^{-t}$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_ball_crossing_of_small_exponent (hc : G.Connected) (hm : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V)
    (p : {q : ℝ≥0 // 0 < q ∧ q ≤ 1})
    (hα : halfSpaceExponent G (modularRatio (markedAut G m)) o p < 1) :
    ∃ t ≥ (1 : ℝ), ∃ r : ℕ,
      Real.exp (-t) < ballHalfProb G (modularRatio (markedAut G m)) o p.val p.property.2 t r := by
  let D := modularRatio (markedAut G m) (V := V)
  obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt hα
  have ht₀ : 0 < t.val := zero_lt_one.trans_le t.property
  change -Real.log (halfSpaceProb G D o p.val p.property.2 t.val) / t.val < 1 at ht
  have hlog := (div_lt_iff₀ ht₀).mp ht
  have hpos := halfSpaceProb_pos G m hc hm hn o p.val p.property.1 p.property.2 t.val
  have hlarge : Real.exp (-t.val) < halfSpaceProb G D o p.val p.property.2 t.val := by
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact ⟨t.val, t.property, ((tendsto_ballHalfProb G D o t.val p.val p.property.2).eventually
    (lt_mem_nhds hlarge)).exists⟩

/-- **Transporting a supercritical witness.** In a sequence with locally matching modular
ratios of transitive mark-preserving groups, a limiting half-space exponent below one at $p$
forces the approximating critical probabilities to be eventually strictly below $p$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem eventually_pc_lt_of_small_exponent {U : ℕ → Type*} [∀ n, Countable (U n)]
    {Gs : ∀ n, SimpleGraph (U n)} [∀ n, (Gs n).LocallyFinite] {B : Type*}
    (ms : ∀ n, U n → U n → B) (hcs : ∀ n, (Gs n).Connected)
    (hts : ∀ n, MarkTransitive (Gs n) (ms n)) (hc : G.Connected) (hm : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V) (os : ∀ n, U n)
    (hmatch : ∀ r : ℕ, ∀ᶠ n in atTop, ∃ e : ball (Gs n) (os n) r ≃g ball G o r,
      (e ⟨os n, by simp⟩ : V) = o ∧ ∀ x y,
      modularRatio (markedAut (Gs n) (ms n)) x.val y.val =
        modularRatio (markedAut G m) (e x).val (e y).val)
    (p : {q : ℝ≥0 // 0 < q ∧ q ≤ 1})
    (hα : halfSpaceExponent G (modularRatio (markedAut G m)) o p < 1) :
    ∀ᶠ n in atTop, criticalProb (Gs n) < (p.val : ℝ) := by
  obtain ⟨t, ht, r, hlarge⟩ := exists_ball_crossing_of_small_exponent G m hc hm hn o p hα
  filter_upwards [hmatch r] with n he
  obtain ⟨e, he, hD⟩ := he
  let D := modularRatio (markedAut G m) (V := V)
  let Dn := modularRatio (markedAut (Gs n) (ms n)) (V := U n)
  let X : {z // (Gs n).dist (os n) z ≤ r} := ⟨os n, by simp⟩
  have hroot : e X = ⟨o, by simp⟩ := Subtype.ext he
  have hh := halfSpaceProb_iso e (fun a b => Dn a.val b.val) (fun a b => D a.val b.val) X
    (fun a => (hD X a).symm) p.val p.property.2 t
  rw [hroot] at hh
  have hsmall := hlarge.trans_eq hh.symm
  by_contra! hp
  exact hsmall.not_ge ((ballHalfProb_le (Gs n) Dn (os n) p.val p.property.2 t r).trans
    (halfSpaceProb_le_of_le_criticalProb (Gs n) (ms n) (hcs n) (hts n) (os n) p.val
      p.property.2 hp (zero_lt_one.trans_le ht)))

/-- **Sprinkling from criticality.** On a connected locally finite countable graph with a
nonunimodular transitive marked group, an upper bound of one on the exponent at a positive
density forces the exponent to be strictly below $1$ at every larger density below one.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceExponent_lt_one_of_sprinkling (hc : G.Connected) (hm : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V)
    {p q : {p : ℝ≥0 // 0 < p ∧ p ≤ 1}} (hpq : p.val < q.val) (hq : q.val < 1)
    (hα : halfSpaceExponent G (modularRatio (markedAut G m)) o p ≤ 1) :
    halfSpaceExponent G (modularRatio (markedAut G m)) o q < 1 := by
  have lq : Real.log (q.val : ℝ) < 0 := Real.log_neg q.property.1 hq
  have l1 : Real.log (p.val : ℝ) < Real.log (q.val : ℝ) := Real.log_lt_log p.property.1 hpq
  have lr := div_nonneg_of_nonpos lq.le (l1.trans lq).le
  exact (halfSpaceExponent_sprinkling G m hc hm hn o hpq hq).trans_lt
    ((mul_le_of_le_one_right lr hα).trans_lt ((div_lt_one_of_neg (l1.trans lq)).mpr l1))

end MathlibExt.Probability.PercolationLocality
