/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.IncidentMassBalance
public import MathlibExt.Probability.PercolationLocality.GhostEdgeComparison

/-! # Real-valued charges obtained from the incident-bond mass transport -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal ENNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Selected incident bonds.** Count the bonds in a given finite window $F$ whose bit passes
the specified Boolean test.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def selectedCount (T : Finset (Sym2 V)) (b : Bool → Bool) (ω : Sym2 V → Bool) : ℕ :=
  (T.filter fun e => b (ω e) = true).card

/-- **Edge charge.** Count the endpoint ghost weight only if the bond $e$ passes the color test.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def edgeCharge (h : ℝ) (b : Bool → Bool) (x y : V) (ω : Sym2 V → Bool) : ℝ :=
  if b (ω s(x, y)) then pairHit G h x y ω else 0

/-- **Root charge.** For the finite carrier $K$ of the root and its incident bonds $T$,
multiply twice the selected-bond count by the hit probability divided by $|K|$. The charge
is zero for an empty carrier.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def rootCharge (h : ℝ) (b : Bool → Bool) (o : V) (ω : Sym2 V → Bool) : ℝ :=
  let K := finiteCarrier G o ω
  let T := touching G K
  (2 * (selectedCount T b ω : ℝ)) * (hitFactor h T.card / K.card)

/-- **Range of an edge charge.** For nonnegative intensity the charge lies in $[0,2]$, since
there are at most two endpoint clusters.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem edgeCharge_range {h : ℝ} (hh : 0 ≤ h) (b : Bool → Bool) (x y : V) (ω : Sym2 V → Bool) :
    edgeCharge G h b x y ω ∈ Set.Icc (0 : ℝ) 2 := by
  classical
  obtain ⟨hx, hx'⟩ := hitFactor_unit hh (touching G (finiteCarrier G x ω)).card
  obtain ⟨hy, hy'⟩ := hitFactor_unit hh (touching G (finiteCarrier G y ω)).card
  unfold edgeCharge pairHit
  split <;> first | (split <;> constructor <;> linarith) | (constructor <;> norm_num)

/-- **Range of a root charge.** If every degree is at most $d$, then a nonnegative-intensity
root charge is at most $2d$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem rootCharge_range {h : ℝ} (hh : 0 ≤ h) (b : Bool → Bool) (o : V) (ω : Sym2 V → Bool)
    {d : ℕ} (hd : ∀ x, G.degree x ≤ d) : rootCharge G h b o ω ∈ Set.Icc (0 : ℝ) (2 * d) := by
  let K := finiteCarrier G o ω
  let T := touching G K
  have hs : selectedCount T b ω ≤ T.card := Finset.card_filter_le ..
  have hsc : (selectedCount T b ω : ℝ) ≤ (d : ℝ) * K.card := by
    exact_mod_cast hs.trans (touching_card_le G hd K)
  obtain ⟨h0, h1⟩ := hitFactor_unit hh T.card
  change (2 * (selectedCount T b ω : ℝ)) * (hitFactor h T.card / K.card) ∈ _
  refine ⟨mul_nonneg (by positivity) (div_nonneg h0 (Nat.cast_nonneg _)), ?_⟩
  by_cases hc : K.card = 0
  · simp [hc]
  · rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))]
    nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (selectedCount T b ω)) h1]

/-- **Measurability of colored edge charge.** This holds for any color test on a countable
locally finite graph $G$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_edgeCharge [Countable V] (h : ℝ) (b : Bool → Bool) (x y : V) :
    Measurable (edgeCharge G h b x y) :=
  Measurable.ite (((Measurable.of_discrete (f := b)).comp (measurable_pi_apply s(x, y)))
    (measurableSet_singleton true)) (measurable_pairHit G h x y) measurable_const

/-- **Measurability of colored root charge.** For each fixed finite carrier $K$ the selected edge
count is a finite sum of measurable one-bond indicators.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem measurable_rootCharge [Countable V] (h : ℝ) (b : Bool → Bool) (o : V) :
    Measurable (rootCharge G h b o) := by
  classical
  apply measurable_on_carrier G o (fun K ω => (2 * (selectedCount (touching G K) b ω : ℝ)) *
    (hitFactor h (touching G K).card / K.card))
  intro K
  apply Measurable.mul _ measurable_const
  apply Measurable.const_mul
  have hb (i : Sym2 V) : MeasurableSet {ω : Sym2 V → Bool | b (ω i) = true} :=
    ((Measurable.of_discrete (f := b)).comp (measurable_pi_apply i)) (measurableSet_singleton true)
  simp only [selectedCount, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  apply Finset.measurable_fun_sum
  exact fun i _ => Measurable.ite (hb i) measurable_const measurable_const

attribute [inherit_doc edgeCharge] edgeCharge.eq_1
attribute [inherit_doc selectedCount] selectedCount.eq_1

end MathlibExt.Probability.PercolationLocality
