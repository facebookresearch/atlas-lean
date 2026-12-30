/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HeavyPeak
public import MathlibExt.Probability.PercolationLocality.FirstDescent

/-! # Charging measurable peak events to their senders -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal ENNReal

/-- **Probability budget at a strict peak.** For an invariant measurable binary relation
sending only to a connected strict peak, each vertex sends at most one unit. If senders at
the root must satisfy $S$, and the root receives modular mass at least $c$ on $U$, then
$c\Pr(U)\le\Pr(S)$. The clusters need not be finite.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem peak_transport_bound {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V) (p : ℝ≥0) (hp : p ≤ 1)
    (B : V → V → Set (Sym2 V → Bool)) (hm : ∀ x y, MeasurableSet (B x y))
    (hi : ∀ (g : markedAut G m) ω x y, ω ∈ B (g • x) (g • y) ↔
      (fun i => ω (i.map (markedAutIso G m g))) ∈ B x y)
    (hB : ∀ ω x y, ω ∈ B x y → y ∈ gcluster G ω x ∧
      ω ∈ strictPeak G (modularRatio (markedAut G m)) y)
    (S U : Set (Sym2 V → Bool)) (hS : MeasurableSet S) (hU : MeasurableSet U) {c : ℝ} (hc₀ : 0 ≤ c)
    (hrow : ∀ ω y, ω ∈ B o y → ω ∈ S)
    (hcol : ∀ ω ∈ U, ENNReal.ofReal c ≤ ∑' x, (B x o).indicator (fun _ => (1 : ℝ≥0∞)) ω *
      ENNReal.ofReal (modularRatio (markedAut G m) o x)) :
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    c * μ.real U ≤ μ.real S := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let F (ω : Sym2 V → Bool) (x y : V) := (B x y).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hI := bond_mass_transport G m hc ht o p hp F
    (fun x y => measurable_const.indicator (hm x y)) (by
      intro g ω x y; simp only [F, Set.indicator_apply, hi g ω x y])
  have out (ω : Sym2 V → Bool) : ∑' y, F ω o y ≤ S.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases hex : ∃ y, ω ∈ B o y
    · obtain ⟨y,hy⟩ := hex
      rw [Set.indicator_of_mem (hrow ω y hy),tsum_eq_single y]
      · exact (Set.indicator_of_mem hy _).le
      · intro z hn; apply Set.indicator_of_notMem; intro hz
        obtain ⟨hoy,hpy⟩ := hB ω o y hy; obtain ⟨hoz,hpz⟩ := hB ω o z hz
        have hl := hpy z (hoy.symm.trans hoz) hn
        have hl' := hpz y (hoz.symm.trans hoy) hn.symm
        have hneq := (mul_le_of_le_one_left (show 0 ≤ D z y from
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hl.le).trans_lt hl'
        have hf := finite_markedAut_suborbit G m hc
        exact hneq.ne ((modularRatio_mul Γ hf y z y).trans
          (div_self (Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem
            (MulAction.mem_orbit_self _) (hf y y)))))
    · have hzero (y : V) : F ω o y = 0 := Set.indicator_of_notMem (fun h => hex ⟨y,h⟩) _
      simp only [hzero,tsum_zero,zero_le]
  have inc (ω : Sym2 V → Bool) : U.indicator (fun _ => ENNReal.ofReal c) ω ≤
      ∑' x, F ω x o * ENNReal.ofReal (D o x) := by
    by_cases hu : ω ∈ U
    · rw [Set.indicator_of_mem hu]; exact hcol ω hu
    · rw [Set.indicator_of_notMem hu]; exact zero_le
  have hh := (lintegral_mono (μ := μ) inc).trans (hI.symm.le.trans (lintegral_mono (μ := μ) out))
  rw [lintegral_indicator_const hU, lintegral_indicator_const hS, one_mul] at hh
  have h := ENNReal.toReal_mono (measure_ne_top μ _) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc₀] at h
  exact h

end MathlibExt.Probability.PercolationLocality
