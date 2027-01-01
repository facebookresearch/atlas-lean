/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BondTransport
public import MathlibExt.Probability.PercolationLocality.HeavyClusters
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The unique highest point of a cluster cannot carry infinite modular mass -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped ENNReal NNReal

variable {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ)

/-- **Strict peak event.** Every other vertex connected to the root has weight strictly less than
$1$ relative to the root. For modular weights the root is the unique highest point.

Source: Local definition for the distinction between heavy and light clusters; see [T.
Hutchcroft, *Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive
graphs* (§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def strictPeak (o : V) : Set (Sym2 V → Bool) :=
  {ω | ∀ z ∈ gcluster G ω o, z ≠ o → D o z < 1}

/-- **Measurability of the peak.** On a countable graph, being a strict peak means missing each
other vertex of weight at least $1$, a countable intersection of measurable events.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem measurable_strictPeak [Countable V] (o : V) : MeasurableSet (strictPeak G D o) := by
  classical
  let S := {z : V | z ≠ o ∧ 1 ≤ D o z}
  have he : strictPeak G D o = ⋂ z : S, {ω | z.val ∈ gcluster G ω o}ᶜ := by
    ext ω
    constructor
    · intro h; exact Set.mem_iInter.mpr (fun z hr => (h z hr z.property.1).not_ge z.property.2)
    · intro h z hr hn
      exact lt_of_not_ge (fun hd => Set.mem_iInter.mp h (⟨z,hn,hd⟩ : S) hr)
  rw [he]; exact MeasurableSet.iInter fun z => (measurable_connected G o z.val).compl

variable {G} in
/-- **Peaks under relabelling.** Pullback of the bond field by a graph isomorphism preserving
weights from the root preserves the event that the root $o$ is a strict peak.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem strictPeak_iso {W : Type*} {H : SimpleGraph W} {e : G ≃g H} (D' : W → W → ℝ)
    {o : V} (he : ∀ z, D' (e o) (e z) = D o z) {ω : Sym2 W → Bool} :
    ω ∈ strictPeak H D' (e o) ↔ (fun i => ω (i.map e)) ∈ strictPeak G D o := by
  have hr (z : V) : e z ∈ gcluster H ω (e o) ↔ z ∈ gcluster G (fun i => ω (i.map e)) o :=
    SimpleGraph.Iso.reachable_iff (φ := openBondIso e ω)
  constructor
  · intro h z hz hn; exact he z ▸ h (e z) ((hr z).mpr hz) (e.injective.ne hn)
  · intro h u hu hn
    obtain ⟨z, rfl⟩ := e.surjective u
    rw [he]; exact h z ((hr z).mp hu) (fun heq => hn (congrArg e heq))

/-- **Heavy clusters have no strict peak.** For a countable connected locally finite graph with a
transitive mark-preserving group, almost surely no unique highest vertex has infinite modular
cluster mass. This holds at every density $p$, without assuming cluster finiteness.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem ae_not_heavy_peak {A : Type*} [Countable V] [G.LocallyFinite] (m : V → V → A)
    (hc : G.Connected) (ht : MarkTransitive G m) (p : ℝ≥0) (hp : p ≤ 1) :
    let W := modularRatio (markedAut G m)
    ∀ᵐ ω ∂bernoulliProductMeasure p hp, ∀ o : V, ω ∈ strictPeak G W o → ω ∉ heavyEvent G W o := by
  classical
  let Γ := markedAut G m
  let W := modularRatio Γ (V := V)
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let F (ω : Sym2 V → Bool) (x y : V) : ℝ≥0∞ :=
    if y ∈ gcluster G ω x ∧ ω ∈ strictPeak G W y then 1 else 0
  have hm (x y : V) : Measurable (fun ω => F ω x y) :=
    Measurable.ite ((measurable_connected G x y).inter (measurable_strictPeak G W y))
      measurable_const measurable_const
  have hi (g : Γ) (ω : Sym2 V → Bool) (x y : V) :
      F ω (g • x) (g • y) = F (fun i => ω (i.map (markedAutIso G m g))) x y := by
    let e := markedAutIso G m g
    have hr : e y ∈ gcluster G ω (e x) ↔ y ∈ gcluster G (fun i => ω (i.map e)) x :=
      SimpleGraph.Iso.reachable_iff (φ := openBondIso e ω)
    change (if e y ∈ gcluster G ω (e x) ∧ ω ∈ strictPeak G W (e y) then _ else _) = _
    rw [hr, strictPeak_iso (e := e) (o := y) W W (modularRatio_smul Γ g y)]
  have out (o : V) (ω : Sym2 V → Bool) : ∑' y, F ω o y ≤ 1 := by
    by_cases hex : ∃ y ∈ gcluster G ω o, ω ∈ strictPeak G W y
    · obtain ⟨y, hy, hpeak⟩ := hex
      rw [tsum_eq_single y]
      · exact (ite_eq_left (And.intro hy hpeak)).le
      · intro z hn
        apply ite_eq_right
        rintro ⟨hz, hpeak'⟩
        have h₁ := hpeak z (hy.symm.trans hz) hn
        have h₂ := hpeak' y (hz.symm.trans hy) hn.symm
        have hpos : 0 ≤ W z y := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hj := (mul_le_of_le_one_left hpos h₁.le).trans_lt h₂
        have hs : W y y = 1 := div_self (Nat.cast_ne_zero.mpr
          (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _)
            (finite_markedAut_suborbit G m hc y y)))
        exact hj.ne ((modularRatio_mul Γ (finite_markedAut_suborbit G m hc) y z y).trans hs)
    · have hv (y : V) : F ω o y = 0 := ite_eq_right fun ⟨hr,hp'⟩ => hex ⟨y,hr,hp'⟩
      simp [hv]
  dsimp only
  apply ae_all_iff.mpr
  intro o
  let incoming ω := ∑' x, F ω x o * ENNReal.ofReal (W o x)
  have hfin : (∫⁻ ω, incoming ω ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ ENNReal.one_lt_top
    calc _ = ∫⁻ ω, ∑' y, F ω o y ∂μ := (bond_mass_transport G m hc ht o p hp F hm hi).symm
         _ ≤ ∫⁻ _ : Sym2 V → Bool, (1 : ℝ≥0∞) ∂μ := lintegral_mono (out o)
         _ = 1 := by simp [μ]
  have hmeas : Measurable incoming := Measurable.tsum fun x => (hm x o).mul_const _
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω hpeak hheavy
  apply hω.ne
  apply Eq.trans _ hheavy
  apply tsum_congr
  intro x
  by_cases hx : x ∈ gcluster G ω o
  · have hfo : F ω x o = 1 := ite_eq_left (And.intro (show o ∈ gcluster G ω x from hx.symm)
        (show ω ∈ strictPeak G W o from hpeak))
    rw [hfo, one_mul, Set.indicator_of_mem hx]
  · have hn : o ∉ gcluster G ω x := fun hr => hx hr.symm
    simp [F, hn, hx]

end MathlibExt.Probability.PercolationLocality
