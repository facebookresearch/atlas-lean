/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.RelabelIncidentMass
public import MathlibExt.Probability.PercolationLocality.TiltedTransport

/-! # Tilted mass transport for a Bernoulli bond observable -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech
open scoped NNReal ENNReal

/-- **Tilted transport of random bond mass.** Under a transitive group of marked graph
automorphisms, the expected total sent by a vertex equals its expected incoming mass weighted by
the modular ratio $\Delta$. Infinite sums and infinite expectations are allowed.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem bond_mass_transport {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V) (p : ℝ≥0) (hp : p ≤ 1)
    (F : (Sym2 V → Bool) → V → V → ℝ≥0∞) (hm : ∀ x y, Measurable (fun ω => F ω x y))
    (hi : ∀ (g : markedAut G m) ω x y,
      F ω (g • x) (g • y) = F (fun i => ω (i.map (markedAutIso G m g))) x y) :
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    (∫⁻ ω, ∑' y, F ω o y ∂μ) =
      ∫⁻ ω, ∑' x, F ω x o * ENNReal.ofReal (modularRatio (markedAut G m) o x) ∂μ := by
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let Γ := markedAut G m
  let K x y := ∫⁻ ω, F ω x y ∂μ
  have he (g : Γ) (x y : V) : K (g • x) (g • y) = K x y := by
    let e := markedAutIso G m g
    let b : Sym2 V ≃ Sym2 V := {
      toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := by rintro ⟨u,v⟩; simp
      right_inv := by rintro ⟨u,v⟩; simp }
    exact (lintegral_congr (fun ω => hi g ω x y)).trans
      (bernoulli_relabel_lintegral b p hp _ (hm x y))
  let D x := ENNReal.ofReal (modularRatio Γ o x)
  have measurableTerm (x : V) : Measurable fun ω => F ω x o * D x := (hm x o).mul_const _
  dsimp only
  rw [lintegral_tsum (fun y => (hm o y).aemeasurable),
    lintegral_tsum (fun x => (measurableTerm x).aemeasurable)]
  apply (tilted_mass_transport Γ (exists_markedAut_smul G m ht)
    (finite_markedAut_suborbit G m hc) K he o).trans
  exact tsum_congr fun x =>
    (lintegral_mul_const' (D x) (fun ω => F ω x o) ENNReal.ofReal_ne_top).symm

end MathlibExt.Probability.PercolationLocality
