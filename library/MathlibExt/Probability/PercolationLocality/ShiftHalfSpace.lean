/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceEntrance
public import MathlibExt.Probability.PercolationLocality.BondRelabel
public import MathlibExt.Probability.PercolationLocality.MarkedAutomorphisms

/-! # Shifting and nesting half-spaces for modular weights -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech MeasureTheory
open scoped NNReal

variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Half-space edges.** An edge remains in the upper half-space graph precisely when it is an
original edge and both endpoint weights from the root $o$ are at least one.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem upper_adj {D : V → V → ℝ} {o x y : V} :
    (upperGraph G D o).Adj x y ↔ G.Adj x y ∧ 1 ≤ D o x ∧ 1 ≤ D o y := by
  simp only [upperGraph, inf_adj, fromEdgeSet_adj, Set.mk_mem_sym2_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h, ⟨hx, hy⟩, _⟩ => ⟨h, hx, hy⟩, fun ⟨h, hx, hy⟩ => ⟨h, ⟨hx, hy⟩, h.ne⟩⟩

/-- **Isomorphism invariance of half-space crossings.** A graph isomorphism $f$ preserving the
weights of vertices from corresponding roots preserves their half-space hitting probabilities.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceProb_iso (e : G ≃g H) (D : V → V → ℝ) (D' : W → W → ℝ) (o : V)
    (hD : ∀ x, D' (e o) (e x) = D o x) (p : ℝ≥0) (hp : p ≤ 1) (t : ℝ) :
    halfSpaceProb G D o p hp t = halfSpaceProb H D' (e o) p hp t := by
  let E : Sym2 V ≃ Sym2 W := {
    toFun := Sym2.map e
    invFun := Sym2.map e.symm
    left_inv := by rintro ⟨a,b⟩; simp
    right_inv := by rintro ⟨a,b⟩; simp }
  let f : upperGraph G D o ≃g upperGraph H D' (e o) := {
    toEquiv := e.toEquiv
    map_rel_iff' := by
      intro x y
      change (upperGraph H D' (e o)).Adj (e x) (e y) ↔ _
      rw [upper_adj, upper_adj, hD, hD, e.map_rel_iff] }
  unfold halfSpaceProb
  rw [bernoulli_relabel_real E]
  congr 1
  ext ω
  constructor
  · rintro ⟨z, hz, hw⟩
    exact ⟨e z, (hD z).symm ▸ hz, hw.map (openBondIso f ω).toHom⟩
  · rintro ⟨z, hz, hw⟩
    obtain ⟨a, rfl⟩ := e.surjective z
    exact ⟨a, (hD a) ▸ hz, (SimpleGraph.Iso.reachable_iff (φ := openBondIso f ω)).mp hw⟩

/-- **Upper half-spaces nest.** For modular ratios with finite suborbits, if the weight of
$y$ from $o$ is at least one, every upper edge based at $y$ is an upper edge based at $o$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem upperGraph_le_of_height (G : SimpleGraph V) {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hf : ∀ a b : V, (suborbit Γ a b).Finite) {o y : V} (hy : 1 ≤ modularRatio Γ o y) :
    upperGraph G (modularRatio Γ) y ≤ upperGraph G (modularRatio Γ) o := by
  intro a b h
  obtain ⟨hG, ha, hb⟩ := upper_adj.mp h
  apply upper_adj.mpr
  exact ⟨hG, (one_le_mul_of_one_le_of_one_le hy ha).trans_eq (modularRatio_mul Γ hf o y a),
    (one_le_mul_of_one_le_of_one_le hy hb).trans_eq (modularRatio_mul Γ hf o y b)⟩

end MathlibExt.Probability.PercolationLocality
