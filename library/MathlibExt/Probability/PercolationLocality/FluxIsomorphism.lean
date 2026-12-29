/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FluxSusceptibility
public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive

/-! # Invariance of the finite-size susceptibility criterion under graph isomorphism -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation SimpleGraph
open scoped NNReal

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def symEquiv (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := by rintro ⟨x, y⟩; simp
  right_inv := by rintro ⟨x, y⟩; simp

/-- **Relabelling a finite vertex window.** A graph isomorphism identifies the probabilities of
connection inside a finite vertex set and inside its image, at the same bond density $p$.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem inside_windowProb_iso (e : G ≃g H) (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) (x y : V) :
    windowProb G p hp S.sym2 x y =
      windowProb H p hp (S.map e.toEquiv.toEmbedding).sym2 (e x) (e y) := by
  classical
  let T := S.map e.toEquiv.toEmbedding
  let E := symEquiv e.toEquiv
  let f := MeasurableEquiv.piCongrLeft (fun _ : Sym2 V => Bool) E.symm
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let ν := bernoulliProductMeasure (E := Sym2 W) p hp
  have hmap : ν.map f = μ := Measure.infinitePi_map_piCongrLeft
    (fun _ : Sym2 V => StatMech.bernoulliMeasure p hp) E.symm
  have hcoord (η : Sym2 W → Bool) (i : Sym2 V) : f η i = η (E i) := by
    change (Equiv.piCongrLeft (fun _ : Sym2 V => Bool) E.symm) η i = η (E i)
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : Sym2 V => Bool) E.symm η (E i)
  have hpre : f ⁻¹' windowConnection G S.sym2 x y = windowConnection H T.sym2 (e x) (e y) := by
    ext η
    let g : openSubgraph G (f η) ⊓ fromEdgeSet (S.sym2 : Set (Sym2 V)) ≃g
        openSubgraph H η ⊓ fromEdgeSet (T.sym2 : Set (Sym2 W)) := {
      toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        change s(e a, e b) ∈ (openSubgraph H η ⊓ fromEdgeSet (T.sym2 : Set (Sym2 W))).edgeSet ↔
          s(a,b) ∈ (openSubgraph G (f η) ⊓ fromEdgeSet (S.sym2 : Set (Sym2 V))).edgeSet
        simp only [mem_window_edges, Finset.mk_mem_sym2_iff]
        change H.Adj (e a) (e b) ∧ η s(e a, e b) = true ∧ (e a ∈ T ∧ e b ∈ T) ↔
          G.Adj a b ∧ f η s(a,b) = true ∧ (a ∈ S ∧ b ∈ S)
        have hT (z : V) : e z ∈ T ↔ z ∈ S := by
          change e.toEquiv z ∈ S.map e.toEquiv.toEmbedding ↔ z ∈ S
          rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
        rw [e.map_rel_iff, hT, hT, hcoord]
        rfl }
    exact (SimpleGraph.Iso.reachable_iff (φ := g) (u := x) (v := y)).symm
  change μ.real _ = ν.real _
  rw [Measure.real, ← hmap, f.map_apply, hpre]
  rfl

/-- **Flux is invariant under relabelling.** A graph isomorphism $f$ between locally finite
graphs preserves the finite-set flux at the corresponding root and the image of the set.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem boundaryFlux_iso [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (p : ℝ≥0)
    (hp : p ≤ 1) (o : V) (S : Finset V) :
    boundaryFlux G p hp o S = boundaryFlux H p hp (e o) (S.map e.toEquiv.toEmbedding) := by
  classical
  apply Finset.sum_equiv (e.toEquiv.prodCongr e.toEquiv)
  · intro z
    have hS (x : V) : e.toEquiv x ∈ S.map e.toEquiv.toEmbedding ↔ x ∈ S := by
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [mem_boundaryPairs, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hS]
    exact and_congr_right (fun _ => and_congr_left (fun _ => e.map_rel_iff.symm))
  · intro z _
    exact congrArg (· * (p : ℝ)) (inside_windowProb_iso e p hp S o z.1)

/-- **Subunit flux implies finite susceptibility.** On a countable locally finite
vertex-transitive graph, one finite set containing the root with flux strictly below $1$ suffices
for summability of the root's two-point function at that bond density.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem summable_twoPoint_of_flux_lt_one [Countable V] [G.LocallyFinite]
    (ht : G.IsVertexTransitive) (p : ℝ≥0) (hp : p ≤ 1) {o : V} (S : Finset V) (ho : o ∈ S)
    (hφ : boundaryFlux G p hp o S < 1) : Summable (twoPoint G p hp o) := by
  apply summable_twoPoint_of_uniform_flux G p hp (C := S.card) hφ _ o
  intro u
  obtain ⟨e, he⟩ := ht o u
  subst u
  exact ⟨S.map e.toEquiv.toEmbedding, Finset.mem_map_of_mem _ ho, (Finset.card_map _).le,
    (boundaryFlux_iso e p hp o S).ge⟩

end MathlibExt.Probability.PercolationLocality
