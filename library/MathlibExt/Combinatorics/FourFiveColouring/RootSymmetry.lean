/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.RootInitialization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Orbit invariance of the rooted-square conditional means and input influences. -/

@[expose] public section

namespace FourFiveColouring

namespace RootInitialization

open Finset MarkedTriangleIncidence AlternatingSquare RelabelSquares MergedPalette
open OneRoundMarginal MeasureTheory unitInterval MathlibExt.Probability.Combinatorics.RandomSubset

private theorem map_card {X Y : Type*} (f : X ≃ Y) (S : Finset X) (R : Finset Y)
    (h : ∀ z, f z ∈ R ↔ z ∈ S) : S.card = R.card := by
  classical
  have eq : S.map f.toEmbedding = R := by
    ext y; obtain ⟨z,rfl⟩ := f.surjective y; simp [h]
  rw [← eq, card_map]

private theorem rows_map {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype (Label V C)]
    (p : Equiv.Perm V)
    (q : Equiv.Perm C) {e : Label V C} {S : Finset (Label V C)} :
    S.map (onLabels p q).toEmbedding ∈ rows (send p q e) ↔ S ∈ rows e := by
  classical
  let L := onLabels p q
  have back : (onLabels p.symm q.symm) = L.symm := rfl
  have sq : IsSquare (S.map L.toEmbedding) ↔ IsSquare S := by
    constructor
    · intro h
      have hh := square_map p.symm q.symm h
      simpa [back, map_map] using hh
    · exact square_map p q
  simp only [in_rows, card_map]
  change L e ∈ S.map L.toEmbedding ∧ _ ∧ _ ↔ _
  rw [sq, mem_map_equiv]
  simp

private theorem map_cells {V C : Type*} [DecidableEq C] (p : Equiv.Perm V)
    (q : Equiv.Perm C) {g : Label V C} {z : V × C} :
    (p.prodCongr q) z ∈ cells (send p q g) ↔ z ∈ cells g := by
  rcases z with ⟨v,i⟩; simp [cells, send]

private theorem reads_map {V C : Type*} [DecidableEq V] [DecidableEq C] (p : Equiv.Perm V)
    (q : Equiv.Perm C) {e : Label V C} {S : Finset (Label V C)} {z : V × C} :
    (p.prodCongr q) z ∈ reads (send p q e) (S.map (onLabels p q).toEmbedding) ↔ z ∈ reads e S := by
  simp only [reads, mem_sdiff, mem_biUnion, map_cells]
  apply and_congr_left; intro _
  constructor
  · rintro ⟨g, hg, hz⟩; obtain ⟨f,hf,rfl⟩ := mem_map.mp hg
    exact ⟨f,hf,(map_cells p q (g := f) (z := z)).mp hz⟩
  · rintro ⟨g,hg,hz⟩
    exact ⟨_,mem_map.mpr ⟨g,hg,rfl⟩,(map_cells p q (g := g) (z := z)).mpr hz⟩

/-- **Invariance of cell influence under relabelling.** The influence of $z$ at $e$ equals that of
the transported cell at the transported root, for all simultaneous vertex and colour permutations.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem influence_symm {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype (Label V C)]
    (p : Equiv.Perm V) (q : Equiv.Perm C) (e : Label V C) (z : V × C) :
    influence (send p q e) ((p.prodCongr q) z) = influence e z := by
  classical
  symm
  refine map_card (Equiv.finsetCongr (onLabels p q)) _ _ fun S => ?_
  simp only [mem_filter, Equiv.finsetCongr_apply, rows_map, reads_map]

/- Product relabelling on the retention table. -/
private def table {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C) : Equiv.Perm (V × C → Bool) :=
  (p.prodCongr q).arrowCongr (Equiv.refl _)

private theorem table_apply {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C)
    (ρ : V × C → Bool) (z : V × C) : table p q ρ ((p.prodCongr q) z) = ρ z := by
  rcases z with ⟨a,i⟩; simp [table]

private theorem kept_iff {V C : Type*} [DecidableEq V] [DecidableEq C]
    (p : Equiv.Perm V) (q : Equiv.Perm C) {g : Label V C} (ρ mask : V × C → Bool)
    (law : ∀ z, mask ((p.prodCongr q) z) = ρ z) : Kept mask (send p q g) ↔ Kept ρ g := by
  have miss := law (g.mark, g.secondary)
  change mask (p g.mark, q g.secondary) = _ at miss
  unfold Kept; dsimp only [send]; rw [miss]; apply and_congr_right; intro _
  constructor
  · intro h z hz; rw [← law]; exact h _ ((copies p q (g := g) (z := z)).mpr hz)
  · intro h z hz; obtain ⟨y,rfl⟩ := (p.prodCongr q).surjective z
    rw [law]; exact h y ((copies p q (g := g) (z := y)).mp hz)

private theorem clamp_map {V C : Type*} [DecidableEq V] [DecidableEq C] (p : Equiv.Perm V)
    (q : Equiv.Perm C) (e : Label V C) (ρ : V × C → Bool) (z : V × C) :
    clamp (send p q e) (table p q ρ) ((p.prodCongr q) z) = clamp e ρ z := by
  simp only [clamp, map_cells, table_apply]
  rcases z with ⟨v,i⟩; simp [send, Prod.mk.injEq]

private theorem probe_map {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype (Label V C)]
    (p : Equiv.Perm V) (q : Equiv.Perm C) (e : Label V C) (ρ : V × C → Bool) :
    (probed (send p q e) (table p q ρ)).card = (probed e ρ).card := by
  classical
  symm
  refine map_card (Equiv.finsetCongr (onLabels p q)) _ _ fun S => ?_
  simp only [probed, mem_filter, Equiv.finsetCongr_apply, rows_map, forall_mem_map,
    Equiv.toEmbedding_apply, show ∀ g, onLabels p q g = send p q g from fun _ => rfl]
  exact and_congr_right fun _ => forall_congr' fun g => forall_congr' fun _ =>
    kept_iff p q _ _ (clamp_map p q e ρ)

/-- **Mean of the clamped square probe.** For a finite vertex and colour set and retention
probability $r\in[0,1]$, take the expected size of the probe at $e$ under independent retention of
every vertex-colour copy with probability $r$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def mean {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)]
    [DecidableEq V] [DecidableEq C] (r : I) (e : Label V C) : ℝ :=
  ∫ ω, ((probed e ω).card : ℝ) ∂randomSubsetLaw (fun _ => r)

/-- **Common mean for all marked roots.** With the same finite vertex set, colour set and uniform
retention probability $r\in[0,1]$, any two roots have equal expected probe counts.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem mean_eq {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)]
    [DecidableEq V] [DecidableEq C] (r : I) (e f : Label V C) : mean r e = mean r f := by
  classical
  obtain ⟨p,q,rfl⟩ := transitive e f
  let μ := randomSubsetLaw (fun _ : V × C => r)
  have norm (g : Label V C) : mean r g = ∑ ω, atom r ω * (probed g ω).card := by
    exact integral_fintype (Integrable.of_finite ..)
  have atom_eq (ω : V × C → Bool) : atom r (table p q ω) = atom r ω := by
    unfold atom
    rw [randomSubsetLaw_real_singleton, randomSubsetLaw_real_singleton, ← (p.prodCongr q).prod_comp]
    apply prod_congr rfl; intro z _; rw [table_apply]
  rw [norm, norm, ← Equiv.sum_comp (table p q) (fun ω => atom r ω * (probed (send p q e) ω).card)]
  exact sum_congr rfl fun ω _ => by rw [atom_eq, probe_map]

end RootInitialization

end FourFiveColouring
