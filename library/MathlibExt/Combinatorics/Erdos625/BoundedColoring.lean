/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace SimpleGraph

open Finset

variable {V : Type*} [Finite V] {G : SimpleGraph V}

-- Mark one vertex of every independent set of size t + 1. A vertex marked
-- by several sets needs only one fresh color.
private theorem exists_indepSet_transversal (G : SimpleGraph V) (t : ℕ) :
    ∃ H : Finset V, H.card ≤ Nat.card {s : Finset V // G.IsNIndepSet (t + 1) s} ∧
      ∀ s : Finset V, G.IsNIndepSet (t + 1) s → ∃ v ∈ s, v ∈ H := by
  classical
  let instV := Fintype.ofFinite V
  let I := {s : Finset V // G.IsNIndepSet (t + 1) s}
  have hne (s : I) : s.val.Nonempty := card_pos.mp (by rw [s.property.card_eq]; omega)
  let p (s : I) := (hne s).choose
  refine ⟨univ.image p, ?_, fun s hs => ?_⟩
  · simpa only [card_univ, Nat.card_eq_fintype_card, I] using (card_image_le (f := p) (s := univ))
  · exact ⟨p ⟨s, hs⟩, (hne ⟨s, hs⟩).choose_spec, mem_image_of_mem p (mem_univ (⟨s, hs⟩ : I))⟩

/-- **Splitting large independent color classes.** For a finite simple graph $G$ and a positive
integer $t$, let $\chi_t(G)$ be the least number of colors in a proper coloring of $G$ with at most
$t$ vertices of each color. If $N_{t+1}(G)$ counts the independent sets of $t+1$ vertices, then
$\chi_t(G)\le\chi(G)+N_{t+1}(G)$, where $\chi(G)$ is the ordinary chromatic number.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The finite splitting inequality is proved here.
The inequality follows by marking one vertex in each large independent set. -/
public theorem boundedChromaticNumber_le_add_indepSetCount (G : SimpleGraph V)
    {t : ℕ} (ht : 0 < t) :
    sInf {k : ℕ | ∃ C : G.Coloring (Fin k), ∀ i, (C.colorClass i).ncard ≤ t} ≤
      G.chromaticNumber.toNat + Nat.card {s : Finset V // G.IsNIndepSet (t + 1) s} := by
  classical
  let instV := Fintype.ofFinite V
  obtain ⟨H, hH, hit⟩ := exists_indepSet_transversal G t
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  let k := G.chromaticNumber.toNat
  let f (v : V) : Fin k ⊕ H := if h : v ∈ H then .inr ⟨v, h⟩ else .inl (C v)
  have hmark {v w : V} (hv : v ∈ H) (he : f v = f w) : v = w := by
    by_cases hw : w ∈ H
    · simpa [f, hv, hw] using he
    · simp [f, hv, hw] at he
  have proper {v w : V} (hadj : G.Adj v w) : f v ≠ f w := by
    intro he
    by_cases hv : v ∈ H
    · exact hadj.ne (hmark hv he)
    by_cases hw : w ∈ H
    · exact hadj.ne (hmark hw he.symm).symm
    exact C.valid hadj (by simpa [f, hv, hw] using he)
  let e : (Fin k ⊕ H) ≃ Fin (k + H.card) := Fintype.equivFinOfCardEq (by simp)
  let D : G.Coloring (Fin (k + H.card)) := Coloring.mk (fun v => e (f v))
    (fun hadj he => proper hadj (e.injective he))
  refine (Nat.sInf_le (show ∃ C' : G.Coloring (Fin (k + H.card)),
    ∀ i, (C'.colorClass i).ncard ≤ t from ⟨D, ?_⟩)).trans (Nat.add_le_add_left hH k)
  intro i
  by_contra! hlarge
  rw [Set.ncard_eq_toFinset_card'] at hlarge
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hlarge
  have hclass {v : V} (hv : v ∈ S) : D v = i := Set.mem_toFinset.mp (hS hv)
  have hind : G.IsIndepSet (S : Set V) := fun _ hv _ hw _ =>
    D.not_adj_of_mem_colorClass (hclass hv) (hclass hw)
  obtain ⟨v, hv, hvH⟩ := hit S ⟨hind, hcard⟩
  have hsub : S ⊆ {v} := fun w hw => mem_singleton.mpr
    (hmark hvH (e.injective ((hclass hv).trans (hclass hw).symm))).symm
  have hone : S.card ≤ 1 := (card_le_card hsub).trans_eq (card_singleton v)
  omega

end SimpleGraph
