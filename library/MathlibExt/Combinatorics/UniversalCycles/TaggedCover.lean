/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SpreadRounding
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Keeping sheet labels on every edge in a fractional cover
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Sheet-labeled family.** Give every member of a finite edge family the same sheet
label $p$. Families on different sheets then have disjoint physical representatives in
the product alphabet, even if their projections to the edge alphabet agree.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: partite bookkeeping)][glockKuhnLoOsthus2023]. -/
@[expose] public def labeledFamily {I E : Type*} [DecidableEq I] [DecidableEq E] (p : I)
    (F : Finset E) := F.image (Prod.mk p)

/-- **Reading a labeled edge.** A pair $(q,e)$ belongs to a family $F$ labeled by $p$
exactly when $p=q$ and $e\in F$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: partite bookkeeping)][glockKuhnLoOsthus2023]. -/
public theorem mem_labeledFamily {I E : Type*} [DecidableEq I] [DecidableEq E] {p q : I}
    {e : E} {F : Finset E} : (q,e) ∈ labeledFamily p F ↔ p = q ∧ e ∈ F := by
  simp [labeledFamily, Finset.mem_image,and_comm]

private theorem sum_at {I : Type*} [Fintype I] (K : I → Type*) [∀ i, Fintype (K i)] (p : I)
    (v : ((i : I) × K i) → ℚ) (off : ∀ i ≠ p, ∀ j, v ⟨i, j⟩ = 0) :
    (∑ z, v z) = ∑ j, v ⟨p,j⟩ := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single p]
  · intro i _ ne; exact Finset.sum_eq_zero fun j _ ↦ off i ne j
  · simp

/-- **Simultaneous tagged fractional cover.** Given one exact fractional $k$-tile cover
on every sheet with nonnegative weights and joint loads bounded by $C\ge0$, tag every
tile by its own sheet. The disjoint union is an exact fractional cover with the same pair
bound. Distinct sheets have joint load zero; neither the load nor the spread constant is
multiplied by the number of sheets. The tile index is a dependent pair and its original
weight is unchanged.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; tagged direct sum)][glockKuhnLoOsthus2023]. -/
public theorem tagged_fractional_cover {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    {K : I → Type*} [∀ i, Fintype (K i)] (H : I → Finset E) (P : ∀ i, K i → Finset E)
    (w : ∀ i, K i → ℚ) (k : ℕ) (C : ℚ) (hc : 0 ≤ C)
    (legal : ∀ i j, (P i j).card = k ∧ 0 ≤ w i j ∧ P i j ⊆ H i)
    (loads : ∀ i, ∀ e ∈ H i, (∑ j, if e ∈ P i j then w i j else 0) = 1)
    (pair : ∀ i, ∀ e ∈ H i, ∀ f ∈ H i, e ≠ f → (∑ j, if e ∈ P i j ∧ f ∈ P i j then w i j
      else 0) ≤ C) : let G := Finset.univ.biUnion fun i ↦ labeledFamily i (H i)
    let tile := fun z : (i : I) × K i ↦ labeledFamily z.1 (P z.1 z.2)
    let v := fun z : (i : I) × K i ↦ w z.1 z.2
    (∀ z, (tile z).card = k ∧ 0 ≤ v z ∧ tile z ⊆ G) ∧
      (∀ x ∈ G, (∑ z, if x ∈ tile z then v z else 0) = 1) ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → (∑ z, if x ∈ tile z ∧ y ∈ tile z then v z else 0) ≤ C := by
  classical
  intro G tile v
  have extract (i : I) (e : E) (he : (i,e) ∈ G) : e ∈ H i := by
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp he
    obtain ⟨eq,member⟩ := mem_labeledFamily.mp hp; exact eq ▸ member
  refine ⟨fun z ↦ ⟨?_,(legal z.1 z.2).2.1,?_⟩,?_,?_⟩
  · change ((P z.1 z.2).image (Prod.mk z.1)).card = k
    rw [Finset.card_image_of_injective _ (fun x y eq ↦ congrArg Prod.snd eq)]; exact (legal ..).1
  · rintro ⟨i,e⟩ h; obtain ⟨eq,hit⟩ := mem_labeledFamily.mp h
    exact Finset.mem_biUnion.mpr ⟨z.1,Finset.mem_univ _,mem_labeledFamily.mpr
      ⟨eq,(legal z.1 z.2).2.2 hit⟩⟩
  · rintro ⟨i,e⟩ he; rw [sum_at K i _ (fun j ne a ↦ ite_eq_right (fun h ↦ ne
      (mem_labeledFamily.mp h).1))]; simpa only [tile,v,mem_labeledFamily,true_and] using
        loads i e (extract i e he)
  · rintro ⟨i,e⟩ he ⟨j,f⟩ hf ne
    rw [sum_at K i _ (fun l nli a ↦ ite_eq_right (fun h ↦ nli (mem_labeledFamily.mp h.1).1))]
    by_cases eq : i = j
    · subst j; have ef : e ≠ f := fun h ↦ ne (congrArg (Prod.mk i) h)
      simpa only [tile,v,mem_labeledFamily,true_and] using
        pair i e (extract i e he) f (extract i f hf) ef
    · rw [Finset.sum_eq_zero (fun a _ ↦ ite_eq_right (fun h ↦ eq (mem_labeledFamily.mp h.2).1))]
      exact hc

/-- **Untagging a packing from a single global decision.** Restrict a set of selected
indexed tiles to sheet $p$. Its union contains $e$ precisely when the global union contains
the labeled pair $(p,e)$. Global edge-disjointness implies local edge-disjointness. No
additional packing choices are made in the projections.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; tagged packing projection)][glockKuhnLoOsthus2023]. -/
public theorem project_labeled_packing {I E : Type*} [DecidableEq I] [DecidableEq E]
    {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (P : ∀ i, K i → Finset E) (S : Finset ((i : I) × K i))
    (sep : (↑S : Set ((i : I) × K i)).PairwiseDisjoint fun z ↦ labeledFamily z.1 (P z.1 z.2))
    (p : I) : let chosen := Finset.univ.filter fun j : K p ↦ Sigma.mk p j ∈ S
    (↑chosen : Set (K p)).PairwiseDisjoint (P p) ∧ ∀ e, e ∈ chosen.biUnion (P p) ↔
      (p,e) ∈ S.biUnion (fun z ↦ labeledFamily z.1 (P z.1 z.2)) := by
  classical
  intro chosen; constructor
  · intro a ha b hb ne; apply Finset.disjoint_left.mpr; intro e ea eb
    exact Finset.disjoint_left.mp (sep (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (fun eq ↦ ne (sigma_mk_injective (β := K) eq))) (mem_labeledFamily.mpr ⟨rfl,ea⟩)
        (mem_labeledFamily.mpr ⟨rfl,eb⟩)
  · intro e; constructor
    · intro he; obtain ⟨j,hj,ej⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨⟨p,j⟩,(Finset.mem_filter.mp hj).2,
        mem_labeledFamily.mpr ⟨rfl,ej⟩⟩
    · intro he; obtain ⟨⟨q,j⟩,hs,hit⟩ := Finset.mem_biUnion.mp he
      obtain ⟨rfl,hh⟩ := mem_labeledFamily.mp hit
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,hh⟩

end MathlibExt.Combinatorics.UniversalCycles
