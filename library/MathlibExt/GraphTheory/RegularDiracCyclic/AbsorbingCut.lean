/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.ThreadMatching
import MathlibExt.GraphTheory.RegularDiracCyclic.CycleSideBalance
import MathlibExt.Combinatorics.SimpleGraph.BondyChvatal
public import MathlibExt.GraphTheory.RegularDiracCyclic.CutMoves
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Hamilton cycles from a dense cut with an internal matching

Add the missing edges inside the smaller side and keep only the matching inside the larger
side. Degree-sum closure fills the cross edges. After transferring Hamiltonicity back, the
side-balance identity excludes every added internal edge.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [DecidableEq V]

private def patch (G : SimpleGraph V) (A : Finset V) (F : Finset (Finset V)) : SimpleGraph V where
  Adj x y := (x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ {x, y} ∈ F) ∨ (x ∉ A ∧ y ∉ A ∧ x ≠ y) ∨
    (G.Adj x y ∧ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))
  symm.symm x y h := by
    rcases h with ⟨hx, hy, hn, he⟩ | ⟨hx, hy, hn⟩ | ⟨h, hc⟩
    · exact Or.inl ⟨hy, hx, hn.symm, pair_comm x y ▸ he⟩
    · exact Or.inr (Or.inl ⟨hy, hx, hn.symm⟩)
    · exact Or.inr (Or.inr ⟨h.symm, by tauto⟩)
  loopless.irrefl x := by tauto

private theorem transfer_patch [Fintype V] (G : SimpleGraph V) (A : Finset V)
    {F : Finset (Finset V)} (hsize : A.card = Aᶜ.card + F.card)
    (he : ∀ E ∈ F, ∃ u v, G.Adj u v ∧ E = {u, v}) (hh : (patch G A F).IsHamiltonian) :
    G.IsHamiltonian := by
  intro hn
  obtain ⟨v, c, hc⟩ := hh hn
  have htouch := hc.every_step_meets_larger_side A F hsize (fun i hi hx hy ↦ by
    have hadj := c.adj_getVert_succ hi
    change (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _) at hadj
    tauto)
  have ok (e : Sym2 V) (hem : e ∈ c.edges) : e ∈ G.edgeSet := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hem
    rw [Walk.getElem_edges, G.mem_edgeSet]
    have hi' : i < c.length := by simpa using hi
    have hadj := c.adj_getVert_succ hi'
    rcases hadj with ⟨_, _, hn, hE⟩ | ⟨hx, hy, _⟩ | ⟨h, _⟩
    · obtain ⟨u, w, huw, huw'⟩ := he _ hE
      have eq : s(c.getVert i, c.getVert (i + 1)) = s(u, w) := by
        apply Sym2.ext
        simpa only [← Sym2.mem_toFinset, Sym2.toFinset_mk_eq] using
          (fun z ↦ show z ∈ ({c.getVert i, c.getVert (i + 1)} : Finset V) ↔
            z ∈ ({u, w} : Finset V) by rw [huw'])
      exact G.mem_edgeSet.mp (eq.symm ▸ G.mem_edgeSet.mpr huw)
    · exact ((htouch i hi').elim hx hy).elim
    · exact h
  exact ⟨v, c.transfer G ok, hc.transfer ok⟩


private theorem closure_complete_cross [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (F : Finset (Finset V)) (K Z : Finset V) (hK : K ⊆ A) (hZ : Z ⊆ Aᶜ)
    (hA : ∀ v ∈ K, A.card + 1 ≤ 2 * (G.neighborFinset v ∩ Aᶜ).card)
    (hB : ∀ v ∈ Z, A.card + 1 ≤ 2 * (G.neighborFinset v ∩ A).card)
    (hminA : ∀ v ∈ A, (A \ K).card + 1 ≤ (G.neighborFinset v ∩ Aᶜ).card)
    (hminB : ∀ v ∈ Aᶜ, (Aᶜ \ Z).card + F.card + 1 ≤ (G.neighborFinset v ∩ A).card)
    (hsize : A.card = Aᶜ.card + F.card) : ∀ x ∈ A, ∀ y ∈ Aᶜ,
      (patch G A F).bondyChvatalClosure.Adj x y := by
  classical
  let J := patch G A F
  let C := J.bondyChvatalClosure
  have hinc : J ≤ C := (bondyChvatalClosure_isLeast J).1.1
  have hstop : ∀ T, ¬BondyChvatalStep C T := (bondyChvatalClosure_isLeast J).1.2
  have htotal := card_add_card_compl A
  have hkcard := card_sdiff_add_card_eq_card hK
  have hzcard := card_sdiff_add_card_eq_card hZ
  have close {x y} (hx : x ∈ A) (hy : y ∈ Aᶜ)
      (h : Fintype.card V ≤ C.degree x + C.degree y) : C.Adj x y := by
    by_contra hnon
    exact hstop _ ⟨x, y, (fun e ↦ (mem_compl.mp hy) (e ▸ hx)), hnon,
      by rwa [C.ncard_neighborSet, C.ncard_neighborSet], rfl⟩
  have step {x y} (hx : x ∈ A) (hy : y ∈ Aᶜ) (he : G.Adj x y) : C.Adj x y :=
    hinc (show J.Adj x y from Or.inr (Or.inr ⟨he, Or.inl ⟨hx, mem_compl.mp hy⟩⟩))
  have clique {x y} (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ) (hne : x ≠ y) : C.Adj x y :=
    hinc (show J.Adj x y from Or.inr (Or.inl ⟨mem_compl.mp hx, mem_compl.mp hy, hne⟩))
  have count (x) (D : Finset V) (hn : ∀ y ∈ D, C.Adj x y) : D.card ≤ C.degree x := by
    rw [← C.card_neighborFinset_eq_degree]
    exact card_le_card fun y hy ↦ (C.mem_neighborFinset x y).mpr (hn y hy)
  have degA (x) (hx : x ∈ A) : (G.neighborFinset x ∩ Aᶜ).card ≤ C.degree x :=
    count x _ fun y hy ↦ step hx (mem_inter.mp hy).2
      ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
  have degreeB (y) (hy : y ∈ Aᶜ) (D : Finset V) (hD : D ⊆ A) (hb : ∀ x ∈ D, C.Adj x y) :
      Aᶜ.card + D.card ≤ C.degree y + 1 := by
    have hd : Disjoint (Aᶜ.erase y) D := disjoint_compl_left.mono (erase_subset ..) hD
    have hp := count y (Aᶜ.erase y ∪ D) (fun v hv ↦ (mem_union.mp hv).elim
      (fun h ↦ clique hy (mem_erase.mp h).2 (mem_erase.mp h).1.symm) (fun h ↦ (hb v h).symm))
    rw [card_union_of_disjoint hd] at hp
    have hs := card_erase_add_one hy
    omega
  have degB (y) (hy : y ∈ Aᶜ) := degreeB y hy (G.neighborFinset y ∩ A) inter_subset_right
    (fun x hx ↦ step (mem_inter.mp hx).2 hy
      ((G.mem_neighborFinset y x).mp (mem_inter.mp hx).1).symm)
  have both {x y} (hx : x ∈ K) (hy : y ∈ Z) : C.Adj x y := by
    apply close (hK hx) (hZ hy)
    have h₁ := hA x hx
    have h₂ := hB y hy
    have dx := degA x (hK hx)
    have dy := degB y (hZ hy)
    omega
  have allB {x y} (hx : x ∈ K) (hy : y ∈ Aᶜ) : C.Adj x y := by
    apply close (hK hx) hy
    have h₁ := count x Z (fun _ hz ↦ both hx hz)
    have h₂ := degB y hy
    have h₃ := hminB y hy
    omega
  intro x hx y hy
  apply close hx hy
  have dx := (hminA x hx).trans (degA x hx)
  have dy := degreeB y hy K hK (fun _ hw ↦ allB hw hy)
  omega


private theorem low_rows [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (p : ℕ) : (A.filter fun v ↦ 2 * (G.neighborFinset v ∩ B).card ≤ p).card * (2 * B.card - p) ≤
      2 * (A.card * B.card - (G.interedges A B).card) := by
  let d (v : V) := (G.neighborFinset v ∩ B).card
  let L := A.filter fun v ↦ 2 * d v ≤ p
  have hle (v) : d v ≤ B.card := card_le_card inter_subset_right
  have hsum : ∑ v ∈ A, (B.card - d v) = A.card * B.card - (G.interedges A B).card := by
    have hh : (∑ v ∈ A, (B.card - d v)) + (∑ v ∈ A, d v) = A.card * B.card := by
      rw [← sum_add_distrib]
      simp only [Nat.sub_add_cancel (hle _), sum_const, nsmul_eq_mul, Nat.cast_id]
    have he : (G.interedges A B).card = ∑ v ∈ A, d v := G.card_interedges_eq_sum_card_neighbors A B
    omega
  calc
    _ = ∑ _ ∈ L, (2 * B.card - p) := by simp [L, d]
    _ ≤ ∑ v ∈ L, 2 * (B.card - d v) := sum_le_sum fun v hv ↦ by
      have hd : 2 * d v ≤ p := (mem_filter.mp hv).2
      have hh := hle v
      omega
    _ ≤ ∑ v ∈ A, 2 * (B.card - d v) := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := by rw [← mul_sum, hsum]

/-- For a nearly complete cut whose larger side exceeds the smaller by the size of a matching
inside it, sufficiently large cross-degrees force a Hamilton cycle. The deficit counts ordered
edges from `A` to its complement only. -/
public theorem isHamiltonian_of_dense_cross_pairs [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (A : Finset V) (F : Finset (Finset V)) (hm : 3 ≤ Fintype.card V)
    (hsize : A.card = Aᶜ.card + F.card) (hgap : F.card < Aᶜ.card)
    (hd : (F : Set (Finset V)).PairwiseDisjoint id)
    (he : ∀ E ∈ F, E ⊆ A ∧ ∃ x y, G.Adj x y ∧ E = {x, y})
    {L : ℕ} (hmiss : 2 * (A.card * Aᶜ.card - (G.interedges A Aᶜ).card) ≤ L * (Aᶜ.card - F.card))
    (ha : ∀ x ∈ A, L + 1 ≤ (G.neighborFinset x ∩ Aᶜ).card)
    (hb : ∀ y ∈ Aᶜ, L + F.card + 1 ≤ (G.neighborFinset y ∩ A).card) : G.IsHamiltonian := by
  classical
  let K := A.filter fun v ↦ A.card + 1 ≤ 2 * (G.neighborFinset v ∩ Aᶜ).card
  let Z := Aᶜ.filter fun v ↦ A.card + 1 ≤ 2 * (G.neighborFinset v ∩ A).card
  have hK : A \ K = A.filter (fun v ↦ 2 * (G.neighborFinset v ∩ Aᶜ).card ≤ A.card) := by
    ext v
    by_cases hv : v ∈ A <;> simp [K, hv]
  have hZ : Aᶜ \ Z = Aᶜ.filter (fun v ↦ 2 * (G.neighborFinset v ∩ A).card ≤ A.card) := by
    ext v
    by_cases hv : v ∈ A <;> simp [Z, hv]
  have lowA : (A \ K).card ≤ L := by
    have h := G.low_rows A Aᶜ A.card
    rw [← hK, show 2 * Aᶜ.card - A.card = Aᶜ.card - F.card by omega] at h
    exact Nat.le_of_mul_le_mul_right (h.trans hmiss) (by omega)
  have lowB : (Aᶜ \ Z).card ≤ L := by
    have h := G.low_rows Aᶜ A A.card
    have hsym := G.symm
    have hc : (G.interedges Aᶜ A).card = (G.interedges A Aᶜ).card := Rel.card_interedges_comm ..
    rw [← hZ, show 2 * A.card - A.card = A.card by omega, hc, mul_comm Aᶜ.card] at h
    have hu := Nat.mul_le_mul_left L (show Aᶜ.card - F.card ≤ A.card by omega)
    exact Nat.le_of_mul_le_mul_right (h.trans (hmiss.trans hu)) (by omega)
  let J := patch G A F
  let C := J.bondyChvatalClosure
  have hinc : J ≤ C := (bondyChvatalClosure_isLeast J).1.1
  have cross := G.closure_complete_cross A F K Z (filter_subset ..) (filter_subset ..)
    (fun _ h ↦ (mem_filter.mp h).2) (fun _ h ↦ (mem_filter.mp h).2)
    (fun v hv ↦ (by omega : (A \ K).card + 1 ≤ L + 1).trans (ha v hv))
    (fun v hv ↦ (by omega : (Aᶜ \ Z).card + F.card + 1 ≤ L + F.card + 1).trans (hb v hv)) hsize
  have hC : C.IsHamiltonian := C.isHamiltonian_of_complete_cross_pairs A F hm hsize cross hd (by
    intro E hE
    obtain ⟨hEA, x, y, hxy, h⟩ := he E hE
    subst E
    exact ⟨hEA, x, y, hinc (show J.Adj x y from
      Or.inl ⟨hEA (by simp), hEA (by simp), hxy.ne, hE⟩), rfl⟩)
  apply G.transfer_patch A hsize (fun E hE ↦ (he _ hE).2)
  exact (isHamiltonian_iff_bondyChvatalClosure J hm).mpr hC

end SimpleGraph
