/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.PrescribedFlow
public import MathlibExt.GraphTheory.HamiltonCyclePacking.RandomSpread

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Piece
import Mathlib.Tactic

/-!
# Removing a graph with prescribed degrees in the presence of exceptional vertices
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/- Removing a graph with prescribed degrees off a set. The vertices of `X` have no arcs and no
demand. -/
private theorem exists_prescribed_removal_off {n : ℕ} {B : Fin n → Fin n → Prop} {f : Fin n → ℕ}
    {X : Finset (Fin n)} (hBX : ∀ x y, B x y → x ∉ X ∧ y ∉ X) (hf0 : ∀ x ∈ X, f x = 0)
    (hf : Even (∑ v, f v)) {β β' τ d δ E : ℝ} {κ : ℕ} (h1 : UpperPairs B β τ)
    (h2 : ∀ A C : Finset (Fin n), Disjoint A X → Disjoint C X → κ ≤ #A → κ ≤ #C →
      β' * #A * #C ≤ (pairCount B A C : ℝ)) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hτ : 0 ≤ τ)
    (hout : ∀ x ∉ X, d ≤ #{y | B x y}) (hin : ∀ y ∉ X, d ≤ #{x | B x y}) (hδ : 0 < δ)
    (hf1 : ∀ x ∉ X, 2 * δ + 1 ≤ f x) (hf2 : ∀ x, (f x : ℝ) + 1 ≤ 2 * E)
    (n1 : E ≤ β' * κ) (n2 : (E / δ + 1) * (β * κ + τ) + E + τ ≤ d) :
    ∃ S : Fin n → Finset (Fin n), (∀ x, ∀ y ∈ S x, B x y) ∧
      ∀ v, #(S v) + #{x | v ∈ S x} = f v := by
  rcases (Xᶜ).eq_empty_or_nonempty with hX | hX
  · obtain rfl := (compl_eq_empty_iff X).mp hX
    exact ⟨fun _ => ∅, by simp, fun v => by simp [hf0 v (mem_univ _)]⟩
  -- Relabel the vertices outside `X`. No demand or incident arc is lost.
  let e := ((Xᶜ).orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = Xᶜ := map_orderEmbOfFin_univ _ _
  have hoff (i) : e i ∉ X := mem_compl.mp (orderEmbOfFin_mem _ _ i)
  have hcases (x : Fin n) : x ∈ X ∨ ∃ i, e i = x := by
    have hx : x ∈ X ∪ univ.map e := by rw [he, union_compl]; exact mem_univ _
    simpa only [mem_union, mem_map, mem_univ, true_and] using hx
  have hcard (p : Fin n → Prop) [inst : DecidablePred p] (hp : ∀ x, p x → x ∉ X) :
      #{x | p x} = #{i | p (e i)} := by
    have h : univ.filter p = (univ.map e).filter p := by
      rw [he]
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_compl]
      exact ⟨fun hx => ⟨hp x hx, hx⟩, And.right⟩
    rw [h, filter_map, card_map]
    rfl
  have heven : Even (∑ i, f (e i)) := by
    rw [← sum_map, he, sum_subset (subset_univ _) (fun x _ hx => hf0 x (notMem_compl.mp hx))]
    exact hf
  let R := fun i j => B (e i) (e j)
  have hpairs (A C : Finset (Fin #(Xᶜ))) :
      pairCount B (A.map e) (C.map e) = pairCount R A C := by
    unfold pairCount
    rw [← prodMap_map_product, filter_map, card_map]
    rfl
  have hd (A : Finset (Fin #(Xᶜ))) : Disjoint (A.map e) X := by
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact hoff i
  have hup : UpperPairs R β τ := fun A C => by
    simpa only [hpairs, card_map] using h1 (A.map e) (C.map e)
  have hlo : LowerPairs R β' κ := fun A C => by
    simpa only [hpairs, card_map] using h2 _ _ (hd A) (hd C)
  obtain ⟨S, hS, hdeg⟩ := exists_prescribed_removal (x₀ := ⟨0, card_pos.mpr hX⟩) heven hup hlo
    hβ hβ' hτ (d := d) (fun i => by
      rw [← hcard (B (e i)) (fun y h => (hBX _ _ h).2)]
      exact hout _ (hoff i)) (fun j => by
      rw [← hcard (fun x => B x (e j)) (fun x h => (hBX _ _ h).1)]
      exact hin _ (hoff j)) hδ (fun i _ => hf1 _ (hoff i)) (fun i => hf2 (e i)) n1 n2
  -- Extend the selected rows by the empty set on `X`.
  let T := Function.extend e (fun i => (S i).map e) (fun _ => ∅)
  have hT (i) : T (e i) = (S i).map e := e.injective.extend_apply _ _ _
  have hTX (x) (hx : x ∈ X) : T x = ∅ :=
    Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact hoff i hx)
  have hB (x y) (hy : y ∈ T x) : B x y := by
    rcases hcases x with hx | ⟨i, rfl⟩
    · simp [hTX x hx] at hy
    rw [hT] at hy
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hS i j hj
  refine ⟨T, hB, fun v => ?_⟩
  rcases hcases v with hv | ⟨i, rfl⟩
  · rw [hTX v hv, hf0 v hv, card_empty, zero_add, card_eq_zero, filter_eq_empty_iff]
    exact fun x _ hx => (hBX x v (hB x v hx)).2 hv
  rw [hcard (fun x => e i ∈ T x) (fun x h => (hBX _ _ (hB _ _ h)).1)]
  simpa only [hT, card_map, mem_map'] using hdeg i

open Classical in
/-- A graph in which degrees can be corrected: it splits into two evenly distributed halves. -/
structure IsCorrector (n : ℕ) (D : Finset (Sym2 (Fin n))) (q β τ : ℝ) (κ : ℕ) : Prop where
  up : UpperPairs (fun x y => s(x, y) ∈ D) β τ
  halves : ∃ S₁ ⊆ D, Even₂ n q κ S₁ ∧ Even₂ n q κ (D \ S₁)

open Classical in
/-- Under the stated separation, size and demand bounds, a corrector contains a subset having
degree `f v` at every vertex, including those in `X`. -/
theorem IsCorrector.exists_removal {n : ℕ} {D : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {q E δ τ β : ℝ} {κ : ℕ} (hC : IsCorrector n D q β τ κ)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ D) (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ D} ≤ 1)
    (hq : 0 < q) (hκ : 4 ≤ κ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hE0 : 1 / 2 ≤ E)
    {f : Fin n → ℕ} (hf : Even (∑ v, f v)) (hδ : 0 < δ) (hf1 : ∀ x ∉ X, 2 * δ + 2 ≤ f x)
    (hf2 : ∀ x ∉ X, (f x : ℝ) + 1 ≤ 2 * E) (hfX : ∀ x ∈ X, f x ≤ #{u | s(x, u) ∈ D})
    (n1 : E ≤ 3 / 16 * q * κ) (n2 : (E / δ + 1) * (β * κ + τ) + E + τ + 1 ≤ q * ((n : ℝ) - 1) / 4) :
    ∃ Rm ⊆ D, ∀ v, #{u | s(v, u) ∈ Rm} = f v := by
  obtain ⟨hup, S₁, hS₁, e1, e2⟩ := hC
  -- the pairs at `X`
  have hch : ∀ x ∈ X, ∃ N ⊆ ({u | s(x, u) ∈ D} : Finset (Fin n)), #N = f x := fun x hx =>
    exists_subset_card_eq (hfX x hx)
  choose! N hN1 hN2 using hch
  have hND : ∀ x ∈ X, ∀ u ∈ N x, s(x, u) ∈ D := fun x hx u hu => (mem_filter.mp (hN1 x hx hu)).2
  have hNX : ∀ x ∈ X, ∀ u ∈ N x, u ∉ X := fun x hx u hu h => hXX x hx u h (hND x hx u hu)
  let hit : Fin n → ℕ := fun v => #{x ∈ X | v ∈ N x}
  have hhit : ∀ v, hit v ≤ 1 := fun v => (card_le_card fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1, hND x (mem_filter.mp hx).1 v (mem_filter.mp hx).2⟩).trans (hX1 v)
  have hhit0 : ∀ v ∈ X, hit v = 0 := fun v hv => by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x hx h => hNX x hx v h hv
  -- the remaining demands
  let g : Fin n → ℕ := fun v => if v ∈ X then 0 else f v - hit v
  have hg0 : ∀ v ∈ X, g v = 0 := fun v hv => ite_eq_left hv
  have hg1 : ∀ v ∉ X, g v + hit v = f v := by
    intro v hv
    simp only [g]
    rw [ite_eq_right hv]
    have h1 := hf1 v hv
    have h2 : (1 : ℝ) ≤ f v := by linarith
    have h3 : 1 ≤ f v := by exact_mod_cast h2
    have := hhit v
    omega
  have hgeven : Even (∑ v, g v) := by
    have h1 : ∑ v, hit v = ∑ x ∈ X, f x := by
      calc ∑ v, hit v = ∑ v, ∑ x ∈ X, if v ∈ N x then 1 else 0 := by
            refine sum_congr rfl fun v _ => ?_
            simp only [hit]; rw [card_filter]
        _ = ∑ x ∈ X, ∑ v, if v ∈ N x then 1 else 0 := sum_comm
        _ = ∑ x ∈ X, f x := by
            refine sum_congr rfl fun x hx => ?_
            rw [← card_filter, ← hN2 x hx]
            congr 1; ext v; simp
    have h2 : ∑ v, f v = ∑ v, g v + 2 * ∑ x ∈ X, f x := by
      have h3 : ∑ v, f v = ∑ v, (g v + hit v) + ∑ v, if v ∈ X then f v else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ X
        · rw [ite_eq_left hv, hg0 v hv, hhit0 v hv]; simp
        · rw [ite_eq_right hv, hg1 v hv, add_zero]
      rw [h3, sum_add_distrib, h1, sum_ite_mem, univ_inter]
      ring
    rw [h2] at hf
    exact (Nat.even_add.mp hf).mpr (even_two_mul _)
  -- the orientation off `X`
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin n → Fin n → Prop, ∀ x y, B₀ x y ↔
      (x < y ∧ s(x, y) ∈ S₁) ∨ (y < x ∧ s(x, y) ∈ D \ S₁) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin n → Fin n → Prop, ∀ x y, B x y ↔ B₀ x y ∧ x ∉ X ∧ y ∉ X :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hBD : ∀ x y, B₀ x y → s(x, y) ∈ D := by
    intro x y h
    rcases (hB₀ x y).mp h with h | h
    · exact hS₁ h.2
    · exact (mem_sdiff.mp h.2).1
  have hanti : ∀ x y, B₀ x y → ¬ B₀ y x := by
    intro x y h h'
    rcases (hB₀ x y).mp h with h | h <;> rcases (hB₀ y x).mp h' with h' | h'
    · exact absurd h.1 (not_lt.mpr h'.1.le)
    · rw [Sym2.eq_swap] at h'; exact (mem_sdiff.mp h'.2).2 h.2
    · rw [Sym2.eq_swap] at h'; exact (mem_sdiff.mp h.2).2 h'.2
    · exact absurd h.1 (not_lt.mpr h'.1.le)
  have b1 : ∀ x y, x < y → s(x, y) ∈ S₁ → B₀ x y := fun x y h h' => (hB₀ x y).mpr (.inl ⟨h, h'⟩)
  have b2 : ∀ x y, y < x → s(x, y) ∈ D \ S₁ → B₀ x y := fun x y h h' =>
    (hB₀ x y).mpr (.inr ⟨h, h'⟩)
  have hdeg := degree_of_even hq e1 e2 b1 b2
  have hout : ∀ x ∉ X, q * ((n : ℝ) - 1) / 4 - 1 ≤ #{y | B x y} := by
    intro x hx
    have h1 : #{y | B₀ x y} ≤ #{y | B x y} + #{y ∈ X | s(y, x) ∈ D} := by
      refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
      have h2 := (mem_filter.mp hy).2
      by_cases h3 : y ∈ X
      · refine mem_union_right _ (mem_filter.mpr ⟨h3, ?_⟩)
        rw [Sym2.eq_swap]; exact hBD _ _ h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (hB x y).mpr ⟨h2, hx, h3⟩⟩)
    have h2 := (hdeg x).1
    have h3 : (#{y | B₀ x y} : ℝ) ≤ #{y | B x y} + 1 := by
      exact_mod_cast h1.trans (Nat.add_le_add_left (hX1 x) _)
    linarith
  have hin : ∀ y ∉ X, q * ((n : ℝ) - 1) / 4 - 1 ≤ #{x | B x y} := by
    intro y hy
    have h1 : #{x | B₀ x y} ≤ #{x | B x y} + #{x ∈ X | s(x, y) ∈ D} := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      have h2 := (mem_filter.mp hx).2
      by_cases h3 : x ∈ X
      · exact mem_union_right _ (mem_filter.mpr ⟨h3, hBD _ _ h2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (hB x y).mpr ⟨h2, h3, hy⟩⟩)
    have h2 := (hdeg y).2
    have h3 : (#{x | B₀ x y} : ℝ) ≤ #{x | B x y} + 1 := by
      exact_mod_cast h1.trans (Nat.add_le_add_left (hX1 y) _)
    linarith
  obtain ⟨S, s1, s2⟩ := exists_prescribed_removal_off (B := B) (X := X) (f := g) (β := β)
    (β' := 3 / 16 * q) (τ := τ) (d := q * ((n : ℝ) - 1) / 4 - 1) (δ := δ) (E := E) (κ := κ)
    (fun x y h => ((hB x y).mp h).2) hg0 hgeven (hup.mono fun x y h => hBD x y ((hB x y).mp h).1)
      (fun A C hA hC hAκ hCκ => by
      have h1 := lowerPairs_of_even hq (by exact_mod_cast hκ) e1 e2 b1 b2 A C
        (by exact_mod_cast hAκ) (by exact_mod_cast hCκ)
      refine h1.trans ?_
      refine Nat.cast_le.mpr (card_le_card fun a ha => ?_)
      obtain ⟨h2, h3⟩ := mem_filter.mp ha
      obtain ⟨h4, h5⟩ := mem_product.mp h2
      exact mem_filter.mpr ⟨h2, (hB _ _).mpr ⟨h3, disjoint_left.mp hA h4, disjoint_left.mp hC h5⟩⟩)
    hβ (by positivity) hτ hout hin hδ (fun x hx => by
      have h1 := hf1 x hx
      have h2 : (f x : ℝ) = g x + hit x := by exact_mod_cast (hg1 x hx).symm
      have h3 : (hit x : ℝ) ≤ 1 := by exact_mod_cast hhit x
      linarith) (fun x => by
      by_cases hx : x ∈ X
      · rw [hg0 x hx]; push_cast; linarith
      · have h2 : g x ≤ f x := by have := hg1 x hx; omega
        have h3 : (g x : ℝ) ≤ f x := by exact_mod_cast h2
        linarith [hf2 x hx]) n1 (by linarith)
  -- the graph to be removed
  have hSX : ∀ x u, u ∈ S x → x ∉ X ∧ u ∉ X := fun x u h => ((hB x u).mp (s1 x u h)).2
  have hSD : ∀ x u, u ∈ S x → s(x, u) ∈ D := fun x u h => hBD x u ((hB x u).mp (s1 x u h)).1
  refine ⟨D.filter fun e => (∃ x, ∃ y ∈ S x, s(x, y) = e) ∨ ∃ x ∈ X, ∃ y ∈ N x, s(x, y) = e,
    filter_subset _ _, fun v => ?_⟩
  by_cases hv : v ∈ X
  · rw [← hN2 v hv]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, ⟨x, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩⟩
      · have h1 := hSX x y hy
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hv h1.1
        · exact absurd hv h1.2
      · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy
        · exact absurd hv (hNX x hx y hy)
    · exact fun h => ⟨hND v hv u h, .inr ⟨v, hv, u, h, rfl⟩⟩
  · rw [← hg1 v hv, ← s2 v]
    have h1 : ({u | s(v, u) ∈ D.filter fun e => (∃ x, ∃ y ∈ S x, s(x, y) = e) ∨
        ∃ x ∈ X, ∃ y ∈ N x, s(x, y) = e} : Finset (Fin n)) =
        (S v ∪ ({x | v ∈ S x} : Finset (Fin n))) ∪ ({x ∈ X | v ∈ N x} : Finset (Fin n)) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨-, ⟨x, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩⟩
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl (.inl hy)
          · exact .inl (.inr hy)
        · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hx hv
          · exact .inr ⟨hx, hy⟩
      · rintro ((h | h) | h)
        · exact ⟨hSD v u h, .inl ⟨v, u, h, rfl⟩⟩
        · refine ⟨?_, .inl ⟨u, v, h, Sym2.eq_swap⟩⟩
          rw [Sym2.eq_swap]; exact hSD u v h
        · refine ⟨?_, .inr ⟨u, h.1, v, h.2, Sym2.eq_swap⟩⟩
          rw [Sym2.eq_swap]; exact hND u h.1 v h.2
    rw [h1, card_union_of_disjoint, card_union_of_disjoint]
    · rw [disjoint_left]
      intro u hu hu'
      exact hanti _ _ ((hB _ _).mp (s1 v u hu)).1
        ((hB _ _).mp (s1 u v (mem_filter.mp hu').2)).1
    · rw [disjoint_left]
      intro u hu hu'
      have h2 := (mem_filter.mp hu').1
      rcases mem_union.mp hu with h | h
      · exact (hSX v u h).2 h2
      · exact (hSX u v (mem_filter.mp h).2).1 h2

end MathlibExt.GraphTheory.HamiltonCyclePacking
