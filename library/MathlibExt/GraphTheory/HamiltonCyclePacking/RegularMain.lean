/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled

import MathlibExt.GraphTheory.HamiltonCyclePacking.PrescribedFlow
import Mathlib.Tactic

/-!
# Regular spanning subgraphs of a sparse directed graph with some vertices of small degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {n : ℕ}

open Classical in
/- The arcs from a set to a set and to its complement. -/
private theorem pairCount_add_compl (B : Fin n → Fin n → Prop) (A C : Finset (Fin n)) :
    pairCount B A C + pairCount B A Cᶜ = ∑ x ∈ A, #{y | B x y} := by
  rw [pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_union_of_disjoint]
  · congr 1
    ext y
    simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
    tauto
  · rw [disjoint_left]
    intro y hy hy'
    exact (mem_compl.mp (mem_filter.mp hy').1) (mem_filter.mp hy).1

/-- The set `C` receives few arcs from the larger set `A`. -/
def FewInto (B : Fin n → Fin n → Prop) (X : Finset (Fin n)) (k : ℕ) (s : ℝ)
    (A C : Finset (Fin n)) : Prop :=
  (pairCount B A C : ℝ) ≤ k * #C + s * #(A \ X)

open Classical in
/-- A relation with the stated minimum in- and outdegrees, slack off `X` and cut bounds has a
subrelation with exactly `k` partners per row and column. -/
theorem exists_regular_subrelation {B : Fin n → Fin n → Prop} {X : Finset (Fin n)} {k : ℕ} {s : ℝ}
    (small : Finset (Fin n) → Finset (Fin n) → Prop)
    (hout : ∀ v, k ≤ #{y | B v y}) (hin : ∀ v, k ≤ #{x | B x v})
    (hout' : ∀ v ∉ X, (k : ℝ) + s ≤ #{y | B v y}) (hin' : ∀ v ∉ X, (k : ℝ) + s ≤ #{x | B x v})
    (h1 : ∀ A C, #C < #A → small A C → FewInto B X k s A C)
    (h2 : ∀ A C, #C < #A → small A C → FewInto (fun x y => B y x) X k s A C)
    (h3 : ∀ A C : Finset (Fin n), ¬ small A Cᶜ → ¬ small C Aᶜ → n < #A + #C →
      (k : ℝ) * (#A + #C - n) ≤ pairCount B A C) :
    ∃ S : Fin n → Finset (Fin n), (∀ x, ∀ y ∈ S x, B x y) ∧ (∀ x, #(S x) = k) ∧
      ∀ y, #{x | y ∈ S x} = k := by
  have key : ∀ (R : Fin n → Fin n → Prop), (∀ v, k ≤ #{y | R v y}) →
      (∀ v ∉ X, (k : ℝ) + s ≤ #{y | R v y}) → ∀ A C : Finset (Fin n), FewInto R X k s A Cᶜ →
      (k : ℝ) * (#A + #C - n) ≤ pairCount R A C := by
    intro R r1 r2 A C h
    have e1 := pairCount_add_compl R A C
    have e2 : (k : ℝ) * #A + s * #(A \ X) ≤ ((∑ x ∈ A, #{y | R x y} : ℕ) : ℝ) := by
      have e3 : ∑ x ∈ A, #{y | R x y} =
          ∑ x ∈ A ∩ X, #{y | R x y} + ∑ x ∈ A \ X, #{y | R x y} := by
        exact (sum_inter_add_sum_sdiff A X _).symm
      have e4 : #A = #(A ∩ X) + #(A \ X) := (card_inter_add_card_sdiff A X).symm
      have e5 : (k : ℝ) * #(A ∩ X) ≤ ∑ x ∈ A ∩ X, (#{y | R x y} : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun v _ => by exact_mod_cast r1 v
      have e6 : ((k : ℝ) + s) * #(A \ X) ≤ ∑ x ∈ A \ X, (#{y | R x y} : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun v hv => r2 v (mem_sdiff.mp hv).2
      rw [e3, e4]
      push_cast
      linarith
    have e7 : (#Cᶜ : ℝ) = n - #C := by
      have := card_add_card_compl C
      rw [Fintype.card_fin] at this
      have h' : (#C : ℝ) + #Cᶜ = n := by exact_mod_cast this
      linarith
    unfold FewInto at h
    rw [e7] at h
    rw [← e1] at e2
    push_cast at e2
    linarith
  have hsymm : ∀ A C : Finset (Fin n), pairCount (fun x y => B y x) C A = pairCount B A C := by
    intro A C
    rw [pairCount_eq_sum', pairCount_eq_sum]
  refine exists_prescribed_subrelation B (fun _ => k) (fun _ => k) rfl fun A C => ?_
  have e8 : #{a ∈ A ×ˢ C | B a.1 a.2} = pairCount B A C := by
    unfold pairCount
    congr!
  rw [e8, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have e9 := card_add_card_compl C
  have e10 := card_add_card_compl A
  rw [Fintype.card_fin] at e9 e10
  by_cases hle : #A ≤ #Cᶜ
  · exact (Nat.mul_le_mul_right k hle).trans (Nat.le_add_left _ _)
  have h4 : (k : ℝ) * (#A + #C - n) ≤ pairCount B A C := by
    by_cases s1 : small A Cᶜ
    · exact key B hout hout' A C (h1 A Cᶜ (by omega) s1)
    · by_cases s2 : small C Aᶜ
      · have h5 := key (fun x y => B y x) hin hin' C A (h2 C Aᶜ (by omega) s2)
        rw [hsymm] at h5
        linarith
      · exact h3 A C s1 s2 (by omega)
  have e11 : (#Cᶜ : ℝ) = n - #C := by
    have h' : (#C : ℝ) + #Cᶜ = n := by exact_mod_cast e9
    linarith
  have h5 : ((#A * k : ℕ) : ℝ) ≤ ((pairCount B A C + #Cᶜ * k : ℕ) : ℝ) := by
    push_cast
    rw [e11]
    linarith
  exact_mod_cast h5

/-- An orientation of a part of the graph `G`. -/
structure Orients (B : Fin n → Fin n → Prop) (G : Finset (Sym2 (Fin n))) : Prop where
  mem : ∀ x y, B x y → s(x, y) ∈ G
  anti : ∀ x y, B x y → ¬ B y x

/-- Reversing all arcs of an orientation gives an orientation of the same graph. -/
theorem Orients.symm {B : Fin n → Fin n → Prop} {G : Finset (Sym2 (Fin n))} (h : Orients B G) :
    Orients (fun x y => B y x) G :=
  ⟨fun x y hxy => by rw [Sym2.eq_swap]; exact h.mem y x hxy, fun x y hxy => h.anti y x hxy⟩

open Classical in
/-- The vertices of `X` are far apart and small sets span few pairs. -/
structure Scattered (G : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (N₀ : ℕ) : Prop where
  one : ∀ v, #{x ∈ X | s(x, v) ∈ G} ≤ 1
  two : ∀ a ∉ X, #{c | s(a, c) ∈ G ∧ ∃ x ∈ X, s(x, c) ∈ G} ≤ 1
  few : ∀ U : Finset (Fin n), #U ≤ N₀ → 2 * #{e ∈ G | ∀ v ∈ e, v ∈ U} ≤ 3 * #U

open Classical in
/- Arcs between two sets are pairs in their union. -/
private theorem Orients.pairCount_le {B : Fin n → Fin n → Prop} {G : Finset (Sym2 (Fin n))}
    (h : Orients B G) (A C : Finset (Fin n)) :
    pairCount B A C ≤ #{e ∈ G | ∀ v ∈ e, v ∈ A ∪ C} := by
  unfold pairCount
  refine card_le_card_of_injOn (fun a => s(a.1, a.2)) (fun a ha => ?_) fun a ha b hb hab => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp ha
    obtain ⟨h3, h4⟩ := mem_product.mp h1
    refine mem_filter.mpr ⟨h.mem _ _ h2, fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_union_left _ h3
    · exact mem_union_right _ h4
  · have h2 := (mem_filter.mp ha).2
    have h3 := (mem_filter.mp hb).2
    rcases Sym2.eq_iff.mp hab with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact Prod.ext h4 h5
    · rw [h4, h5] at h2
      exact absurd h3 (h.anti _ _ h2)

open Classical in
/- Arcs into very small sets. -/
private theorem Scattered.pairCount_le {B : Fin n → Fin n → Prop} {G : Finset (Sym2 (Fin n))}
    {X : Finset (Fin n)} {N₀ : ℕ} (hG : Scattered G X N₀) (hB : Orients B G)
    {A C : Finset (Fin n)} (hN : #(A \ X) + #C ≤ N₀) :
    pairCount B A C ≤ #C + 7 * #(A \ X) := by
  set A₁ := A \ X with hA₁
  -- the vertices of `C` with an arc from `X`
  set C₁ : Finset (Fin n) := {c ∈ C | ∃ x ∈ X, B x c} with hC₁
  set C₂ : Finset (Fin n) := {c ∈ C \ C₁ | #{a ∈ A₁ | B a c} ≤ 1} with hC₂
  set C₃ : Finset (Fin n) := {c ∈ C \ C₁ | ¬ #{a ∈ A₁ | B a c} ≤ 1} with hC₃
  have hdeg : ∀ c, #{a ∈ A | B a c} ≤ #{a ∈ A₁ | B a c} + #{x ∈ X | B x c} := by
    intro c
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    rw [mem_union, mem_filter, mem_filter]
    by_cases h3 : a ∈ X
    · exact .inr ⟨h3, h2⟩
    · exact .inl ⟨mem_sdiff.mpr ⟨h1, h3⟩, h2⟩
  have hX1 : ∀ c, #{x ∈ X | B x c} ≤ 1 := fun c =>
    (card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1, hB.mem _ _ (mem_filter.mp hx).2⟩).trans (hG.one c)
  have hX0 : ∀ c ∈ C \ C₁, #{x ∈ X | B x c} = 0 := by
    intro c hc
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hxc
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, x, hx, hxc⟩)
  have e1 : ∑ c ∈ C₁, #{a ∈ A₁ | B a c} ≤ #A₁ := by
    rw [← pairCount_eq_sum' B A₁ C₁, pairCount_eq_sum]
    refine (sum_le_sum fun a ha => ?_).trans (card_eq_sum_ones A₁).ge
    refine le_trans (card_le_card fun c hc => ?_) (hG.two a (mem_sdiff.mp ha).2)
    obtain ⟨h1, h2⟩ := mem_filter.mp hc
    obtain ⟨-, x, hx, hxc⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_univ _, hB.mem _ _ h2, x, hx, hB.mem _ _ hxc⟩
  have e3 : ∑ c ∈ C₃, #{a ∈ A₁ | B a c} ≤ 6 * #A₁ := by
    have h1 : 2 * #C₃ ≤ ∑ c ∈ C₃, #{a ∈ A₁ | B a c} := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun c hc => ?_
      have := (mem_filter.mp hc).2
      omega
    have h2 : ∑ c ∈ C₃, #{a ∈ A₁ | B a c} ≤ #{e ∈ G | ∀ v ∈ e, v ∈ A₁ ∪ C₃} := by
      rw [← pairCount_eq_sum']
      exact hB.pairCount_le A₁ C₃
    have h3 : #(A₁ ∪ C₃) ≤ #A₁ + #C₃ := card_union_le _ _
    have h4 : #C₃ ≤ #C := card_le_card ((filter_subset _ _).trans sdiff_subset)
    have h5 := hG.few (A₁ ∪ C₃) (by omega)
    omega
  have hsplit : ∑ c ∈ C, #{a ∈ A | B a c} = ∑ c ∈ C₁, #{a ∈ A | B a c} +
      (∑ c ∈ C₂, #{a ∈ A | B a c} + ∑ c ∈ C₃, #{a ∈ A | B a c}) := by
    rw [hC₂, hC₃, sum_filter_add_sum_filter_not, add_comm,
      sum_sdiff (filter_subset (fun c => ∃ x ∈ X, B x c) C)]
  have hcard : #C = #C₁ + (#C₂ + #C₃) := by
    rw [hC₂, hC₃, card_filter_add_card_filter_not, add_comm,
      card_sdiff_add_card_eq_card (filter_subset (fun c => ∃ x ∈ X, B x c) C)]
  have s1 : ∑ c ∈ C₁, #{a ∈ A | B a c} ≤ #A₁ + #C₁ := by
    refine (sum_le_sum fun c _ => (hdeg c).trans (Nat.add_le_add_left (hX1 c) _)).trans ?_
    rw [sum_add_distrib, ← card_eq_sum_ones]
    exact Nat.add_le_add_right e1 _
  have s2 : ∑ c ∈ C₂, #{a ∈ A | B a c} ≤ #C₂ := by
    rw [card_eq_sum_ones C₂]
    refine sum_le_sum fun c hc => ?_
    have h1 := hdeg c
    have h2 := hX0 c (mem_filter.mp hc).1
    have h3 := (mem_filter.mp hc).2
    omega
  have s3 : ∑ c ∈ C₃, #{a ∈ A | B a c} ≤ 6 * #A₁ := by
    refine (sum_le_sum fun c hc => ?_).trans e3
    have h1 := hdeg c
    have h2 := hX0 c (mem_filter.mp hc).1
    omega
  rw [pairCount_eq_sum', hsplit]
  omega

open Classical in
/-- Under the orientation, cut and size bounds, separation of `X` gives the `FewInto` inequality
for `A` and `C`. -/
theorem Scattered.fewInto {B : Fin n → Fin n → Prop} {G : Finset (Sym2 (Fin n))}
    {X : Finset (Fin n)} {N₀ k : ℕ} {β τ s : ℝ} (hG : Scattered G X N₀) (hB : Orients B G)
    (hup : UpperPairs (fun x y => s(x, y) ∈ G) β τ) (hτ : 0 ≤ τ) (hk : 1 ≤ k)
    (hs : 9 * τ + 7 ≤ s) (hN : 3 * #X ≤ N₀) {A C : Finset (Fin n)} (hAC : #C < #A)
    (h : β * #C ≤ s / 3 ∨ (β * #A ≤ k / 3 ∧ 3 * τ + 3 ≤ k)) (hβ : 0 ≤ β) :
    FewInto B X k s A C := by
  unfold FewInto
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : #A = #(A ∩ X) + #(A \ X) := (card_inter_add_card_sdiff A X).symm
  have hAX : #(A ∩ X) ≤ #X := card_le_card inter_subset_right
  have hC0 : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ #(A \ X) := Nat.cast_nonneg _
  -- the arcs from `X`
  have h1 : pairCount B A C ≤ pairCount B (A \ X) C + #C := by
    rw [pairCount_eq_sum', pairCount_eq_sum', card_eq_sum_ones C, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    refine le_trans ?_ (Nat.add_le_add_left (hG.one c) _)
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.mp ha
    rw [mem_union, mem_filter, mem_filter]
    by_cases h3 : a ∈ X
    · exact .inr ⟨h3, hB.mem _ _ h2⟩
    · exact .inl ⟨mem_sdiff.mpr ⟨h1, h3⟩, h2⟩
  have h2 := hup.mono hB.mem (A \ X) C
  have h3 : (pairCount B A C : ℝ) ≤ pairCount B (A \ X) C + #C := by exact_mod_cast h1
  rcases h with h | ⟨h, hk3⟩
  · by_cases h4 : #C ≤ 2 * #(A \ X)
    · have h5 : (#C : ℝ) ≤ 2 * #(A \ X) := by exact_mod_cast h4
      have h6 : β * #(A \ X) * #C ≤ s / 3 * #(A \ X) := by
        calc β * #(A \ X) * #C = β * #C * #(A \ X) := by ring
          _ ≤ _ := by gcongr
      have h7 : τ * (#(A \ X) + #C) ≤ τ * (3 * #(A \ X)) := by gcongr; linarith
      have h8 : (3 * τ) * #(A \ X) ≤ (s / 3) * #(A \ X) := by gcongr; linarith
      have h9 : 1 * (#C : ℝ) ≤ k * #C := by gcongr
      have h10 : 0 ≤ s * (#(A \ X) : ℝ) := mul_nonneg (by linarith) hA0
      linarith
    · have h5 := hG.pairCount_le hB (A := A) (C := C) (by omega)
      have h6 : (pairCount B A C : ℝ) ≤ #C + 7 * #(A \ X) := by exact_mod_cast h5
      have h7 : 7 * (#(A \ X) : ℝ) ≤ s * #(A \ X) := by gcongr; linarith
      have h9 : 1 * (#C : ℝ) ≤ k * #C := by gcongr
      linarith
  · have h4 : (#(A \ X) : ℝ) ≤ #A := by exact_mod_cast card_le_card sdiff_subset
    have h5 : β * #(A \ X) * #C ≤ k / 3 * #C := by
      gcongr
      exact le_trans (by gcongr) h
    have h6 : (τ + 1) * (#C : ℝ) ≤ (k / 3) * #C := by gcongr; linarith
    have h7 : τ * (#(A \ X) : ℝ) ≤ s * #(A \ X) := by gcongr; linarith
    have h8 : 0 ≤ (k : ℝ) / 3 * #C := by positivity
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
