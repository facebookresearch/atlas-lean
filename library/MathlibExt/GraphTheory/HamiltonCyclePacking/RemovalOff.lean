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
    (hf1 : ∀ x ∉ X, 2 * δ + 1 ≤ f x) (hf2 : ∀ x, (f x : ℝ) + 1 ≤ 2 * E) (hE0 : 0 ≤ E)
    (n1 : E ≤ β' * κ) (n2 : (E / δ + 1) * (β * κ + τ) + E + τ ≤ d) :
    ∃ S : Fin n → Finset (Fin n), (∀ x, ∀ y ∈ S x, B x y) ∧
      ∀ v, #(S v) + #{x | v ∈ S x} = f v := by
  -- halves of the odd values are rounded up
  let O : Finset (Fin n) := {v | ¬ Even (f v)}
  have hO : Even #O := by
    have h3 : ∑ v, f v = ∑ v, 2 * (f v / 2) + #O := by
      rw [card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : Even (f v)
      · rw [ite_eq_right (not_not.mpr h)]
        obtain ⟨k, hk⟩ := h; omega
      · rw [ite_eq_left h]
        rw [Nat.not_even_iff] at h; omega
    rw [h3, ← mul_sum] at hf
    exact (Nat.even_add.mp hf).mp (even_two_mul _)
  obtain ⟨T, hTO, hT⟩ : ∃ T ⊆ O, #T = #O / 2 := exists_subset_card_eq (Nat.div_le_self _ _)
  let r : Fin n → ℕ := fun v => f v / 2 + if v ∈ T then 1 else 0
  let s : Fin n → ℕ := fun v => f v / 2 + if v ∈ O \ T then 1 else 0
  have hrs : ∀ v, r v + s v = f v := by
    intro v
    simp only [r, s, mem_sdiff]
    by_cases h : v ∈ O
    · have h3 := (mem_filter.mp h).2
      rw [Nat.not_even_iff] at h3
      by_cases h4 : v ∈ T <;> simp only [h, h4, ite_true, ite_false, not_true, not_false_iff,
        and_true, and_false] <;> omega
    · have h3 : Even (f v) := by
        by_contra hno; exact h (mem_filter.mpr ⟨mem_univ _, hno⟩)
      have h4 : v ∉ T := fun h4 => h (hTO h4)
      simp only [h, h4, ite_false, false_and]
      obtain ⟨k, hk⟩ := h3; omega
  have hsum : ∑ v, r v = ∑ v, s v := by
    simp only [r, s, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
    rw [card_sdiff_of_subset hTO, hT]
    obtain ⟨k, hk⟩ := hO; omega
  have hlow : ∀ v ∉ X, δ ≤ r v ∧ δ ≤ s v := by
    intro v hv
    have h3 := hf1 v hv
    have h4 : f v ≤ 2 * (f v / 2) + 1 := by omega
    have h5 : (f v : ℝ) ≤ 2 * ((f v / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h4
    have h6 : δ ≤ ((f v / 2 : ℕ) : ℝ) := by linarith
    simp only [r, s]
    push_cast
    constructor
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  have hzero : ∀ v ∈ X, r v = 0 ∧ s v = 0 := fun v hv => by
    have := hrs v
    rw [hf0 v hv] at this; omega
  have hup : ∀ v, (r v : ℝ) ≤ E ∧ (s v : ℝ) ≤ E := by
    intro v
    have h3 := hf2 v
    have h4 : 2 * r v ≤ f v + 1 := by
      simp only [r]
      by_cases h : v ∈ T
      · have h5 := (mem_filter.mp (hTO h)).2
        rw [Nat.not_even_iff] at h5
        rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]; omega
    have h5 : 2 * s v ≤ f v + 1 := by
      simp only [s]
      by_cases h : v ∈ O \ T
      · have h5 := (mem_filter.mp (mem_sdiff.mp h).1).2
        rw [Nat.not_even_iff] at h5
        rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]; omega
    have h6 : 2 * (r v : ℝ) ≤ f v + 1 := by exact_mod_cast h4
    have h7 : 2 * (s v : ℝ) ≤ f v + 1 := by exact_mod_cast h5
    constructor <;> linarith
  -- sums do not see `X`
  have hoff : ∀ (g : Fin n → ℕ), (∀ v ∈ X, g v = 0) → ∀ A : Finset (Fin n),
      ∑ v ∈ A, g v = ∑ v ∈ A \ X, g v := fun g hg A => by
    rw [← sum_inter_add_sum_sdiff A X, sum_eq_zero fun v hv => hg v (mem_inter.mp hv).2, zero_add]
  have hsumlow : ∀ (g : Fin n → ℕ), (∀ v ∉ X, δ ≤ g v) → ∀ A : Finset (Fin n),
      (#(A \ X) : ℝ) * δ ≤ ((∑ v ∈ A, g v : ℕ) : ℝ) := by
    intro g hg A
    have h3 : (#(A \ X) : ℝ) * δ ≤ ((∑ v ∈ A \ X, g v : ℕ) : ℝ) := by
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => hg v (mem_sdiff.mp hv).2
    have h5 : ((∑ v ∈ A \ X, g v : ℕ) : ℝ) ≤ ((∑ v ∈ A, g v : ℕ) : ℝ) := by
      exact_mod_cast sum_le_sum_of_subset sdiff_subset
    exact h3.trans h5
  have hsumup : ∀ (g : Fin n → ℕ), (∀ v, (g v : ℝ) ≤ E) → (∀ v ∈ X, g v = 0) →
      ∀ A : Finset (Fin n), ((∑ v ∈ A, g v : ℕ) : ℝ) ≤ #(A \ X) * E := by
    intro g hg hg0 A
    rw [hoff g hg0 A]
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v _ => hg v
  -- the arcs do not see `X`
  have hpair : ∀ A C : Finset (Fin n), pairCount B A C = pairCount B (A \ X) (C \ X) := by
    intro A C
    unfold pairCount
    congr 1
    ext a
    simp only [mem_filter, mem_product, mem_sdiff]
    exact ⟨fun h => ⟨⟨⟨h.1.1, (hBX _ _ h.2).1⟩, h.1.2, (hBX _ _ h.2).2⟩, h.2⟩,
      fun h => ⟨⟨h.1.1.1, h.1.2.1⟩, h.2⟩⟩
  -- the main estimate for a small set `Y` and another set `A'`
  have key : ∀ (y a e : ℝ) (R : ℝ), 0 ≤ y → y ≤ κ → 0 ≤ a → e ≤ β * a * y + τ * (a + y) →
      a * δ ≤ R → y * E ≤ d * y - e ∨ y * E ≤ R := by
    intro y a e R hy hyκ ha he hR
    by_cases hc : a ≤ (E / δ + 1) * y
    · left
      have h3 : e ≤ ((E / δ + 1) * (β * κ + τ) + τ) * y := by
        calc e ≤ β * a * y + τ * (a + y) := he
          _ = a * (β * y + τ) + τ * y := by ring
          _ ≤ (E / δ + 1) * y * (β * κ + τ) + τ * y := by gcongr
          _ = _ := by ring
      have h4 : ((E / δ + 1) * (β * κ + τ) + E + τ) * y ≤ d * y := by gcongr
      linarith
    · right
      push Not at hc
      have h6 : E / δ * y ≤ a := by linarith
      calc y * E = E / δ * y * δ := by field_simp
        _ ≤ a * δ := by gcongr
        _ ≤ R := hR
  obtain ⟨S, s1, s2, s3⟩ := exists_prescribed_subrelation B r s hsum (fun A Y => by
    have hpc : #{a ∈ A ×ˢ Y | B a.1 a.2} = pairCount B A Y := rfl
    rw [hpc]
    have hsA := sum_add_sum_compl A r
    have hsY := sum_add_sum_compl Y s
    have huA := hsumup r (fun v => (hup v).1) (fun v hv => (hzero v hv).1) A
    have huY := hsumup s (fun v => (hup v).2) (fun v hv => (hzero v hv).2) Y
    by_cases hYκ : #(Y \ X) < κ
    · -- few columns
      have h3 : pairCount B A Y + pairCount B Aᶜ Y = ∑ y ∈ Y, #{x | B x y} := by
        rw [pairCount_eq_sum', pairCount_eq_sum', ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right),
          ← filter_union, union_compl]
      have h4 : (d : ℝ) * #(Y \ X) ≤ pairCount B A Y + pairCount B Aᶜ Y := by
        have h5 : (d : ℝ) * #(Y \ X) ≤ ((∑ y ∈ Y \ X, #{x | B x y} : ℕ) : ℝ) := by
          push_cast
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun y hy => hin y (mem_sdiff.mp hy).2
        have h6 : ((∑ y ∈ Y \ X, #{x | B x y} : ℕ) : ℝ) ≤ ((∑ y ∈ Y, #{x | B x y} : ℕ) : ℝ) := by
          exact_mod_cast sum_le_sum_of_subset sdiff_subset
        rw [← h3] at h6
        rw [Nat.cast_add] at h6
        exact h5.trans h6
      have h5 := key #(Y \ X) #(Aᶜ \ X) (pairCount B Aᶜ Y) ((∑ v ∈ Aᶜ, r v : ℕ) : ℝ)
        (Nat.cast_nonneg _) (by exact_mod_cast hYκ.le) (Nat.cast_nonneg _)
        (by rw [hpair]; exact h1 _ _) (hsumlow r (fun v hv => (hlow v hv).1) Aᶜ)
      have h6 : ((∑ v ∈ Y, s v : ℕ) : ℝ) ≤ pairCount B A Y + ((∑ v ∈ Aᶜ, r v : ℕ) : ℝ) := by
        have h7 : (0 : ℝ) ≤ pairCount B A Y := Nat.cast_nonneg _
        have h8 : (0 : ℝ) ≤ ((∑ v ∈ Aᶜ, r v : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases h5 with h5 | h5 <;> linarith
      have h7 : ∑ v ∈ Y, s v ≤ pairCount B A Y + ∑ v ∈ Aᶜ, r v := by exact_mod_cast h6
      omega
    by_cases hAκ : #(A \ X) < κ
    · -- few rows
      have h3 : pairCount B A Y + pairCount B A Yᶜ = ∑ x ∈ A, #{y | B x y} := by
        rw [pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right),
          ← filter_union, union_compl]
      have h4 : (d : ℝ) * #(A \ X) ≤ pairCount B A Y + pairCount B A Yᶜ := by
        have h5 : (d : ℝ) * #(A \ X) ≤ ((∑ x ∈ A \ X, #{y | B x y} : ℕ) : ℝ) := by
          push_cast
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun y hy => hout y (mem_sdiff.mp hy).2
        have h6 : ((∑ x ∈ A \ X, #{y | B x y} : ℕ) : ℝ) ≤ ((∑ x ∈ A, #{y | B x y} : ℕ) : ℝ) := by
          exact_mod_cast sum_le_sum_of_subset sdiff_subset
        rw [← h3] at h6
        rw [Nat.cast_add] at h6
        exact h5.trans h6
      have h5 := key #(A \ X) #(Yᶜ \ X) (pairCount B A Yᶜ) ((∑ v ∈ Yᶜ, s v : ℕ) : ℝ)
        (Nat.cast_nonneg _) (by exact_mod_cast hAκ.le) (Nat.cast_nonneg _) (by
          have := h1 (A \ X) (Yᶜ \ X)
          rw [hpair]; linarith) (hsumlow s (fun v hv => (hlow v hv).2) Yᶜ)
      have h6 : ((∑ v ∈ A, r v : ℕ) : ℝ) ≤ pairCount B A Y + ((∑ v ∈ Yᶜ, s v : ℕ) : ℝ) := by
        have h7 : (0 : ℝ) ≤ pairCount B A Y := Nat.cast_nonneg _
        have h8 : (0 : ℝ) ≤ ((∑ v ∈ Yᶜ, s v : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases h5 with h5 | h5 <;> linarith
      exact_mod_cast h6
    · push Not at hYκ hAκ
      have h3 := h2 (A \ X) (Y \ X) sdiff_disjoint sdiff_disjoint hAκ hYκ
      rw [← hpair] at h3
      have h4 : (κ : ℝ) ≤ #(Y \ X) := by exact_mod_cast hYκ
      have h5 : ((∑ v ∈ A, r v : ℕ) : ℝ) ≤ pairCount B A Y := by
        calc ((∑ v ∈ A, r v : ℕ) : ℝ) ≤ #(A \ X) * E := huA
          _ ≤ #(A \ X) * (β' * κ) := mul_le_mul_of_nonneg_left n1 (Nat.cast_nonneg _)
          _ ≤ #(A \ X) * (β' * #(Y \ X)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h4 hβ') (Nat.cast_nonneg _)
          _ = β' * #(A \ X) * #(Y \ X) := by ring
          _ ≤ _ := h3
      have h6 : ∑ v ∈ A, r v ≤ pairCount B A Y := by exact_mod_cast h5
      omega)
  exact ⟨S, s1, fun v => by rw [s2, s3, hrs]⟩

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
        linarith [hf2 x hx]) (by linarith) n1 (by linarith)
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
