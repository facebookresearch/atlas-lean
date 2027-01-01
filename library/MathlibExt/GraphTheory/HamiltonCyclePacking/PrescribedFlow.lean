/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled

import MathlibExt.Combinatorics.Graph.HoffmanCirculation
import Mathlib.Tactic

/-!
# Subrelations with prescribed numbers of partners
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.Graph.ArcNetwork

/-- A finite relation admits a subrelation with the prescribed row and column counts if their
totals agree and every cut meets the demand bound. -/
theorem exists_prescribed_subrelation {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (R : X → Y → Prop) [∀ x y, Decidable (R x y)] (r : X → ℕ) (s : Y → ℕ)
    (hsum : ∑ x, r x = ∑ y, s y)
    (hcut : ∀ (A : Finset X) (B : Finset Y),
      ∑ x ∈ A, r x ≤ #{a ∈ A ×ˢ B | R a.1 a.2} + ∑ y ∈ Bᶜ, s y) :
    ∃ S : X → Finset Y, (∀ x, ∀ y ∈ S x, R x y) ∧ (∀ x, #(S x) = r x) ∧
      ∀ y, #{x | y ∈ S x} = s y := by
  classical
  let tail : X × Y → X ⊕ Y := fun a => .inl a.1
  let head : X × Y → X ⊕ Y := fun a => .inr a.2
  let u : X × Y → ℤ := fun a => if R a.1 a.2 then 1 else 0
  let b : X ⊕ Y → ℤ := Sum.elim (fun x => -(r x : ℤ)) fun y => s y
  have hflow : ∃ f, IsBoundedFlow tail head (fun e => ((0 : ℤ) : ℝ)) (fun e => (u e : ℝ))
      (fun v => (b v : ℝ)) f := by
    rw [exists_boundedFlow_iff]
    · intro Z
      let A : Finset X := {x | .inl x ∉ Z}
      let B : Finset Y := {y | .inr y ∈ Z}
      have h1 : ∑ v ∈ Z, (b v : ℝ) = ∑ y ∈ B, (s y : ℝ) - ∑ x ∈ Aᶜ, (r x : ℝ) := by
        have h2 : ∑ v ∈ Z, (b v : ℝ) = ∑ v, if v ∈ Z then (b v : ℝ) else 0 := by
          rw [sum_ite_mem, univ_inter]
        have h3 : Aᶜ = ({x | Sum.inl x ∈ Z} : Finset X) := by ext x; simp [A]
        rw [h2, Fintype.sum_sum_type, h3]
        simp only [b, Sum.elim_inl, Sum.elim_inr, ← sum_filter, B]
        push_cast
        rw [sum_neg_distrib]; ring
      have h4 : ∑ e ∈ enteringArcs tail head Z, (u e : ℝ) = #{a ∈ A ×ˢ B | R a.1 a.2} := by
        rw [card_filter]
        push_cast
        have h5 : enteringArcs tail head Z = A ×ˢ B := by
          ext a
          simp [enteringArcs, tail, head, A, B]
        rw [h5]
        exact sum_congr rfl fun a _ => by simp only [u]; split_ifs <;> simp
      rw [h1, h4]
      simp only [Int.cast_zero, sum_const_zero, sub_zero]
      have h6 := hcut A B
      have h7 : (∑ x ∈ A, (r x : ℝ)) ≤ #{a ∈ A ×ˢ B | R a.1 a.2} + ∑ y ∈ Bᶜ, (s y : ℝ) := by
        exact_mod_cast h6
      have h8 : ∑ x ∈ A, (r x : ℝ) + ∑ x ∈ Aᶜ, (r x : ℝ) = ∑ x, (r x : ℝ) := sum_add_sum_compl A _
      have h9 : ∑ y ∈ B, (s y : ℝ) + ∑ y ∈ Bᶜ, (s y : ℝ) = ∑ y, (s y : ℝ) := sum_add_sum_compl B _
      have h10 : ∑ x, (r x : ℝ) = ∑ y, (s y : ℝ) := by exact_mod_cast hsum
      linarith
    · intro e
      simp only [u]
      split_ifs <;> norm_num
    · rw [Fintype.sum_sum_type]
      have h10 : ∑ x, (r x : ℝ) = ∑ y, (s y : ℝ) := by exact_mod_cast hsum
      simp only [b, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [sum_neg_distrib, h10]; ring
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_int_boundedFlow tail head (fun _ => 0) u b hflow
  have gl (e) : 0 ≤ g e := Int.cast_le.mp (show (((0 : ℤ)) : ℝ) ≤ (g e : ℝ) from hg1 e)
  have gu (e) : g e ≤ u e := Int.cast_le.mp (show ((g e : ℤ) : ℝ) ≤ (u e : ℝ) from hg2 e)
  have g01 (e) : g e = 0 ∨ g e = 1 ∧ R e.1 e.2 := by
    have h1 := gl e
    have h2 := gu e
    simp only [u] at h2
    split_ifs at h2 with h3
    · rcases eq_or_lt_of_le h1 with h4 | h4
      · exact .inl h4.symm
      · exact .inr ⟨by omega, h3⟩
    · exact .inl (by omega)
  have gind (e) : g e = if g e = 1 then 1 else 0 := by
    rcases g01 e with h | h
    · simp [h]
    · simp [h.1]
  have hbal (v) := congrFun hg3 v
  refine ⟨fun x => {y | g (x, y) = 1}, fun x y hy => ?_, fun x => ?_, fun y => ?_⟩
  · have h1 : g (x, y) = 1 := by simpa using hy
    rcases g01 (x, y) with h | h
    · omega
    · exact h.2
  · have h1 := hbal (.inl x)
    rw [incidence_mulVec, sum_filter, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at h1
    simp only [tail, head, reduceCtorEq, ite_false, sum_const_zero, Sum.inl.injEq, b,
      Sum.elim_inl, zero_sub] at h1
    rw [sum_comm] at h1
    simp only [sum_ite_eq', mem_univ, ite_true] at h1
    have h2 : (∑ y, g (x, y) : ℤ) = r x := by
      have h3 : ((∑ y, g (x, y) : ℤ) : ℝ) = r x := by push_cast at h1 ⊢; linarith
      exact_mod_cast h3
    rw [card_filter]
    rw [sum_congr rfl fun y _ => gind (x, y)] at h2
    exact_mod_cast h2
  · have h1 := hbal (.inr y)
    rw [incidence_mulVec, sum_filter, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at h1
    simp only [tail, head, reduceCtorEq, ite_false, sum_const_zero, Sum.inr.injEq, b,
      Sum.elim_inr, sub_zero, sum_ite_eq', mem_univ, ite_true] at h1
    have h2 : (∑ x, g (x, y) : ℤ) = s y := by exact_mod_cast h1
    simp only [mem_filter, mem_univ, true_and]
    rw [card_filter]
    rw [sum_congr rfl fun x _ => gind (x, y)] at h2
    exact_mod_cast h2

open Classical in
/-- Under the degree, cut and demand assumptions, a directed relation contains a set of arcs with
prescribed total incident count `f v` at each vertex. -/
theorem exists_prescribed_removal {n : ℕ} {B : Fin n → Fin n → Prop} {f : Fin n → ℕ}
    (hf : Even (∑ v, f v)) {x₀ : Fin n} {β β' τ d δ E : ℝ} {κ : ℕ} (h1 : UpperPairs B β τ)
    (h2 : LowerPairs B β' κ) (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hτ : 0 ≤ τ)
    (hout : ∀ x, d ≤ #{y | B x y}) (hin : ∀ y, d ≤ #{x | B x y}) (hδ : 0 < δ)
    (hf1 : ∀ x, x ≠ x₀ → 2 * δ + 1 ≤ f x) (hf2 : ∀ x, (f x : ℝ) + 1 ≤ 2 * E)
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
  have hlow : ∀ v, v ≠ x₀ → δ ≤ r v ∧ δ ≤ s v := by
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
  have hE0 : 0 ≤ E := le_trans (Nat.cast_nonneg _) (hup x₀).1
  -- lower bounds for sums
  have hsumlow : ∀ (g : Fin n → ℕ), (∀ v, v ≠ x₀ → δ ≤ g v) → ∀ A : Finset (Fin n),
      ((#A : ℝ) - 1) * δ ≤ ((∑ v ∈ A, g v : ℕ) : ℝ) := by
    intro g hg A
    have h3 : ((#(A.erase x₀) : ℕ) : ℝ) * δ ≤ ((∑ v ∈ A.erase x₀, g v : ℕ) : ℝ) := by
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => hg v (ne_of_mem_erase hv)
    have h4 : (#A : ℝ) - 1 ≤ #(A.erase x₀) := by
      have := pred_card_le_card_erase (a := x₀) (s := A)
      have h5 : #A ≤ #(A.erase x₀) + 1 := by omega
      have h6 : (#A : ℝ) ≤ #(A.erase x₀) + 1 := by exact_mod_cast h5
      linarith
    have h5 : ((∑ v ∈ A.erase x₀, g v : ℕ) : ℝ) ≤ ((∑ v ∈ A, g v : ℕ) : ℝ) := by
      exact_mod_cast sum_le_sum_of_subset (erase_subset _ _)
    calc ((#A : ℝ) - 1) * δ ≤ #(A.erase x₀) * δ := by gcongr
      _ ≤ _ := h3.trans h5
  have hsumup : ∀ (g : Fin n → ℕ), (∀ v, (g v : ℝ) ≤ E) → ∀ A : Finset (Fin n),
      ((∑ v ∈ A, g v : ℕ) : ℝ) ≤ #A * E := by
    intro g hg A
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v _ => hg v
  -- the main estimate for a small set `Y` and another set `A'`
  have key : ∀ (y a e : ℝ) (R : ℝ), 1 ≤ y → y ≤ κ → 0 ≤ a → e ≤ β * a * y + τ * (a + y) →
      (a - 1) * δ ≤ R → y * E ≤ d * y - e ∨ y * E ≤ R := by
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
      have h6 : E / δ * y ≤ a - 1 := by linarith
      calc y * E = E / δ * y * δ := by field_simp
        _ ≤ (a - 1) * δ := by gcongr
        _ ≤ R := hR
  have hcard : ∀ A : Finset (Fin n), A.Nonempty → (1 : ℝ) ≤ #A := fun A hA => by
    exact_mod_cast hA.card_pos
  obtain ⟨S, s1, s2, s3⟩ := exists_prescribed_subrelation B r s hsum (fun A Y => by
    have hpc : #{a ∈ A ×ˢ Y | B a.1 a.2} = pairCount B A Y := rfl
    rw [hpc]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · have h3 : ∑ x ∈ A, r x ≤ ∑ x, r x := sum_le_sum_of_subset (subset_univ _)
      rw [compl_empty, ← hsum]; omega
    have hsA := sum_add_sum_compl A r
    have hsY := sum_add_sum_compl Y s
    have huA := hsumup r (fun v => (hup v).1) A
    have huY := hsumup s (fun v => (hup v).2) Y
    by_cases hYκ : #Y < κ
    · -- few columns
      have h3 : pairCount B A Y + pairCount B Aᶜ Y = ∑ y ∈ Y, #{x | B x y} := by
        rw [pairCount_eq_sum', pairCount_eq_sum', ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right),
          ← filter_union, union_compl]
      have h4 : (d : ℝ) * #Y ≤ pairCount B A Y + pairCount B Aᶜ Y := by
        have h5 : (d : ℝ) * #Y ≤ ((∑ y ∈ Y, #{x | B x y} : ℕ) : ℝ) := by
          push_cast
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun y _ => hin y
        rw [← h3] at h5
        exact_mod_cast h5
      have h5 := key #Y #Aᶜ (pairCount B Aᶜ Y) ((∑ v ∈ Aᶜ, r v : ℕ) : ℝ) (hcard Y hY)
        (by exact_mod_cast hYκ.le) (Nat.cast_nonneg _) (h1 Aᶜ Y)
        (hsumlow r (fun v hv => (hlow v hv).1) Aᶜ)
      have h6 : ((∑ v ∈ Y, s v : ℕ) : ℝ) ≤ pairCount B A Y + ((∑ v ∈ Aᶜ, r v : ℕ) : ℝ) := by
        have h7 : (0 : ℝ) ≤ pairCount B A Y := Nat.cast_nonneg _
        have h8 : (0 : ℝ) ≤ ((∑ v ∈ Aᶜ, r v : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases h5 with h5 | h5 <;> linarith
      have h7 : ∑ v ∈ Y, s v ≤ pairCount B A Y + ∑ v ∈ Aᶜ, r v := by exact_mod_cast h6
      omega
    by_cases hAκ : #A < κ
    · -- few rows
      have h3 : pairCount B A Y + pairCount B A Yᶜ = ∑ x ∈ A, #{y | B x y} := by
        rw [pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right),
          ← filter_union, union_compl]
      have h4 : (d : ℝ) * #A ≤ pairCount B A Y + pairCount B A Yᶜ := by
        have h5 : (d : ℝ) * #A ≤ ((∑ x ∈ A, #{y | B x y} : ℕ) : ℝ) := by
          push_cast
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun y _ => hout y
        rw [← h3] at h5
        exact_mod_cast h5
      have h5 := key #A #Yᶜ (pairCount B A Yᶜ) ((∑ v ∈ Yᶜ, s v : ℕ) : ℝ) (hcard A hA)
        (by exact_mod_cast hAκ.le) (Nat.cast_nonneg _) (by
          have := h1 A Yᶜ
          linarith) (hsumlow s (fun v hv => (hlow v hv).2) Yᶜ)
      have h6 : ((∑ v ∈ A, r v : ℕ) : ℝ) ≤ pairCount B A Y + ((∑ v ∈ Yᶜ, s v : ℕ) : ℝ) := by
        have h7 : (0 : ℝ) ≤ pairCount B A Y := Nat.cast_nonneg _
        have h8 : (0 : ℝ) ≤ ((∑ v ∈ Yᶜ, s v : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases h5 with h5 | h5 <;> linarith
      exact_mod_cast h6
    · push Not at hYκ hAκ
      have h3 := h2 A Y hAκ hYκ
      have h4 : (κ : ℝ) ≤ #Y := by exact_mod_cast hYκ
      have h5 : ((∑ v ∈ A, r v : ℕ) : ℝ) ≤ pairCount B A Y := by
        calc ((∑ v ∈ A, r v : ℕ) : ℝ) ≤ #A * E := huA
          _ ≤ #A * (β' * κ) := by gcongr
          _ ≤ #A * (β' * #Y) := by gcongr
          _ = β' * #A * #Y := by ring
          _ ≤ _ := h3
      have h6 : ∑ v ∈ A, r v ≤ pairCount B A Y := by exact_mod_cast h5
      omega)
  exact ⟨S, s1, fun v => by rw [s2, s3, hrs]⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
