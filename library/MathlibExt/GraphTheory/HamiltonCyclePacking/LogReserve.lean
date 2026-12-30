/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.RegularMain
public import MathlibExt.GraphTheory.HamiltonCyclePacking.WideStage

import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import Mathlib.Tactic

/-!
# A sparse reserve inside a sparse graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- On `n` vertices, a loopless pair set of maximum degree at most `Δ` has twice its size at most
`n Δ`. -/
theorem two_card_le_degrees {n : ℕ} {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag) {Δ : ℝ}
    (hΔ : ∀ v, (#{p | s(v, p) ∈ E} : ℝ) ≤ Δ) : 2 * (#E : ℝ) ≤ n * Δ := by
  classical
  have h1 : 2 * #E ≤ ∑ v : Fin n, #(pairsAt E v) := by
    have h2 : ∑ v : Fin n, #(pairsAt E v) = ∑ e ∈ E, #{v : Fin n | v ∈ e} := by
      simp only [pairsAt, card_filter]; exact sum_comm
    rw [h2, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he => ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
    have h3 : x ≠ y := fun h => hE _ he (by simpa using h)
    rw [← card_pair h3]
    refine card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [mem_insert, mem_singleton] at hv
    exact Sym2.mem_iff.mpr hv
  have h2 : ((2 * #E : ℕ) : ℝ) ≤ ((∑ v : Fin n, #(pairsAt E v) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  refine h2.trans ((sum_le_sum fun v _ => ?_).trans (le_of_eq (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])))
  rw [card_pairsAt]
  exact hΔ v

open Classical in
/-- Under the degree, cut, density and size hypotheses, `E₀` contains a wide reserve of maximum
degree at most `2ϱ Δ` with the stated large-cut bounds. -/
theorem exists_wide_reserve {n : ℕ} (hn : 0 < n) {E₀ : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {d Δ s ϱ δ δ₂ β τ t : ℝ} {Δ' : ℕ} (hE : ∀ e ∈ E₀, ¬ e.IsDiag)
    (hs0 : 0 < s) (hd0 : 0 < d) (hsd : s ≤ d) (hdΔ : d ≤ Δ) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hdeg : ∀ v ∉ X, s ≤ #{p | s(v, p) ∈ E₀})
    (hmax : ∀ v, (#{p | s(v, p) ∈ E₀} : ℝ) ≤ Δ) (hmax' : ∀ v, #{p | s(v, p) ∈ E₀} ≤ Δ')
    (hΔ'' : (Δ' : ℝ) ≤ 2 * Δ) (hup : UpperPairs (fun x y => s(x, y) ∈ E₀) β τ) (hβ : 0 ≤ β)
    (hlarge : ∀ A C : Finset (Fin n), δ₂ * n ≤ #A → δ₂ * n ≤ #C →
      9 / 10 * d / n * #A * #C ≤ (pairCount (fun x y => s(x, y) ∈ E₀) A C : ℝ) ∧
      (pairCount (fun x y => s(x, y) ∈ E₀) A C : ℝ) ≤ 11 / 10 * d / n * #A * #C)
    (hδ₂ : 0 < δ₂) (hδ : δ₂ ≤ δ)
    (n1 : 16 * ((Δ' : ℝ) * (2 : ℕ) + 1) * Real.exp (-((ϱ * s / 2) ^ 2 / (4 * (2 * ϱ * Δ)))) ≤ 1)
    (ht0 : 0 < t) (n2 : 4 * (n : ℝ) + 4 ≤ t ^ 2 / (4 * (ϱ * (n * Δ)))) (n3 : t ≤ 2 * (ϱ * (n * Δ)))
    (n4 : β * (δ₂ * n) + τ ≤ δ * (ϱ * s / 2)) (hτ : 0 ≤ τ) (n5 : 2 * t ≤ ϱ * d / 10 * δ₂ ^ 2 * n) :
    ∃ Ea ⊆ E₀, IsWide n Ea X (ϱ * s / 2) (4 * Δ / s) 1 δ ∧
      (∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 2 * ϱ * Δ) ∧
      ∀ A C : Finset (Fin n), δ₂ * n ≤ #A → δ₂ * n ≤ #C →
        (pairCount (fun x y => s(x, y) ∈ Ea) A C : ℝ) ≤ 2 * ϱ * d / n * #A * #C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ0 : 0 < Δ := by linarith
  have hE2 : ϱ * (#E₀ : ℝ) ≤ ϱ * (n * Δ) := by
    have h1 := two_card_le_degrees hE hmax
    have h2 : (0 : ℝ) ≤ #E₀ := Nat.cast_nonneg _
    gcongr
    linarith
  obtain ⟨Ea, h1, h2, h3⟩ := exists_balanced_subset (E := E₀) (ρ := ϱ) (M := 2 * ϱ * Δ)
    (t := ϱ * s / 2) hϱ0.le hϱ1 (by positivity) (by positivity) (by
      have h1 : ϱ * s ≤ ϱ * Δ := by gcongr; linarith
      have h2 : 0 < ϱ * Δ := by positivity
      linarith) (pairsAt E₀) (fun v => filter_subset _ _) (r := Δ') (m := 2)
    (fun v => by rw [card_pairsAt]; exact hmax' v) (by
      calc ϱ * (Δ' : ℝ) ≤ ϱ * (2 * Δ) := by gcongr
        _ = _ := by ring) (card_mem_pairsAt E₀) n1
    (fun S => ∀ A C : Finset (Fin n), |(#(S ∩ incPairs A C) : ℝ) - ϱ * #(E₀ ∩ incPairs A C)| < t)
    (by rw [Fintype.card_fin]; exact hn)
    (by
      rw [Fintype.card_fin]
      have h1 := pr_inc_pairs_le (n := n) (E := E₀) (t := t) 1 hϱ0.le hϱ1
        (by positivity : 0 < ϱ * (n * Δ)) hE2 ht0 n3 (by push_cast; linarith)
      rwa [Nat.cast_one, one_mul] at h1)
  have hEa : ∀ e ∈ Ea, ¬ e.IsDiag := fun e he => hE e (h1 he)
  have hdegEa : ∀ v, |(#{p | s(v, p) ∈ Ea} : ℝ) - ϱ * #{p | s(v, p) ∈ E₀}| < ϱ * s / 2 := by
    intro v
    have h4 := h2 v
    rwa [inter_pairsAt h1, card_pairsAt, card_pairsAt] at h4
  have hhi : ∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 2 * ϱ * Δ := by
    intro v
    have h4 := (abs_lt.mp (hdegEa v)).2
    have h5 : ϱ * (#{p | s(v, p) ∈ E₀} : ℝ) ≤ ϱ * Δ := by gcongr; exact hmax v
    have h6 : ϱ * s ≤ ϱ * Δ := by gcongr; linarith
    linarith
  have hRr : 4 * Δ / s * (ϱ * s / 2) = 2 * ϱ * Δ := by field_simp; ring
  -- pairs between large sets
  have hcount : ∀ A C : Finset (Fin n), |(pairCount (fun x y => s(x, y) ∈ Ea) A C : ℝ) -
      ϱ * pairCount (fun x y => s(x, y) ∈ E₀) A C| ≤ 2 * t := by
    intro A C
    rw [pairCount_eq_inc hEa, pairCount_eq_inc hE]
    have h4 := abs_lt.mp (h3 A C)
    have h5 := abs_lt.mp (h3 C A)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have hbig : ∀ A C : Finset (Fin n), δ₂ * n ≤ #A → δ₂ * n ≤ #C →
      2 * t ≤ ϱ * d / 10 / n * #A * #C := by
    intro A C hA hC
    refine n5.trans ?_
    calc ϱ * d / 10 * δ₂ ^ 2 * n = ϱ * d / 10 / n * (δ₂ * n) * (δ₂ * n) := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨Ea, h1, ⟨fun v => by rw [hRr]; exact hhi v, fun v hv => ?_, fun A C => ?_,
    fun A C hA hC => ?_⟩, hhi, fun A C hA hC => ?_⟩
  · have h4 := (abs_lt.mp (hdegEa v)).1
    have h5 : ϱ * s ≤ ϱ * (#{p | s(v, p) ∈ E₀} : ℝ) := by gcongr; exact hdeg v hv
    linarith
  · rw [hRr]
    have hmono : (pairCount (fun x y => s(x, y) ∈ Ea) A C : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ E₀) A C := by
      exact_mod_cast pairCount_mono (fun x y h => h1 h) A C
    have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
    have hpos : 0 ≤ 2 * ϱ * Δ / n * #A * #C := by positivity
    have hr0 : 0 ≤ δ * (ϱ * s / 2) := le_trans (by positivity) n4
    have hu := hup A C
    by_cases hA : δ₂ * n ≤ #A
    · by_cases hC : δ₂ * n ≤ #C
      · have h4 := (abs_le.mp (hcount A C)).2
        have h5 := (hlarge A C hA hC).2
        have h6 := hbig A C hA hC
        have h7 : ϱ * (pairCount (fun x y => s(x, y) ∈ E₀) A C : ℝ) ≤
            ϱ * (11 / 10 * d / n * #A * #C) := by gcongr
        have h8 : 2 * ϱ * d / n * #A * #C ≤ 2 * ϱ * Δ / n * #A * #C := by gcongr
        have h9 : 0 ≤ ϱ * d / n * #A * #C := by positivity
        have h10 : 0 ≤ δ * (ϱ * s / 2) * (#A + #C) := by positivity
        have e1 : ϱ * (11 / 10 * d / n * #A * #C) = 11 / 10 * (ϱ * d / n * #A * #C) := by ring
        have e2 : ϱ * d / 10 / n * #A * #C = 1 / 10 * (ϱ * d / n * #A * #C) := by ring
        have e3 : 2 * ϱ * d / n * #A * #C = 2 * (ϱ * d / n * #A * #C) := by ring
        linarith
      · push Not at hC
        have h4 : β * #A * #C ≤ β * (δ₂ * n) * #A := by
          calc β * #A * #C ≤ β * #A * (δ₂ * n) := by gcongr
            _ = _ := by ring
        have h5 : (β * (δ₂ * n) + τ) * #A ≤ δ * (ϱ * s / 2) * #A := by gcongr
        have h6 : τ * #C ≤ δ * (ϱ * s / 2) * #C := by
          gcongr
          have : 0 ≤ β * (δ₂ * n) := by positivity
          linarith
        linarith
    · push Not at hA
      have h4 : β * #A * #C ≤ β * (δ₂ * n) * #C := by gcongr
      have h5 : (β * (δ₂ * n) + τ) * #C ≤ δ * (ϱ * s / 2) * #C := by gcongr
      have h6 : τ * #A ≤ δ * (ϱ * s / 2) * #A := by
        gcongr
        have : 0 ≤ β * (δ₂ * n) := by positivity
        linarith
      linarith
  · have hA' : δ₂ * n ≤ #A := le_trans (by gcongr) hA
    have hC' : δ₂ * n ≤ #C := le_trans (by gcongr) hC
    have h4 := (abs_le.mp (hcount A C)).1
    have h5 := (hlarge A C hA' hC').1
    have h6 := hbig A C hA' hC'
    have h7 : ϱ * (9 / 10 * d / n * #A * #C) ≤
        ϱ * (pairCount (fun x y => s(x, y) ∈ E₀) A C : ℝ) := by gcongr
    have h8 : 1 * (ϱ * s / 2) / n * #A * #C ≤ 1 * (ϱ * d / 2) / n * #A * #C := by gcongr
    have h9 : 0 ≤ ϱ * d / n * #A * #C := by positivity
    have e1 : ϱ * (9 / 10 * d / n * #A * #C) = 9 / 10 * (ϱ * d / n * #A * #C) := by ring
    have e2 : ϱ * d / 10 / n * #A * #C = 1 / 10 * (ϱ * d / n * #A * #C) := by ring
    have e3 : 1 * (ϱ * d / 2) / n * #A * #C = 1 / 2 * (ϱ * d / n * #A * #C) := by ring
    linarith
  · have h4 := (abs_le.mp (hcount A C)).2
    have h5 := (hlarge A C hA hC).2
    have h6 := hbig A C hA hC
    have h7 : ϱ * (pairCount (fun x y => s(x, y) ∈ E₀) A C : ℝ) ≤
        ϱ * (11 / 10 * d / n * #A * #C) := by gcongr
    have h9 : 0 ≤ ϱ * d / n * #A * #C := by positivity
    have e1 : ϱ * (11 / 10 * d / n * #A * #C) = 11 / 10 * (ϱ * d / n * #A * #C) := by ring
    have e2 : ϱ * d / 10 / n * #A * #C = 1 / 10 * (ϱ * d / n * #A * #C) := by ring
    have e3 : 2 * ϱ * d / n * #A * #C = 2 * (ϱ * d / n * #A * #C) := by ring
    linarith

/- Counting in a sum type. -/
private theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    #{i | p i} = #{a | p (.inl a)} + #{b | p (.inr b)} := by
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]

open Classical in
/-- Under the stated separation, degree and size hypotheses, there is an orientation with both
degrees at least `k` everywhere and at least `k + s / 4` off `X`. -/
theorem exists_balanced_orientation {n k : ℕ} (hn : 0 < n) {G : Finset (Sym2 (Fin n))}
    {X : Finset (Fin n)} {s t M₂ : ℝ} {Δ' : ℕ} (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ G) (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ G} ≤ 1) (hs : 2 ≤ s)
    (hΔ0 : 0 < Δ') (hdegX : ∀ v, 2 * k ≤ #{p | s(v, p) ∈ G})
    (hdeg : ∀ v ∉ X, 2 * (k : ℝ) + 2 * s ≤ #{p | s(v, p) ∈ G})
    (hmax : ∀ v, #{p | s(v, p) ∈ G} ≤ Δ') (hsΔ : s ≤ 4 * Δ')
    (n1 : 16 * ((Δ' : ℝ) * (2 : ℕ) + 1) * Real.exp (-((s / 8) ^ 2 / (4 * (1 / 2 * Δ')))) ≤ 1)
    (ht0 : 0 < t) (hM : (#G : ℝ) ≤ M₂) (n2 : 5 * (n : ℝ) + 4 ≤ t ^ 2 / (4 * (1 / 2 * M₂)))
    (n3 : t ≤ M₂) :
    ∃ B : Fin n → Fin n → Prop, Orients B G ∧ (∀ v, k ≤ #{y | B v y}) ∧ (∀ v, k ≤ #{x | B x v}) ∧
      (∀ v ∉ X, (k : ℝ) + s / 4 ≤ #{y | B v y}) ∧ (∀ v ∉ X, (k : ℝ) + s / 4 ≤ #{x | B x v}) ∧
      ∀ A C : Finset (Fin n), 1 / 2 * (pairCount (fun x y => s(x, y) ∈ G ∧ x ∉ X ∧ y ∉ X) A C : ℝ) -
        2 * t ≤ pairCount B A C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM₂ : 0 < M₂ := by linarith
  obtain ⟨G', hG'⟩ : ∃ G' : Finset (Sym2 (Fin n)), G' = {e ∈ G | ∀ x ∈ e, x ∉ X} := ⟨_, rfl⟩
  have hG'G : G' ⊆ G := by rw [hG']; exact filter_subset _ _
  have hG'd : ∀ e ∈ G', ¬ e.IsDiag := fun e he => hG e (hG'G he)
  have hmem : ∀ x y, s(x, y) ∈ G' ↔ s(x, y) ∈ G ∧ x ∉ X ∧ y ∉ X := by
    intro x y
    simp only [hG', mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  obtain ⟨up, hup⟩ : ∃ up : Fin n → Finset (Sym2 (Fin n)), ∀ v, up v = G' ∩ incPairs {v} univ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨dn, hdn⟩ : ∃ dn : Fin n → Finset (Sym2 (Fin n)), ∀ v, dn v = G' ∩ incPairs univ {v} :=
    ⟨_, fun _ => rfl⟩
  have hsplit : ∀ v, #(up v) + #(dn v) = #{p | s(v, p) ∈ G'} := by
    intro v
    rw [hup, hdn, ← pairCount_eq_inc hG'd {v} univ, pairCount_eq_sum, sum_singleton]
    congr!
  let T : Fin n ⊕ Fin n → Finset (Sym2 (Fin n)) := Sum.elim up dn
  have hdegG' : ∀ v, #{p | s(v, p) ∈ G'} ≤ Δ' := fun v =>
    (card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _, hG'G (mem_filter.mp hp).2⟩).trans (hmax v)
  have hTm : ∀ e, #{i | e ∈ T i} ≤ 2 := by
    intro e
    rw [card_filter_sum]
    simp only [T, Sum.elim_inl, Sum.elim_inr]
    have h1 : #{v | e ∈ up v} ≤ 1 := by
      refine card_le_one.mpr fun v hv w hw => ?_
      replace hv := (mem_filter.mp hv).2
      replace hw := (mem_filter.mp hw).2
      simp only [hup] at hv hw
      obtain ⟨a, ha, ha'⟩ := mem_image.mp (mem_inter.mp hv).2
      obtain ⟨b, hb, hb'⟩ := mem_image.mp (mem_inter.mp hw).2
      obtain ⟨a1, a2⟩ := mem_filter.mp ha
      obtain ⟨b1, b2⟩ := mem_filter.mp hb
      have a3 := mem_singleton.mp (mem_product.mp a1).1
      have b3 := mem_singleton.mp (mem_product.mp b1).1
      rcases Sym2.eq_iff.mp (ha'.trans hb'.symm) with ⟨h, -⟩ | ⟨h, h'⟩
      · rw [← a3, ← b3, h]
      · rw [h, h'] at a2; exact absurd a2 (lt_asymm b2)
    have h2 : #{v | e ∈ dn v} ≤ 1 := by
      refine card_le_one.mpr fun v hv w hw => ?_
      replace hv := (mem_filter.mp hv).2
      replace hw := (mem_filter.mp hw).2
      simp only [hdn] at hv hw
      obtain ⟨a, ha, ha'⟩ := mem_image.mp (mem_inter.mp hv).2
      obtain ⟨b, hb, hb'⟩ := mem_image.mp (mem_inter.mp hw).2
      obtain ⟨a1, a2⟩ := mem_filter.mp ha
      obtain ⟨b1, b2⟩ := mem_filter.mp hb
      have a3 := mem_singleton.mp (mem_product.mp a1).2
      have b3 := mem_singleton.mp (mem_product.mp b1).2
      rcases Sym2.eq_iff.mp (ha'.trans hb'.symm) with ⟨-, h⟩ | ⟨h, h'⟩
      · rw [← a3, ← b3, h]
      · rw [h, h'] at a2; exact absurd a2 (lt_asymm b2)
    exact Nat.add_le_add h1 h2
  obtain ⟨S, h1, h2, h3⟩ := exists_balanced_subset (E := G') (ρ := 1 / 2) (M := 1 / 2 * Δ')
    (t := s / 8) (by norm_num) (by norm_num) (by positivity) (by linarith) (by linarith) T
    (by
      rintro (v | v)
      · simp only [T, Sum.elim_inl, hup]; exact inter_subset_left
      · simp only [T, Sum.elim_inr, hdn]; exact inter_subset_left) (r := Δ') (m := 2)
    (by
      rintro (v | v)
      · have := hsplit v; have := hdegG' v; simp only [T, Sum.elim_inl]; omega
      · have := hsplit v; have := hdegG' v; simp only [T, Sum.elim_inr]; omega) le_rfl hTm n1
    (fun S => ∀ A C : Finset (Fin n), |(#(S ∩ incPairs A C) : ℝ) -
      1 / 2 * #(G' ∩ incPairs A C)| < t)
    (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
    (by
      rw [Fintype.card_sum, Fintype.card_fin]
      have h1 := pr_inc_pairs_le (n := n) (E := G') (ρ := 1 / 2) (t := t) 2 (by norm_num)
        (by norm_num) (by positivity : 0 < 1 / 2 * M₂) (by
          have : (#G' : ℝ) ≤ #G := by exact_mod_cast card_le_card hG'G
          linarith) ht0 (by linarith) (by push_cast; linarith)
      refine h1.trans (le_of_eq ?_)
      push_cast; ring_nf)
  -- half of the pairs at the vertices of `X` go out
  have hO : ∀ x : Fin n, ∃ O ⊆ ({p | s(x, p) ∈ G} : Finset (Fin n)), #O = #{p | s(x, p) ∈ G} / 2 :=
    fun x => exists_subset_card_eq (Nat.div_le_self _ _)
  choose O hO1 hO2 using hO
  have hOm : ∀ x y, y ∈ O x → s(x, y) ∈ G := fun x y h => (mem_filter.mp (hO1 x h)).2
  let B₀ : Fin n → Fin n → Prop := fun x y => (x < y ∧ s(x, y) ∈ S) ∨
    (y < x ∧ s(x, y) ∈ G' ∧ s(x, y) ∉ S)
  obtain ⟨B, hBd⟩ : ∃ B : Fin n → Fin n → Prop, ∀ x y, B x y ↔ B₀ x y ∨ (x ∈ X ∧ y ∈ O x) ∨
      (y ∈ X ∧ s(x, y) ∈ G ∧ x ∉ O y) := ⟨_, fun _ _ => Iff.rfl⟩
  have hB₀ : ∀ x y, B₀ x y → s(x, y) ∈ G' := by
    rintro x y (⟨-, h⟩ | ⟨-, h, -⟩)
    · exact h1 h
    · exact h
  have hBG : Orients B G := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩ <;> simp only [hBd]
    · rintro (h | ⟨-, h⟩ | ⟨-, h, -⟩)
      · exact hG'G (hB₀ x y h)
      · exact hOm x y h
      · exact h
    · rintro (h | ⟨hx, h⟩ | ⟨hy, h, h'⟩) (h4 | ⟨hy', h4⟩ | ⟨hx', h4, h4'⟩)
      · rcases h with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩ <;> rcases h4 with ⟨h8, h9⟩ | ⟨h8, h9, h10⟩
        · exact lt_asymm h5 h8
        · rw [Sym2.eq_swap] at h10; exact h10 h6
        · rw [Sym2.eq_swap] at h9; exact h7 h9
        · exact lt_asymm h5 h8
      · exact ((hmem x y).mp (hB₀ x y h)).2.2 hy'
      · exact ((hmem x y).mp (hB₀ x y h)).2.1 hx'
      · exact ((hmem y x).mp (hB₀ y x h4)).2.2 hx
      · exact hXX x hx y hy' (hOm x y h)
      · exact h4' h
      · exact ((hmem y x).mp (hB₀ y x h4)).2.1 hy
      · exact h' h4
      · exact hXX x hx' y hy h
  -- the vertices of `X`
  have hXout : ∀ v ∈ X, k ≤ #{y | B v y} ∧ k ≤ #{x | B x v} := by
    intro v hv
    have h4 := hdegX v
    have h5 := hO2 v
    constructor
    · refine le_trans (by omega) (card_le_card (s := O v) fun y hy => mem_filter.mpr
        ⟨mem_univ _, (hBd _ _).mpr (.inr (.inl ⟨hv, hy⟩))⟩)
    · have h6 : #(({p | s(v, p) ∈ G} : Finset (Fin n)) \ O v) ≤ #{x | B x v} := by
        refine card_le_card fun y hy => ?_
        obtain ⟨h7, h8⟩ := mem_sdiff.mp hy
        have h9 := (mem_filter.mp h7).2
        rw [Sym2.eq_swap] at h9
        exact mem_filter.mpr ⟨mem_univ _, (hBd _ _).mpr (.inr (.inr ⟨hv, h9, h8⟩))⟩
      rw [card_sdiff_of_subset (hO1 v)] at h6
      omega
  -- the other vertices
  have hdegv : ∀ v ∉ X, 2 * (k : ℝ) + 2 * s - 1 ≤ #(up v) + #(dn v) := by
    intro v hv
    have h4 : #{p | s(v, p) ∈ G} ≤ #{p | s(v, p) ∈ G'} + #{x ∈ X | s(x, v) ∈ G} := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      have h5 := (mem_filter.mp hp).2
      by_cases h6 : p ∈ X
      · rw [Sym2.eq_swap] at h5; exact mem_union_right _ (mem_filter.mpr ⟨h6, h5⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (hmem v p).mpr ⟨h5, hv, h6⟩⟩)
    have h5 := hX1 v
    have h6 := hsplit v
    have h7 : #{p | s(v, p) ∈ G} ≤ #(up v) + #(dn v) + 1 := by omega
    have h8 : (#{p | s(v, p) ∈ G} : ℝ) ≤ #(up v) + #(dn v) + 1 := by exact_mod_cast h7
    linarith [hdeg v hv]
  have hupS : ∀ v, |(#(S ∩ up v) : ℝ) - 1 / 2 * #(up v)| < s / 8 := fun v => h2 (.inl v)
  have hdnS : ∀ v, |(#(S ∩ dn v) : ℝ) - 1 / 2 * #(dn v)| < s / 8 := fun v => h2 (.inr v)
  have hSup : ∀ A C, S ∩ (G' ∩ incPairs A C) = S ∩ incPairs A C := fun A C => by
    rw [← inter_assoc, inter_eq_left.mpr h1]
  have hcountB : ∀ A C : Finset (Fin n), #(S ∩ incPairs A C) + #((G' \ S) ∩ incPairs C A) ≤
      pairCount B A C := by
    intro A C
    rw [← card_inc_filter, ← card_dec_filter, ← card_union_of_disjoint]
    · refine card_le_card fun a ha => ?_
      rw [mem_union, mem_filter, mem_filter] at ha
      rcases ha with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
      · exact mem_filter.mpr ⟨h4, (hBd _ _).mpr (.inl (.inl ⟨h5, h6⟩))⟩
      · obtain ⟨h7, h8⟩ := mem_sdiff.mp h6
        exact mem_filter.mpr ⟨h4, (hBd _ _).mpr (.inl (.inr ⟨h5, h7, h8⟩))⟩
    · rw [disjoint_left]
      intro a ha ha'
      exact lt_asymm (mem_filter.mp ha).2.1 (mem_filter.mp ha').2.1
  have hsd : ∀ A C : Finset (Fin n), (#((G' \ S) ∩ incPairs A C) : ℝ) =
      #(G' ∩ incPairs A C) - #(S ∩ incPairs A C) := by
    intro A C
    have h4 : (G' \ S) ∩ incPairs A C = (G' ∩ incPairs A C) \ (S ∩ incPairs A C) := by
      ext e; simp only [mem_inter, mem_sdiff]; tauto
    have h5 : S ∩ incPairs A C ⊆ G' ∩ incPairs A C := inter_subset_inter_right h1
    rw [h4, card_sdiff_of_subset h5, Nat.cast_sub (card_le_card h5)]
  have hout : ∀ v ∉ X, (k : ℝ) + s / 4 ≤ #{y | B v y} := by
    intro v hv
    have h4 := hcountB {v} univ
    have h5 : pairCount B {v} univ = #{y | B v y} := by
      rw [pairCount_eq_sum, sum_singleton]
    have h6 : ((#(S ∩ incPairs {v} univ) + #((G' \ S) ∩ incPairs univ {v}) : ℕ) : ℝ) ≤
        #{y | B v y} := by rw [← h5]; exact_mod_cast h4
    push_cast at h6
    rw [hsd] at h6
    have h7 := abs_lt.mp (hupS v)
    have h8 := abs_lt.mp (hdnS v)
    simp only [hup, hdn, hSup] at h7 h8
    have h9 := hdegv v hv
    simp only [hup, hdn] at h9
    linarith
  have hin : ∀ v ∉ X, (k : ℝ) + s / 4 ≤ #{x | B x v} := by
    intro v hv
    have h4 := hcountB univ {v}
    have h5 : pairCount B univ {v} = #{x | B x v} := by
      rw [pairCount_eq_sum', sum_singleton]
    have h6 : ((#(S ∩ incPairs univ {v}) + #((G' \ S) ∩ incPairs {v} univ) : ℕ) : ℝ) ≤
        #{x | B x v} := by rw [← h5]; exact_mod_cast h4
    push_cast at h6
    rw [hsd] at h6
    have h7 := abs_lt.mp (hupS v)
    have h8 := abs_lt.mp (hdnS v)
    simp only [hup, hdn, hSup] at h7 h8
    have h9 := hdegv v hv
    simp only [hup, hdn] at h9
    linarith
  have hge : ∀ {a b : ℕ}, (a : ℝ) + s / 4 ≤ b → a ≤ b := fun {a b} h => by
    have : (a : ℝ) ≤ b := by linarith
    exact_mod_cast this
  refine ⟨B, hBG, fun v => ?_, fun v => ?_, hout, hin, fun A C => ?_⟩
  · by_cases hv : v ∈ X
    · exact (hXout v hv).1
    · exact hge (hout v hv)
  · by_cases hv : v ∈ X
    · exact (hXout v hv).2
    · exact hge (hin v hv)
  · have h4 : ((#(S ∩ incPairs A C) + #((G' \ S) ∩ incPairs C A) : ℕ) : ℝ) ≤ pairCount B A C := by
      exact_mod_cast hcountB A C
    push_cast at h4
    rw [hsd] at h4
    have h5 := abs_lt.mp (h3 A C)
    have h6 := abs_lt.mp (h3 C A)
    have h7 : pairCount (fun x y => s(x, y) ∈ G ∧ x ∉ X ∧ y ∉ X) A C =
        #(G' ∩ incPairs A C) + #(G' ∩ incPairs C A) := by
      rw [← pairCount_eq_inc hG'd]
      congr 1
      ext x y
      exact (hmem x y).symm
    rw [h7]
    push_cast
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
