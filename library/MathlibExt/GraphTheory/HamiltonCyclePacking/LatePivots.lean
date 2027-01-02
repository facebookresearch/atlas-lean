/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Rotator
public import MathlibExt.GraphTheory.HamiltonCyclePacking.SparsePivots

import Mathlib.Tactic

/-!
# Pivots when the designated arcs have small total load
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {n r : ℕ} {R θ ρ : ℝ} {Ea T F : Finset (Sym2 (Fin n))} {X S J : Finset (Fin n)}

/-- Cut estimates for a rotation reserve. -/
structure LateCuts (Ea : Finset (Sym2 (Fin n))) (R θ ρ : ℝ) : Prop where
  nd : ∀ e ∈ Ea, ¬ e.IsDiag
  up : UpperPairs (fun x y => s(x, y) ∈ Ea) (4 * R / n) (ρ * (θ * R) / 10000)
  large : ∀ H C : Finset (Fin n), θ * n / 2000 ≤ #H → θ * n / 200 ≤ #C →
    R / (2 * n) * #H * #C ≤ (pairCount (fun x y => s(x, y) ∈ Ea) H C : ℝ)

/- A large cut still contains many pairs when the loss into the pivots is small outside `J`. -/
private theorem LateCuts.residual (h : LateCuts Ea R θ ρ) (hR : 0 < R) (hθ : 0 < θ) (hn : 0 < n)
    (hj : (#J : ℝ) ≤ θ * n / 10000)
    (ht : ∀ v ∉ X, v ∉ J → (#{p ∈ S \ J | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ θ * R / 5000)
    (H C : Finset (Fin n)) (hx : ∀ v ∈ H, v ∉ X) (hc : C ⊆ S)
    (hH : θ * n / 1000 ≤ #H) (hC : θ * n / 100 ≤ #C) :
    θ * R * (θ * n) / 10 ^ 6 ≤ (pairCount (fun x y => s(x, y) ∈ Ea \ T) H C : ℝ) := by
  classical
  have hh (A : Finset (Fin n)) : (#A : ℝ) ≤ #(A \ J) + (#J : ℝ) := by
    have := le_card_sdiff J A
    exact_mod_cast (show #A ≤ #(A \ J) + #J by omega)
  have hH' : θ * n / 2000 ≤ #(H \ J) := by linarith [hh H]
  have hC' : θ * n / 200 ≤ #(C \ J) := by linarith [hh C]
  have hu : (pairCount (fun x y => s(x, y) ∈ Ea) (H \ J) (C \ J) : ℝ) ≤
      pairCount (fun x y => s(x, y) ∈ Ea \ T) (H \ J) (C \ J) + #(H \ J) * (θ * R / 5000) := by
    rw [pairCount_eq_sum, pairCount_eq_sum]
    push_cast
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv, hv'⟩ := mem_sdiff.mp hv
    have h1 : #{p ∈ C \ J | s(v, p) ∈ Ea} ≤ #{p ∈ C \ J | s(v, p) ∈ Ea \ T} +
        #{p ∈ S \ J | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      obtain ⟨hp, hp'⟩ := mem_filter.mp hp
      by_cases h2 : s(v, p) ∈ T
      · exact mem_union_right _ (mem_filter.mpr ⟨sdiff_subset_sdiff hc Subset.rfl hp, hp', h2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨hp', h2⟩⟩)
    refine le_trans ?_ (add_le_add_right (ht v (hx v hv) hv') _)
    convert Nat.cast_le (α := ℝ) |>.mpr h1 using 1 <;> push_cast <;> congr!
  have hm : pairCount (fun x y => s(x, y) ∈ Ea \ T) (H \ J) (C \ J) ≤
      pairCount (fun x y => s(x, y) ∈ Ea \ T) H C :=
    by
      have sub (P : Fin n → Fin n → Prop) : pairCount P (H \ J) (C \ J) ≤ pairCount P H C :=
        card_le_card (filter_subset_filter _ (product_subset_product sdiff_subset sdiff_subset))
      exact sub _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : θ * R / 400 * #(H \ J) ≤ R / (2 * n) * #(H \ J) * #(C \ J) := by
    calc θ * R / 400 * #(H \ J) = R / (2 * n) * #(H \ J) * (θ * n / 200) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h1 := h.large _ _ hH' hC'
  have h2 := mul_le_mul_of_nonneg_left hH' (show 0 ≤ θ * R by positivity)
  linarith [Nat.cast_le (α := ℝ) |>.mpr hm, show 0 < θ * R * (θ * n) by positivity]

/-- Numerical requirements for a pivot set and a small rotator. -/
structure PivotSize (n r d₁ m s : ℕ) (R θ ρ lam g c : ℝ) : Prop extends ThinSize n r θ ρ R where
  lam0 : 0 < lam
  d0 : 0 < d₁
  r0 : 0 < r
  d1 : (d₁ : ℝ) ≤ 35 / 100 * R
  dc : 4 * c ≤ (1 / 10) ^ 2 * (θ * d₁)
  mc : 4 * c ≤ (1 / 10) ^ 2 * (θ * (R / 10000))
  loc : 8 * ((r : ℝ) * (3 * r) + 1) * Real.exp (-c) ≤ 1
  ml : θ * R / 4 ≤ m
  mh : (m : ℝ) + 2 ≤ (1 - 1 / 10) * (θ * d₁)
  sl : θ * n / 10 ≤ s
  sh : (s : ℝ) * r ≤ ((n : ℝ) - n / 100) * ((1 - 1 / 10) * (θ * d₁))
  pot : Real.exp (3 * θ * Real.exp (2 * lam)) ≤ g * (1 - 12 * (3 * r) * Real.exp (-c))
  exp : 12 * (3 * (r : ℝ)) * Real.exp (-c) < 1

/-- Under the late-stage size, separation and load hypotheses, there are good pivots and a rotator
on at most `2ρ R n` unused pairs with threshold `(θ n)² / 10 ^ 5`. -/
theorem exists_late_pivots {d m s : ℕ} {lam g c : ℝ} {L : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (hs : PivotSize n r d m s R θ ρ lam g c) (h : LateCuts Ea R θ ρ)
    (hr : ∀ v, #{p | s(v, p) ∈ Ea} ≤ r) (hx : (#X : ℝ) ≤ n / 100)
    (hj : (#J : ℝ) ≤ θ * n / 10000)
    (hl : ∀ v ∉ X, d ≤ #{p | (s(v, p) ∈ Ea ∧ s(v, p) ∉ T) ∧ p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X})
    (hu : ∀ v ∉ X, v ∉ J → (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ R / 10000) :
    ∃ S, GoodPivots Ea X T σ L lam g m s n S ∧
      ∃ Q ⊆ Ea \ T, (#Q : ℝ) ≤ 2 * ρ * R * n ∧ Rotator X S Q ((θ * n) ^ 2 / 10 ^ 5) := by
  classical
  let F := Ea.filter fun e => e ∉ T ∨ ∀ v ∈ e, v ∉ J
  have hF : F ⊆ Ea := filter_subset _ _
  have hfe : ∀ e ∈ Ea, e ∉ T → e ∈ F := fun _ he ht => mem_filter.mpr ⟨he, .inl ht⟩
  have hR := hs.pos
  have hθ := hs.th0
  have hr' : ∀ v, #{p | s(v, p) ∈ F} ≤ r := fun v => (card_le_card
    fun p hp => mem_filter.mpr ⟨mem_univ _, hF (mem_filter.mp hp).2⟩).trans (hr v)
  have hd : ∀ v ∉ X, d ≤ #{p | (s(v, p) ∈ F ∧ s(v, p) ∉ T) ∧ p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X} := by
    intro v hv
    refine (hl v hv).trans (card_le_card fun p hp => ?_)
    obtain ⟨hp, ⟨h1, h2⟩, h3⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, ⟨hfe _ h1 h2, h2⟩, h3⟩
  have hd' : ∀ v ∉ X, d ≤ #{p | s(v, p) ∈ F ∧ p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X} := by
    intro v hv
    refine (hd v hv).trans (card_le_card fun p hp => ?_)
    obtain ⟨hp, ⟨h1, -⟩, h3⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, h1, h3⟩
  have hu' : ∀ v ∉ X, (#{p | s(v, p) ∈ F ∧ s(v, p) ∈ T} : ℝ) ≤ R / 10000 := by
    intro v hv
    by_cases hvj : v ∈ J
    · rw [filter_false_of_mem, card_empty, Nat.cast_zero]
      · positivity
      · rintro p _ ⟨h1, h2⟩
        exact ((mem_filter.mp h1).2.resolve_left (not_not.mpr h2)) v (Sym2.mem_mk_left _ _) hvj
    · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hu v hv hvj)
      intro p hp
      obtain ⟨hp, h1, h2⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, hF h1, h2⟩
  have sh : (s : ℝ) * r ≤ ((n : ℝ) - #X) * ((1 - 1 / 10) * (θ * d)) := by
    refine hs.sh.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact mul_nonneg (by norm_num) (by positivity)
  obtain ⟨S, hS⟩ := exists_good_pivots (σ := σ) (L := L) hs.lam0.le hθ hs.th1
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) (by positivity : 0 < R / 10000)
    hs.d0 hs.r0 hr' hd' le_rfl hd hu' hs.dc hs.mc hs.loc hs.mh sh hs.pot hs.exp
  have low : ∀ v ∉ X, m + 2 ≤ #{p ∈ S | s(v, p) ∈ Ea ∧ s(v, p) ∉ T} := by
    intro v hv
    refine (hS.low v hv).trans (card_le_card fun p hp => ?_)
    obtain ⟨hp, h1, h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, hF h1, h2⟩
  refine ⟨S, ⟨hS.size, hS.act, low, fun v _ => ?_, hS.pot⟩, ?_⟩
  · exact Nat.cast_le.mpr ((card_filter_le _ _).trans (by simpa using card_le_univ S))
  have ht : ∀ v ∉ X, v ∉ J → (#{p ∈ S \ J | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ θ * R / 5000 := by
    intro v hv hvj
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((hS.high v hv).trans ?_)
    · intro p hp
      obtain ⟨hp, h1, h2⟩ := mem_filter.mp hp
      obtain ⟨hp, hpj⟩ := mem_sdiff.mp hp
      refine mem_filter.mpr ⟨hp, mem_filter.mpr ⟨h1, .inr ?_⟩, h2⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · linarith [mul_pos hθ hR]
  refine exists_rotator hs.toThinSize (fun e he => h.nd e (mem_sdiff.mp he).1)
    (fun v => (card_le_card fun p hp => mem_filter.mpr
      ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hp).2).1⟩).trans (hr v))
    (hs.sl.trans (Nat.cast_le.mpr hS.size)) (fun v hv => ?_)
    (h.up.mono fun _ _ h' => (mem_sdiff.mp h').1) (h.residual hR hθ hs.n0 hj ht)
  refine hs.ml.trans (Nat.cast_le.mpr (le_trans (by omega : m ≤ m + 2) ((low v hv).trans ?_)))
  exact card_le_card fun p hp => mem_filter.mpr
    ⟨(mem_filter.mp hp).1, mem_sdiff.mpr (mem_filter.mp hp).2⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
