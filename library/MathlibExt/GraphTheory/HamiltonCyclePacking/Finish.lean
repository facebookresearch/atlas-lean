/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.StockLaw
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LateNumbers

import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import MathlibExt.GraphTheory.HamiltonCyclePacking.Piece
import MathlibExt.GraphTheory.HamiltonCyclePacking.RandomSpread
import Mathlib.Tactic

/-!
# Resilience of degree correction and a chain ending with sparse reserves
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {G J W B : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}

private theorem even₂_after_loss {q κ L : ℝ} (h : Even₂ n q κ J) (hq : 0 ≤ q)
    (hb : ∀ v, (#{p | s(v, p) ∈ B} : ℝ) ≤ L) (hnd : ∀ e ∈ B, ¬ e.IsDiag)
    (h1 : L ≤ q * ((n : ℝ) - 1) / 8) (h2 : n * L ≤ q * κ ^ 2 / 8) :
    Even₂ n (q / 2) κ (J \ B) := by
  classical
  have aux (T : Finset (Sym2 (Fin n))) (ht : q / 2 * #T ≤ (#(J ∩ T) : ℝ))
      (hc : (#(B ∩ T) : ℝ) ≤ q / 4 * #T) : q / 2 / 2 * #T ≤ (#((J \ B) ∩ T) : ℝ) := by
    have hs : J ∩ T ⊆ (J \ B) ∩ T ∪ B ∩ T := by
      intro e he
      simp only [mem_inter, mem_union, mem_sdiff] at he ⊢
      tauto
    have h3 : (#(J ∩ T) : ℝ) ≤ #((J \ B) ∩ T) + (#(B ∩ T) : ℝ) := by
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    linarith
  constructor
  · intro T ht
    refine aux T (h.1 T ht) ?_
    have hl : 3 / 8 * κ ^ 2 ≤ #T := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hp).2
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (inter_subset_left (s₁ := B) (s₂ := T)))
    linarith [two_card_le_degrees hnd hb, mul_le_mul_of_nonneg_left hl hq,
      mul_nonneg hq (sq_nonneg κ)]
  · intro T ht
    refine aux T (h.2 T ht) ?_
    have h3 : ((n : ℝ) - 1) / 2 ≤ #T := (mem_filter.mp ht).2
    have h4 : ∃ v, ∀ e ∈ T, v ∈ e := by
      rcases mem_union.mp (mem_filter.mp ht).1 with h4 | h4
      · obtain ⟨v, -, rfl⟩ := mem_image.mp h4
        refine ⟨v, fun e he => ?_⟩
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp he
        have hx : x = v := mem_singleton.mp (mem_product.mp (mem_filter.mp hxy).1).1
        rw [hx]; exact Sym2.mem_mk_left _ _
      · obtain ⟨v, -, rfl⟩ := mem_image.mp h4
        refine ⟨v, fun e he => ?_⟩
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp he
        have hy : y = v := mem_singleton.mp (mem_product.mp (mem_filter.mp hxy).1).2
        rw [hy]; exact Sym2.mem_mk_right _ _
    obtain ⟨v, hv⟩ := h4
    have h5 : B ∩ T ⊆ pairsAt B v := fun e he => mem_filter.mpr
      ⟨(mem_inter.mp he).1, hv e (mem_inter.mp he).2⟩
    have h6 := Nat.cast_le (α := ℝ) |>.mpr (card_le_card h5)
    rw [card_pairsAt] at h6
    linarith [hb v, mul_le_mul_of_nonneg_left h3 hq]

/-- Removing non-diagonal pairs of maximum degree at most `L` preserves a corrector with `q` halved
when `q ≥ 0`, `8 L ≤ q (n - 1)` and `8 n L ≤ q κ²`. -/
theorem IsCorrector.after_loss {q β τ L : ℝ} {κ : ℕ} (h : IsCorrector n J q β τ κ)
    (hq : 0 ≤ q) (hb : ∀ v, (#{p | s(v, p) ∈ B} : ℝ) ≤ L) (hnd : ∀ e ∈ B, ¬ e.IsDiag)
    (h1 : L ≤ q * ((n : ℝ) - 1) / 8) (h2 : n * L ≤ q * (κ : ℝ) ^ 2 / 8) :
    IsCorrector n (J \ B) (q / 2) β τ κ := by
  obtain ⟨up, S, hs, h3, h4⟩ := h
  refine ⟨up.mono fun x y h => (mem_sdiff.mp h).1, S \ B, sdiff_subset_sdiff hs Subset.rfl,
    even₂_after_loss h3 hq hb hnd h1 h2, ?_⟩
  rw [show (J \ B) \ (S \ B) = (J \ S) \ B by ext; simp only [mem_sdiff]; tauto]
  exact even₂_after_loss h4 hq hb hnd h1 h2

/-- Under the stated inclusion, degree and size hypotheses, a corrector supplies pairs outside `P`
and `B` that complete `P` to degree `2c` at each vertex. -/
theorem IsCorrector.top_up {q β τ : ℝ} {κ c : ℕ} {R : ℝ} {P : Finset (Sym2 (Fin n))}
    (h : IsCorrector n (J \ (P ∪ B)) q β τ κ) (hj : J ⊆ completeBoard n) (hp : P ⊆ J)
    (hq : 0 < q) (hκ : 4 ≤ κ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hn : 0 < n) (hr : 1000 ≤ R)
    (hhi : ∀ v, (#{u | s(v, u) ∈ P} : ℝ) ≤ 102 / 100 * R)
    (hc : 104 / 100 * R ≤ 2 * (c : ℝ)) (hc' : 2 * (c : ℝ) ≤ 11 / 10 * R)
    (h1 : R ≤ 3 / 16 * q * κ) (h2 : 201 * (β * κ + τ) + R + τ ≤ q * ((n : ℝ) - 1) / 4) :
    ∃ Y ⊆ J \ (P ∪ B), ∀ v, #{u | s(v, u) ∈ P ∪ Y} = 2 * c := by
  let f := fun v => 2 * c - #{u | s(v, u) ∈ P}
  have he (v) : f v + #{u | s(v, u) ∈ P} = 2 * c := by
    apply Nat.sub_add_cancel
    exact Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith [hhi v])
  have hf : Even (∑ v, f v) := by
    have h' : (∑ v, f v) + (∑ v, #{u | s(v, u) ∈ P}) = ∑ _v : Fin n, 2 * c := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => he v
    have h3 := even_sum_degrees (C := P) (fun _ he => not_isDiag_of_mem_completeBoard (hj (hp he)))
    have h4 : Even (∑ _v : Fin n, 2 * c) := by
      rw [sum_const, smul_eq_mul]; exact (even_two_mul c).mul_left _
    rw [← h', Nat.even_add] at h4
    exact h4.mpr h3
  have he' (v) : (f v : ℝ) + #{u | s(v, u) ∈ P} = 2 * (c : ℝ) := by exact_mod_cast he v
  obtain ⟨S, hs, h3, h4⟩ := h.halves
  have hr' : 0 < R := by linarith
  obtain ⟨Y, hy, hy'⟩ := exists_removal_set hs hq hκ h3 h4 h.up hβ hτ hf
    (x₀ := ⟨0, hn⟩) (show 0 < R / 200 by positivity) (fun v _ => by linarith [he' v, hhi v])
    (fun v => by linarith [he' v, Nat.cast_nonneg (α := ℝ) #{u | s(v, u) ∈ P}]) h1 (by
      rw [show R / (R / 200) = 200 by field_simp]
      linarith)
  have hd : Disjoint P Y := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hy h2)).2
    (mem_union_left _ h1)
  exact ⟨Y, hy, fun v => by rw [card_nbr_union hd, hy', add_comm, he]⟩

/-- A suffix of the decomposition, valid for every regular input in `G` avoiding `F`. -/
structure Finishes (G F : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (A a k : ℕ) : Prop where
  input : a ≤ k
  min : ∀ v, 2 * (k - a) ≤ #{u | s(v, u) ∈ F}
  max : ∀ v, #{u | s(v, u) ∈ F} ≤ 2 * (k - a) + 4 * A
  atX : ∀ v ∈ X, #{u | s(v, u) ∈ F} = 2 * (k - a)
  pack : ∀ W ⊆ G, Disjoint W F → (∀ v, #{u | s(v, u) ∈ W} = 2 * a) → HasCycles (W ∪ F) k

/-- For `n ≥ 3`, a `2c`-regular stage disjoint from the finishing reserve that packs `a` cycles
with every disjoint `2a`-regular input in `G` extends the finish from `k` to `a + k` cycles. -/
theorem Finishes.cons {F P : Finset (Sym2 (Fin n))} {A a c k : ℕ} (hn : 3 ≤ n)
    (h : Finishes G F X A c k) (hp : P ⊆ G) (hd : Disjoint P F)
    (hdeg : ∀ v, #{u | s(v, u) ∈ P} = 2 * c)
    (hstage : ∀ W ⊆ G, Disjoint W P → (∀ v, #{u | s(v, u) ∈ W} = 2 * a) → HasCycles (W ∪ P) a) :
    Finishes G (P ∪ F) X A a (a + k) := by
  have hc := h.input
  refine ⟨by omega, fun v => ?_, fun v => ?_, fun v hv => ?_, fun W hw hwp hwdeg => ?_⟩
  · rw [card_nbr_union hd, hdeg]; have := h.min v; omega
  · rw [card_nbr_union hd, hdeg]; have := h.max v; omega
  · rw [card_nbr_union hd, hdeg, h.atX v hv]; omega
  · obtain ⟨hwp, hwf⟩ := disjoint_union_right.mp hwp
    obtain ⟨W', hw', hd', hrest⟩ := HasCycles.exists_rest hn hwdeg hdeg hwp (hstage W hw hwp hwdeg)
    have hdis : Disjoint (W ∪ P) F := disjoint_union_left.mpr ⟨hwf, hd⟩
    rw [← union_assoc]
    exact hrest F k hdis (h.pack W' (hw'.trans (union_subset hw hp))
      (disjoint_of_subset_left hw' hdis) hd')

/-- Under the stage hypotheses, each `A ≤ a ≤ M` has a finishing reserve in `J` with output count
at most `40a`. -/
theorem exists_finishing_suffix {A M : ℕ} (hn : 3 ≤ n) (ha : 1000 ≤ A) (hj : J ⊆ G)
    (last : ∀ a : ℕ, A ≤ a → a ≤ M → a ≤ 2 * A → ∃ F ⊆ J, Finishes G F X A a a)
    (step : ∀ (a c : ℕ), 2 * A < a → a ≤ M → c = 97 * a / 100 →
      ∀ F ⊆ J, (∀ v, #{u | s(v, u) ∈ F} ≤ 100 * c) → ∃ P ⊆ J, Disjoint P F ∧
      (∀ v, #{u | s(v, u) ∈ P} = 2 * c) ∧
      ∀ W ⊆ G, Disjoint W P → (∀ v, #{u | s(v, u) ∈ W} = 2 * a) → HasCycles (W ∪ P) a) :
    ∀ a : ℕ, A ≤ a → a ≤ M → ∃ F ⊆ J, ∃ k, Finishes G F X A a k ∧ k ≤ 40 * a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha' hm
    rcases le_or_gt a (2 * A) with ht | ht
    · obtain ⟨F, hf, h⟩ := last a ha' hm ht
      exact ⟨F, hf, a, h, by omega⟩
    let c := 97 * a / 100
    obtain ⟨F, hf, k, hk, hkc⟩ := ih c (by unfold c; omega) (by unfold c; omega)
        (by unfold c; omega)
    obtain ⟨P, hp, hd, hdeg, hstage⟩ := step a c ht hm rfl F hf (fun v => by
      have h1 := hk.max v; unfold c at *; omega)
    exact ⟨P ∪ F, union_subset hp hf, _, hk.cons hn (hp.trans hj) hd hdeg hstage,
      by unfold c at *; omega⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
