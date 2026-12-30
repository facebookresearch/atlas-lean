/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.LinkSampling

/-!
# Stability and the original forbidden configuration

For a near clean family, a coloring violating the sharper estimate would retain that property
under every nondecreasing one-vertex move. The terminal coloring rules this out. Removing edges
through inactive pairs gives a clean subfamily; this removal is used only to establish closeness,
not for the exact upper bound.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

variable {n : ℕ} {G : Finset (Finset (Fin n))} {D : Finset (Finset (Fin 11))}

lemma rounded_lower (hd : IsSteinerSystem 4 5 11 D) (n : ℕ) :
    66 * (n / 11) ^ 5 ≤ maxBlowUpSize D 5 n := by
  let x := fun i : Fin 11 => n / 11 + if i = 0 then n % 11 else 0
  have hx : ∑ i, x i = n := by
    simpa [x, sum_add_distrib, add_comm] using Nat.div_add_mod n 11
  refine le_trans ?_ (count_le_max hd.1 x hx)
  calc
    _ = ∑ _B ∈ D, (n / 11) ^ 5 := by rw [sum_const, card_design hd, smul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun B hb => ?_
      rw [← hd.1 B hb, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => Nat.le_add_right _ _

private lemma design_clean {D : Finset (Finset (Fin 11))} (hd : IsSteinerSystem 4 5 11 D) :
    Clean D := by
  intro A ha B hb he C hc _
  have heq := (hd.2 _ he).unique ⟨ha, inter_subset_left⟩ ⟨hb, inter_subset_right⟩
  rw [heq, inter_self, hd.1 B hb] at he
  contradiction

/-- The maximum size of a blow-up of an eleven-point design of strength four and block size
five is a lower bound for the generalized triangle Turán number on any number of vertices. -/
theorem lower {D : Finset (Finset (Fin 11))} (hd : IsSteinerSystem 4 5 11 D) (n : ℕ) :
    maxBlowUpSize D 5 n ≤ generalizedTriangleTuranNumber 5 n := by
  refine Finset.sup_le fun φ _ => ?_
  unfold generalizedTriangleTuranNumber
  apply le_csSup
  · refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
    rintro _ ⟨G, -, -, rfl⟩
    exact card_le_univ G
  · exact ⟨blowUp D 5 φ, fun _ hb => (mem_powersetCard.mp (mem_filter.mp hb).1).2,
      ((design_clean hd).pullback φ).no_triangle, rfl⟩

private lemma changed_one (φ : Fin n → Fin n) (i j : Fin n) :
    (symmDiff (blowUp G 5 φ) (blowUp G 5 (Function.update φ i j))).card ≤ 2 * n ^ 4 := by
  let F := symmDiff (blowUp G 5 φ) (blowUp G 5 (Function.update φ i j))
  have hs : F ⊆ (univ.powersetCard 5).filter ({i} ⊆ ·) := by
    intro T ht
    have hT : T ∈ univ.powersetCard 5 :=
      (mem_symmDiff.mp ht).elim (fun h => (mem_filter.mp h.1).1) (fun h => (mem_filter.mp h.1).1)
    refine mem_filter.mpr ⟨hT, singleton_subset_iff.mpr ?_⟩
    by_contra hn
    have he : T.image (Function.update φ i j) = T.image φ := image_congr fun v hv =>
      Function.update_of_ne (show v ≠ i from fun e => hn (e ▸ hv)) j φ
    simp only [F, mem_symmDiff, blowUp, mem_filter, he] at ht
    tauto
  apply (card_le_card hs).trans
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp), card_univ,
    Fintype.card_fin, card_singleton]
  have h := (Nat.choose_le_choose 4 (Nat.sub_le n 1)).trans (Nat.choose_le_pow n 4)
  exact h.trans (by omega)

set_option exponentiation.threshold 2101 in
private lemma close_prev {H : Finset (Finset (Fin n))} (hn : 10 ^ 2101 ≤ n)
    (he : (symmDiff G H).card ≤ 4 * n ^ 4) (h : Close H (1 / (2 * 10 ^ 60))) :
    Close G (1 / 10 ^ 60) := by
  obtain ⟨D, hd, φ, hs, hh⟩ := h
  refine ⟨D, hd, φ, fun i => (hs i).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have hc := (card_le_card (show symmDiff G (blowUp D 5 φ) ⊆
        symmDiff G H ∪ symmDiff H (blowUp D 5 φ) from symmDiff_triangle G H _)).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right he _))
    have he' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at he'
    have hn' : (10 : ℝ) ^ 2101 ≤ n := by exact_mod_cast hn
    linarith only [hh, he', mul_le_mul_of_nonneg_right hn' (show (0 : ℝ) ≤ n ^ 4 by positivity),
      show (0 : ℝ) ≤ n ^ 4 by positivity]

private lemma stability (hn : 10 ^ 2101 ≤ n) (hu : SetFamily.IsUniform G 5) (hc : Clean G)
    (he : Near G) : Close G (1 / (2 * 10 ^ 60)) := by
  by_contra hno
  let P := fun φ : Fin n → Fin n => Near (blowUp G 5 φ) ∧ ¬ Close (blowUp G 5 φ) (1 / (2 * 10 ^ 60))
  have hi : P id := by simpa only [P, blow_id hu] using And.intro he hno
  have hstep (φ : Fin n → Fin n) (hp : P φ) (i j : Fin n)
      (hij : (blowUp G 5 φ).card ≤ (blowUp G 5 (Function.update φ i j)).card) :
      P (Function.update φ i j) := by
    refine ⟨le_trans hp.1 (Nat.cast_le.mpr hij), fun h => hp.2 ?_⟩
    have he' := changed_one (G := G) φ i j
    exact sharpen hn (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)
      (hc.pullback φ) hp.1 (close_prev hn (he'.trans (Nat.mul_le_mul_right _ (by decide))) h)
  obtain ⟨φ, hh, hp⟩ := terminal hu hc P ⟨id, hi⟩ hstep
  exact hh.2 (terminal_close hu hc φ hp (lt_of_lt_of_le (by positivity) hn) hh.1)

private lemma round_gap {r a : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hround : r ≤ a + 1) :
    66 * r ^ 5 - 330 * r ^ 4 ≤ 66 * a ^ 5 := by
  have hh := one_add_mul_sub_le_pow (show -1 ≤ a / r by linarith [div_nonneg ha hr.le]) 5
  rw [div_pow, le_div_iff₀ (by positivity)] at hh
  norm_num at hh
  field_simp at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hround (show 0 ≤ r ^ 4 by positivity)]

set_option exponentiation.threshold 2101 in
lemma cleanup (D : Finset (Finset (Fin 11))) (hd : IsSteinerSystem 4 5 11 D)
    (hn : 10 ^ 2101 ≤ n) (hu : SetFamily.IsUniform G 5) (hf : ¬ ContainsGeneralizedTriangle 5 G)
    (he : maxBlowUpSize D 5 n ≤ G.card) : Close G (1 / 10 ^ 60) := by
  let r := (n : ℝ) / 11
  have hr : (n : ℝ) = 11 * r := by unfold r; ring
  have hlarge : 10 ^ 2099 ≤ r := by
    unfold r
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show 10 ^ 2099 * 11 ≤ n by exact le_trans (by norm_num) hn)
  have hp : 0 < r := by linarith
  obtain ⟨H, hsub, hclean, hloss⟩ := clean_subfamily hu hf
  have hcore : SetFamily.IsUniform H 5 := fun B hb => hu _ (hsub hb)
  have hdist : (symmDiff G H).card ≤ 4 * n ^ 4 := by
    rw [symmDiff_comm, symmDiff_of_le hsub]
    exact hloss
  apply close_prev hn hdist
  apply stability hn hcore hclean
  let a := ((n / 11 : ℕ) : ℝ)
  have hround : r ≤ a + 1 := by
    have hle : (n : ℝ) ≤ 11 * a + 11 := by
      unfold a
      exact_mod_cast (show n ≤ 11 * (n / 11) + 11 by omega)
    linarith
  have hcount : 66 * a ^ 5 ≤ (G.card : ℝ) := by
    unfold a
    exact_mod_cast (rounded_lower hd n).trans he
  have hl := Nat.cast_le (α := ℝ) |>.mpr (show G.card ≤ 4 * n ^ 4 + H.card from
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hloss _))
  push_cast at hl
  rw [hr] at hl
  have hgap := round_gap (show 0 ≤ a by unfold a; positivity) hp hround
  change (66 - 1 / 10 ^ 2000) * r ^ 5 ≤ (H.card : ℝ)
  linarith only [hl, hgap, hcount, mul_le_mul_of_nonneg_right hlarge (show 0 ≤ r ^ 4 by positivity),
    show 0 ≤ r ^ 4 by positivity]

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
