/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Kernel
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From averages over differences to finite zero sums

If the boundary weights give quadratic forms with nonnegative real parts, one real constant
bounds every finite sum of masses uniformly in `R ≥ 1`. We use sets of sums of ordinates with
large overlaps under translation.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Finset Filter

private def box (E : Finset ℝ) (n : ℕ) : Finset ℝ :=
  univ.image (fun k : E → Fin (n + 1) => ∑ t : E, (k t).val * (t : ℝ))

private lemma box_pos (E : Finset ℝ) (n : ℕ) : 0 < (box E n).card :=
  card_pos.mpr (univ_nonempty.image _)

private lemma small_step (E : Finset ℝ) :
    ∃ n, 2 * (box E (n + 1)).card ≤ 3 * (box E n).card := by
  by_contra! h
  have hl (n : ℕ) : (3 / 2 : ℝ) ^ n ≤ (box E n).card := by
    induction n with
    | zero => rw [pow_zero]; exact_mod_cast box_pos E 0
    | succ n ih =>
      have h' : (3 : ℝ) * (box E n).card < 2 * (box E (n + 1)).card := by exact_mod_cast h n
      rw [pow_succ]; linarith
  have hu (n : ℕ) : (box E n).card ≤ (n + 1) ^ E.card := by
    unfold box
    refine card_image_le.trans ?_
    simp
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt E.card
    (show (1 : ℝ) < 3 / 2 by norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / 3 by norm_num))).exists
  simp only [Function.comp_apply] at hn
  rw [div_lt_iff₀ (by positivity), pow_succ] at hn
  have hu' : ((box E n).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ E.card := by exact_mod_cast hu n
  linarith [hl n]

private lemma box_sub (E : Finset ℝ) (n : ℕ) : box E n ⊆ box E (n + 1) := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨fun t => (k t).castSucc, mem_univ _, rfl⟩

private lemma translate_sub (E : Finset ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ E) :
    (box E n).image (· + t) ⊆ box E (n + 1) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hx
  let p : E := ⟨t, ht⟩
  let j (w : E) : Fin (n + 2) := if w = p then (k w).succ else (k w).castSucc
  refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
  have he (w : E) : (j w).val * (w : ℝ) = (k w).val * (w : ℝ) + if w = p then t else 0 := by
    by_cases h : w = p
    · subst w; simp [j, p, add_mul]
    · simp [j, h]
  simp_rw [he]
  rw [sum_add_distrib, sum_ite_eq']; simp

private lemma overlap (E : Finset ℝ) : ∃ S : Finset ℝ, 0 < S.card ∧
    ∀ t ∈ E, S.card ≤ 2 * (S.filter (fun u => u - t ∈ S)).card := by
  obtain ⟨n, hn⟩ := small_step E
  let S := box E n
  refine ⟨S, box_pos E n, fun t ht => ?_⟩
  let T := S.image (· + t)
  have hc : T.card = S.card := card_image_of_injective _ (add_left_injective t)
  have hu : (S ∪ T).card ≤ (box E (n + 1)).card :=
    card_le_card (union_subset (box_sub E n) (translate_sub E n ht))
  have he : S.filter (fun u => u - t ∈ S) = S ∩ T := by
    ext u
    simp only [mem_filter, mem_inter, T, mem_image]
    constructor
    · exact fun h => ⟨h.1, u - t, h.2, sub_add_cancel u t⟩
    · rintro ⟨hu, v, hv, rfl⟩
      exact ⟨hu, by simpa⟩
  rw [he]
  have := card_union_add_card_inter S T
  change 2 * (box E (n + 1)).card ≤ 3 * S.card at hn
  omega

private lemma average_lower (E S : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hov : ∀ t ∈ E, S.card ≤ 2 * (S.filter (fun u => u - t ∈ S)).card) :
    (S.card : ℝ) * (∑ t ∈ E, f t) ≤ 2 * ∑ u ∈ S, ∑ w ∈ S, f (u - w) := by
  calc
    _ ≤ 2 * ∑ t ∈ E, ∑ u ∈ S, if u - t ∈ S then f t else 0 := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hov t ht) (hf t)
    _ ≤ _ := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by norm_num)
      rw [← sum_filter]
      let V := E.filter (fun t => u - t ∈ S)
      have hV : V ⊆ S.image (u - ·) := by
        intro t ht
        exact mem_image.mpr ⟨u - t, (mem_filter.mp ht).2, sub_sub_cancel u t⟩
      have h := sum_le_sum_of_subset_of_nonneg (f := f) hV (fun t _ _ => hf t)
      rw [sum_image (fun _ _ _ _ he => sub_right_injective he)] at h
      exact h

private lemma average_upper (S : Finset ℝ) (A : ℝ → ℝ) (ha : ∀ t, 0 ≤ A t)
    (hs : (Function.support A).Finite) :
    ∑ u ∈ S, ∑ w ∈ S, A (u - w) ≤ (S.card : ℝ) * ∑ t ∈ hs.toFinset, A t := by
  classical
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u _ => ?_
  let T := S.image (u - ·)
  have h : ∑ t ∈ T, A t = ∑ w ∈ S, A (u - w) :=
    sum_image (fun _ _ _ _ he => sub_right_injective he)
  rw [← h]
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := T) (s₂ := hs.toFinset))
    (fun t _ _ => ha t)).trans (le_of_eq ?_)
  symm
  exact sum_subset subset_union_right fun t _ ht =>
    not_not.mp (fun hn => ht (hs.mem_toFinset.mpr hn))

/-- If `NonnegativeForms weight` holds, there is a real constant `C` such that for every real
`R ≥ 1` and every finite set `E` of reals, the sum of `mass R t` over `t ∈ E` is at most `C`. -/
public theorem mass_bound (hw : NonnegativeForms weight) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ E : Finset ℝ, ∑ t ∈ E, mass R t ≤ C := by
  classical
  obtain ⟨A, ha, hs, hav⟩ := mass_average hw
  refine ⟨2 * ∑ t ∈ hs.toFinset, A t, fun R hR E => ?_⟩
  obtain ⟨S, hS, hov⟩ := overlap E
  have hr : 0 < R := by linarith
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < S.card by exact_mod_cast hS)
  refine (average_lower E S (mass R) (fun t => by unfold mass; positivity) hov).trans ?_
  rw [mul_left_comm (S.card : ℝ)]
  exact mul_le_mul_of_nonneg_left ((hav R hR S).trans (average_upper S A ha hs)) (by norm_num)

end MathlibExt.NumberTheory.ChebyshevRace
