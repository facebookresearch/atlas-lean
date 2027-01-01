/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustCRT
public import Mathlib.Analysis.PSeries
import MathlibExt.Combinatorics.AP.VanDerWaerdenRatio

/-!
# The density of the residue classes counted by the near-zero lower bound
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open MvPolynomial Jets Finset Residues

variable {d n : ℕ}

/-- For `M ≥ 1` and `T ≥ 0`, the window has at most `2T/M + 1` elements. -/
lemma card_win_le {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ((win M T).card : ℝ) ≤ 2 * T / M + 1 := by
  set F := ⌊T⌋ with hF
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hF0 : 0 ≤ F := Int.floor_nonneg.mpr hT
  set q := F / (M : ℤ) with hq
  have hmaps : ∀ t ∈ win M T, t / (M : ℤ) ∈ Finset.Icc (-q) q := by
    intro t ht
    obtain ⟨htI, hdvd⟩ := mem_filter.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp htI
    obtain ⟨j, rfl⟩ := hdvd
    rw [Int.mul_ediv_cancel_left _ hM0.ne']
    rw [Finset.mem_Icc]
    constructor
    · have : -j ≤ q := by rw [hq, Int.le_ediv_iff_mul_le hM0]; nlinarith
      linarith
    · rw [hq, Int.le_ediv_iff_mul_le hM0]; nlinarith
  have hinj : Set.InjOn (fun t : ℤ => t / (M : ℤ)) (win M T) := by
    intro t ht t' ht' h
    obtain ⟨j, rfl⟩ := (mem_filter.mp ht).2
    obtain ⟨j', rfl⟩ := (mem_filter.mp ht').2
    simp only [Int.mul_ediv_cancel_left _ hM0.ne'] at h
    rw [h]
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hc
  have hq0 : 0 ≤ q := Int.ediv_nonneg hF0 hM0.le
  have e : (q + 1 - -q).toNat = 2 * q.toNat + 1 := by omega
  rw [e] at hc
  have hqr : (q : ℝ) ≤ T / M := by
    have h1 : q * (M : ℤ) ≤ F := Int.ediv_mul_le F hM0.ne'
    have h2 : (F : ℝ) ≤ T := Int.floor_le T
    rw [le_div_iff₀ hMr]
    have : (q : ℝ) * M ≤ F := by exact_mod_cast h1
    linarith
  have hqn : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
    rw [show ((q.toNat : ℕ) : ℝ) = ((q.toNat : ℤ) : ℝ) from rfl, Int.toNat_of_nonneg hq0]
  calc ((win M T).card : ℝ) ≤ ((2 * q.toNat + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ = 2 * (q : ℝ) + 1 := by push_cast; rw [hqn]
    _ ≤ 2 * (T / M) + 1 := by linarith
    _ = 2 * T / M + 1 := by ring

private lemma prod_small_eq (w k Q₁ : ℕ) (hw : w ≤ Q₁) :
    ∏ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w), ((p.1 : ℝ) ^ k) =
      (modulus w k : ℝ) := by
  classical
  unfold modulus
  push_cast
  have hmap : ((univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (Finset.range (w + 1)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by omega, pidx_prime p⟩
    · rintro ⟨hq, hpr⟩
      exact ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩⟩, by
        simp only; omega, rfl⟩
  rw [← hmap, Finset.prod_map]
  rfl

private lemma sum_large_le (w Q₁ : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => ¬ p.1 ≤ w), 1 / (p.1 : ℝ) ^ (n + 1) ≤
      1 / 2 := by
  classical
  have hterm : ∀ p : PIdx Q₁, 1 / (p.1 : ℝ) ^ (n + 1) ≤ (1 / 2) * ((p.1 : ℝ) ^ 2)⁻¹ := by
    intro p
    have h2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast (pidx_prime p).two_le
    rw [one_div, ← one_div, div_le_iff₀ (by positivity)]
    have : (p.1 : ℝ) ^ (n + 1) = (p.1 : ℝ) ^ 2 * (p.1 : ℝ) ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    have h3 : (2 : ℝ) ≤ (p.1 : ℝ) ^ (n - 1) :=
      h2.trans (le_self_pow₀ (by linarith) (by omega))
    field_simp
    nlinarith [show (0 : ℝ) < (p.1 : ℝ) ^ 2 by positivity]
  have hmap : ((univ : Finset (PIdx Q₁)).filter (fun p => ¬ p.1 ≤ w)).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.Ioo 1 (Q₁ + 1) := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hq
    simp only [Function.Embedding.coeFn_mk]
    have h1 := pidx_le p
    exact Finset.mem_Ioo.mpr ⟨(pidx_prime p).one_lt, by omega⟩
  calc _ ≤ ∑ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => ¬ p.1 ≤ w),
        (1 / 2) * (((p.1 : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum fun p _ => hterm p
    _ = (1 / 2) * ∑ q ∈ ((univ : Finset (PIdx Q₁)).filter (fun p => ¬ p.1 ≤ w)).map
        ⟨Subtype.val, Subtype.val_injective⟩, ((q : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_map, ← Finset.mul_sum]; rfl
    _ ≤ (1 / 2) * ∑ q ∈ Finset.Ioo 1 (Q₁ + 1), ((q : ℝ) ^ 2)⁻¹ := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity) (by norm_num)
    _ ≤ (1 / 2) * (2 / ((1 : ℕ) + 1)) := by
        gcongr; exact sum_Ioo_inv_sq_le 1 (Q₁ + 1)
    _ = 1 / 2 := by norm_num

open Classical in
/-- For `n ≥ 2` and `w ≤ Q₁`, the residue-set density is at least the product of the normalised
local counts at primes up to `w`, divided by `2 · modulus w k`. -/
lemma resSet_density (a : Vec d n) {w k Q₁ : ℕ} (hw : w ≤ Q₁) (hn : 2 ≤ n) :
    (∏ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w),
        (@Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a / (p.1 : ℝ) ^ (k * n))) /
        (2 * modulus w k) ≤
      (#(resSet a w k Q₁) : ℝ) / (((∏ p : PIdx Q₁, modA w k p : ℕ)) : ℝ) ^ (n + 1) := by
  set S₁ := (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w)
  set S₂ := (univ : Finset (PIdx Q₁)).filter (fun p => ¬ p.1 ≤ w)
  set L := ∏ p ∈ S₁, @Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a
  set R := ∏ p ∈ S₂, ((p.1 : ℝ) ^ (n + 1) - 1)
  set P := ∏ p ∈ S₂, (p.1 : ℝ)
  set Mm := (modulus w k : ℝ) with hMmdef
  have hpos : ∀ p : PIdx Q₁, (0 : ℝ) < p.1 := fun p => by exact_mod_cast (pidx_prime p).pos
  have hMm : 0 < Mm := by
    rw [hMmdef, ← prod_small_eq w k Q₁ hw]; exact prod_pos fun p _ => pow_pos (hpos p) _
  have hP : 0 < P := prod_pos fun p _ => hpos p
  have hL : 0 ≤ L := prod_nonneg fun p _ => by unfold Medium.lcount; positivity
  have hm : ((∏ p : PIdx Q₁, modA w k p : ℕ) : ℝ) = Mm * P := by
    rw [Nat.cast_prod, ← prod_filter_mul_prod_filter_not univ (fun p : PIdx Q₁ => p.1 ≤ w),
      hMmdef, ← prod_small_eq w k Q₁ hw]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      have : ex' w k p.1 = k := ite_eq_left (mem_filter.mp hp).2
      simp [modA, this]
    · refine prod_congr rfl fun p hp => ?_
      have : ex' w k p.1 = 1 := ite_eq_right (mem_filter.mp hp).2
      simp [modA, this]
  have hfrac : ∏ p ∈ S₁, (@Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a / (p.1 : ℝ) ^ (k * n)) =
      L / Mm ^ n := by
    rw [prod_div_distrib, hMmdef, ← prod_small_eq w k Q₁ hw, ← prod_pow]
    congr 1
    exact prod_congr rfl fun p _ => by rw [pow_mul]
  have hR : 1 / 2 ≤ R / P ^ (n + 1) := by
    have e : R / P ^ (n + 1) = ∏ p ∈ S₂, (1 - 1 / (p.1 : ℝ) ^ (n + 1)) := by
      rw [← prod_pow, ← prod_div_distrib]
      exact prod_congr rfl fun p _ => by
        have : (0 : ℝ) < (p.1 : ℝ) ^ (n + 1) := pow_pos (hpos p) _
        field_simp
    rw [e]
    refine le_trans ?_ (Erdos138.one_sub_sum_le_prod_one_sub S₂
      (fun p => 1 / (p.1 : ℝ) ^ (n + 1)) (fun _ _ => by positivity) fun p _ => ?_)
    swap
    · rw [div_le_one (pow_pos (hpos p) _)]
      exact one_le_pow₀ (by exact_mod_cast (pidx_prime p).one_lt.le)
    have := sum_large_le w Q₁ hn (n := n)
    linarith
  have hG := card_resSet_ge a w k Q₁
  rw [hfrac, hm, mul_pow]
  calc L / Mm ^ n / (2 * Mm) = (L / Mm ^ (n + 1)) * (1 / 2) := by
        rw [pow_succ]; field_simp
    _ ≤ (L / Mm ^ (n + 1)) * (R / P ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
    _ = (L * R) / (Mm ^ (n + 1) * P ^ (n + 1)) := by field_simp
    _ ≤ _ := by gcongr

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
