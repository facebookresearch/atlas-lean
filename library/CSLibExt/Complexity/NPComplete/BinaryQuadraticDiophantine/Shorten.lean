/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Scale
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Shortening representatives of a prescribed residue class

Equal norms and congruent coordinates at two different scales yield a contracting unit that
preserves the required residue. The pigeonhole argument is used only to bound the witness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open Zsqrtd

variable {D M : ℤ} {B : ℕ}

private theorem contraction (h : ScaleBound B D) (hM : 0 < M) (hm : M ≤ B) :
    ∃ ε : ℤ√D, Matches M ε 1 ∧ ε.norm = 1 ∧
      1 ≤ value ε * (B : ℝ) ^ (2 * B ^ 7 + 1) ∧ value ε < 1 := by
  classical
  have hb := h.1
  have hb' : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hD := h.2.1
  choose f hfn hfb hlo hhi using fun i : ℕ =>
    exists_scale h (show 0 < B ^ (2 * i) by exact pow_pos (by omega) _)
  let recd := fun i => ((f i).norm, (f i).re % (M * (f i).norm), (f i).im % (M * (f i).norm))
  let S := Finset.Icc (-(B : ℤ)) B
  let T := Finset.Ico (0 : ℤ) ((B : ℤ) ^ 2)
  have hmem (i : ℕ) (_ : i ∈ Finset.range (B ^ 7 + 1)) : recd i ∈ S ×ˢ T ×ˢ T := by
    have hr (x : ℤ) : x % (M * (f i).norm) ∈ T := by
      have hne := mul_ne_zero hM.ne' (hfn i)
      refine Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hne, (Int.emod_lt _ hne).trans_le ?_⟩
      rw [Int.natCast_natAbs, abs_mul, abs_of_pos hM, pow_two]
      exact mul_le_mul hm (hfb i) (abs_nonneg _) (by omega)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hfb i)),
      Finset.mem_product.mpr ⟨hr _, hr _⟩⟩
  have hc : (S ×ˢ T ×ˢ T).card < (Finset.range (B ^ 7 + 1)).card := by
    have hs : S.card ≤ B ^ 3 := by
      unfold S
      rw [Int.card_Icc]
      exact le_trans (show ((B : ℤ) + 1 - -(B : ℤ)).toNat ≤ B ^ 2 by
        have : 2 * B + 1 ≤ B ^ 2 := by nlinarith
        omega) (Nat.pow_le_pow_right (by omega) (by decide))
    have ht : T.card = B ^ 2 := by
      rw [show T = Finset.Ico (0 : ℤ) ((B : ℤ) ^ 2) from rfl, Int.card_Ico, sub_zero,
        ← Int.natCast_pow, Int.toNat_natCast]
    rw [Finset.card_product, Finset.card_product, ht, Finset.card_range]
    apply Nat.lt_succ_of_le
    calc
      _ ≤ B ^ 3 * (B ^ 2 * B ^ 2) := by gcongr
      _ = _ := by ring
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmem
  obtain ⟨i, j, hij, hj, he⟩ : ∃ i j, i < j ∧ j ≤ B ^ 7 ∧ recd i = recd j := by
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, by omega, he⟩
    · exact ⟨j, i, hgt, by omega, he.symm⟩
  simp only [recd, Prod.mk.injEq] at he
  obtain ⟨hn, hu, hr⟩ := he
  rw [hn] at hu hr
  have ht : Matches (M * (f j).norm) (f i) (f j) := by
    apply matches_iff.mpr
    exact ⟨Int.modEq_iff_dvd.mp (show (f j).re ≡ (f i).re [ZMOD M * (f j).norm] from hu.symm),
      Int.modEq_iff_dvd.mp (show (f j).im ≡ (f i).im [ZMOD M * (f j).norm] from hr.symm)⟩
  obtain ⟨k, hk⟩ := ht
  let ε : ℤ√D := 1 + (M : ℤ√D) * (k * star (f j))
  have he : ε * f j = f i := by
    rw [Int.cast_mul, norm_eq_mul_conj] at hk
    unfold ε
    rw [← sub_add_cancel (f i) (f j), hk]
    ring
  have hε : ε.norm = 1 := by
    have hp := congrArg Zsqrtd.norm he
    rw [norm_mul, hn] at hp
    exact mul_right_cancel₀ (hfn j) (hp.trans (one_mul _).symm)
  have hv := congrArg (toReal hD.le) he
  rw [map_mul, ← value_eq, ← value_eq, ← value_eq] at hv
  push_cast at hlo hhi
  have h₁ : 1 ≤ value (f i) := (one_le_pow₀ hb'.le).trans (hlo i)
  have h₂ : value (f i) < value (f j) := by
    refine (hhi i).trans_lt (lt_of_lt_of_le ?_ (hlo j))
    rw [← pow_succ']
    exact pow_lt_pow_right₀ hb' (by omega)
  have hj' : 0 < value (f j) := by linarith
  have h₃ : value (f j) ≤ (B : ℝ) ^ (2 * B ^ 7 + 1) := by
    apply (hhi j).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hb'.le (by omega)
  have hε' : 0 < value ε := pos_of_mul_pos_left (show 0 < value ε * value (f j) by
    rw [hv]; linarith) hj'.le
  refine ⟨ε, ⟨k * star (f j), add_sub_cancel_left _ _⟩, hε, ?_, ?_⟩
  · exact (h₁.trans hv.ge).trans (mul_le_mul_of_nonneg_left h₃ hε'.le)
  · apply lt_of_mul_lt_mul_right _ hj'.le
    rwa [hv, one_mul]

/-- The allowed chain depth as a function of the binary length of the size parameter. -/
def depth (B : ℕ) := 10 * B.size + 10

/-- Under `ScaleBound B D`, for `0 < M ≤ B`, every `Large B` element has a `Large B`
representative with the same norm and residue modulo `M` and value at most `B^(2^depth B + 6)`. -/
theorem shorten (h : ScaleBound B D) (hM : 0 < M) (hm : M ≤ B)
    {w : ℤ√D} (hw : Large B w) :
    ∃ z : ℤ√D, Large B z ∧ Matches M z w ∧ z.norm = w.norm ∧
      value z ≤ (B : ℝ) ^ (2 ^ depth B + 6) := by
  classical
  obtain ⟨ε, hmε, hnε, hmin, hmax⟩ := contraction h hM hm
  have hb := h.1
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hD := h.2.1
  let L := (B : ℝ) ^ 12
  let U := (B : ℝ) ^ (2 * B ^ 7 + 1)
  have hl : 0 < L := zero_lt_one.trans_le (one_le_pow₀ hb')
  have hu : 0 < U := zero_lt_one.trans_le (one_le_pow₀ hb')
  have hw' := hl.trans_le hw.2.2
  have hε := pos_of_mul_pos_left (zero_lt_one.trans_le hmin) hu.le
  -- Stop immediately before the first contraction taking the point off the large ray.
  have hex : ∃ n : ℕ, value ε ^ n * value w < L := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hl hw') hmax
    exact ⟨n, (lt_div_iff₀ hw').mp hn⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro e
    have hh := Nat.find_spec hex
    rw [e, pow_zero, one_mul] at hh
    exact hh.not_ge hw.2.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let z := ε ^ k * w
  have hz : value z = value ε ^ k * value w := by
    rw [value_eq hD.le, value_eq hD.le, value_eq hD.le, map_mul, map_pow]
  have hzl : L ≤ value z := by
    rw [hz]
    exact le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  have hzu : value z * value ε < L := by
    have hh := Nat.find_spec hex
    rw [hk, pow_succ, mul_right_comm] at hh
    rwa [hz]
  have hn : z.norm = w.norm := by
    have e : (ε ^ k).norm = ε.norm ^ k := map_pow normMonoidHom ε k
    rw [show z = ε ^ k * w from rfl, norm_mul, e, hnε, one_pow, one_mul]
  refine ⟨z, ⟨hn.symm ▸ hw.1, hn.symm ▸ hw.2.1, hzl⟩, ?_, hn, ?_⟩
  · have hd := dvd_mul_of_dvd_left (dvd_trans hmε (sub_dvd_pow_sub_pow ε 1 k)) w
    simpa [Matches, z, sub_mul] using hd
  · have he : 12 + (2 * B ^ 7 + 1) ≤ 2 ^ depth B + 6 := by
      have hB : B ^ 7 ≤ 2 ^ (B.size * 7) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      have hsize : 16 * 2 ^ (B.size * 7) ≤ 2 ^ depth B := by
        rw [show 16 = 2 ^ 4 by decide, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold depth; omega)
      have : 0 < 2 ^ (B.size * 7) := by positivity
      omega
    calc
      _ ≤ value z * (value ε * U) := le_mul_of_one_le_right (hl.le.trans hzl) hmin
      _ ≤ L * U := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hzu.le hu.le
      _ ≤ _ := by unfold L U; rw [← pow_add]; exact pow_le_pow_right₀ hb' he

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
