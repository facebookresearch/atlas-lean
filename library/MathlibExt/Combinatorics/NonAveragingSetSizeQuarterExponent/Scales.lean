/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Caps
import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.SeedSelection
import Mathlib.Data.Int.Interval

/-!
# Choosing the scales and proving determinant growth

The initial grid gives polynomial support size. The discarded indices have size bounded by a
constant times `m^(1-δ)`. For the walk we use a uniform upper bound `⌊m^(δ/2)⌋` both for the
number of digits and for the number of repetitions. The same cutoff works in all dimensions.
-/

noncomputable section

namespace NonAveraging

open Finset Filter

variable {d m r K : ℕ} {A B : Finset ℕ} {x : ℕ → Fin d → ℝ} {δ s D C : ℝ}

private lemma grid_count (hd : d ≤ 4) (hm : 5 ≤ m) (ha : A.card = m)
    (hc : Chart A A x r 2) (hr : r ≤ m ^ 4) (H : Finset ℕ) (hH : H ⊆ A) :
    ((sums (hom ∘ x) H).card : ℝ) ≤ (m : ℝ) ^ 30 := by
  let U := sums (hom ∘ x) H
  let f (v : Fin (d + 1) → ℝ) (i) := ⌊(r : ℝ) * v i⌋
  have hz (v) (hv : v ∈ U) (i) : (f v i : ℝ) = r * v i ∧
      |(r : ℝ) * v i| ≤ 2 * m ^ 5 := by
    obtain ⟨S, hs, rfl⟩ := mem_sums.mp hv
    have hs' : S ⊆ A := hs.trans hH
    have hb (a) (ha : a ∈ S) : (∃ z : ℤ, (r : ℝ) * hom (x a) i = z) ∧
        |hom (x a) i| ≤ 2 := by
      cases i using Fin.lastCases with
      | last => exact ⟨⟨r, by simp [hom]⟩, by norm_num [hom]⟩
      | cast j => simpa only [hom, Fin.snoc_castSucc] using
          And.intro (hc.grid a (hs' ha) j) (hc.box a (hs' ha) j)
    unfold f
    simp only [Finset.sum_apply, Function.comp_apply, Finset.mul_sum]
    constructor
    · choose! z he using fun a ha ↦ (hb a ha).1
      have hsum : ∑ a ∈ S, (r : ℝ) * hom (x a) i = ((∑ a ∈ S, z a : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        exact sum_congr rfl he
      rw [hsum, Int.floor_intCast]
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ S, (r : ℝ) * 2 := by
          refine sum_le_sum fun a ha ↦ ?_
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hb a ha).2 (by positivity)
        _ ≤ (m : ℝ) * ((m : ℝ) ^ 4 * 2) := by
          rw [sum_const, nsmul_eq_mul]
          have hS := (card_le_card hs').trans_eq ha
          exact mul_le_mul (by exact_mod_cast hS) (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hr) (by norm_num)) (by positivity) (by positivity)
        _ = _ := by ring
  let I := Icc (-(2 * (m : ℤ) ^ 5)) (2 * (m : ℤ) ^ 5)
  let P := Fintype.piFinset (fun _ : Fin (d + 1) ↦ I)
  have hcard : U.card ≤ P.card := by
    apply card_le_card_of_injOn f
    · intro v hv
      refine Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr ?_
      have he := abs_le.mp (hz v hv i).2
      rw [← (hz v hv i).1] at he
      exact_mod_cast he
    · intro v hv w hw he
      funext i
      apply mul_left_cancel₀ (by exact_mod_cast hc.positive.ne' : (r : ℝ) ≠ 0)
      rw [← (hz v hv i).1, ← (hz w hw i).1, he]
  have hi : I.card ≤ m ^ 6 := by
    have hm' : 5 ≤ (m : ℤ) := by exact_mod_cast hm
    have hp : (1 : ℤ) ≤ (m : ℤ) ^ 5 := one_le_pow₀ (by omega)
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Int.card_Icc_of_le _ _ (by linarith), Nat.cast_pow, pow_succ]
    nlinarith
  have hp : P.card = I.card ^ (d + 1) := by simp [P, Fintype.card_piFinset]
  suffices U.card ≤ m ^ 30 by exact_mod_cast this
  refine ((hcard.trans_eq hp).trans (Nat.pow_le_pow_left hi _)).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private lemma power_large {p : ℝ} (hp : 0 < p) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c < (m : ℝ) ^ p := by
  exact ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop c)

private lemma dominates_log {p : ℝ} (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop, 120 * Real.log m < (m : ℝ) ^ p := by
  have h := (isLittleO_log_rpow_atTop hp).def (by norm_num : (0 : ℝ) < 1 / 121)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, power_large hp 0] with m hm hm'
  simp only [Real.norm_eq_abs, abs_of_pos hm'] at hm
  linarith [le_abs_self (Real.log m)]

private lemma greedy_cost (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ 30 < (1 + (m : ℝ) ^ (-1 + 2 * δ)) ^ ⌊(m : ℝ) ^ (1 - δ)⌋₊ := by
  filter_upwards [dominates_log hδ, power_large (by linarith : 0 < 1 - δ) 2,
    eventually_gt_atTop 1] with m hlog ht hm
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  let α := (m : ℝ) ^ (-1 + 2 * δ)
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm'.le (by linarith)
  have hl : α / 2 ≤ Real.log (1 + α) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg ha.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let t := (m : ℝ) ^ (1 - δ)
  have ht' : t / 2 ≤ (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have he : t * α = (m : ℝ) ^ δ := by
    unfold t α
    rw [← Real.rpow_add hp]
    congr 1
    ring
  change (m : ℝ) ^ 30 < (1 + α) ^ ⌊t⌋₊
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith [mul_le_mul ht' hl (by positivity) (Nat.cast_nonneg _)]

private lemma seeds (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, d ≤ 4 → ∀ (A : Finset ℕ), A.card = m →
      ∀ (x : ℕ → Fin d → ℝ) (r : ℕ), Chart A A x r 2 → r ≤ m ^ 4 →
      ∃ B ⊆ A, B.card < m ∧ ((A \ B).card : ℝ) ≤ C * (m : ℝ) ^ (1 - δ) ∧
        Flexible A B (hom ∘ x) ((m : ℝ) ^ (1 - 6 * δ)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (30 / δ)
  let C : ℝ := 1 + ((K * K + 1 : ℕ) : ℝ) * (3 * (4 : ℝ) ^ K)
  refine ⟨C, ?_⟩
  filter_upwards [greedy_cost hδ hδ', eventually_ge_atTop 5] with m ht hm
  intro d hd A ha x r hc hr
  have h1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hp : 0 < (m : ℝ) := by linarith
  have hg := Real.one_lt_rpow h1 hδ
  have hk : (m : ℝ) ^ 30 < ((m : ℝ) ^ δ) ^ K := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt h1
    have := (div_lt_iff₀ hδ).mp hK
    push_cast
    linarith
  have hs : ((m : ℝ) ^ δ) ^ 2 * ((m : ℝ) ^ (1 - 6 * δ) * (m : ℝ) ^ (-1 + 2 * δ)) < 1 := by
    rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  obtain ⟨B, hB, hlt, hn, hf⟩ := select_seeds (card_pos.mp (by omega : 0 < A.card))
    (grid_count hd hm ha hc hr) hg hk (by positivity) ht (by positivity) hs
  refine ⟨B, hB, hlt.trans_eq ha, ?_, hf⟩
  have hcard : (A \ B).card ≤ 1 + (K * K + 1) * (3 * (4 ^ K * ⌊(m : ℝ) ^ (1 - δ)⌋₊)) := by
    have := card_sdiff_add_card_eq_card hB
    omega
  refine (Nat.cast_le.mpr hcard).trans ?_
  have h₁ := Real.one_le_rpow h1.le (show 0 ≤ 1 - δ by linarith)
  unfold C
  push_cast
  rw [add_mul 1, one_mul]
  refine add_le_add h₁ ?_
  simp only [mul_assoc]
  gcongr
  exact Nat.floor_le (by positivity)

private lemma walk_scales (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, d ≤ 4 → ∃ k q : ℕ, m ^ 16 < 2 ^ k ∧ 0 < q ∧
      2 * (↑(k * (k * q)) : ℝ) + d * (((m : ℝ) ^ (1 - 7 * δ) + 2 * (↑(k * (k * q)) : ℝ)) * 2)
        ≤ (m : ℝ) ^ (1 - 6 * δ) ∧
      ((d : ℝ) + 2) * (k / (q : ℝ)) ≤ (m : ℝ) ^ (-1 + 10 * δ) := by
  have hd2 : 0 < δ / 2 := by linarith
  filter_upwards [dominates_log hd2, power_large hd2 12, power_large hδ 18,
    power_large (by linarith : 0 < 1 - 9 * δ) 2, eventually_gt_atTop 1]
    with m hlog h12 h18 hq hm
  intro d hd
  have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  have h1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  let k := ⌊(m : ℝ) ^ (δ / 2)⌋₊
  let q := ⌊(m : ℝ) ^ (1 - 9 * δ)⌋₊
  have hk : (k : ℝ) ≤ (m : ℝ) ^ (δ / 2) := Nat.floor_le (by positivity)
  have hq' : (q : ℝ) ≤ (m : ℝ) ^ (1 - 9 * δ) := Nat.floor_le (by positivity)
  have hq'' : (m : ℝ) ^ (1 - 9 * δ) / 2 ≤ q := by
    unfold q
    linarith [Nat.lt_floor_add_one ((m : ℝ) ^ (1 - 9 * δ))]
  have hq0 : 0 < q := Nat.floor_pos.mpr (by linarith)
  refine ⟨k, q, ?_, hq0, ?_, ?_⟩
  · have hk' : (m : ℝ) ^ (δ / 2) / 2 ≤ k := by
      unfold k
      linarith [Nat.lt_floor_add_one ((m : ℝ) ^ (δ / 2))]
    have h₂ : 1 / 2 ≤ Real.log 2 := by
      have := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      norm_num at this
      linarith
    suffices (m : ℝ) ^ 16 < (2 : ℝ) ^ k by exact_mod_cast this
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [mul_le_mul hk' h₂ (by norm_num) (Nat.cast_nonneg _)]
  · let R := (m : ℝ) ^ (1 - 7 * δ)
    have hn : (↑(k * (k * q)) : ℝ) ≤ R / 2 := by
      push_cast
      refine le_trans (mul_le_mul hk (mul_le_mul hk hq' (by positivity) (by positivity))
        (by positivity) (by positivity)) ?_
      rw [← Real.rpow_add hp, ← Real.rpow_add hp,
        show δ / 2 + (δ / 2 + (1 - 9 * δ)) = (1 - 7 * δ) - δ by ring, Real.rpow_sub hp]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have he : (m : ℝ) ^ (1 - 6 * δ) = R * (m : ℝ) ^ δ := by
      unfold R
      rw [← Real.rpow_add hp]
      congr 1
      ring
    rw [he]
    have hr : 0 < R := by unfold R; positivity
    have hl := mul_le_mul_of_nonneg_right hd' (show 0 ≤ (R + 2 * (↑(k * (k * q)) : ℝ)) * 2 by
      positivity)
    linarith [mul_le_mul_of_nonneg_left h18.le hr.le]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine le_trans (mul_le_mul (by linarith : (d : ℝ) + 2 ≤ 6) hk (by positivity)
      (by norm_num)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq'' (by positivity))
    rw [← mul_div_assoc, ← Real.rpow_add hp,
      show -1 + 10 * δ + (1 - 9 * δ) = δ / 2 + δ / 2 by ring, Real.rpow_add hp]
    nlinarith

private lemma cap_scales (hδ : 0 < δ) (hδ' : δ < 1 / 200) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ A B : Finset ℕ, A.card = m → B ⊆ A →
      ((A \ B).card : ℝ) ≤ C * (m : ℝ) ^ (1 - δ) →
      9 / 10 * (m : ℝ) ≤ B.card ∧ 1 < capSize δ d m ∧ capSize δ d m ≤ B.card ∧
      864 * (16 * ((A \ B).card : ℝ) + B.card * (32 / (m : ℝ) ^ (1 - 7 * δ))) ≤
        m * mesh δ m ^ 8 := by
  filter_upwards [power_large hδ (10 * C), power_large (by linarith : 0 < δ / 2)
    (864 * (16 * C + 32)), power_large (by linarith : 0 < 1 + -δ / 16 * 3) (16 * 7 ^ 3),
    eventually_gt_atTop 1] with m h10 h864 h16 hm
  intro d hd hd' A B ha hB hsize
  have h1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hmesh : mesh δ m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)
  have hpos : 0 < mesh δ m := by unfold mesh; positivity
  have hm' : (m : ℝ) ^ (1 - δ) * (m : ℝ) ^ δ = m := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have hbig : 9 / 10 * (m : ℝ) ≤ B.card := by
    have he : ((A \ B).card : ℝ) + B.card = m := by
      exact_mod_cast (card_sdiff_add_card_eq_card hB).trans ha
    linarith [mul_le_mul_of_nonneg_left h10.le (by positivity : 0 ≤ (m : ℝ) ^ (1 - δ))]
  refine ⟨hbig, ?_, ?_, ?_⟩
  · have hl : mesh δ m ^ 3 ≤ mesh δ m ^ (d - 1) :=
      pow_le_pow_of_le_one hpos.le hmesh (by omega)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    have he : (m : ℝ) * mesh δ m ^ 3 = (m : ℝ) ^ (1 + -δ / 16 * 3) := by
      unfold mesh
      rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_mul hp.le, Real.rpow_ofNat]
    linarith
  · unfold capSize
    refine le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hpos.le hmesh)) ?_
    linarith
  · have hb : (B.card : ℝ) ≤ m := by exact_mod_cast (card_le_card hB).trans_eq ha
    have hl : (B.card : ℝ) * (32 / (m : ℝ) ^ (1 - 7 * δ)) ≤ 32 * (m : ℝ) ^ (1 - δ) := by
      refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
      rw [← mul_div_assoc, mul_comm _ (32 : ℝ), mul_div_assoc]
      have he : (m : ℝ) / (m : ℝ) ^ (1 - 7 * δ) = (m : ℝ) ^ (1 - (1 - 7 * δ)) := by
        rw [Real.rpow_sub hp 1 (1 - 7 * δ), Real.rpow_one]
      rw [he]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1.le
        (by linarith)) (by norm_num)
    have he : (m : ℝ) * mesh δ m ^ 8 = (m : ℝ) ^ (1 - δ) * (m : ℝ) ^ (δ / 2) := by
      unfold mesh
      rw [← Real.rpow_add hp, show 1 - δ + δ / 2 = 1 + -δ / 16 * 8 by ring,
        Real.rpow_add hp, Real.rpow_one, Real.rpow_mul hp.le, Real.rpow_ofNat]
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h864.le (by positivity : 0 ≤ (m : ℝ) ^ (1 - δ))]

private lemma step (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ (A : Finset ℕ), A.card = m →
      ∀ (x : ℕ → Fin d → ℝ) (s D : ℝ), Regular A x s D → D ≤ (m : ℝ) ^ 4 → Descent δ d m D := by
  obtain ⟨C, hseed⟩ := seeds hδ hδ'
  filter_upwards [hseed, walk_scales hδ hδ', cap_scales hδ hδ' C,
    eventual_large_descent hδ hδ', eventual_cap_descent hδ hδ', eventually_ge_atTop 1]
    with m hs hw hc hlarge hcap hm
  intro d hd hd' A ha x s D h hD
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨y, r, hy, hr, hchart⟩ := initial_chart h
  obtain ⟨B, hB, hlt, hn, hf⟩ := hs d hd' A ha y r hchart (by exact_mod_cast hr.trans hD)
  obtain ⟨hbig, hmin, hsize, hmass⟩ := hc d hd hd' A B ha hB hn
  have lower {S : Finset ℕ} (hS : S ⊆ B) (hn : capSize δ d m ≤ S.card)
      {z : ℕ → Fin d → ℝ} {t : ℝ} (hz : Regular A z t D) (hnf : ¬Spans S z) :
      Descent δ d m D := by
    obtain ⟨e, w, r, he, he', hw⟩ := (restrict_rank hz (hS.trans hB)
      (by exact_mod_cast hmin.trans_le hn)).resolve_left hnf
    exact hcap d hd' S D ((card_le_card hS).trans_lt hlt) hn e he he'.le w r D hw
      (by simp [he'.ne])
  by_cases hsp : Spans B y
  · rcases normalize hy hB hsp with hhalf | ⟨z, t, L, hz, ht, hgrid, hL⟩
    · exact hlarge d hd hd' B D hlt hbig (.inl ⟨_, _, _, hhalf, le_rfl⟩)
    obtain ⟨k, q, hk, hq, hlen, hcost⟩ := hw d hd'
    have ht' : t ≤ m ^ 4 := by exact_mod_cast ht.trans hD
    have hpow : t ^ d ≤ m ^ 16 := by
      refine (Nat.pow_le_pow_left ht' d).trans ?_
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hm (by omega)
    rcases lattice_step hz hB hgrid (hpow.trans_lt hk) hq hlen with hcorr | ⟨r', hhalf⟩ | ⟨w, hl⟩
    · have hsup := supporting_normals hd' (by positivity) hz.free hB hgrid.box hcorr
        (hf.map L hL)
      have hh : mesh δ m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm' (by linarith)
      obtain ⟨S, hS, hsn, hdet⟩ := find_cap hd hd' (by unfold mesh; positivity) hh
        (by positivity) (fun b hb ↦ hgrid.box b (hB hb)) hbig hsup hmass
      by_cases hsf : Spans S z
      · have hSA := hS.trans hB
        have hreg : Regular S z t (D * capFactor δ d m) := by
          refine ⟨fun a ha U hU ↦ hz.free a (hSA ha) U (hU.trans (erase_subset_erase _ hSA)),
            hz.pos, hsf, fun f hf ↦ hz.integral f fun i ↦ hSA (hf i), ?_⟩
          intro f hf
          rw [abs_mul, abs_of_pos hz.pos]
          exact mul_le_mul ht (hdet f hf) (abs_nonneg _) (by linarith [h.one_le])
        exact hcap d hd' S D ((card_le_card hS).trans_lt hlt) hsn d hd le_rfl z t _ hreg (by simp)
      exact lower hS hsn hz hsf
    · exact hlarge d hd hd' B D hlt hbig (.inl ⟨_, _, _, hhalf, le_rfl⟩)
    · refine hlarge d hd hd' B D hlt hbig (.inr ⟨_, _, _, hl, ?_⟩)
      rw [mul_comm _ D, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcost (by linarith [h.one_le])
  exact lower (Subset.refl _) hsize hy hsp

/-- For each `0 < δ < 1/200` there is a common positive constant `c` such that in dimensions
`1 ≤ d ≤ 4`, every non-averaging configuration indexed by `A` with a nonsingular frame and
integral homogeneous determinants at positive scale `s`, bounded in absolute value by `D`
after scaling, satisfies `c |A|^((5-d)(1-16δ)) ≤ D`. -/
public theorem determinant_growth (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ (A : Finset ℕ) (x : ℕ → Fin d → ℝ)
      (s D : ℝ), Regular A x s D → c * (A.card : ℝ) ^ exponent δ d ≤ D :=
  determinant_induction hδ hδ' (step hδ hδ')

end NonAveraging
