/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogStage
public import MathlibExt.Combinatorics.HamiltonicityGameCriticalBias

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Closing the cycles in a graph of logarithmic degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- The pairs that can become closing pairs. -/
noncomputable def closingPool (n : ℕ) (S₁ : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := (completeBoard n \ S₁).filter fun e => ∀ x ∈ e, x ∉ X

/-- A closing pair is exactly a board pair outside the first round with both endpoints outside `X`.
-/
theorem mem_closingPool {n : ℕ} {S₁ : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {e : Sym2 (Fin n)} :
    e ∈ closingPool n S₁ X ↔ (e ∈ completeBoard n ∧ e ∉ S₁) ∧ ∀ x ∈ e, x ∉ X := by
  rw [closingPool, mem_filter, mem_sdiff]

/-- The complete graph has at most `n ^ 2` pairs. -/
theorem card_completeBoard_le (n : ℕ) : (#(completeBoard n) : ℝ) ≤ (n : ℝ) ^ 2 := by
  classical
  have h1 : completeBoard n ⊆ ((univ : Finset (Fin n × Fin n)).image fun a => s(a.1, a.2)) := by
    intro e _
    obtain ⟨a, rfl⟩ := Sym2.mk_surjective e
    exact mem_image_of_mem _ (mem_univ _)
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h2
  have h3 : (#(completeBoard n) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h2
  refine h3.trans (le_of_eq ?_)
  push_cast; ring

open Classical in
/-- Under the logarithmic regime's parameter bounds there are constants such that, for large `n`
and a good first graph, the sampled closing pairs fail to supply the required packing with at most
the stated exponential probability. -/
theorem pr_log_closing_le (η₀ C B₀ ε : ℝ) (hη0 : 0 < η₀) (hη1 : η₀ ≤ 4 / 5) (hC : 1 ≤ C)
    (hB : 0 < B₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hηε : η₀ ≤ 4 * C * ε) :
    ∃ (q : ℕ) (δ₂ δ₃ c₁ C₁ : ℝ), 0 < q ∧ 0 < δ₂ ∧ 0 < δ₃ ∧ 0 < c₁ ∧ 0 < C₁ ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (H S₁ : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (k : ℕ)
        (d w : ℝ), 4 / 5 * Real.log n ≤ d → d ≤ C * Real.log n →
        GoodLog n H S₁ X k d (η₀ * Real.log n) (C * Real.log n) (B₀ * Real.log n / n)
          (δ₃ * Real.log n) δ₂ ε q → (#X : ℝ) ≤ n / 100 → C₁ * √(Real.log n) ≤ w → w ≤ n →
        pr (closingPool n S₁ X) (w / n) (fun S => ¬ HasCycles (H ∪ S) k) ≤
          Real.exp (-(c₁ * n * w)) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = η₀ / (8 * C) := ⟨_, rfl⟩
  have hϱ0 : 0 < ϱ := by rw [hϱ]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ϱ * η₀ / 2 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * C / η₀ := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hη0]; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max 1 (C / η) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact le_max_left _ _
  have hΛ2 : C ≤ Λ * η := by rw [← div_le_iff₀ hηpos, hΛ]; exact le_max_right _ _
  obtain ⟨δ, c₁, C₁, hδ0, hδ1, hc₁, hC₁, hstage⟩ :=
      pr_wide_stage η Λ R 1 hηpos hΛ1 hR1 one_pos le_rfl
  obtain ⟨δ₂, δ₃, hδ₂, hδ₃, hnum⟩ := exists_log_numbers (B₀ := B₀) hη0 hη1 hC hB hε0 hε1 hηε hδ0
    (by linarith)
  -- the length of short cycles
  obtain ⟨ν, hν⟩ : ∃ ν, ν = η / (100 * R) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈C * Real.exp (4 / ν)⌉₊ := ⟨_, rfl⟩
  have hq1 : C * Real.exp (4 / ν) ≤ q := by rw [hq]; exact Nat.le_ceil _
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
    exact_mod_cast this
  refine ⟨q, δ₂, δ₃, c₁, C₁ * √η, hq0, hδ₂, hδ₃, hc₁, by positivity, ?_⟩
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hstage, hnum, hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4 / ν),
    hlog.eventually_ge_atTop (4 / η), hlog.eventually_ge_atTop η, hlog.eventually_ge_atTop C,
    Filter.eventually_ge_atTop 1] with n h1 h2 n1 n2 n3 n4 n5 hn H S₁ X k d w hd1 hd2 hG hX hw hwn
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at n1 n2 n3 n4 n5 hd1 hd2 hG hw
  have hl0 : 0 < l := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- nothing to do
    have h3 : pr (closingPool n S₁ X) (w / n) (fun S => ¬ HasCycles (H ∪ S) 0) ≤ 0 := by
      refine (pr_mono (B := fun _ => False) (by positivity) ((div_le_one hn0).mpr hwn)
        fun S _ h => h ⟨fun _ => 1, by simp, by simp, by simp⟩).trans (le_of_eq ?_)
      simp [pr]
    exact h3.trans (Real.exp_pos _).le
  obtain ⟨t₁, t₂, N⟩ := h2 d (by rw [← hl]; exact hd1) (by rw [← hl]; exact hd2)
  rw [← hl, ← hϱ] at N
  obtain ⟨Ea, σ, Ds, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ :=
    hG.setup N hn hk hq0 (show 0 < 4 / ν by positivity)
  obtain ⟨r, hr⟩ : ∃ r, r = η * l := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have e1 : ϱ * (η₀ * l) / 2 = r := by rw [hr, hη]; ring
  have e2 : 4 * (C * l) / (η₀ * l) = R := by rw [hR]; field_simp
  rw [e1, e2] at a2
  have hkC : (k : ℝ) ≤ C * l := by
    have h3 := hG.small
    have h4 : (1 - 4 * ε) * d ≤ 1 * d := by
      have : 0 ≤ d := by linarith
      gcongr; linarith
    linarith
  have hkΛ : (k : ℝ) ≤ Λ * r := by
    refine hkC.trans ?_
    rw [hr, ← mul_assoc]; gcongr
  have hrl : r ≤ Real.log n ^ 80 := by
    rw [hr, ← hl]
    calc η * l ≤ l * l := by gcongr
      _ = l ^ 2 := by ring
      _ ≤ l ^ 80 := pow_le_pow_right₀ n1 (by norm_num)
  have hS₁card : (#S₁ : ℝ) ≤ n * Real.log n ^ 80 := by
    have h3 := two_card_le_degrees (E := S₁) (fun e he => hG.nd e (hG.sub he)) (Δ := C * l)
      fun v => (hG.max v).trans' (by
        exact_mod_cast card_le_card fun p hp => mem_filter.mpr
          ⟨mem_univ _, hG.sub (mem_filter.mp hp).2⟩)
    have h4 : C * l ≤ l ^ 80 := by
      calc C * l ≤ l * l := by gcongr
        _ = l ^ 2 := by ring
        _ ≤ l ^ 80 := pow_le_pow_right₀ n1 (by norm_num)
    have h5 : (n : ℝ) * (C * l) ≤ n * l ^ 80 := by gcongr
    have h6 : (0 : ℝ) ≤ #S₁ := Nat.cast_nonneg _
    rw [← hl]; linarith
  have key := h1 k r w X Ea (closingPool n S₁ X) σ Ds (by rw [← hl, hr]) hrl hkΛ hX a2 a4 a5 a6 a7
    (fun i hi x h => by
      obtain ⟨⟨-, h3⟩, h4⟩ := mem_closingPool.mp h
      exact h3 (hG.atX _ (a3 i hi x) h4)) a8 a9
    (by
      rw [disjoint_left]
      exact fun e he he' => (mem_closingPool.mp he').1.2 (a1 he))
    (le_trans (by
      exact_mod_cast card_le_card ((filter_subset _ _).trans sdiff_subset))
        (card_completeBoard_le n))
    (le_trans (by
      refine Nat.cast_le.mpr (card_le_card fun e he => ?_)
      obtain ⟨-, h3, h4, h5⟩ := mem_filter.mp he
      by_contra hno
      refine h5 (mem_closingPool.mpr ⟨⟨?_, hno⟩, h4⟩)
      obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
      exact mem_completeBoard.mpr (by simpa using h3)) hS₁card)
    (fun i hi v hv => by
      have h3 : (#{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} : ℝ) ≤ 1 := by
        exact_mod_cast a10 i hi v hv
      rw [div_le_iff₀ hηpos] at n3
      refine h3.trans ?_
      rw [hr]; linarith)
    (fun v _ => by
      refine (a11 v).trans ?_
      rw [← hl]
      have h3 : 2 * k * Real.exp (4 / ν) / q ≤ 2 * l := by
        rw [div_le_iff₀ (by exact_mod_cast hq0)]
        calc 2 * k * Real.exp (4 / ν) ≤ 2 * (C * l) * Real.exp (4 / ν) := by gcongr
          _ = 2 * l * (C * Real.exp (4 / ν)) := by ring
          _ ≤ 2 * l * q := by gcongr
      have h4 : (l + 2 * k * Real.exp (4 / ν) / q) / (4 / ν) ≤ (l + 2 * l) / (4 / ν) := by gcongr
      have h5 : (l + 2 * l) / (4 / ν) = 3 / 4 * (ν * l) := by field_simp; ring
      have h6 : 1 / (100 * R) * r = ν * l := by rw [hr, hν]; field_simp
      rw [div_le_iff₀ hν0] at n2
      rw [h6]; linarith)
    (a12.trans (by
      have h3 : √(k : ℝ) ≤ √(Λ * r) := Real.sqrt_le_sqrt hkΛ
      have h4 : 16 * (n : ℝ) * √k ≤ 17 * n * √(Λ * r) := by gcongr; norm_num
      linarith))
    (by
      rw [hr, Real.sqrt_mul hηpos.le, ← mul_assoc]
      exact hw) hwn
  refine le_trans (pr_mono (by positivity) ((div_le_one hn0).mpr hwn) fun S _ h => ?_) key
  intro h'
  refine h ?_
  refine (hasCycles_of_family a3 h').mono (union_subset subset_union_left (union_subset ?_
    subset_union_right))
  exact (a1.trans hG.sub).trans subset_union_left

end MathlibExt.GraphTheory.HamiltonCyclePacking
