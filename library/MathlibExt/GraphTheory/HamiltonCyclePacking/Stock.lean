/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LatePivots

import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import MathlibExt.GraphTheory.HamiltonCyclePacking.RandomSpread
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import Mathlib.Tactic

/-!
# Selecting the rotation part of a late reserve
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {R θ ρ K δ ε : ℝ} {P B : Finset (Sym2 (Fin n))}

/-- A possible source of rotation edges of degree `D` with local and global cut estimates. -/
structure Stock (P : Finset (Sym2 (Fin n))) (D δ ε : ℝ) : Prop where
  deg : ∀ v, |(#{p | s(v, p) ∈ P} : ℝ) - D| ≤ D / 1000
  up : UpperPairs (fun x y => s(x, y) ∈ P) (8 * D / n) (δ * D)
  cuts : ∀ A C : Finset (Fin n),
    |(pairCount (fun x y => s(x, y) ∈ P) A C : ℝ) - D / n * #A * #C| ≤ ε * D * n

/-- Numerical requirements for the random selection from a stock of degree `K R`. -/
structure StockSize (n : ℕ) (K R θ ρ δ ε : ℝ) : Prop where
  n0 : 0 < n
  R0 : 0 < R
  θ0 : 0 < θ
  ρ0 : 0 < ρ
  K1 : 10 ^ 6 ≤ K
  ε0 : 0 < ε
  ε1 : ε ≤ 1
  δ0 : 0 < δ
  δ1 : 9 * δ * K ≤ ρ * θ / 10000
  small : 3 * ε ≤ ρ * θ / 10000 * δ
  large : 3 * ε + 100 / K ≤ θ ^ 2 / (8 * 10 ^ 6)
  Kr : 100 ≤ K * R
  loc : 16 * (2 * K * R * 2 + 1) * Real.exp (-(R / (8 * 10 ^ 6))) ≤ 1
  glob : 4 * (n : ℝ) + 4 ≤ ε ^ 2 * R * n / 8

/-- Under the stock, scale and exclusion bounds there is a subset of `P` outside `B` satisfying
`LateCuts` with degrees at most `1.01 R` everywhere and at least `0.95 R` off `X`. -/
theorem Stock.select (h : Stock P (K * R) δ ε) (hs : StockSize n K R θ ρ δ ε)
    (hp : P ⊆ completeBoard n) {X : Finset (Fin n)}
    (hb : ∀ v ∉ X, (#{p | s(v, p) ∈ B} : ℝ) ≤ 100 * R) (hbc : 2 * (#B : ℝ) ≤ 100 * R * n) :
    ∃ Ea ⊆ P \ B, LateCuts Ea R θ ρ ∧
      (∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 101 / 100 * R) ∧
      ∀ v ∉ X, 95 / 100 * R ≤ #{p | s(v, p) ∈ Ea} := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast hs.n0
  have hK : 0 < K := by linarith [hs.K1]
  have hR := hs.R0
  have hδ := hs.δ0
  have hε := hs.ε0
  have hρ := hs.ρ0
  have hθ := hs.θ0
  let r := ⌊2 * K * R⌋₊
  have hd : ∀ v, #{p | s(v, p) ∈ P \ B} ≤ r := by
    intro v
    apply Nat.le_floor
    have h1 := (abs_le.mp (h.deg v)).2
    have h2 : #{p | s(v, p) ∈ P \ B} ≤ #{p | s(v, p) ∈ P} :=
      card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hp).2).1⟩
    linarith [Nat.cast_le (α := ℝ) |>.mpr h2, mul_pos hK hR]
  have hr : (r : ℝ) ≤ 2 * K * R := Nat.floor_le (by positivity)
  have he : ∀ e ∈ P \ B, ¬ e.IsDiag := fun e h => not_isDiag_of_mem_completeBoard
    (hp (mem_sdiff.mp h).1)
  have e1 : 1 / K * (2 * K * R) = 2 * R := by field_simp
  have e2 : 1 / K * (n * (2 * K * R)) = 2 * R * n := by field_simp
  obtain ⟨Ea, ha, hdeg, hcut⟩ := exists_pivot_thinning hs.n0 (by positivity : 0 < 2 * K * R)
    (by positivity : 0 < 1 / K) ((div_le_one hK).mpr (by linarith [hs.K1])) he univ hd hr
    (show 0 < R / 1000 by positivity) (by rw [e1]; linarith)
    (show 0 < ε * R * n by positivity) (by
      rw [e2]; linarith [mul_le_mul_of_nonneg_right hs.ε1 (mul_pos hR hn).le, mul_pos hR hn])
    (by
      rw [e1, show (R / 1000) ^ 2 / (4 * (2 * R)) = R / (8 * 10 ^ 6) by field_simp; ring]
      refine le_trans ?_ hs.loc
      gcongr)
    (by
      rw [e2, show (ε * R * n) ^ 2 / (4 * (2 * R * n)) = ε ^ 2 * R * n / 8 by field_simp; ring]
      exact hs.glob)
  have hnd : ∀ e ∈ Ea, ¬ e.IsDiag := fun e h => he e (ha h)
  have hpm : Ea ⊆ P := ha.trans sdiff_subset
  have hbound (v) : (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 101 / 100 * R ∧
      (v ∉ X → 95 / 100 * R ≤ #{p | s(v, p) ∈ Ea}) := by
    have hv := abs_lt.mp (hdeg v)
    have hv' := abs_le.mp (h.deg v)
    have h1 := card_nbr_sdiff (inter_subset_left (s₁ := P) (s₂ := B)) v
    rw [sdiff_inter_self_left] at h1
    have h2 : #{u | s(v, u) ∈ P ∩ B} ≤ #{u | s(v, u) ∈ B} := card_le_card fun u hu =>
      mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hu).2).2⟩
    have h3 : (#{u | s(v, u) ∈ P \ B} : ℝ) + #{u | s(v, u) ∈ P ∩ B} = #{u | s(v, u) ∈ P} := by
      exact_mod_cast h1
    have h5 := mul_le_mul_of_nonneg_right hs.K1 hR.le
    rw [one_div, inv_mul_eq_div] at hv
    have h6 : ((#{u | s(v, u) ∈ P \ B} : ℝ) / K) * K = #{u | s(v, u) ∈ P \ B} :=
      div_mul_cancel₀ _ hK.ne'
    have h7 := Nat.cast_nonneg (α := ℝ) #{u | s(v, u) ∈ P ∩ B}
    constructor
    · apply le_of_mul_le_mul_right _ hK
      linarith [mul_lt_mul_of_pos_right hv.2 hK]
    · intro hx
      have h4 := (Nat.cast_le (α := ℝ) |>.mpr h2).trans (hb v hx)
      apply le_of_mul_le_mul_right _ hK
      linarith [mul_lt_mul_of_pos_right hv.1 hK]
  refine ⟨Ea, ha, ⟨hnd, ?_, ?_⟩, fun v => (hbound v).1, fun v => (hbound v).2⟩
  · intro A C
    have ha0 : (0 : ℝ) ≤ #A := by positivity
    have hc0 : (0 : ℝ) ≤ #C := by positivity
    by_cases hsmall : (#A : ℝ) + #C ≤ δ * n
    · have hm := h.up.mono (fun x y he => hpm he) A C
      have h1 : 8 * (K * R) / n * #A * #C ≤ 8 * δ * K * R * (#A + #C) := by
        calc _ ≤ 8 * (K * R) / n * (δ * n) * ((#A : ℝ) + #C) := by gcongr <;> linarith
          _ = _ := by field_simp
      have h2 := mul_le_mul_of_nonneg_right hs.δ1
        (show 0 ≤ R * ((#A : ℝ) + #C) by positivity)
      linarith [show 0 ≤ 4 * R / n * #A * #C by positivity]
    · have ht := (abs_le.mp (hcut A C)).2
      have hm : (pairCount (fun x y => s(x, y) ∈ P \ B) A C : ℝ) ≤
          pairCount (fun x y => s(x, y) ∈ P) A C := by
        exact_mod_cast pairCount_mono (Q := fun x y => s(x, y) ∈ P \ B)
          (Q' := fun x y => s(x, y) ∈ P) (fun _ _ he => (mem_sdiff.mp he).1) A C
      have hc := mul_le_mul_of_nonneg_left (hm.trans (sub_le_iff_le_add.mp
        (abs_le.mp (h.cuts A C)).2)) (show 0 ≤ 1 / K by positivity)
      have eq : 1 / K * (ε * (K * R) * n + K * R / n * #A * #C) =
          ε * R * n + R / n * #A * #C := by field_simp
      rw [eq] at hc
      have h2 := mul_le_mul_of_nonneg_right hs.small (mul_pos hR hn).le
      have h3 := mul_le_mul_of_nonneg_left (not_le.mp hsmall).le
        (show 0 ≤ ρ * (θ * R) / 10000 by positivity)
      rw [show 4 * R / n = 4 * (R / n) by ring]
      linarith [show 0 ≤ R / n * #A * #C by positivity]
  · intro H C hH hC
    have ht := (abs_le.mp (hcut H C)).1
    have h1 : pairCount (fun x y => s(x, y) ∈ P) H C ≤
        pairCount (fun x y => s(x, y) ∈ P \ B) H C + 2 * #B := by
      refine le_trans (pairCount_le_add (Q₂ := fun x y => s(x, y) ∈ B) ?_ H C)
        (Nat.add_le_add_left (pairCount_le_of_mem (fun _ _ _ _ h => h)) _)
      intro x y hxy
      by_cases h : s(x, y) ∈ B
      · exact .inr h
      · exact .inl (mem_sdiff.mpr ⟨hxy, h⟩)
    have h2 := Nat.cast_le (α := ℝ) |>.mpr h1
    push_cast at h2
    have h3 := (abs_le.mp (h.cuts H C)).1
    have h4 : K * R / n * #H * #C - ε * (K * R) * n - n * (100 * R) ≤
        (pairCount (fun x y => s(x, y) ∈ P \ B) H C : ℝ) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / K by positivity)
    have eq : 1 / K * (K * R / n * #H * #C - ε * (K * R) * n - n * (100 * R)) =
        R / n * #H * #C - ε * R * n - 100 / K * R * n := by field_simp
    rw [eq] at h5
    have h6 := mul_le_mul_of_nonneg_right hs.large (mul_pos hR hn).le
    have h7 : θ ^ 2 / (8 * 10 ^ 6) * (R * n) ≤ R / (2 * n) * #H * #C := by
      calc _ ≤ R / (2 * n) * (θ * n / 2000) * (θ * n / 200) := by
                field_simp; norm_num
        _ ≤ _ := by gcongr
    rw [show R / n = 2 * (R / (2 * n)) by field_simp] at h5
    linarith [show 0 ≤ R / (2 * n) * #H * #C by positivity]

end MathlibExt.GraphTheory.HamiltonCyclePacking
