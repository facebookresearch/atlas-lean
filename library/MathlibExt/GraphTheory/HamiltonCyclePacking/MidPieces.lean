/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidChain
public import MathlibExt.GraphTheory.HamiltonCyclePacking.RemovalOff

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogStage
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseCore
import MathlibExt.GraphTheory.HamiltonCyclePacking.RandomSpread
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import Mathlib.Tactic

/-!
# Correctable reserves
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/-- The likely properties of a random graph of density `ρ` that serves as a reserve. -/
structure MidPiece (n : ℕ) (Q : Finset (Sym2 (Fin n))) (ρ ε₁ l : ℝ) (κ : ℕ) : Prop where
  deg : ∀ v, |(#{u | s(v, u) ∈ Q} : ℝ) - ρ * n| ≤ ε₁ * (ρ * n)
  up : UpperPairs (fun x y => s(x, y) ∈ Q) (4 * ρ) (48 * l)
  parts : ∃ Qa ⊆ Q, IsCorrector n Qa (ρ / 4) (4 * ρ) (48 * l) κ ∧
    IsCorrector n (Q \ Qa) (ρ / 4) (4 * ρ) (48 * l) κ

open Classical in
private theorem IsCorrector.degree_ge {n κ : ℕ} {D : Finset (Sym2 (Fin n))} {q β τ : ℝ}
    (h : IsCorrector n D q β τ κ) (hq : 0 < q) (v : Fin n) :
    q * ((n : ℝ) - 1) / 4 ≤ #{u | s(v, u) ∈ D} := by
  obtain ⟨-, S₁, hS₁, e1, e2⟩ := h
  convert (degree_of_even (B := fun x y => s(x, y) ∈ D) hq e1 e2 (fun x y _ h' => hS₁ h')
    (fun x y _ h' => (mem_sdiff.mp h').1) v).1

open Classical in
private theorem IsCorrector.pairCount_ge {n κ : ℕ} {D : Finset (Sym2 (Fin n))} {q β τ : ℝ}
    (h : IsCorrector n D q β τ κ) (hq : 0 < q) (hκ : 4 ≤ κ) (A C : Finset (Fin n)) (hA : κ ≤ #A)
    (hC : κ ≤ #C) : 3 / 16 * q * #A * #C ≤ (pairCount (fun x y => s(x, y) ∈ D) A C : ℝ) := by
  obtain ⟨-, S₁, hS₁, e1, e2⟩ := h
  exact lowerPairs_of_even hq (by exact_mod_cast hκ) e1 e2 (fun x y _ h' => hS₁ h')
    (fun x y _ h' => (mem_sdiff.mp h').1) A C (by exact_mod_cast hA) (by exact_mod_cast hC)

open Classical in
/- Removing pairs with few pairs at every vertex. -/
private theorem pairCount_sdiff_ge {n : ℕ} {D Rm : Finset (Sym2 (Fin n))} {E : ℝ}
    (hRm : ∀ v, (#{u | s(v, u) ∈ Rm} : ℝ) ≤ E) (A C : Finset (Fin n)) :
    (pairCount (fun x y => s(x, y) ∈ D) A C : ℝ) ≤
      pairCount (fun x y => s(x, y) ∈ D \ Rm) A C + #A * E := by
  have h1 : pairCount (fun x y => s(x, y) ∈ D) A C ≤
      pairCount (fun x y => s(x, y) ∈ D \ Rm) A C + ∑ x ∈ A, #{u | s(x, u) ∈ Rm} := by
    rw [pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    refine le_trans (card_le_card fun y hy => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_sdiff, mem_univ, true_and] at hy ⊢
    by_cases h4 : s(x, y) ∈ Rm
    · exact .inr h4
    · exact .inl ⟨hy.1, hy.2, h4⟩
  have h2 : ((∑ x ∈ A, #{u | s(x, u) ∈ Rm} : ℕ) : ℝ) ≤ #A * E := by
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => hRm x
  have h3 : (pairCount (fun x y => s(x, y) ∈ D) A C : ℝ) ≤
      pairCount (fun x y => s(x, y) ∈ D \ Rm) A C +
        ((∑ x ∈ A, #{u | s(x, u) ∈ Rm} : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

open Classical in
/-- If `Rm ⊆ D`, the degree remaining after removal plus the removed degree equals the original
degree at each vertex. -/
theorem card_nbr_sdiff {n : ℕ} {D Rm : Finset (Sym2 (Fin n))} (h : Rm ⊆ D) (v : Fin n) :
    #{u | s(v, u) ∈ D \ Rm} + #{u | s(v, u) ∈ Rm} = #{u | s(v, u) ∈ D} := by
  rw [← card_nbr_union disjoint_sdiff_self_left, sdiff_union_of_subset h]

/-- The numerical conditions for a piece. -/
structure PieceSize (n κ c N₃ : ℕ) (ρ ε₁ l δ : ℝ) : Prop where
  ε0 : 0 < ε₁
  ε1 : 2000 * ε₁ ≤ δ
  δ1 : δ ≤ 1 / 100
  κ1 : 200 * ε₁ * n ≤ κ
  κ2 : (κ : ℝ) ≤ δ * n
  κ3 : 2000 * (κ : ℝ) ≤ n
  κ4 : 4 ≤ κ
  l0 : 0 ≤ l
  big : 10 ^ 6 * l ≤ ε₁ * (ρ * n)
  big' : 1000 ≤ ε₁ * (ρ * n)
  N1 : 10 * (N₃ : ℝ) + 20 ≤ ε₁ * (ρ * n)
  c1 : |2 * (c : ℝ) - (1 - 4 * ε₁) * (ρ * n)| ≤ 2

/- Consequences of the numerical conditions. -/
private theorem PieceSize.facts {n κ c N₃ : ℕ} {ρ ε₁ l δ : ℝ} (N : PieceSize n κ c N₃ ρ ε₁ l δ)
    (hn : 100 ≤ n) : 0 < ρ ∧ 0 < ρ * n ∧ ε₁ * (ρ * n) ≤ 1 / 200000 * (ρ * n) ∧
      ρ / 4 * ((n : ℝ) - 1) / 4 = ρ * n / 16 - ρ / 16 ∧ ρ ≤ ρ * n / 100 ∧ 4 * ρ * κ ≤ ρ * n / 500 ∧
      3 * (ε₁ * (ρ * n)) ≤ 3 / 16 * (ρ / 4) * κ ∧ (0 : ℝ) < c ∧ 2 * (c : ℝ) ≤ ρ * n ∧
      1 / 4 * (ρ * n) ≤ c := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n8', n9, n10⟩ := N
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hκρ : 3 / 16 * (ρ / 4) * (200 * ε₁ * n) = 75 / 8 * (ε₁ * (ρ * n)) := by ring
  have hρn1 : ρ / 4 * ((n : ℝ) - 1) / 4 = ρ * n / 16 - ρ / 16 := by ring
  obtain ⟨M, hM⟩ : ∃ M, M = ρ * n := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    have h1 : 0 < ε₁ * M := by rw [hM]; linarith
    exact pos_of_mul_pos_right h1 n0.le
  have hρ0 : 0 < ρ := by
    rw [hM] at hM0; exact pos_of_mul_pos_left hM0 hn0.le
  have hε : ε₁ ≤ 1 / 200000 := by linarith
  have hεM : ε₁ * M ≤ 1 / 200000 * M := by gcongr
  have hc := abs_le.mp n10
  rw [← hM] at n8' hc
  refine ⟨hρ0, by rw [← hM]; exact hM0, by rw [← hM]; exact hεM, hρn1, ?_, ?_, ?_, by linarith,
    by rw [← hM]; linarith, by rw [← hM]; linarith⟩
  · rw [le_div_iff₀ (by norm_num)]; gcongr
  · calc 4 * ρ * (κ : ℝ) = ρ * (2000 * κ) / 500 := by ring
      _ ≤ ρ * n / 500 := by gcongr
  · calc 3 * (ε₁ * (ρ * n)) ≤ 3 / 16 * (ρ / 4) * (200 * ε₁ * n) := by
          rw [hκρ, ← hM]; have : 0 < ε₁ * M := by positivity
          linarith
      _ ≤ _ := by gcongr

open Classical in
/- Pairs between large sets after two removals. -/
private theorem piece_large {n κ c : ℕ} {Q Qa Rm Rm' : Finset (Sym2 (Fin n))} {ρ δ τ E₁ E₂ : ℝ}
    (ha : IsCorrector n Qa (ρ / 4) (4 * ρ) τ κ) (hQa : Qa ⊆ Q) (hn : 0 < n)
      (hρ : 0 < ρ) (hκ : 4 ≤ κ)
    (hκδ : (κ : ℝ) ≤ δ * n) (h1 : ∀ v, (#{u | s(v, u) ∈ Rm} : ℝ) ≤ E₁)
    (h2 : ∀ v, (#{u | s(v, u) ∈ Rm'} : ℝ) ≤ E₂) (hE : E₁ + E₂ ≤ 1 / 64 * (δ * (ρ * n)))
    (hc : 2 * (c : ℝ) ≤ ρ * n) {A C : Finset (Fin n)} (hA : δ * n ≤ #A) (hC : δ * n ≤ #C) :
    1 / 16 * (c : ℝ) / n * #A * #C ≤ (pairCount (fun x y => s(x, y) ∈ (Q \ Rm) \ Rm') A C : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hAκ : κ ≤ #A := by exact_mod_cast hκδ.trans hA
  have hCκ : κ ≤ #C := by exact_mod_cast hκδ.trans hC
  have h3 := ha.pairCount_ge (by positivity) hκ A C hAκ hCκ
  have h4 : (pairCount (fun x y => s(x, y) ∈ Qa) A C : ℝ) ≤
      pairCount (fun x y => s(x, y) ∈ Q) A C := by
    exact_mod_cast pairCount_mono (fun x y h => hQa h) A C
  have h5 := pairCount_sdiff_ge (D := Q) h1 A C
  have h6 := pairCount_sdiff_ge (D := Q \ Rm) h2 A C
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have h7 : E₁ + E₂ ≤ 1 / 64 * ρ * #C := by
    refine hE.trans ?_
    calc 1 / 64 * (δ * (ρ * n)) = 1 / 64 * ρ * (δ * n) := by ring
      _ ≤ _ := by gcongr
  have h8 : (#A : ℝ) * (E₁ + E₂) ≤ #A * (1 / 64 * ρ * #C) := by gcongr
  have h9 : 1 / 16 * (c : ℝ) / n * #A * #C ≤ 1 / 32 * ρ * #A * #C := by
    gcongr
    rw [div_le_iff₀ hn0]
    linarith
  have h10 : (#A : ℝ) * (1 / 64 * ρ * #C) = 1 / 64 * (ρ * #A * #C) := by ring
  have h11 : 1 / 32 * ρ * #A * #C = 1 / 32 * (ρ * #A * #C) := by ring
  have h12 : 3 / 16 * (ρ / 4) * #A * #C = 3 / 64 * (ρ * #A * #C) := by ring
  rw [h10] at h8
  rw [h11] at h9
  rw [h12] at h3
  linarith

open Classical in
/-- Under the size and separation hypotheses, a middle-range piece contains a correctable reserve
of degree `2c` on `X` and `2c + 2N₃ + 4` elsewhere. -/
theorem MidPiece.exists_correctable {n κ c N₃ : ℕ} {Q : Finset (Sym2 (Fin n))} {ρ ε₁ l δ : ℝ}
    {X : Finset (Fin n)} (hQ : MidPiece n Q ρ ε₁ l κ) (N : PieceSize n κ c N₃ ρ ε₁ l δ)
      (hn : 100 ≤ n)
    (hQb : Q ⊆ completeBoard n) (hXX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ Q)
    (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ Q} ≤ 1) :
    ∃ P ⊆ Q, (∀ v ∈ X, #{u | s(v, u) ∈ P} = 2 * c) ∧
      (∀ v ∉ X, #{u | s(v, u) ∈ P} = 2 * c + (2 * N₃ + 4)) ∧
      Correctable n X N₃ P c c 10 (1 / 16) δ := by
  obtain ⟨hρ0, hM0, hεM, hρn1, hρ1, hβκ, hκρ, hcr, hcM, hcM'⟩ := N.facts hn
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n8', n9, n10⟩ := N
  obtain ⟨hdeg, hup, Qa, hQa, ha, hb⟩ := hQ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨M, hM⟩ : ∃ M, M = ρ * n := ⟨_, rfl⟩
  rw [← hM] at hdeg n8 n8' n9 n10 hM0 hεM hρn1 hρ1 hβκ hκρ hcM hcM'
  have hN0 : (0 : ℝ) ≤ N₃ := Nat.cast_nonneg _
  have hc := abs_le.mp n10
  -- the first removal
  let f : Fin n → ℕ := fun v => #{u | s(v, u) ∈ Q} - (2 * c + if v ∈ X then 0 else 2 * N₃ + 4)
  have hle : ∀ v, 2 * c + (2 * N₃ + 4) ≤ #{u | s(v, u) ∈ Q} := by
    intro v
    have h1 := (abs_le.mp (hdeg v)).1
    have h2 : ((2 * c + (2 * N₃ + 4) : ℕ) : ℝ) ≤ #{u | s(v, u) ∈ Q} := by push_cast; linarith
    exact_mod_cast h2
  have hfX : ∀ v ∈ X, f v + 2 * c = #{u | s(v, u) ∈ Q} := fun v hv => by
    have := hle v
    simp only [f]; rw [ite_eq_left hv]; omega
  have hfo : ∀ v ∉ X, f v + (2 * c + (2 * N₃ + 4)) = #{u | s(v, u) ∈ Q} := fun v hv => by
    have := hle v
    simp only [f]; rw [ite_eq_right hv]; omega
  have hQd : ∀ e ∈ Q, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_completeBoard (hQb he)
  have hfe : Even (∑ v, f v) := by
    have h1 : ∑ v, #{u | s(v, u) ∈ Q} =
        ∑ v, f v + 2 * ∑ v : Fin n, (c + if v ∈ X then 0 else N₃ + 2) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ X
      · rw [← hfX v hv, ite_eq_left hv]; ring
      · rw [← hfo v hv, ite_eq_right hv]; ring
    have h2 := even_sum_degrees hQd
    rw [h1] at h2
    exact (Nat.even_add.mp h2).mpr (even_two_mul _)
  have hfub : ∀ v, (f v : ℝ) ≤ 5 * (ε₁ * M) + 2 := by
    intro v
    have h1 := (abs_le.mp (hdeg v)).2
    have h2 : f v + 2 * c ≤ #{u | s(v, u) ∈ Q} := by
      by_cases hv : v ∈ X
      · exact (hfX v hv).le
      · have := hfo v hv; omega
    have h3 : (f v : ℝ) + 2 * c ≤ #{u | s(v, u) ∈ Q} := by exact_mod_cast h2
    linarith
  have hsubX : ∀ {Q' : Finset (Sym2 (Fin n))}, Q' ⊆ Q → (∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ Q') ∧
      ∀ v, #{x ∈ X | s(x, v) ∈ Q'} ≤ 1 := fun h => ⟨fun x hx y hy h' => hXX x hx y hy (h h'),
    fun v => (card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1, h (mem_filter.mp hx).2⟩).trans (hX1 v)⟩
  obtain ⟨Rm, r1, r2⟩ := ha.exists_removal (X := X) (E := 3 * (ε₁ * M)) (δ := ε₁ * M / 2)
    (hsubX hQa).1 (hsubX hQa).2 (by positivity) n6 (by positivity) (by positivity)
    (by linarith) hfe (by linarith) (fun v hv => by
      have h1 := (abs_le.mp (hdeg v)).1
      have h2 : (f v : ℝ) + (2 * c + (2 * N₃ + 4)) = #{u | s(v, u) ∈ Q} := by
          exact_mod_cast hfo v hv
      linarith) (fun v _ => by have := hfub v; linarith) (fun v _ => by
      have h1 := ha.degree_ge (by positivity) v
      rw [hρn1] at h1
      have h2 := hfub v
      have h3 : (f v : ℝ) ≤ #{u | s(v, u) ∈ Qa} := by linarith
      exact_mod_cast h3) hκρ (by
      have h1 : 3 * (ε₁ * M) / (ε₁ * M / 2) = 6 := by field_simp; norm_num
      rw [h1, hρn1]; linarith)
  -- the reserve
  have hRmQ : Rm ⊆ Q := r1.trans hQa
  have hdegP : ∀ v, #{u | s(v, u) ∈ Q \ Rm} + f v = #{u | s(v, u) ∈ Q} := fun v => by
    rw [← r2 v]; exact card_nbr_sdiff hRmQ v
  have hPX : ∀ v ∈ X, #{u | s(v, u) ∈ Q \ Rm} = 2 * c := fun v hv => by
    have h1 := hdegP v
    have h2 := hfX v hv
    omega
  have hPo : ∀ v ∉ X, #{u | s(v, u) ∈ Q \ Rm} = 2 * c + (2 * N₃ + 4) := fun v hv => by
    have h1 := hdegP v
    have h2 := hfo v hv
    omega
  refine ⟨Q \ Rm, sdiff_subset, hPX, hPo, fun D hD0 hDN hDe => ?_⟩
  -- the second removal
  let g : Fin n → ℕ := fun v => if v ∈ X then 0 else 2 * N₃ + 4 + D v
  have hge : Even (∑ v, g v) := by
    have h1 : ∑ v, g v = 2 * ∑ v : Fin n, (if v ∈ X then 0 else N₃ + 2) + ∑ v, D v := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      simp only [g]
      by_cases hv : v ∈ X
      · rw [ite_eq_left hv, ite_eq_left hv, hD0 v hv, mul_zero]
      · rw [ite_eq_right hv, ite_eq_right hv]; ring
    rw [h1]
    exact (even_two_mul _).add hDe
  have hgo : ∀ v ∉ X, g v = 2 * N₃ + 4 + D v := fun v hv => ite_eq_right hv
  have hgX : ∀ v ∈ X, g v = 0 := fun v hv => ite_eq_left hv
  have hbQ : Q \ Qa ⊆ Q := sdiff_subset
  obtain ⟨Rm', r1', r2'⟩ := hb.exists_removal (X := X) (E := 2 * N₃ + 4) (δ := N₃ + 1)
    (hsubX hbQ).1 (hsubX hbQ).2 (by positivity) n6 (by positivity) (by positivity)
    (by linarith) hge (by linarith) (fun v hv => by
      rw [hgo v hv]; push_cast
      have : (0 : ℝ) ≤ D v := Nat.cast_nonneg _
      linarith) (fun v hv => by
      rw [hgo v hv]; push_cast
      have : (D v : ℝ) ≤ N₃ := by exact_mod_cast hDN v
      linarith) (fun v hv => by rw [hgX v hv]; exact Nat.zero_le _) (by linarith) (by
      have h1 : (2 * (N₃ : ℝ) + 4) / (N₃ + 1) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : ((2 * (N₃ : ℝ) + 4) / (N₃ + 1) + 1) * (4 * ρ * κ + 48 * l) ≤
          5 * (4 * ρ * κ + 48 * l) := by gcongr; linarith
      rw [hρn1]; linarith)
  have hRm'P : Rm' ⊆ Q \ Rm := fun e he => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (r1' he)
    exact mem_sdiff.mpr ⟨h1, fun h3 => h2 (r1 h3)⟩
  have hdegP' : ∀ v, #{u | s(v, u) ∈ (Q \ Rm) \ Rm'} + D v = 2 * c := by
    intro v
    have h1 := card_nbr_sdiff hRm'P v
    rw [r2' v] at h1
    by_cases hv : v ∈ X
    · rw [hgX v hv, hPX v hv] at h1; rw [hD0 v hv]; omega
    · rw [hgo v hv, hPo v hv] at h1; omega
  have hDr : ∀ v, (D v : ℝ) ≤ N₃ := fun v => by exact_mod_cast hDN v
  have hdr : ∀ v, (#{u | s(v, u) ∈ (Q \ Rm) \ Rm'} : ℝ) = 2 * c - D v := fun v => by
    have h1 : (#{u | s(v, u) ∈ (Q \ Rm) \ Rm'} : ℝ) + D v = 2 * c := by exact_mod_cast hdegP' v
    linarith
  refine ⟨(Q \ Rm) \ Rm', sdiff_subset, hdegP', fun v => ?_, fun v _ => ?_, ?_, fun A C hA hC => ?_⟩
  · rw [hdr]
    have : (0 : ℝ) ≤ D v := Nat.cast_nonneg _
    linarith
  · rw [hdr]; linarith [hDr v]
  · intro A C
    refine (hup.mono (fun x y h => (mem_sdiff.mp (mem_sdiff.mp h).1).1) A C).trans ?_
    have h1 : 4 * ρ ≤ 10 * (c : ℝ) / n := by
      rw [le_div_iff₀ hn0]
      have : 4 * ρ * n = 4 * M := by rw [hM]; ring
      linarith
    have h2 : 48 * l ≤ δ * c := by
      have h3 : 2000 * ε₁ * (c : ℝ) ≤ δ * c := by gcongr
      have h4 : ε₁ * (1 / 4 * M) ≤ ε₁ * c := by gcongr
      linarith
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right h2 (by positivity))
  · refine piece_large ha hQa (by omega) hρ0 n6 n4 (Rm := Rm) (Rm' := Rm')
      (E₁ := 5 * (ε₁ * M) + 2) (E₂ := 3 * N₃ + 4) (fun v => by rw [r2 v]; exact hfub v) (fun v => by
      rw [r2' v]
      by_cases hv : v ∈ X
      · rw [hgX v hv]; push_cast; positivity
      · rw [hgo v hv]; push_cast; linarith [hDr v]) ?_ (by rw [← hM]; exact hcM) hA hC
    rw [← hM]
    have h8 : 2000 * ε₁ * M ≤ δ * M := by gcongr
    linarith

open Classical in
/- Pairs of a relation outside a second one. -/
private theorem pairCount_le_add_sum {n : ℕ} {Q Q' : Fin n → Fin n → Prop} {g : Fin n → ℕ}
    (h : ∀ v, #{u | Q v u ∧ ¬ Q' v u} ≤ g v) (A C : Finset (Fin n)) :
    pairCount Q A C ≤ pairCount Q' A C + ∑ v ∈ A, g v := by
  rw [pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => le_trans (card_le_card fun u hu => ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_left (h v) _))
  obtain ⟨h0, h1⟩ := mem_filter.mp hu
  by_cases h2 : Q' v u
  · exact mem_union_left _ (mem_filter.mpr ⟨h0, h2⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)

open Classical in
/-- Under the size, cut and separation hypotheses, deleting pairs meeting `X` from the last
middle-range piece gives a wide reserve at scale `ρ n / 2`. -/
theorem MidPiece.isWide_last {n κ : ℕ} {L : Finset (Sym2 (Fin n))} {ρ ε₁ l δ : ℝ}
    {X : Finset (Fin n)} (hL : MidPiece n L ρ ε₁ l κ) (hn : 0 < n) (hρ : 0 < ρ) (hε : ε₁ ≤ 1 / 100)
    (hδ0 : 0 < δ) (hκ : 4 ≤ κ) (hκδ : (κ : ℝ) ≤ δ * n) (hl : 96 * l ≤ δ * (ρ * n))
    (hδρ : 128 ≤ δ * (ρ * n)) (hδ1 : δ ≤ 1) (hX : 256 * (#X : ℝ) ≤ δ ^ 2 * n)
    (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ L} ≤ 1) :
    IsWide n (L.filter fun e => ∀ x ∈ e, x ∉ X) X (ρ * n / 2) 10 (1 / 16) δ := by
  obtain ⟨hdeg, hup, Qa, hQa, ha, -⟩ := hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ x y, s(x, y) ∈ (L.filter fun e => ∀ x ∈ e, x ∉ X) ↔
    s(x, y) ∈ L ∧ x ∉ X ∧ y ∉ X := by
    intro x y
    simp only [mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  obtain ⟨Ea, hEa⟩ : ∃ Ea, Ea = L.filter fun e => ∀ x ∈ e, x ∉ X := ⟨_, rfl⟩
  rw [← hEa] at hmem ⊢
  have hM0 : 0 < ρ * n := by positivity
  have hεM : ε₁ * (ρ * n) ≤ 1 / 100 * (ρ * n) := by gcongr
  have hM128 : 128 ≤ ρ * n := hδρ.trans (mul_le_of_le_one_left hM0.le hδ1)
  have hsub : ∀ v, #{u | s(v, u) ∈ Ea} ≤ #{u | s(v, u) ∈ L} := fun v => card_le_card fun u hu =>
    mem_filter.mpr ⟨mem_univ _, ((hmem v u).mp (mem_filter.mp hu).2).1⟩
  have hrest : ∀ v, #{u | s(v, u) ∈ L} ≤ #{u | s(v, u) ∈ Ea} +
      (1 + if v ∈ X then #{u | s(v, u) ∈ L} else 0) := by
    intro v
    by_cases hv : v ∈ X
    · rw [ite_eq_left hv]; omega
    · rw [ite_eq_right hv, add_zero]
      refine le_trans (card_le_card fun u hu => ?_) ((card_union_le _ _).trans
        (Nat.add_le_add_left (hX1 v) _))
      have h1 := (mem_filter.mp hu).2
      by_cases h2 : u ∈ X
      · refine mem_union_right _ (mem_filter.mpr ⟨h2, ?_⟩)
        rw [Sym2.eq_swap]; exact h1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (hmem v u).mpr ⟨h1, hv, h2⟩⟩)
  refine ⟨fun v => ?_, fun v hv => ?_, ?_, fun A C hA hC => ?_⟩
  · have h1 : (#{u | s(v, u) ∈ Ea} : ℝ) ≤ #{u | s(v, u) ∈ L} := by exact_mod_cast hsub v
    have h2 := (abs_le.mp (hdeg v)).2
    linarith
  · have h1 := hrest v
    rw [ite_eq_right hv, add_zero] at h1
    have h2 : (#{u | s(v, u) ∈ L} : ℝ) ≤ #{u | s(v, u) ∈ Ea} + 1 := by exact_mod_cast h1
    have h3 := (abs_le.mp (hdeg v)).1
    linarith
  · intro A C
    refine (hup.mono (fun x y h => ((hmem x y).mp h).1) A C).trans ?_
    have h1 : 4 * ρ ≤ 10 * (ρ * n / 2) / n := by
      rw [le_div_iff₀ hn0]; linarith
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hAκ : κ ≤ #A := by exact_mod_cast hκδ.trans hA
    have hCκ : κ ≤ #C := by exact_mod_cast hκδ.trans hC
    have h3 := ha.pairCount_ge (by positivity) hκ A C hAκ hCκ
    have h4 : (pairCount (fun x y => s(x, y) ∈ Qa) A C : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ L) A C := by
      exact_mod_cast pairCount_mono (fun x y h => hQa h) A C
    have h5 : pairCount (fun x y => s(x, y) ∈ L) A C ≤ pairCount (fun x y => s(x, y) ∈ Ea) A C +
        ∑ v ∈ A, (1 + if v ∈ X then #{u | s(v, u) ∈ L} else 0) := by
      refine pairCount_le_add_sum (fun v => ?_) A C
      by_cases hv : v ∈ X
      · rw [ite_eq_left hv]
        refine le_trans (card_le_card fun u hu => ?_) (Nat.le_add_left _ _)
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact hu.1
      · rw [ite_eq_right hv, add_zero]
        refine le_trans (card_le_card fun u hu => ?_) (hX1 v)
        simp only [mem_filter, mem_univ, true_and] at hu
        obtain ⟨h1, h2⟩ := hu
        have h3 : u ∈ X := by
          by_contra h3; exact h2 ((hmem v u).mpr ⟨h1, hv, h3⟩)
        refine mem_filter.mpr ⟨h3, ?_⟩
        rw [Sym2.eq_swap]; exact h1
    have h6 : ((∑ v ∈ A, (1 + if v ∈ X then #{u | s(v, u) ∈ L} else 0) : ℕ) : ℝ) ≤
        #A + #X * (2 * (ρ * n)) := by
      rw [sum_add_distrib, ← card_eq_sum_ones, sum_ite_mem]
      push_cast
      gcongr
      refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ =>
        Nat.cast_nonneg _).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v _ => ?_
      have := (abs_le.mp (hdeg v)).2
      linarith
    have h7 : (pairCount (fun x y => s(x, y) ∈ L) A C : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ Ea) A C +
          ((∑ v ∈ A, (1 + if v ∈ X then #{u | s(v, u) ∈ L} else 0) : ℕ) : ℝ) := by exact_mod_cast h5
    obtain ⟨Y, hY⟩ : ∃ Y, Y = ρ * #A * #C := ⟨_, rfl⟩
    have h8 : 128 * (#A : ℝ) ≤ Y := by
      calc 128 * (#A : ℝ) ≤ δ * (ρ * n) * #A := by gcongr
        _ = ρ * #A * (δ * n) := by ring
        _ ≤ Y := by rw [hY]; gcongr
    have h9 : 256 * ((#X : ℝ) * (ρ * n)) ≤ Y := by
      calc 256 * ((#X : ℝ) * (ρ * n)) = 256 * #X * (ρ * n) := by ring
        _ ≤ δ ^ 2 * n * (ρ * n) := by gcongr
        _ = ρ * (δ * n) * (δ * n) := by ring
        _ ≤ Y := by rw [hY]; gcongr
    have e1 : 1 / 16 * (ρ * n / 2) / n * #A * #C = 1 / 32 * Y := by rw [hY]; field_simp; ring
    have e2 : 3 / 16 * (ρ / 4) * #A * #C = 3 / 64 * Y := by rw [hY]; ring
    rw [e1]
    rw [e2] at h3
    linarith

open Classical in
/-- A graph containing a corrector and meeting the stated separation, degree and slack bounds has a
`2a`-regular spanning subset. -/
theorem IsCorrector.exists_regular {n κ a : ℕ} {M M' : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {q β τ E δ : ℝ} (hM : IsCorrector n M q β τ κ) (hMM : M ⊆ M') (hM' : M' ⊆ completeBoard n)
    (hXX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ M') (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ M'} ≤ 1) (hq : 0 < q)
    (hκ : 4 ≤ κ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hE0 : 1 / 2 ≤ E) (hδ : 0 < δ)
    (h0 : ∀ v, 2 * a ≤ #{u | s(v, u) ∈ M'})
    (h1 : ∀ v ∉ X, 2 * (a : ℝ) + 2 * δ + 2 ≤ #{u | s(v, u) ∈ M'})
    (h2 : ∀ v, (#{u | s(v, u) ∈ M'} : ℝ) + 1 ≤ 2 * a + 2 * E) (n0 : 2 * E ≤ q * ((n : ℝ) - 1) / 4)
    (n1 : E ≤ 3 / 16 * q * κ) (n2 : (E / δ + 1) * (β * κ + τ) + E + τ + 1 ≤ q * ((n : ℝ) - 1) / 4) :
    ∃ W ⊆ M', ∀ v, #{u | s(v, u) ∈ W} = 2 * a := by
  let f : Fin n → ℕ := fun v => #{u | s(v, u) ∈ M'} - 2 * a
  have hf : ∀ v, f v + 2 * a = #{u | s(v, u) ∈ M'} := fun v => Nat.sub_add_cancel (h0 v)
  have hfr : ∀ v, (f v : ℝ) + 2 * a = #{u | s(v, u) ∈ M'} := fun v => by exact_mod_cast hf v
  have hfe : Even (∑ v, f v) := by
    have h3 : ∑ v, #{u | s(v, u) ∈ M'} = ∑ v, f v + 2 * ∑ _v : Fin n, a := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => (hf v).symm
    have h4 := even_sum_degrees (fun e he => not_isDiag_of_mem_completeBoard (hM' he))
    rw [h3] at h4
    exact (Nat.even_add.mp h4).mpr (even_two_mul _)
  obtain ⟨Rm, r1, r2⟩ := hM.exists_removal (X := X) (E := E) (δ := δ) (f := f)
    (fun x hx y hy h => hXX x hx y hy (hMM h)) (fun v => (card_le_card fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, hMM (mem_filter.mp hx).2⟩).trans (hX1 v))
    hq hκ hβ hτ hE0 hfe hδ (fun v hv => by have := h1 v hv; have := hfr v; linarith)
    (fun v _ => by have := h2 v; have := hfr v; linarith) (fun v _ => by
      have h3 := hM.degree_ge hq v
      have h4 : (f v : ℝ) ≤ #{u | s(v, u) ∈ M} := by have := h2 v; have := hfr v; linarith
      exact_mod_cast h4) n1 n2
  refine ⟨M' \ Rm, sdiff_subset, fun v => ?_⟩
  have h3 := card_nbr_sdiff (r1.trans hMM) v
  rw [r2 v] at h3
  have := hf v
  omega

open Classical in
/-- Under the stated order, rate and cut bounds, a board subset of density `2q` fails the corrector
conditions with probability at most `20 / n³`. -/
theorem pr_not_corrector_le {n κ : ℕ} {q β τ : ℝ} (hn : 10 ≤ n) (hq0 : 0 < q) (hq1 : 2 * q ≤ 1)
    (hκ : 4 ≤ κ) (h1 : 400 * (n : ℝ) ≤ q * (κ : ℝ) ^ 2) (h2 : 400 * Real.log n ≤ q * n)
    (hβ : 8 * q ≤ β) (hτ : 48 * Real.log n ≤ τ) :
    pr (completeBoard n) (2 * q) (fun D => ¬ IsCorrector n D q β τ κ) ≤ 20 / (n : ℝ) ^ 3 := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have E1 := pr_not_upper_le (n := n) hn (q := 2 * q) (by linarith) hq1
  have E2 := pr_no_split_le (ρ := 2 * q) (q := 1 / 2) (by linarith) hq1 (by norm_num)
    (by norm_num) (completeBoard n) (fun S => ¬ Even₂ n q κ S) fun S => ¬ Even₂ n q κ S
  have e1 : 2 * q * (1 / 2) = q := by ring
  have e2 : 2 * q * (1 - 1 / 2) = q := by ring
  rw [e1, e2] at E2
  have E3 := pr_not_even_le (n := n) hn (q := q) (κ := κ) hq0 (by linarith) hκ0 h1 h2
  have E4 := (pr_or_le (E := completeBoard n) (ρ := 2 * q) (by linarith) hq1).trans
    (add_le_add E1 (E2.trans (add_le_add E3 E3)))
  refine le_trans (pr_mono (by linarith) hq1 fun D _ hno => ?_) (E4.trans (le_of_eq (by ring)))
  by_contra hall
  simp only [not_or, not_not] at hall
  obtain ⟨h3, S, s1, s2, s3⟩ := hall
  refine hno ⟨fun A C => (h3 A C).trans ?_, S, s1, s2, s3⟩
  have e3 : 4 * (2 * q) ≤ β := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e3
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right hτ (by positivity))

open Classical in
/-- Under the stated order, rate and cut bounds, a board subset of density `ρ` fails the
middle-range piece conditions with probability at most `50 / n³`. -/
theorem pr_not_midPiece_le {n κ : ℕ} {ρ ε₁ : ℝ} (hn : 100 ≤ n) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε0 : 0 < ε₁) (hε1 : ε₁ ≤ 1) (hκ : 4 ≤ κ) (h1 : 1600 * (n : ℝ) ≤ ρ * (κ : ℝ) ^ 2)
    (h2 : 1600 * Real.log n ≤ ρ * n) (h3 : 256 * Real.log n ≤ ε₁ ^ 2 * (ρ * n))
    (h4 : 4 ≤ ε₁ * (ρ * n)) :
    pr (completeBoard n) ρ (fun D => ¬ MidPiece n D ρ ε₁ (Real.log n) κ) ≤ 50 / (n : ℝ) ^ 3 := by
  have hn1 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : 0 < ρ * n := by positivity
  have E1 : pr (completeBoard n) ρ (fun D => ∃ v, ε₁ * (ρ * n) / 2 + ρ * (1 : ℕ) ≤
      |(#{y | s(v, y) ∈ D} : ℝ) - ρ * n|) ≤ 1 / (n : ℝ) ^ 3 := by
    refine (pr_degree_deviation
      (fun v => card_not_mem_completeBoard v) hρ0.le hρ1 (by positivity) (by nlinarith)).trans
      (large_deviation hn1 ?_)
    have e1 : (ε₁ * (ρ * n) / 2) ^ 2 / (4 * (ρ * n)) = ε₁ ^ 2 * (ρ * n) / 16 := by
      field_simp; ring
    rw [e1]; linarith
  have E2 := pr_not_upper_le (n := n) (by omega) hρ0.le hρ1
  have E3 := pr_no_split_le (ρ := ρ) (q := 1 / 2) hρ0.le hρ1 (by norm_num) (by norm_num)
    (completeBoard n) (fun S => ¬ IsCorrector n S (ρ / 4) (4 * ρ) (48 * Real.log n) κ)
    fun S => ¬ IsCorrector n S (ρ / 4) (4 * ρ) (48 * Real.log n) κ
  have e1 : ρ * (1 / 2) = 2 * (ρ / 4) := by ring
  have e2 : ρ * (1 - 1 / 2) = 2 * (ρ / 4) := by ring
  rw [e1, e2] at E3
  have E4 := pr_not_corrector_le (n := n) (κ := κ) (q := ρ / 4) (β := 4 * ρ) (τ := 48 * Real.log n)
    (by omega) (by positivity) (by linarith) hκ (by linarith) (by linarith) (by linarith) le_rfl
  have E5 := (pr_or_le (E := completeBoard n) hρ0.le hρ1).trans (add_le_add E1
    ((pr_or_le (E := completeBoard n) hρ0.le hρ1).trans (add_le_add E2 (E3.trans
      (add_le_add E4 E4)))))
  refine le_trans (pr_mono hρ0.le hρ1 fun D _ hno => ?_) (E5.trans ?_)
  · by_contra hall
    simp only [not_or, not_not] at hall
    obtain ⟨h5, h6, S, s1, s2, s3⟩ := hall
    push Not at h5
    refine hno ⟨fun v => ?_, h6, S, s1, s2, s3⟩
    refine (h5 v).le.trans ?_
    push_cast; linarith
  · rw [← add_div, ← add_div, ← add_div]
    gcongr
    norm_num

end MathlibExt.GraphTheory.HamiltonCyclePacking
