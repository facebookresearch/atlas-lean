/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extremes
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidEvents

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidQuantile
import MathlibExt.GraphTheory.HamiltonCyclePacking.Regularize
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The packing theorem when the mean degree lies between the logarithm and one of its powers
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/- The union bound over small sets of vertices and small sets of pairs. -/
private theorem pr_union_sets_le {n N₂ N₄ : ℕ} {E : Finset (Sym2 (Fin n))} (hn : 2 ≤ n) {ρ b : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hb : 0 ≤ b)
    (Q : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℕ → Finset (Sym2 (Fin n)) → Prop)
    (hQ : ∀ X A k, #X ≤ N₂ → pr E ρ (Q X A k) ≤ b) :
    pr E ρ (fun S => ∃ (X : Finset (Fin n)) (A : Finset (Sym2 (Fin n))) (k : ℕ),
      #X ≤ N₂ ∧ A ⊆ completeBoard n ∧ #A ≤ N₄ ∧ k ≤ n ∧ Q X A k S) ≤
      ((n : ℝ) ^ N₂ * Real.exp 1) * (((n : ℝ) ^ 2) ^ N₄ * Real.exp 1) * (2 * n) * b := by
  let I₁ : Finset (Finset (Fin n)) := {Z ∈ (univ : Finset (Fin n)).powerset | #Z ≤ N₂}
  let I₂ : Finset (Finset (Sym2 (Fin n))) := {Z ∈ (completeBoard n).powerset | #Z ≤ N₄}
  let I : Finset (Finset (Fin n) × Finset (Sym2 (Fin n)) × ℕ) := I₁ ×ˢ I₂ ×ˢ range (n + 1)
  have hone : ∀ i ∈ I, pr E ρ (Q i.1 i.2.1 i.2.2) ≤ b := by
    rintro ⟨X, A, k⟩ hi
    obtain ⟨h2, h3⟩ := mem_product.mp hi
    exact hQ X A k (mem_filter.mp h2).2
  have h2 := pr_exists_card_le h0 h1 I _ hone
  refine (pr_mono h0 h1 fun S _ h => ?_).trans (h2.trans ?_)
  · obtain ⟨X, A, k, h3, h4, h5, h6, h7⟩ := h
    exact ⟨(X, A, k), mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h3⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr h4, h5⟩,
        mem_range.mpr (Nat.lt_succ_of_le h6)⟩⟩, h7⟩
  · gcongr
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hcB : 1 ≤ #(completeBoard n) := by
      refine card_pos.mpr ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), mem_completeBoard.mpr ?_⟩
      simp [Fin.ext_iff]
    have e1 := card_small_subsets_le (E := (univ : Finset (Fin n)))
      (by rw [card_univ, Fintype.card_fin]; omega) N₂
    have e2 := card_small_subsets_le hcB N₄
    rw [card_univ, Fintype.card_fin] at e1
    have e3 : (#(completeBoard n) : ℝ) ^ N₄ ≤ ((n : ℝ) ^ 2) ^ N₄ := by
      gcongr; exact card_completeBoard_le n
    have e4 : (#I : ℝ) = #I₁ * (#I₂ * (n + 1)) := by
      simp only [I, card_product, card_range]; push_cast; ring
    rw [e4, mul_assoc]
    have e5 : (#I₂ : ℝ) ≤ ((n : ℝ) ^ 2) ^ N₄ * Real.exp 1 := e2.trans (by gcongr)
    gcongr
    linarith

open Classical in
/-- A regular graph and a chain of reserves in the first round and the pairs at the exceptional
vertices. -/
private structure MidGood (n : ℕ) (S₁ A : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (m k N₃ : ℕ)
    (δ C₁ w : ℝ) : Prop where
  atX : ∀ e ∈ A, ∃ x ∈ X, x ∈ e
  chain : ∃ (a : ℕ) (W F : Finset (Sym2 (Fin n))), MidChain n X N₃ 1 10 10 (1 / 16) δ C₁ w m a k F ∧
    W ⊆ S₁ ∪ A ∧ F ⊆ S₁ ∪ A ∧ Disjoint W F ∧ ∀ v, #{u | s(v, u) ∈ W} = 2 * a

open Classical in
/-- The closing pairs in the second round do not complete the Hamilton cycles. -/
private def MidFail (n : ℕ) (S₁ : Finset (Sym2 (Fin n))) (m N₃ q : ℕ) (δ C₁ w Δ : ℝ)
    (X : Finset (Fin n))
    (A : Finset (Sym2 (Fin n))) (k : ℕ) (S : Finset (Sym2 (Fin n))) : Prop :=
  MidGood n S₁ A X m k N₃ δ C₁ w ∧ NiceGraph n ((S₁ ∪ A) ∪ (S ∩ closingPool n S₁ X)) X q Δ ∧
    (∀ v, #{u | s(v, u) ∈ S ∩ closingPool n S₁ X} ≤ N₃) ∧
      ¬ HasCycles ((S₁ ∪ A) ∪ (S ∩ closingPool n S₁ X)) k

open Classical in
/- The probability of a failure for given exceptional sets. -/
private theorem pr_midFail_le {n : ℕ} {S₁ : Finset (Sym2 (Fin n))} {m N₃ q : ℕ} {δ C₁ c₁ w Δ ρ : ℝ}
    {X : Finset (Fin n)} {A : Finset (Sym2 (Fin n))} {k : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hchain : ∀ (a : ℕ) (F : Finset (Sym2 (Fin n))),
      MidChain n X N₃ 1 10 10 (1 / 16) δ C₁ w m a k F → ∀ (G W : Finset (Sym2 (Fin n))), W ⊆ G →
      F ⊆ G → Disjoint W F → (∀ v, #{u | s(v, u) ∈ W} = 2 * a) →
      pr (closingPool n G X) ρ (fun C => NiceGraph n (G ∪ C) X q Δ ∧
        (∀ v, #{u | s(v, u) ∈ C} ≤ N₃) ∧ ¬ HasCycles (W ∪ F ∪ C) k) ≤
          (m + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w)))) :
    pr (completeBoard n \ S₁) ρ (MidFail n S₁ m N₃ q δ C₁ w Δ X A k) ≤
      (m + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w))) := by
  by_cases hG : MidGood n S₁ A X m k N₃ δ C₁ w
  · obtain ⟨hA, a, W, F, h1, h2, h3, h4, h5⟩ := hG
    have hpool : closingPool n S₁ X = closingPool n (S₁ ∪ A) X := by
      ext e
      rw [mem_closingPool, mem_closingPool, mem_union]
      constructor
      · rintro ⟨⟨h6, h7⟩, h8⟩
        refine ⟨⟨h6, ?_⟩, h8⟩
        rintro (h9 | h9)
        · exact h7 h9
        · obtain ⟨x, hx, hxe⟩ := hA e h9
          exact h8 x hxe hx
      · rintro ⟨⟨h6, h7⟩, h8⟩
        exact ⟨⟨h6, fun h9 => h7 (.inl h9)⟩, h8⟩
    refine le_trans (pr_mono hρ0 hρ1 fun S _ h => h.2) (le_trans (le_of_eq
      (pr_inter_eq (A := closingPool n S₁ X) (filter_subset _ _) ρ fun C =>
        NiceGraph n ((S₁ ∪ A) ∪ C) X q Δ ∧ (∀ v, #{u | s(v, u) ∈ C} ≤ N₃) ∧
          ¬ HasCycles ((S₁ ∪ A) ∪ C) k)) ?_)
    rw [hpool]
    refine le_trans (pr_mono hρ0 hρ1 fun C _ h => ⟨h.1, h.2.1, fun h' => h.2.2 (h'.mono ?_)⟩)
      (hchain a F h1 (S₁ ∪ A) W h2 h3 h4 h5)
    exact union_subset_union_left (union_subset h2 h3)
  · exact pr_void (fun S _ h => hG h.1) (by positivity)

/- The numbers of the union bound. -/
private theorem mid_union_small {n N₂ N₃ m L : ℕ} {l η c₁ C₁ d δ γ₀ : ℝ} (hη : 0 < η)
    (hl : MidLarge l η δ γ₀ (c₁ * C₁) L) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hn : (n : ℝ) = Real.exp l)
    (hd : l ≤ d) (hN₂ : (N₂ : ℝ) ≤ Real.exp (l / 5)) (hN₃ : (N₃ : ℝ) ≤ l ^ 70)
    (hm : (m : ℝ) + 1 ≤ 60 * l) :
    ((n : ℝ) ^ N₂ * Real.exp 1) * (((n : ℝ) ^ 2) ^ (N₂ * N₃) * Real.exp 1) * (2 * n) *
      ((m + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * (C₁ * √d))))) ≤ η := by
  have hl1000 := hl.big
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hc : 0 < c₁ * C₁ := by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (l / 5) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  rw [← hE] at hN₂
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos l
  have hsd : 1 ≤ √d := Real.one_le_sqrt.mpr (by linarith)
  have hsl : √l ≤ √d := Real.sqrt_le_sqrt hd
  have hN₃1 : (N₃ : ℝ) + 1 ≤ l ^ 71 := by
    have h1 : 1 ≤ l ^ 70 := one_le_pow₀ hl1
    calc (N₃ : ℝ) + 1 ≤ 2 * l ^ 70 := by linarith
      _ ≤ l * l ^ 70 := by gcongr; linarith
      _ = _ := by ring
  have e1 : (n : ℝ) ^ N₂ = Real.exp (N₂ * l) := by rw [hn, ← Real.exp_nat_mul]
  have e2 : ((n : ℝ) ^ 2) ^ (N₂ * N₃) = Real.exp (2 * (N₂ * N₃) * l) := by
    rw [hn, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
  have e3 : ((N₃ : ℝ) + 1) ^ n ≤ Real.exp (n * (71 * Real.log l)) := by
    have h1 : (N₃ : ℝ) + 1 ≤ Real.exp (71 * Real.log l) := by
      refine hN₃1.trans (le_of_eq ?_)
      rw [mul_comm, Real.exp_mul, Real.exp_log hl0]
      exact_mod_cast (Real.rpow_natCast l 71).symm
    rw [Real.exp_nat_mul]; gcongr
  have e4 : (m : ℝ) + 1 ≤ Real.exp (60 * l) := by
    have := Real.add_one_le_exp (60 * l); linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  -- the two large terms
  have k1 : n * (71 * Real.log l) ≤ c₁ * C₁ / 2 * (n * √d) := by
    have h3 := hl.b2
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h3
    have h4 : 71 * Real.log l ≤ c₁ * C₁ / 2 * √d := by
      have : √l * (c₁ * C₁) ≤ √d * (c₁ * C₁) := by gcongr
      linarith
    calc n * (71 * Real.log l) ≤ n * (c₁ * C₁ / 2 * √d) := by gcongr
      _ = _ := by ring
  have k2 : 70 * l ^ 71 * E ≤ c₁ * C₁ / 2 * (n * √d) := by
    have h3 := hl.b1
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h3
    have h4 : (n : ℝ) = Real.exp (4 / 5 * l) * E := by
      rw [hn, hE, ← Real.exp_add]; ring_nf
    calc 70 * l ^ 71 * E ≤ Real.exp (4 / 5 * l) * (c₁ * C₁) / 2 * E := by gcongr; linarith
      _ = c₁ * C₁ / 2 * (n * 1) := by rw [h4]; ring
      _ ≤ _ := by gcongr
  have key : N₂ * l + 1 + (2 * (N₂ * N₃) * l + 1) + (1 + l) + 60 * l +
      n * (71 * Real.log l) - c₁ * n * (C₁ * √d) ≤ -(1 * l) := by
    have h3 : (N₂ : ℝ) * l ≤ E * l := by gcongr
    have h4 : 2 * ((N₂ : ℝ) * N₃) * l ≤ 2 * (E * l ^ 70) * l := by gcongr
    have h5 : 2 * (E * l ^ 70) * l = 2 * (E * l ^ 71) := by ring
    have h6 : l ≤ l ^ 71 := le_self_pow₀ hl1 (by norm_num)
    have h7 : E * l ≤ E * l ^ 71 := by gcongr
    have h8 : 1 * l ≤ E * l := by gcongr
    have h9 : c₁ * n * (C₁ * √d) = 2 * (c₁ * C₁ / 2 * (n * √d)) := by ring
    have h10 : 70 * l ^ 71 * E = 70 * (E * l ^ 71) := by ring
    rw [h10] at k2
    rw [h9]
    linarith
  calc _ ≤ Real.exp (N₂ * l) * Real.exp 1 * (Real.exp (2 * (N₂ * N₃) * l) * Real.exp 1) *
        (Real.exp 1 * Real.exp l) * (Real.exp (60 * l) * (Real.exp (n * (71 * Real.log l)) *
          Real.exp (-(c₁ * n * (C₁ * √d))))) := by
        rw [e1, e2]; gcongr; exact hn.le
    _ = Real.exp (N₂ * l + 1 + (2 * (N₂ * N₃) * l + 1) + (1 + l) + 60 * l +
          n * (71 * Real.log l) - c₁ * n * (C₁ * √d)) := by
        simp only [← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp (-(1 * l)) := Real.exp_le_exp.mpr key
    _ ≤ η := by
        have := hl.small hη (x := 1) (by norm_num)
        linarith [Real.exp_pos (-(1 * l))]

open Classical in
/- The packing from the likely events. -/
private theorem packing_of_mid {n T t₀ N₂ N₃ q m κ κ₀ : ℕ} {S₁ S₂ : Finset (Sym2 (Fin n))}
    {c : ℕ → ℕ}
    {Δ d Y s p₁ ε₁ l δ C₁ w r' δ₀ : ℝ} (hn : 100 ≤ n) (hS₁ : S₁ ⊆ completeBoard n)
    (hS₂ : S₂ ⊆ completeBoard n) (hE : MidEvent n (S₁ ∪ S₂) T t₀ N₂ q Δ d (8 * Y + 2))
    (hdeg₂ : ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃)
    (hU : ∃ U : ℕ → Finset (Sym2 (Fin n)), U 0 = S₁ ∧ (∀ i < m + 1, U (i + 1) ⊆ U i) ∧
      IsCorrector n (U 0 \ U 1) (p₁ / 4) (2 * p₁) (48 * l) κ₀ ∧
      (∀ j < m, MidPiece n (U (j + 1) \ U (j + 1 + 1)) (p₁ / 2 ^ (j + 2)) ε₁ l κ) ∧
      MidPiece n (U (m + 1)) (p₁ / 2 ^ (m + 1)) ε₁ l κ)
    (hT : (t₀ : ℝ) + s + N₃ ≤ T) (hY : 2 ≤ Y) (hYd : 100 * Y ≤ d)
    (hsetup : ∀ k : ℕ, d / 4 ≤ k → (k : ℝ) ≤ 3 / 5 * d →
      SetupSize n m k N₃ κ κ₀ c p₁ ε₁ l δ C₁ w r' s (10 * Y) δ₀)
    (hXn : 256 * (N₂ : ℝ) ≤ δ ^ 2 * n)
    (hclose : ¬ ∃ (X : Finset (Fin n)) (A : Finset (Sym2 (Fin n))) (k : ℕ), #X ≤ N₂ ∧
      A ⊆ completeBoard n ∧ #A ≤ N₂ * N₃ ∧ k ≤ n ∧ MidFail n S₁ m N₃ q δ C₁ w Δ X A k S₂) :
    ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ S₁ ∪ S₂} ≤ #{u | s(v, u) ∈ S₁ ∪ S₂}) ∧
      HasHamPacking (SimpleGraph.fromEdgeSet ((S₁ ∪ S₂ : Finset _) : Set (Sym2 (Fin n))))
        (#{u | s(x₀, u) ∈ S₁ ∪ S₂} / 2) := by
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image (univ : Finset (Fin n))
    (fun v => #{u | s(v, u) ∈ S₁ ∪ S₂}) ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨x₀, fun v => hx₀ v (mem_univ _), ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = #{u | s(x₀, u) ∈ S₁ ∪ S₂} / 2 := ⟨_, rfl⟩
  rw [← hk]
  obtain ⟨hnice, hlow, hcard, hdev⟩ := hE
  obtain ⟨X, hX⟩ : ∃ X, X = lowSet (S₁ ∪ S₂) T := ⟨_, rfl⟩
  rw [← hX] at hnice hcard
  obtain ⟨A, hA⟩ : ∃ A, A = pairsTouching S₂ X := ⟨_, rfl⟩
  have hAS : A ⊆ S₂ := by rw [hA]; exact fun e he => (mem_pairsTouching.mp he).1
  have hHG : S₁ ∪ A ⊆ S₁ ∪ S₂ := union_subset_union_right hAS
  -- the degrees
  have hk1 : ∀ v, 2 * k ≤ #{u | s(v, u) ∈ S₁ ∪ S₂} := fun v => by
    have := hx₀ v (mem_univ _); omega
  have hk2 : (#{u | s(x₀, u) ∈ S₁ ∪ S₂} : ℝ) ≤ 2 * k + 1 := by
    exact_mod_cast (by omega : #{u | s(x₀, u) ∈ S₁ ∪ S₂} ≤ 2 * k + 1)
  have hk1' : (2 * k : ℝ) ≤ #{u | s(x₀, u) ∈ S₁ ∪ S₂} := by exact_mod_cast hk1 x₀
  have hd1 := abs_le.mp (hdev x₀)
  have hsize := hsetup k (by linarith) (by linarith)
  have hHX : ∀ x ∈ X, ∀ u, s(x, u) ∈ S₁ ∪ S₂ → s(x, u) ∈ S₁ ∪ A := by
    intro x hx u h
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    · refine mem_union_right _ ?_
      rw [hA]; exact mem_pairsTouching.mpr ⟨h, x, hx, Sym2.mem_mk_left _ _⟩
  have hoff : ∀ v ∉ X, 2 * (k : ℝ) + s ≤ #{u | s(v, u) ∈ S₁ ∪ A} := by
    intro v hv
    have h1 : T < #{u | s(v, u) ∈ S₁ ∪ S₂} := by
      rw [hX, mem_lowSet, not_le] at hv; exact hv
    have h2 : #{u | s(v, u) ∈ S₁ ∪ S₂} ≤ #{u | s(v, u) ∈ S₁ ∪ A} + #{u | s(v, u) ∈ S₂} := by
      refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
      have h3 := (mem_filter.mp hu).2
      rcases mem_union.mp h3 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, mem_union_left _ h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h3 := hdeg₂ v
    obtain ⟨u, hu⟩ := hlow
    have h4 := (hk1 u).trans hu
    have h5 : (T : ℝ) + 1 ≤ #{u | s(v, u) ∈ S₁ ∪ A} + N₃ := by
      exact_mod_cast (by omega : T + 1 ≤ #{u | s(v, u) ∈ S₁ ∪ A} + N₃)
    have h6 : 2 * (k : ℝ) ≤ t₀ := by exact_mod_cast h4
    linarith
  have hs0 : 0 ≤ s := by
    have h1 := hsize.slack
    have h2 := hsize.δ₀0
    have h3 : 0 ≤ r' := (Real.log_natCast_nonneg n).trans hsize.st4.1
    have h4 : (0 : ℝ) ≤ m * (2 * N₃ + 4) := by positivity
    linarith
  have hall : ∀ v, 2 * k ≤ #{u | s(v, u) ∈ S₁ ∪ A} := by
    intro v
    by_cases hv : v ∈ X
    · exact (hk1 v).trans (card_le_card fun u hu => mem_filter.mpr
        ⟨mem_univ _, hHX v hv u (mem_filter.mp hu).2⟩)
    · have h1 := hoff v hv
      have h2 : ((2 * k : ℕ) : ℝ) ≤ #{u | s(v, u) ∈ S₁ ∪ A} := by push_cast; linarith
      exact_mod_cast h2
  have hup : ∀ v, (#{u | s(v, u) ∈ S₁ ∪ A} : ℝ) + 1 ≤ 2 * k + 2 * (10 * Y) := by
    intro v
    have h1 : (#{u | s(v, u) ∈ S₁ ∪ A} : ℝ) ≤ #{u | s(v, u) ∈ S₁ ∪ S₂} := by
      exact_mod_cast card_le_card fun u hu => mem_filter.mpr
        ⟨mem_univ _, hHG (mem_filter.mp hu).2⟩
    have h2 := (abs_le.mp (hdev v)).2
    linarith
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := hU
  have hniceH := hnice.mono hHG
  obtain ⟨a, W, F, w1, w2, w3, w4, w5⟩ := exists_midChain hsize hn (H := S₁ ∪ A) (U := U) (X := X)
    (by rw [u1]; exact subset_union_left) (union_subset hS₁ (hAS.trans hS₂)) u2 hniceH.noX
    hniceH.one (by
      refine le_trans ?_ hXn
      gcongr) u3 u4 u5 hall hoff hup
  by_contra hno
  refine hclose ⟨X, A, k, hcard, hAS.trans hS₂, ?_, ?_,
    ⟨fun e he => ?_, a, W, F, w1, w2, w3, w4, w5⟩,
    hnice.mono (union_subset hHG (inter_subset_left.trans subset_union_right)), fun v => ?_,
    fun h => hno ?_⟩
  · rw [hA]
    exact (card_pairsTouching_le hdeg₂ X).trans
      (Nat.mul_le_mul_right _ hcard)
  · have h1 : #{u | s(x₀, u) ∈ S₁ ∪ S₂} ≤ #(univ : Finset (Fin n)) := card_filter_le _ _
    rw [card_univ, Fintype.card_fin] at h1
    omega
  · rw [hA] at he; exact (mem_pairsTouching.mp he).2
  · exact (card_le_card fun u hu => mem_filter.mpr
      ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hu).2).1⟩).trans (hdeg₂ v)
  · exact (h.mono (union_subset hHG (inter_subset_left.trans subset_union_right))).hasHamPacking
      (by omega)

/- Bernoulli's inequality for the density of the second round. -/
private theorem second_density {w n : ℝ} {m : ℕ} (hn : 0 < n) (hw0 : 0 ≤ w) (hwn : w ≤ n) :
    0 ≤ 1 - (1 - w / n) ^ (m + 1) ∧ 1 - (1 - w / n) ^ (m + 1) ≤ 1 ∧
      (1 - (1 - w / n) ^ (m + 1)) * n ≤ (m + 1) * w := by
  have h1 : w / n ≤ 1 := (div_le_one hn).mpr hwn
  have h2 : 0 ≤ w / n := by positivity
  have h3 : 0 ≤ 1 - w / n := by linarith
  have h4 : (1 - w / n) ^ (m + 1) ≤ 1 := pow_le_one₀ h3 (by linarith)
  have h5 : 0 ≤ (1 - w / n) ^ (m + 1) := by positivity
  have h6 := one_add_mul_le_pow (show -2 ≤ -(w / n) by linarith) (m + 1)
  refine ⟨by linarith, by linarith, ?_⟩
  have h7 : 1 - (1 - w / n) ^ (m + 1) ≤ (m + 1) * (w / n) := by
    have h8 : 1 + -(w / n) = 1 - w / n := by ring
    rw [h8] at h6; push_cast at h6; linarith
  calc (1 - (1 - w / n) ^ (m + 1)) * n ≤ (m + 1) * (w / n) * n := by gcongr
    _ = _ := by field_simp

/- The densities of the two rounds. -/
private theorem mid_rounds {n p d w : ℝ} {m : ℕ} (hn : 0 < n) (hd : d = p * n)
    (hd0 : 0 < d) (hp : p ≤ 1 / 100)
    (hw0 : 0 ≤ w) (hw1 : 100 * ((m + 1) * w) ≤ d) :
    ∃ ρ p₁ : ℝ, ρ = 1 - (1 - w / n) ^ (m + 1) ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ * n ≤ (m + 1) * w ∧ 0 < p₁ ∧
      p₁ ≤ 1 ∧ 1 - (1 - p₁) * (1 - ρ) = p ∧ 49 / 50 * d ≤ p₁ * n ∧ p₁ * n ≤ d ∧ w ≤ n := by
  have hdn : d ≤ n := by rw [hd]; exact mul_le_of_le_one_left hn.le (by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hwd : 100 * w ≤ d := by
    refine le_trans ?_ hw1
    have : 0 ≤ (m : ℝ) * w := by positivity
    linarith
  have hwn : w ≤ n := by linarith
  obtain ⟨r0, r1, r2⟩ := second_density (m := m) hn hw0 hwn
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - (1 - w / n) ^ (m + 1) := ⟨_, rfl⟩
  rw [← hρ] at r0 r1 r2
  have hρp : ρ ≤ p := by
    have h4 : ρ * n ≤ p * n := by rw [← hd]; linarith
    exact le_of_mul_le_mul_right h4 hn
  obtain ⟨d1, d2, d3, d4, d5⟩ := first_density r0 hρp (by linarith) hn.le
  rw [← hd] at d4 d5
  have hP1 : 49 / 50 * d ≤ (p - ρ) / (1 - ρ) * n := by linarith
  have h4 : 0 < (p - ρ) / (1 - ρ) * n := by linarith
  exact ⟨ρ, (p - ρ) / (1 - ρ), hρ, r0, r1, r2, pos_of_mul_pos_left h4 hn.le, d2, d3, hP1, d5, hwn⟩

/- The gap between the two quantiles. -/
private theorem mid_gap {n T t₀ N₃ : ℕ} {p d l Y m₀ m₁ ν : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hd : d = p * n)
    (hd4 : 4 ≤ d) (hl : 0 ≤ l) (hY0 : 0 < Y) (hY2 : Y ^ 2 = d * l) (hm₀ : 0 < m₀) (hm₁ : m₀ ≤ m₁)
    (hN₃ : (N₃ : ℝ) ≤ ν * Y) (hν : ν * Y ≤ 1 / 10 ^ 7 * (m₀ * Y))
    (hTt : (t₀ : ℝ) + m₁ * √(((n - 2 : ℕ) : ℝ) * p * l) ≤ T) : (t₀ : ℝ) + m₀ / 4 * Y + N₃ ≤ T := by
  have hm2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub hn]; norm_num
  have hnp : (n - 2 : ℝ) * p = d - 2 * p := by rw [hd]; ring
  have h4 : Y / 2 ≤ √(((n - 2 : ℕ) : ℝ) * p * l) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hm2, hnp, div_pow, hY2]
    calc d * l / 2 ^ 2 = d / 4 * l := by ring
      _ ≤ (d - 2 * p) * l := by gcongr; linarith
  have hm₁0 : 0 ≤ m₁ := hm₀.le.trans hm₁
  have h5 : m₀ * (Y / 2) ≤ m₁ * √(((n - 2 : ℕ) : ℝ) * p * l) := by gcongr
  have h6 : 0 < m₀ * Y := by positivity
  linarith

/- The number of exceptional vertices. -/
private theorem mid_exceptional {n L : ℕ} {l η δ γ₀ c : ℝ} (hl : MidLarge l η δ γ₀ c L) (hδ : 0 < δ)
    (hnl : (n : ℝ) = Real.exp l) : ∃ N₂ : ℕ, (N₂ : ℝ) ≤ Real.exp (l / 5) ∧
      Real.exp (l / 5) ≤ (N₂ : ℝ) + 1 ∧ 256 * (N₂ : ℝ) ≤ δ ^ 2 * n ∧ 100 * (N₂ : ℝ) ≤ n := by
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = ⌊Real.exp (l / 5)⌋₊ := ⟨_, rfl⟩
  have hN₂a : (N₂ : ℝ) ≤ Real.exp (l / 5) := by rw [hN₂]; exact Nat.floor_le (by positivity)
  have hN₂b : Real.exp (l / 5) ≤ (N₂ : ℝ) + 1 := by rw [hN₂]; exact (Nat.lt_floor_add_one _).le
  have hn45 : (n : ℝ) = Real.exp (4 / 5 * l) * Real.exp (l / 5) := by
    rw [hnl, ← Real.exp_add]; ring_nf
  have hE0 := Real.exp_pos (l / 5)
  refine ⟨N₂, hN₂a, hN₂b, ?_, ?_⟩
  · have h4 := hl.b3
    rw [pow_zero, mul_one, div_le_iff₀ (by positivity)] at h4
    calc 256 * (N₂ : ℝ) ≤ Real.exp (4 / 5 * l) * δ ^ 2 * Real.exp (l / 5) := by gcongr
      _ = δ ^ 2 * n := by rw [hn45]; ring
  · have h4 := hl.b4
    rw [pow_zero, mul_one] at h4
    rw [hn45]; gcongr

/- The failure of the chain is unlikely. -/
private theorem mid_chain_small {n m L : ℕ} {l η δ γ₀ c : ℝ} (hl : MidLarge l η δ γ₀ c L)
    (hη : 0 < η)
    (hn : 100 ≤ n) (hnl : (n : ℝ) = Real.exp l) (hm : (m : ℝ) + 1 ≤ 60 * l) :
    (50 * (m : ℝ) + 70) / (n : ℝ) ^ 3 ≤ η := by
  have hl1000 := hl.big
  have h5 := hl.a4
  rw [one_mul, ← hnl, div_mul_eq_mul_div, div_le_iff₀ hη] at h5
  have h6 : l ≤ n := by rw [hnl]; linarith [Real.add_one_le_exp l]
  have h7 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h8 : 1 ≤ η * n := by
    have : 1 ≤ l ^ 70 := one_le_pow₀ (by linarith)
    linarith
  have h9 : 4000 * l ≤ n := by
    have h10 := hl.a6
    rw [one_mul, ← hnl] at h10
    have h11 : 40 * l ≤ l ^ 70 := by
      calc 40 * l ≤ l * l := by gcongr; linarith
        _ = l ^ 2 := by ring
        _ ≤ l ^ 70 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc 50 * (m : ℝ) + 70 ≤ 1 * (n * 1) := by linarith
    _ ≤ η * n * (n * n) := by gcongr; linarith
    _ = _ := by ring

open Classical in
/- The failure probability for given numbers. -/
private theorem pr_mid_failure_le {n m q κ κ₀ N₂ N₃ T t₀ L : ℕ} {c : ℕ → ℕ}
    {l d Y w δ C₁ c₁ m₀ ε₁ c₀ ν γ₀ K₀ p p₁ ρ η : ℝ} (hM : MidConsts δ C₁ m₀ ε₁ c₀ ν γ₀ K₀)
    (F : MidFacts l d Y δ C₁ m₀ ε₁ c₀ ν γ₀ m) (hl : MidLarge l η δ γ₀ (c₁ * C₁) L) (hη : 0 < η)
    (hn : 100 ≤ n) (hln : l = Real.log n) (hnl : (n : ℝ) = Real.exp l) (hc₁ : 0 < c₁) (hd : l ≤ d)
    (hw : w = C₁ * √d) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ * n ≤ (m + 1) * w) (hp₁0 : 0 < p₁)
    (hp₁1 : p₁ ≤ 1) (hp : 1 - (1 - p₁) * (1 - ρ) = p) (hP1 : 49 / 50 * d ≤ p₁ * n)
    (hEv : pr (completeBoard n) p (fun G => ¬ MidEvent n G T t₀ N₂ q (l ^ 80) d (8 * Y + 2))
      ≤ 6 * η)
    (hfail : ∀ S₁ X A k, #X ≤ N₂ → pr (completeBoard n \ S₁) ρ
      (MidFail n S₁ m N₃ q δ C₁ w (l ^ 80) X A k) ≤
        (m + 1) * (((N₃ : ℝ) + 1) ^ n * Real.exp (-(c₁ * n * w))))
    (k1 : δ * n / 500 ≤ κ) (k2 : γ₀ * n ≤ κ₀) (k3 : 4 ≤ κ) (k4 : 4 ≤ κ₀)
    (k6 : ν * Y ≤ ((N₃ : ℝ) + 1) * (m + 1))
    (hsetup : ∀ k : ℕ, d / 4 ≤ k → (k : ℝ) ≤ 3 / 5 * d → SetupSize n m k N₃ κ κ₀ c p₁ ε₁ l δ C₁ w
      (p₁ / 2 ^ (m + 1) * n / 2) (m₀ / 4 * Y) (10 * Y) (m₀ / 100 * Y))
    (hT : (t₀ : ℝ) + m₀ / 4 * Y + N₃ ≤ T) (hN₂ : (N₂ : ℝ) ≤ Real.exp (l / 5))
    (hX1 : 256 * (N₂ : ℝ) ≤ δ ^ 2 * n) (hN₃ : (N₃ : ℝ) ≤ l ^ 70) (hm : (m : ℝ) + 1 ≤ 60 * l) :
    pr (completeBoard n) p (fun G => ¬ ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ G} ≤ #{u | s(v, u) ∈ G}) ∧
      HasHamPacking (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n))))
        (#{u | s(x₀, u) ∈ G} / 2)) ≤ 9 * η := by
  obtain ⟨p1, p2, p3, p4, hε1, hνY, hY1, hc₀Y, hm₀Y, hYd, hYd', hYγ, hεδ⟩ := mid_basic hM F
  have hY0 := F.Y0
  have hw0 : 0 ≤ w := by rw [hw]; have := hM.C0; positivity
  have key := pr_two_rounds_le (E := completeBoard n) (p₁ := p₁) (p₂ := ρ) (b₂ := η) (b₄ := η)
    (F := fun G => ¬ ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ G} ≤ #{u | s(v, u) ∈ G}) ∧
      HasHamPacking (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))) (#{u | s(x₀, u) ∈ G} / 2))
    (A₁ := fun G => ¬ MidEvent n G T t₀ N₂ q (l ^ 80) d (8 * Y + 2))
    (A₂ := fun S₂ => ¬ ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃)
    (A₃ := fun G => ¬ ∃ U : ℕ → Finset (Sym2 (Fin n)), U 0 = G ∧
      (∀ i < m + 1, U (i + 1) ⊆ U i) ∧ IsCorrector n (U 0 \ U 1) (p₁ / 4) (2 * p₁) (48 * l) κ₀ ∧
      (∀ j < m, MidPiece n (U (j + 1) \ U (j + 1 + 1)) (p₁ / 2 ^ (j + 2)) ε₁ l κ) ∧
      MidPiece n (U (m + 1)) (p₁ / 2 ^ (m + 1)) ε₁ l κ)
    (J := fun S₁ S₂ => ∃ (X : Finset (Fin n)) (A : Finset (Sym2 (Fin n))) (k : ℕ), #X ≤ N₂ ∧
      A ⊆ completeBoard n ∧ #A ≤ N₂ * N₃ ∧ k ≤ n ∧ MidFail n S₁ m N₃ q δ C₁ w (l ^ 80) X A k S₂)
    hp₁0.le hp₁1 hρ0 hρ1 (fun S₁ hS₁ S₂ hS₂ hF => ?_) (fun S₁ _ => ?_) (fun S₁ _ => ?_)
  · rw [hp] at key
    have hF3 := (pr_no_midChain_le (n := n) (κ := κ) (κ₀ := κ₀) hM F hn hln hp₁0 hp₁1 hP1 k1 k2 k3
      k4).trans (mid_chain_small hl hη hn hnl hm)
    exact key.trans ((add_le_add hEv (add_le_add le_rfl (add_le_add hF3 le_rfl))).trans
      (le_of_eq (by ring)))
  · -- without a failure there is a packing
    by_contra hall
    simp only [not_or, not_not] at hall
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hall
    exact hF (packing_of_mid hn hS₁ (hS₂.trans sdiff_subset) g₁ g₂ g₃ hT (by linarith) (by linarith)
      hsetup hX1 g₄)
  · refine pr_mid_second_degree_le hnl hρ0 hρ1 ?_ ?_ (hl.small hη (by norm_num))
    · have h5 : 6 * l * ((m : ℝ) + 1) ≤ ((N₃ : ℝ) + 1) * (m + 1) := F.m2.trans k6
      exact le_of_mul_le_mul_right h5 (by positivity)
    · have hw2 := F.w2
      rw [← hw] at hw2
      have h6 := le_of_mul_le_mul_right (hw2.trans k6) (by positivity)
      linarith
  · refine (pr_union_sets_le (by omega) hρ0 hρ1 (by positivity) _ fun X A k hX =>
      hfail S₁ X A k hX).trans ?_
    rw [hw]
    exact mid_union_small hη hl hc₁ hM.C0 hnl hd hN₂ hN₃ hm

open Filter Topology unitInterval in
/-- There is a constant `K₀ ≥ 1` such that, for each `ε > 0` and all sufficiently large `n`,
every edge probability with `K₀ log n ≤ n p ≤ (log n) ^ 70` satisfies `packProb n p ≥ 1 - ε`. -/
private theorem packProb_mid : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop, ∀ p : I,
    K₀ * Real.log n ≤ (p : ℝ) * n → (p : ℝ) * n ≤ Real.log n ^ 70 → 1 - ε' ≤ packProb n p := by
  classical
  obtain ⟨m₁, hm₁, hquant⟩ := exists_mid_quantiles
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = min m₁ 1 := ⟨_, rfl⟩
  have hm₀0 : 0 < m₀ := by rw [hm₀]; positivity
  have hm₀1 : m₀ ≤ 1 := by rw [hm₀]; exact min_le_right _ _
  have hm₀2 : m₀ ≤ m₁ := by rw [hm₀]; exact min_le_left _ _
  obtain ⟨q, δ, c₁, C₁, hq, hδ, hδ1, hc₁, hC₁, hchain⟩ := pr_mid_chain 1 10 10 (1 / 16) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε₁, c₀, ν, γ₀, K₁, hM⟩ := exists_midConsts hδ hδ1 hC₁ hm₀0 hm₀1
  refine ⟨max K₁ 2000, (by norm_num : (1 : ℝ) ≤ 2000).trans (le_max_right _ _), fun ε' hε' => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, η = ε' / 9 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hchain, hlog.eventually hquant, hlog.eventually (exists_midFacts hM),
    hlog.eventually (eventually_midLarge η δ γ₀ (c₁ * C₁) (6 * q)), eventually_ge_atTop 100]
    with n h1 h2 h3 hl hn p hp1 hp2
  obtain ⟨p, hpI0, hpI1⟩ := p
  simp only at hp1 hp2
  obtain ⟨l, hln⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hln] at h1 h2 h3 hl hp1 hp2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnl : (n : ℝ) = Real.exp l := by rw [hln, Real.exp_log hn0]
  have hl1000 := hl.big
  have hl0 : 0 < l := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = p * n := ⟨_, rfl⟩
  rw [← hd] at hp1 hp2
  have hd1 : K₁ * l ≤ d := le_trans (by gcongr; exact le_max_left _ _) hp1
  have hd2 : 2000 * l ≤ d := le_trans (by gcongr; exact le_max_right _ _) hp1
  obtain ⟨m, F⟩ := h3 d hd1 hp2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √(d * l) := ⟨_, rfl⟩
  rw [← hY] at F
  obtain ⟨p1, p2, p3, p4, hε1, hνY, hY1, hc₀Y, hm₀Y, hYd, hYd', hYγ, hεδ⟩ := mid_basic hM F
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by rw [hd] at hd0; exact pos_of_mul_pos_left hd0 hn0.le
  have hp3 : p ≤ 1 / 100 := by
    have h4 := hl.a6
    rw [one_mul, ← hnl] at h4
    have h5 : p * n ≤ 1 / 100 * n := by rw [← hd]; linarith
    exact le_of_mul_le_mul_right h5 hn0
  obtain ⟨w, hw⟩ : ∃ w, w = C₁ * √d := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨ρ, p₁, hρ, r0, r1, r2, hp₁0, hp₁1, hpp, hP1, hP2, hwn⟩ :=
    mid_rounds (m := m) hn0 hd hd0 hp3
    hw0.le (by rw [hw]; exact F.w1)
  have hn1 : 10 ^ 6 ≤ δ * n := by
    have h4 := hl.b5
    rw [pow_zero, mul_one, one_mul, ← hnl, div_le_iff₀ hδ] at h4
    linarith
  have hn2 : 4 ≤ γ₀ * n := by
    have h4 := hl.b6
    rw [pow_zero, mul_one, one_mul, ← hnl, div_le_iff₀ p4] at h4
    linarith
  obtain ⟨κ, κ₀, N₃, c, k1, k2, k3, k4, k5, k6, hsetup⟩ :=
      exists_setupSize hM F hn1 hn2 hln hp2 hp₁0
    hp₁1 hP1 hP2
  have hN₃Y : (N₃ : ℝ) ≤ ν * Y := by
    refine le_trans ?_ k5
    have : 0 ≤ (N₃ : ℝ) * m := by positivity
    linarith
  obtain ⟨T, t₀, hT1, ht₀, hTt⟩ := h2 (n - 2) p hp0 (by linarith) (by
    rw [Nat.cast_sub (by omega)]
    have : ((n : ℝ) - (2 : ℕ)) * p = d - 2 * p := by rw [hd]; push_cast; ring
    rw [this]; linarith)
  have hTY := mid_gap (by omega) hpI1 hd (by linarith) hl0.le F.Y0 F.Y2 hm₀0 hm₀2 hN₃Y hY1 hTt
  obtain ⟨N₂, hN₂a, hN₂b, hX1, hX2⟩ := mid_exceptional hl hδ hnl
  have hEv := pr_not_midEvent_le (n := n) (T := T) (t₀ := t₀) (N₂ := N₂) (q := q) hn hln hη0 hl hp0
    (by rw [← hd]; linarith) (by rw [← hd]; exact hp2) hT1 ht₀ hN₂b
  rw [← hd, ← hY] at hEv
  refine le_packProb_of_pr ⟨p, hpI0, hpI1⟩ ((pr_mid_failure_le (c := c) hM F hl hη0 hn hln hnl hc₁
    (by linarith) hw r0 r1 r2 hp₁0 hp₁1 hpp hP1 hEv (fun S₁ X A k hX => ?_) k1 k2 k3 k4 k6
    (by rw [hw]; exact hsetup) hTY hN₂a hX1 ?_ ?_).trans (le_of_eq (by rw [hη]; ring)))
  · refine pr_midFail_le r0 r1 fun a F' hF' G W hW hFG hWF hWd => ?_
    have h4 : (#X : ℝ) ≤ n / 100 := by
      have : (#X : ℝ) ≤ N₂ := by exact_mod_cast hX
      linarith
    rw [hρ]
    exact h1 N₃ w X h4 hw0.le hwn m a k F' hF' G W hW hFG hWF hWd
  · have : ν * Y ≤ d := by linarith
    linarith
  · have h4 := F.m1
    have h5 := Real.log_le_sub_one_of_pos hl0
    linarith

open Filter Topology unitInterval in
/-- For each `ε > 0`, eventually `packProb n p ≥ 1 - ε` for every edge probability with `0.9 log
n < n p < (log n) ^ 70`. -/
theorem packProb_sparse_range (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : I, (9 / 10) * Real.log n / n < (p : ℝ) →
      (p : ℝ) * n < Real.log n ^ 70 → 1 - ε ≤ packProb n p := by
  obtain ⟨K₀, hK, hmid⟩ := packProb_mid
  filter_upwards [hmid ε hε, packProb_log K₀ ε hK hε] with n h1 h2 p hp hp'
  rcases le_total ((p : ℝ) * n) (K₀ * Real.log n) with h | h
  · exact h2 p hp h
  · exact h1 p h hp'.le

end MathlibExt.GraphTheory.HamiltonCyclePacking
