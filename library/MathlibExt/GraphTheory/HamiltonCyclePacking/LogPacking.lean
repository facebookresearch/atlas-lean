/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extremes
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogClosing
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogEvents

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Gap
import MathlibExt.GraphTheory.HamiltonCyclePacking.Growth
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogQuantile
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Tactic

/-!
# The packing theorem for random graphs of logarithmic degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/-- The likely structure of a random graph of logarithmic degree. -/
structure LogEvent (n : ℕ) (G : Finset (Sym2 (Fin n))) (T t₀ N₁ N₂ L : ℕ) (Δ β τ : ℝ) : Prop where
  noX : ∀ x ∈ lowSet G T, ∀ y ∈ lowSet G T, s(x, y) ∉ G
  one : ∀ v, #{x ∈ lowSet G T | s(x, v) ∈ G} ≤ 1
  two : ∀ a ∉ lowSet G T, #{c | s(a, c) ∈ G ∧ ∃ x ∈ lowSet G T, s(x, c) ∈ G} ≤ 1
  few : ∀ U : Finset (Fin n), #U ≤ N₁ → 2 * #{e ∈ G | ∀ v ∈ e, v ∈ U} ≤ 3 * #U
  cyc : ∀ U : Finset (Fin n), #U ≤ L → #{e ∈ G | ∀ v ∈ e, v ∈ U} ≤ #U
  max : ∀ v, (#{u | s(v, u) ∈ G} : ℝ) ≤ Δ
  up : UpperPairs (fun x y => s(x, y) ∈ G) β τ
  low : ∃ v, #{u | s(v, u) ∈ G} ≤ t₀
  card : #(lowSet G T) ≤ N₂

/-- The pairs of `S₂` at the vertices of `X`. -/
noncomputable def pairsTouching {n : ℕ} (S₂ : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := X.biUnion fun x => pairsAt S₂ x

/-- A pair belongs to `pairsTouching S₂ X` exactly when it belongs to `S₂` and has an endpoint in
`X`. -/
theorem mem_pairsTouching {n : ℕ} {S₂ : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {e : Sym2 (Fin n)} : e ∈ pairsTouching S₂ X ↔ e ∈ S₂ ∧ ∃ x ∈ X, x ∈ e := by
  simp only [pairsTouching, pairsAt, mem_biUnion, mem_filter]
  exact ⟨fun ⟨x, h1, h2, h3⟩ => ⟨h2, x, h1, h3⟩, fun ⟨h1, x, h2, h3⟩ => ⟨x, h2, h1, h3⟩⟩

/-- If every degree in `S₂` is at most `N`, at most `#X * N` pairs in `S₂` meet `X`. -/
theorem card_pairsTouching_le {n N : ℕ} {S₂ : Finset (Sym2 (Fin n))}
    (hN : ∀ v, #{u | s(v, u) ∈ S₂} ≤ N) (X : Finset (Fin n)) : #(pairsTouching S₂ X) ≤ #X * N := by
  refine card_biUnion_le.trans ((sum_le_sum fun x _ => ?_).trans (le_of_eq (by
    rw [sum_const, smul_eq_mul])))
  rw [card_pairsAt]; exact hN x

/-- The ordered pair count is at most the product of the sizes of the two sets. -/
theorem pairCount_le_card {V : Type*} (Q : V → V → Prop) (A C : Finset V) :
    pairCount Q A C ≤ #A * #C := by
  classical
  rw [pairCount_eq_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => card_filter_le _ _

/-- A relation on `Fin n` containing all off-diagonal pairs misses at most `n` ordered pairs in
`A × C`. -/
theorem card_le_pairCount_add {n : ℕ} {Q : Fin n → Fin n → Prop} (h : ∀ x y, x ≠ y → Q x y)
    (A C : Finset (Fin n)) : #A * #C ≤ pairCount Q A C + n := by
  classical
  have h2 : #(A ×ˢ C) ≤ pairCount Q A C + #((univ : Finset (Fin n)).image fun x => (x, x)) := by
    unfold pairCount
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    by_cases h3 : a.1 = a.2
    · refine mem_union_right _ (mem_image.mpr ⟨a.1, mem_univ _, ?_⟩)
      exact Prod.ext rfl h3
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h _ _ h3⟩)
  rw [card_product] at h2
  refine h2.trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  rw [card_univ, Fintype.card_fin]

open Classical in
/- A likely graph is good. -/
private theorem goodLog_of_events {n T t₀ N₁ N₂ N₃ q k : ℕ} {S₁ S₂ : Finset (Sym2 (Fin n))}
    {Δ β τ δ₂ ε d s t₃ p₁ : ℝ} (hn : 0 < n) (hS₁ : S₁ ⊆ completeBoard n)
      (hS₂ : S₂ ⊆ completeBoard n)
    (hE : LogEvent n (S₁ ∪ S₂) T t₀ N₁ N₂ (6 * q) Δ β τ)
    (hdeg₂ : ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃) (hN : 3 * N₂ ≤ N₁)
    (hk : ∀ v, 2 * k ≤ #{u | s(v, u) ∈ S₁ ∪ S₂}) (hT : (t₀ : ℝ) + 2 * s + N₃ ≤ T)
    (hTd : (T : ℝ) ≤ (1 - 4 * ε) * d) (hd : d = p₁ * n) (hp₁ : 0 ≤ p₁) (hs : 0 ≤ s)
    (hL : ∀ A C : Finset (Fin n), |(#(S₁ ∩ incPairs A C) : ℝ) -
      p₁ * #(completeBoard n ∩ incPairs A C)| < t₃)
    (hlarge : d + 2 * t₃ + 2 * (N₂ * Δ) ≤ ε * d * δ₂ ^ 2 * n)
      (hδ : 0 ≤ δ₂) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ) :
    GoodLog n (S₁ ∪ pairsTouching S₂ (lowSet (S₁ ∪ S₂) T)) S₁ (lowSet (S₁ ∪ S₂) T) k d s Δ β τ δ₂ ε
      q := by
  obtain ⟨X, hX⟩ : ∃ X, X = lowSet (S₁ ∪ S₂) T := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = S₁ ∪ pairsTouching S₂ X := ⟨_, rfl⟩
  obtain ⟨noX, one, two, few, cyc, hmax, up, low, card⟩ := hE
  rw [← hX] at noX one two card ⊢
  rw [← hH]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hHG : H ⊆ S₁ ∪ S₂ := by
    rw [hH]; exact union_subset_union_right fun e he => (mem_pairsTouching.mp he).1
  have hS₁H : S₁ ⊆ H := by rw [hH]; exact subset_union_left
  have hnd : ∀ e ∈ H, ¬ e.IsDiag := fun e he => by
    rcases mem_union.mp (hHG he) with h | h
    · exact not_isDiag_of_mem_completeBoard (hS₁ h)
    · exact not_isDiag_of_mem_completeBoard (hS₂ h)
  have hHX : ∀ x ∈ X, ∀ u, s(x, u) ∈ S₁ ∪ S₂ → s(x, u) ∈ H := by
    intro x hx u h
    rw [hH]
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_pairsTouching.mpr ⟨h, x, hx, Sym2.mem_mk_left _ _⟩)
  have hdeg : ∀ v ∉ X, 2 * (k : ℝ) + 2 * s + 1 ≤ #{p | s(v, p) ∈ S₁} := by
    intro v hv
    have h1 : T < #{u | s(v, u) ∈ S₁ ∪ S₂} := by
      rw [hX, mem_lowSet, not_le] at hv; exact hv
    have h2 : #{u | s(v, u) ∈ S₁ ∪ S₂} ≤ #{u | s(v, u) ∈ S₁} + #{u | s(v, u) ∈ S₂} := by
      refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
      have h3 := (mem_filter.mp hu).2
      rcases mem_union.mp h3 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h3 := hdeg₂ v
    obtain ⟨u, hu⟩ := low
    have h4 := (hk u).trans hu
    have h5 : (T : ℝ) + 1 ≤ #{u | s(v, u) ∈ S₁} + N₃ := by exact_mod_cast (by omega :
      T + 1 ≤ #{u | s(v, u) ∈ S₁} + N₃)
    have h6 : 2 * (k : ℝ) ≤ t₀ := by exact_mod_cast h4
    linarith
  have hXdeg : ∀ v, (#{u | s(v, u) ∈ S₁} : ℝ) ≤ Δ := fun v => by
    refine le_trans ?_ (hmax v)
    exact_mod_cast card_le_card fun u hu => mem_filter.mpr
      ⟨mem_univ _, mem_union_left _ (mem_filter.mp hu).2⟩
  refine ⟨hnd, hS₁H, fun e he h => ?_, fun v => ?_, hdeg, fun v => ?_, ⟨fun v => ?_, fun a ha => ?_,
    fun U hU => ?_⟩, fun x hx y hy h => noX x hx y hy (hHG h), fun U hU => ?_,
    up.mono fun x y h => hHG h, fun A C hA hC => ?_, ?_⟩
  · rw [hH] at he
    rcases mem_union.mp he with h1 | h1
    · exact h1
    · obtain ⟨-, x, hx, hxe⟩ := mem_pairsTouching.mp h1
      exact absurd hx (h x hxe)
  · by_cases hv : v ∈ X
    · refine (hk v).trans (card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      exact hHX v hv u (mem_filter.mp hu).2
    · have h1 := hdeg v hv
      have h2 : #{p | s(v, p) ∈ S₁} ≤ #{p | s(v, p) ∈ H} :=
        card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, hS₁H (mem_filter.mp hu).2⟩
      have h3 : ((2 * k : ℕ) : ℝ) ≤ #{p | s(v, p) ∈ S₁} := by push_cast; linarith
      exact (by exact_mod_cast h3 : 2 * k ≤ #{p | s(v, p) ∈ S₁}).trans h2
  · refine le_trans ?_ (hmax v)
    exact_mod_cast card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, hHG (mem_filter.mp hu).2⟩
  · refine (card_le_card fun x hx => ?_).trans (one v)
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hHG (mem_filter.mp hx).2⟩
  · refine (card_le_card fun c hc => ?_).trans (two a ha)
    obtain ⟨-, h1, x, hx, h2⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _, hHG h1, x, hx, hHG h2⟩
  · refine le_trans (Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter _ hHG)))
      (few U (by omega))
  · exact (card_le_card (filter_subset_filter _ hHG)).trans (cyc U hU)
  · -- pairs between large sets
    have hc1 : (pairCount (fun x y => s(x, y) ∈ completeBoard n) A C : ℝ) ≤ #A * #C := by
      exact_mod_cast pairCount_le_card _ A C
    have hc2 : (#A : ℝ) * #C - n ≤ pairCount (fun x y => s(x, y) ∈ completeBoard n) A C := by
      have h2 : (#A : ℝ) * #C ≤ pairCount (fun x y => s(x, y) ∈ completeBoard n) A C + n := by
        exact_mod_cast card_le_pairCount_add (fun x y h => mem_completeBoard.mpr h) A C
      linarith
    have hS₁nd : ∀ e ∈ S₁, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_completeBoard (hS₁ he)
    have hc3 : |(pairCount (fun x y => s(x, y) ∈ S₁) A C : ℝ) -
        p₁ * pairCount (fun x y => s(x, y) ∈ completeBoard n) A C| ≤ 2 * t₃ := by
      rw [pairCount_eq_inc hS₁nd, pairCount_eq_inc fun e he => not_isDiag_of_mem_completeBoard he]
      have h1 := abs_lt.mp (hL A C)
      have h2 := abs_lt.mp (hL C A)
      push_cast
      rw [abs_le]; constructor <;> linarith
    have hc4 : (pairCount (fun x y => s(x, y) ∈ S₁) A C : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C + 2 * (N₂ * Δ) := by
      have h1 : pairCount (fun x y => s(x, y) ∈ S₁) A C ≤
          pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C +
            (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∈ X) A C +
              pairCount (fun x y => s(x, y) ∈ S₁ ∧ y ∈ X) A C) := by
        refine (pairCount_le_add (Q₂ := fun x y => (s(x, y) ∈ S₁ ∧ x ∈ X) ∨ (s(x, y) ∈ S₁ ∧ y ∈ X))
          (fun x y h => ?_) A C).trans (Nat.add_le_add_left (pairCount_le_add
          (Q₁ := fun x y => s(x, y) ∈ S₁ ∧ x ∈ X) (Q₂ := fun x y => s(x, y) ∈ S₁ ∧ y ∈ X)
          (fun _ _ h => h) A C) _)
        by_cases h2 : x ∈ X
        · exact .inr (.inl ⟨h, h2⟩)
        · by_cases h3 : y ∈ X
          · exact .inr (.inr ⟨h, h3⟩)
          · exact .inl ⟨h, h2, h3⟩
      have hside : ∀ f : Fin n → Fin n → Prop, (∀ x u, f x u → s(x, u) ∈ S₁ ∧ x ∈ X) →
          ∀ A' : Finset (Fin n), ∀ C' : Finset (Fin n),
          ((∑ x ∈ A', #{u ∈ C' | f x u} : ℕ) : ℝ) ≤ N₂ * Δ := by
        intro f hf A' C'
        have h2 : ∑ x ∈ A', #{u ∈ C' | f x u} ≤ ∑ x ∈ X, #{u | s(x, u) ∈ S₁} := by
          rw [← sum_filter_add_sum_filter_not A' (fun x => x ∈ X)]
          have h3 : ∑ x ∈ A' with x ∉ X, #{u ∈ C' | f x u} = 0 := by
            refine sum_eq_zero fun x hx => ?_
            rw [card_eq_zero, filter_eq_empty_iff]
            exact fun u _ h => (mem_filter.mp hx).2 (hf x u h).2
          rw [h3, add_zero]
          calc ∑ x ∈ A' with x ∈ X, #{u ∈ C' | f x u} ≤ ∑ x ∈ A' with x ∈ X, #{u | s(x, u) ∈ S₁} :=
                sum_le_sum fun x _ => card_le_card fun u hu => mem_filter.mpr
                  ⟨mem_univ _, (hf x u (mem_filter.mp hu).2).1⟩
            _ ≤ _ := sum_le_sum_of_subset fun x hx => (mem_filter.mp hx).2
        have h3 : ((∑ x ∈ X, #{u | s(x, u) ∈ S₁} : ℕ) : ℝ) ≤ N₂ * Δ := by
          push_cast
          refine (sum_le_sum fun x _ => hXdeg x).trans ?_
          rw [sum_const, nsmul_eq_mul]
          have : (#X : ℝ) ≤ N₂ := by exact_mod_cast card
          gcongr
        exact le_trans (by exact_mod_cast h2) h3
      have h2 : (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∈ X) A C : ℝ) ≤ N₂ * Δ := by
        rw [pairCount_eq_sum]
        exact hside (fun x u => s(x, u) ∈ S₁ ∧ x ∈ X) (fun _ _ h => h) A C
      have h3 : (pairCount (fun x y => s(x, y) ∈ S₁ ∧ y ∈ X) A C : ℝ) ≤ N₂ * Δ := by
        rw [pairCount_eq_sum']
        exact hside (fun y x => s(x, y) ∈ S₁ ∧ y ∈ X)
          (fun y x h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2⟩) C A
      have h4 : (pairCount (fun x y => s(x, y) ∈ S₁) A C : ℝ) ≤
          pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C +
            (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∈ X) A C +
              pairCount (fun x y => s(x, y) ∈ S₁ ∧ y ∈ X) A C) := by exact_mod_cast h1
      linarith
    have hc5 : (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C : ℝ) ≤
        pairCount (fun x y => s(x, y) ∈ S₁) A C := by
      exact_mod_cast pairCount_mono (Q := fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X)
        (Q' := fun x y => s(x, y) ∈ S₁) (fun x y h => h.1) A C
    have hc6 := abs_le.mp hc3
    have hd0 : 0 ≤ d := by rw [hd]; positivity
    obtain ⟨m, hm⟩ : ∃ m, m = d / n * #A * #C := ⟨_, rfl⟩
    have hm1 : p₁ * (#A * #C) = m := by rw [hm, hd]; field_simp
    have hm2 : ε * d * δ₂ ^ 2 * n ≤ ε * m := by
      calc ε * d * δ₂ ^ 2 * n = ε * (d / n * (δ₂ * n) * (δ₂ * n)) := by field_simp
        _ ≤ ε * m := by rw [hm]; gcongr
    have hm3 : p₁ * (pairCount (fun x y => s(x, y) ∈ completeBoard n) A C : ℝ) ≤ m := by
      rw [← hm1]; gcongr
    have hm4 : m - d ≤ p₁ * (pairCount (fun x y => s(x, y) ∈ completeBoard n) A C : ℝ) := by
      have h1 : p₁ * (#A * #C - n) ≤ p₁ * pairCount (fun x y => s(x, y) ∈ completeBoard n) A C := by
        gcongr
      rw [hd, ← hm1]; linarith
    have hND : 0 ≤ (N₂ : ℝ) * Δ := by positivity
    have e1 : (1 - ε) * d / n * #A * #C = m - ε * m := by rw [hm]; ring
    have e2 : (1 + ε) * d / n * #A * #C = m + ε * m := by rw [hm]; ring
    rw [e1, e2]
    constructor <;> linarith
  · obtain ⟨u, hu⟩ := low
    have h4 := (hk u).trans hu
    have h6 : 2 * (k : ℝ) ≤ t₀ := by exact_mod_cast h4
    have h7 : (0 : ℝ) ≤ N₃ := Nat.cast_nonneg _
    linarith

/-- For nonempty `E`, the number of subsets of size at most `T` is at most `#E ^ T * exp 1`. -/
theorem card_small_subsets_le {α : Type*} {E : Finset α} (hE : 1 ≤ #E) (T : ℕ) :
    (#{Z ∈ E.powerset | #Z ≤ T} : ℝ) ≤ (#E : ℝ) ^ T * Real.exp 1 := by
  have h1 : (1 : ℝ) ≤ #E := by exact_mod_cast hE
  have h2 := sum_small_subsets_le (ρ := 1) (θ := #E) zero_le_one h1 E T
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at h2
  rwa [div_self (by linarith)] at h2

open Classical in
/-- Given a uniform closing failure bound for fixed exceptional data, the probability of a failure
for some admissible exceptional set, incident pair set and cycle count is bounded by the stated
counting factor times that bound. -/
theorem pr_closing_union_le {n q N₂ N₄ : ℕ} {S₁ : Finset (Sym2 (Fin n))} (hn : 2 ≤ n)
    {d s Δ β τ δ₂ ε ρ b : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hb : 0 ≤ b)
    (hclose : ∀ (H : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (k : ℕ), #X ≤ N₂ →
      GoodLog n H S₁ X k d s Δ β τ δ₂ ε q →
      pr (closingPool n S₁ X) ρ (fun S => ¬ HasCycles (H ∪ S) k) ≤ b) :
    pr (completeBoard n \ S₁) ρ (fun S₂ => ∃ (X : Finset (Fin n)) (A : Finset (Sym2 (Fin n)))
      (k : ℕ),
      #X ≤ N₂ ∧ A ⊆ completeBoard n ∧ #A ≤ N₄ ∧ k ≤ n ∧ GoodLog n (S₁ ∪ A) S₁ X k d s Δ β τ δ₂ ε q ∧
        ¬ HasCycles ((S₁ ∪ A) ∪ (S₂ ∩ closingPool n S₁ X)) k) ≤
      ((n : ℝ) ^ N₂ * Real.exp 1) * (((n : ℝ) ^ 2) ^ N₄ * Real.exp 1) * (2 * n) * b := by
  let I₁ : Finset (Finset (Fin n)) := {Z ∈ (univ : Finset (Fin n)).powerset | #Z ≤ N₂}
  let I₂ : Finset (Finset (Sym2 (Fin n))) := {Z ∈ (completeBoard n).powerset | #Z ≤ N₄}
  let I : Finset (Finset (Fin n) × Finset (Sym2 (Fin n)) × ℕ) := I₁ ×ˢ I₂ ×ˢ range (n + 1)
  have hone : ∀ i ∈ I, pr (completeBoard n \ S₁) ρ (fun S₂ =>
      GoodLog n (S₁ ∪ i.2.1) S₁ i.1 i.2.2 d s Δ β τ δ₂ ε q ∧
        ¬ HasCycles ((S₁ ∪ i.2.1) ∪ (S₂ ∩ closingPool n S₁ i.1)) i.2.2) ≤ b := by
    rintro ⟨X, A, k⟩ hi
    obtain ⟨h2, h3⟩ := mem_product.mp hi
    by_cases hG : GoodLog n (S₁ ∪ A) S₁ X k d s Δ β τ δ₂ ε q
    · refine le_trans (pr_mono h0 h1 fun S _ h => h.2) (le_trans (le_of_eq ?_)
        (hclose (S₁ ∪ A) X k (mem_filter.mp h2).2 hG))
      exact pr_inter_eq (filter_subset _ _) ρ fun S => ¬ HasCycles ((S₁ ∪ A) ∪ S) k
    · refine le_trans (pr_mono (B := fun _ => False) h0 h1 fun S _ h => hG h.1) (le_trans
        (le_of_eq ?_) hb)
      simp [pr]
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
/-- Under the two-round degree, gap, size and closing assumptions, the union admits a packing of
half its minimum degree rounded down, witnessed at a minimum-degree vertex. -/
theorem packing_of_events {n T t₀ N₁ N₂ N₃ q : ℕ} {S₁ S₂ : Finset (Sym2 (Fin n))}
    {Δ β τ δ₂ ε d s t₃ p₁ : ℝ} (hn : 3 ≤ n) (hS₁ : S₁ ⊆ completeBoard n)
    (hS₂ : S₂ ⊆ completeBoard n)
    (hE : LogEvent n (S₁ ∪ S₂) T t₀ N₁ N₂ (6 * q) Δ β τ)
    (hdeg₂ : ∀ v, #{u | s(v, u) ∈ S₂} ≤ N₃) (hN : 3 * N₂ ≤ N₁) (hT : (t₀ : ℝ) + 2 * s + N₃ ≤ T)
    (hTd : (T : ℝ) ≤ (1 - 4 * ε) * d) (hd : d = p₁ * n) (hp₁ : 0 ≤ p₁) (hs : 0 ≤ s)
    (hL : ∀ A C : Finset (Fin n), |(#(S₁ ∩ incPairs A C) : ℝ) -
      p₁ * #(completeBoard n ∩ incPairs A C)| < t₃)
    (hlarge : d + 2 * t₃ + 2 * (N₂ * Δ) ≤ ε * d * δ₂ ^ 2 * n)
      (hδ : 0 ≤ δ₂) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ)
    (hclose : ¬ ∃ (X : Finset (Fin n)) (A : Finset (Sym2 (Fin n))) (k : ℕ), #X ≤ N₂ ∧
      A ⊆ completeBoard n ∧ #A ≤ N₂ * N₃ ∧ k ≤ n ∧ GoodLog n (S₁ ∪ A) S₁ X k d s Δ β τ δ₂ ε q ∧
        ¬ HasCycles ((S₁ ∪ A) ∪ (S₂ ∩ closingPool n S₁ X)) k) :
    ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ S₁ ∪ S₂} ≤ #{u | s(v, u) ∈ S₁ ∪ S₂}) ∧
      HasHamPacking (SimpleGraph.fromEdgeSet ((S₁ ∪ S₂ : Finset _) : Set (Sym2 (Fin n))))
        (#{u | s(x₀, u) ∈ S₁ ∪ S₂} / 2) := by
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image (univ : Finset (Fin n))
    (fun v => #{u | s(v, u) ∈ S₁ ∪ S₂}) ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨x₀, fun v => hx₀ v (mem_univ _), ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = #{u | s(x₀, u) ∈ S₁ ∪ S₂} / 2 := ⟨_, rfl⟩
  rw [← hk]
  have hG := goodLog_of_events (k := k) (by omega) hS₁ hS₂ hE hdeg₂ hN
    (fun v => by have := hx₀ v (mem_univ _); omega) hT hTd hd hp₁ hs hL hlarge hδ hε hΔ
  by_contra hno
  refine hclose ⟨_, _, k, hE.card, fun e he => hS₂ (mem_pairsTouching.mp he).1,
    (card_pairsTouching_le hdeg₂ _).trans
      (Nat.mul_le_mul_right _ hE.card), ?_, hG, fun h => hno ?_⟩
  · have h1 : #{u | s(x₀, u) ∈ S₁ ∪ S₂} ≤ #(univ : Finset (Fin n)) := card_filter_le _ _
    rw [card_univ, Fintype.card_fin] at h1
    omega
  · refine (h.mono ?_).hasHamPacking hn
    refine union_subset (union_subset subset_union_left fun e he => ?_)
      (inter_subset_left.trans subset_union_right)
    exact mem_union_right _ (mem_pairsTouching.mp he).1

/-- If failure implies one of four exceptional events, with the stated second-round bounds, its
probability at the combined rate is at most the sum of the four bounds. -/
theorem pr_two_rounds_le {α : Type*} [DecidableEq α] {E : Finset α} {p₁ p₂ b₂ b₄ : ℝ} (h0 : 0 ≤ p₁)
    (h1 : p₁ ≤ 1) (h2 : 0 ≤ p₂) (h3 : p₂ ≤ 1) {F A₁ A₃ : Finset α → Prop}
    {A₂ : Finset α → Prop} {J : Finset α → Finset α → Prop}
    (hF : ∀ S₁ ⊆ E, ∀ S₂ ⊆ E \ S₁, F (S₁ ∪ S₂) → A₁ (S₁ ∪ S₂) ∨ A₂ S₂ ∨ A₃ S₁ ∨ J S₁ S₂)
    (hb₂ : ∀ S₁ ⊆ E, pr (E \ S₁) p₂ A₂ ≤ b₂) (hb₄ : ∀ S₁ ⊆ E, pr (E \ S₁) p₂ (J S₁) ≤ b₄) :
    pr E (1 - (1 - p₁) * (1 - p₂)) F ≤
      pr E (1 - (1 - p₁) * (1 - p₂)) A₁ + (b₂ + (pr E p₁ A₃ + b₄)) := by
  classical
  rw [← pr_split, ← pr_split]
  have h4 : ex E p₁ (fun S₁ => pr (E \ S₁) p₂ fun S₂ => F (S₁ ∪ S₂)) ≤
      ex E p₁ (fun S₁ => pr (E \ S₁) p₂ (fun S₂ => A₁ (S₁ ∪ S₂)) +
        (b₂ + ((if A₃ S₁ then 1 else 0) + b₄))) := by
    refine ex_mono h0 h1 fun S₁ hS₁ => ?_
    refine (pr_mono h2 h3 (hF S₁ hS₁)).trans ((pr_or_le h2 h3).trans ?_)
    refine add_le_add le_rfl ((pr_or_le h2 h3).trans (add_le_add (hb₂ S₁ hS₁)
      ((pr_or_le h2 h3).trans (add_le_add ?_ (hb₄ S₁ hS₁)))))
    split_ifs with h
    · exact pr_le_one h2 h3
    · refine le_of_eq ?_
      simp [pr, h]
  refine h4.trans (le_of_eq ?_)
  rw [ex_add, ex_add, ex_add, ex_const, ex_const, ex_ite_eq_pr]

open Classical in
/-- For `n ≥ 2` and `0 ≤ p ≤ 1 / 2`, the probability of more than `N` vertices of degree at most
`t`, multiplied by `N + 1`, is at most `n * binC (n - 2) p t`. -/
theorem pr_card_lowSet_le {n t N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hn : 2 ≤ n) :
    pr (completeBoard n) p (fun S => ¬ #(lowSet S t) ≤ N) * (N + 1) ≤ n * binC (n - 2) p t := by
  have hp1 : p ≤ 1 := by linarith
  have hone : ∀ v : Fin n, pr (completeBoard n) p (fun S => v ∈ lowSet S t) ≤ binC (n - 2) p t := by
    intro v
    have h2 := pr_config_le (t := t) (c := 0) h0 h1 (V := {v}) (Y := {v}) (F := ∅) (empty_subset _)
      (by simp) Subset.rfl (by simp) (by omega)
    rw [card_empty, card_singleton, pow_zero, pow_zero, pow_one, one_mul, one_mul] at h2
    refine (pr_mono h0 hp1 fun S _ h => ⟨empty_subset _, fun y hy => ?_⟩).trans h2
    rw [mem_singleton] at hy
    rw [hy]; exact mem_lowSet.mp h
  have h2 : ex (completeBoard n) p (fun S => ∑ v : Fin n, if v ∈ lowSet S t then (1 : ℝ) else 0) ≤
      n * binC (n - 2) p t := by
    rw [ex_sum]
    calc ∑ v : Fin n, ex (completeBoard n) p (fun S => if v ∈ lowSet S t then (1 : ℝ) else 0) ≤
        ∑ _v : Fin n, binC (n - 2) p t := sum_le_sum fun v _ => by
          rw [ex_ite_eq_pr (completeBoard n) p fun S => v ∈ lowSet S t]; exact hone v
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans ?_ h2
  rw [pr_eq_ex, mul_comm, ← ex_const_mul]
  refine ex_mono h0 hp1 fun S _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  split_ifs with h
  · rw [mul_zero]; exact Nat.cast_nonneg _
  · rw [mul_one]
    exact_mod_cast not_le.mp h

/-- For `c > 0` and fixed `a` and natural `k`, eventually `a l ^ k ≤ exp (c l)`. -/
theorem eventually_pow_le_exp (a : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℝ in Filter.atTop, a * l ^ k ≤ Real.exp (c * l) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
  have h2 := h1.const_mul (a / c ^ k)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one)] with l h3
  simp only [Function.comp_apply, id] at h3
  rw [Real.exp_neg, mul_pow] at h3
  have h4 := Real.exp_pos (c * l)
  have h5 : a / c ^ k * (c ^ k * l ^ k * (Real.exp (c * l))⁻¹) = a * l ^ k / Real.exp (c * l) := by
    field_simp
  rw [h5, div_lt_one h4] at h3
  exact h3.le

/-- The numerical facts for large `l = log n`. -/
structure LogLarge (l K η m₀ ω δ₂ δ₃ ε c₁ C₁ ε₀ : ℝ) (L : ℕ) : Prop where
  big : 100 ≤ l
  a1 : 200 * K ^ 4 / η * l ^ 4 ≤ Real.exp (3 / 4 * l)
  a2 : 4 / η * l ^ 0 ≤ Real.exp (1 / 20 * l)
  a3 : 3 * Real.exp (K * L ^ 2) / η * l ^ (L + 1) ≤ Real.exp (1 * l)
  a4 : 8 * K / η * l ^ 1 ≤ Real.exp (1 * l)
  b1 : 100 * (Real.log (K * l) + 1) ≤ δ₃ * l
  b2 : C₁ * √l ≤ ω * l
  b3 : 64 * K * l ^ 0 ≤ Real.exp (1 / 20 * l)
  b4 : 100 * l ^ 0 ≤ Real.exp (4 / 5 * l)
  b5 : 100 / (ε * δ₂ ^ 2) * l ^ 0 ≤ Real.exp (1 * l)
  b6 : 100 * (3 * K + 3) / (ε * δ₂ ^ 2) * l ^ 1 ≤ Real.exp (4 / 5 * l)
  b7 : 4096 / (ε ^ 2 * δ₂ ^ 4) ≤ l
  b8 : 2 / m₀ ≤ l
  b9 : (2 * m₀ + 20) / (c₁ * ω) * l ^ 2 ≤ Real.exp (4 / 5 * l)
  b10 : 20 / 3 * K * l ^ 1 ≤ Real.exp (1 * l)

/-- For fixed parameters with `K ≥ 1`, `ω > 0` and `δ₃ > 0`, the `LogLarge` inequalities hold for
all sufficiently large `l`. -/
theorem eventually_logLarge {K η m₀ ω δ₂ δ₃ ε c₁ C₁ ε₀ : ℝ} (L : ℕ) (hK : 1 ≤ K) (hω : 0 < ω)
    (hδ₃ : 0 < δ₃) : ∀ᶠ l : ℝ in Filter.atTop, LogLarge l K η m₀ ω δ₂ δ₃ ε c₁ C₁ ε₀ L := by
  have hK0 : 0 < K := by linarith
  have hb1 : ∀ᶠ l : ℝ in Filter.atTop, 100 * (Real.log (K * l) + 1) ≤ δ₃ * l := by
    have h2 : (fun l : ℝ => Real.log (K * l)) =o[Filter.atTop] fun l : ℝ => l := by
      have h3 := Real.isLittleO_log_id_atTop.comp_tendsto
        (Filter.Tendsto.const_mul_atTop hK0 Filter.tendsto_id)
      exact h3.trans_isBigO (Asymptotics.isBigO_const_mul_self K _ _)
    filter_upwards [h2.bound (show 0 < δ₃ / 200 by positivity),
      Filter.eventually_ge_atTop (200 / δ₃), Filter.eventually_ge_atTop 1] with l h3 h4 h5
    rw [Real.norm_of_nonneg (Real.log_nonneg (by nlinarith)),
      Real.norm_of_nonneg (by linarith)] at h3
    rw [div_le_iff₀ hδ₃] at h4
    linarith
  have hb2 : ∀ᶠ l : ℝ in Filter.atTop, C₁ * √l ≤ ω * l := by
    filter_upwards [(Real.tendsto_sqrt_atTop).eventually_ge_atTop (C₁ / ω),
      Filter.eventually_ge_atTop 0] with l h3 h4
    rw [div_le_iff₀ hω] at h3
    have h5 : √l * √l = l := Real.mul_self_sqrt h4
    have h6 : 0 ≤ √l := Real.sqrt_nonneg l
    nlinarith
  filter_upwards [Filter.eventually_ge_atTop 100, eventually_pow_le_exp (200 * K ^ 4 / η) 4
      (show (0 : ℝ) < 3 / 4 by norm_num), eventually_pow_le_exp (4 / η) 0
      (show (0 : ℝ) < 1 / 20 by norm_num),
        eventually_pow_le_exp (3 * Real.exp (K * L ^ 2) / η) (L + 1)
      (show (0 : ℝ) < 1 by norm_num), eventually_pow_le_exp (8 * K / η) 1
      (show (0 : ℝ) < 1 by norm_num), hb1, hb2, eventually_pow_le_exp (64 * K) 0
      (show (0 : ℝ) < 1 / 20 by norm_num), eventually_pow_le_exp 100 0
      (show (0 : ℝ) < 4 / 5 by norm_num), eventually_pow_le_exp (100 / (ε * δ₂ ^ 2)) 0
      (show (0 : ℝ) < 1 by norm_num), eventually_pow_le_exp (100 * (3 * K + 3) / (ε * δ₂ ^ 2)) 1
      (show (0 : ℝ) < 4 / 5 by norm_num), Filter.eventually_ge_atTop (4096 / (ε ^ 2 * δ₂ ^ 4)),
    Filter.eventually_ge_atTop (2 / m₀), eventually_pow_le_exp ((2 * m₀ + 20) / (c₁ * ω)) 2
      (show (0 : ℝ) < 4 / 5 by norm_num), eventually_pow_le_exp (20 / 3 * K) 1
      (show (0 : ℝ) < 1 by norm_num)] with l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
