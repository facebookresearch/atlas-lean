/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogReserve
public import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseArcs

import Mathlib.Tactic

/-!
# The packing for graphs of logarithmic degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

open Classical in
/-- Degree, cut and sparsity bounds for `H` with a scattered exceptional set `X`. Every pair of
`H` outside `S₁` meets `X`, and outside `X` the degree in `S₁` is at least `2 k + 2 s + 1`. -/
structure GoodLog (n : ℕ) (H S₁ : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) (k : ℕ)
    (d s Δ β τ δ₂ ε : ℝ) (q : ℕ) : Prop where
  nd : ∀ e ∈ H, ¬ e.IsDiag
  sub : S₁ ⊆ H
  atX : ∀ e ∈ H, (∀ x ∈ e, x ∉ X) → e ∈ S₁
  degX : ∀ v, 2 * k ≤ #{p | s(v, p) ∈ H}
  deg : ∀ v ∉ X, 2 * (k : ℝ) + 2 * s + 1 ≤ #{p | s(v, p) ∈ S₁}
  max : ∀ v, (#{p | s(v, p) ∈ H} : ℝ) ≤ Δ
  scat : Scattered H X (3 * #X)
  noX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ H
  cyc : ∀ U : Finset (Fin n), #U ≤ 6 * q → #{e ∈ H | ∀ v ∈ e, v ∈ U} ≤ #U
  up : UpperPairs (fun x y => s(x, y) ∈ H) β τ
  large : ∀ A C : Finset (Fin n), δ₂ * n ≤ #A → δ₂ * n ≤ #C →
    (1 - ε) * d / n * #A * #C ≤
      (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C : ℝ) ∧
    (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C : ℝ) ≤ (1 + ε) * d / n * #A * #C
  small : 2 * (k : ℝ) ≤ (1 - 4 * ε) * d

/-- The numerical conditions for the first steps. -/
structure LogNumbers (n : ℕ) (d s Δ β τ δ δ₂ ε ϱ t₁ t₂ : ℝ) (Δ' : ℕ) : Prop where
  s4 : 4 ≤ s
  sd : s ≤ d
  dΔ : d ≤ Δ
  ϱe : ϱ = s / (8 * Δ)
  ϱε : 2 * ϱ ≤ ε
  ε1 : ε ≤ 1 / 10
  Δ1 : Δ ≤ Δ'
  Δ2 : (Δ' : ℝ) ≤ 2 * Δ
  β0 : 0 ≤ β
  τ0 : 0 ≤ τ
  δ0 : 0 < δ₂
  δ1 : δ₂ ≤ δ
  n1 : 16 * ((Δ' : ℝ) * (2 : ℕ) + 1) * Real.exp (-((ϱ * s / 2) ^ 2 / (4 * (2 * ϱ * Δ)))) ≤ 1
  t10 : 0 < t₁
  n2 : 4 * (n : ℝ) + 4 ≤ t₁ ^ 2 / (4 * (ϱ * (n * Δ)))
  n3 : t₁ ≤ 2 * (ϱ * (n * Δ))
  n4 : β * (δ₂ * n) + τ ≤ δ * (ϱ * s / 2)
  n5 : 2 * t₁ ≤ ϱ * d / 10 * δ₂ ^ 2 * n
  o1 : 16 * ((Δ' : ℝ) * (2 : ℕ) + 1) * Real.exp (-((s / 2 / 8) ^ 2 / (4 * (1 / 2 * Δ')))) ≤ 1
  t20 : 0 < t₂
  o2 : 5 * (n : ℝ) + 4 ≤ t₂ ^ 2 / (4 * (1 / 2 * (n * Δ)))
  o3 : t₂ ≤ n * Δ
  o4 : 2 * t₂ ≤ ε * d / 2 * δ₂ ^ 2 * n
  f1 : 9 * τ + 7 ≤ s / 8
  f2 : δ₂ * n * (24 * β) ≤ s

open Classical in
/-- When a relation is contained in the union of two relations, its ordered pair count is at most
the sum of theirs. -/
theorem pairCount_le_add {V : Type*} {Q Q₁ Q₂ : V → V → Prop} (h : ∀ x y, Q x y → Q₁ x y ∨ Q₂ x y)
    (A C : Finset V) : pairCount Q A C ≤ pairCount Q₁ A C + pairCount Q₂ A C := by
  rw [pairCount_eq_sum, pairCount_eq_sum, pairCount_eq_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.mp hy
  rcases h x y h2 with h3 | h3
  · exact mem_union_left _ (mem_filter.mpr ⟨h1, h3⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨h1, h3⟩)

open Classical in
/-- Under the stated order, cycle-count and parameter bounds, a good logarithmic graph admits a
wide reserve and a family of permutations with designated arcs satisfying the closing conditions.
-/
theorem GoodLog.setup {n k q : ℕ} {H S₁ : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    {d s Δ β τ δ δ₂ ε ϱ t₁ t₂ lam : ℝ} {Δ' : ℕ} (hG : GoodLog n H S₁ X k d s Δ β τ δ₂ ε q)
    (N : LogNumbers n d s Δ β τ δ δ₂ ε ϱ t₁ t₂ Δ') (hn : 0 < n) (hk : 1 ≤ k) (hq : 0 < q)
    (hlam : 0 < lam) :
    ∃ (Ea : Finset (Sym2 (Fin n))) (σ : ℕ → Equiv.Perm (Fin n)) (Ds : ℕ → Finset (Fin n)),
      Ea ⊆ S₁ ∧ IsWide n Ea X (ϱ * s / 2) (4 * Δ / s) 1 δ ∧ (∀ i < k, ∀ x, s(x, σ i x) ∈ H) ∧
      (∀ i < k, ∀ x, σ i x ≠ x) ∧ (∀ i < k, ∀ x, σ i (σ i x) ≠ x) ∧
      (∀ i < k, ∀ j < k, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) ∧
      (∀ i < k, ∀ x, s(x, σ i x) ∉ Ea) ∧
      (∀ i < k, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < k, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X) ∧
      (∀ i < k, ∀ v ∉ X,
        #{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X)} ≤ 1) ∧
      (∀ v, ((∑ i ∈ range k, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ) ≤
          1 + (Real.log n + 2 * k * Real.exp lam / q) / lam) ∧
      ((∑ i ∈ range k, #(Ds i) : ℕ) : ℝ) ≤ 16 * n * √k + k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s := by linarith [N.s4]
  have hd0 : 0 < d := by linarith [N.sd]
  have hΔ0 : 0 < Δ := by linarith [N.dΔ]
  have hϱ0 : 0 < ϱ := by rw [N.ϱe]; positivity
  have hϱs : 2 * ϱ * Δ = s / 4 := by rw [N.ϱe]; field_simp; norm_num
  have hε0 : 0 < ε := by linarith [N.ϱε]
  -- the graph off `X`
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Finset (Sym2 (Fin n)), E₀ = {e ∈ S₁ | ∀ x ∈ e, x ∉ X} := ⟨_, rfl⟩
  have hE₀S : E₀ ⊆ S₁ := by rw [hE₀]; exact filter_subset _ _
  have hmem : ∀ x y, s(x, y) ∈ E₀ ↔ s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X := by
    intro x y
    simp only [hE₀, mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  have hcE : ∀ A C, pairCount (fun x y => s(x, y) ∈ E₀) A C =
      pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C := by
    intro A C; congr 1; ext x y; exact hmem x y
  have hE₀d : ∀ e ∈ E₀, ¬ e.IsDiag := fun e he => hG.nd e (hG.sub (hE₀S he))
  have hE₀deg : ∀ v ∉ X, s ≤ #{p | s(v, p) ∈ E₀} := by
    intro v hv
    have h1 : #{p | s(v, p) ∈ S₁} ≤ #{p | s(v, p) ∈ E₀} + #{x ∈ X | s(x, v) ∈ H} := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      have h2 := (mem_filter.mp hp).2
      by_cases h3 : p ∈ X
      · refine mem_union_right _ (mem_filter.mpr ⟨h3, ?_⟩)
        rw [Sym2.eq_swap]; exact hG.sub h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (hmem v p).mpr ⟨h2, hv, h3⟩⟩)
    have h2 := hG.scat.one v
    have h3 : (#{p | s(v, p) ∈ S₁} : ℝ) ≤ #{p | s(v, p) ∈ E₀} + 1 := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    have h4 := hG.deg v hv
    have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hE₀max : ∀ v, (#{p | s(v, p) ∈ E₀} : ℝ) ≤ Δ := fun v => by
    refine le_trans ?_ (hG.max v)
    exact_mod_cast card_le_card fun p hp => mem_filter.mpr
      ⟨mem_univ _, hG.sub (hE₀S (mem_filter.mp hp).2)⟩
  have hnat : ∀ m : ℕ, (m : ℝ) ≤ Δ → m ≤ Δ' := fun m h => by
    exact_mod_cast h.trans N.Δ1
  -- the reserve
  obtain ⟨Ea, a1, a2, a3, a4⟩ := exists_wide_reserve (X := X) (δ := δ) hn hE₀d
    hs0 hd0 N.sd N.dΔ hϱ0
    (by linarith [N.ϱε, N.ε1]) hE₀deg hE₀max (fun v => hnat _ (hE₀max v)) N.Δ2
    (hG.up.mono fun x y h => hG.sub (hE₀S h)) N.β0 (fun A C hA hC => by
      obtain ⟨h1, h2⟩ := hG.large A C hA hC
      rw [hcE]
      have hp : 0 ≤ d / n * #A * #C := by positivity
      have hεp : ε * (d / n * #A * #C) ≤ 1 / 10 * (d / n * #A * #C) := by gcongr; exact N.ε1
      have e1 : (1 - ε) * d / n * #A * #C = d / n * #A * #C - ε * (d / n * #A * #C) := by ring
      have e2 : (1 + ε) * d / n * #A * #C = d / n * #A * #C + ε * (d / n * #A * #C) := by ring
      have e3 : 9 / 10 * d / n * #A * #C = 9 / 10 * (d / n * #A * #C) := by ring
      have e4 : 11 / 10 * d / n * #A * #C = 11 / 10 * (d / n * #A * #C) := by ring
      constructor <;> linarith) N.δ0 N.δ1 N.n1 N.t10 N.n2 N.n3 N.n4 N.τ0 N.n5
  -- the main part and its orientation
  obtain ⟨M, hM⟩ : ∃ M : Finset (Sym2 (Fin n)), M = H \ Ea := ⟨_, rfl⟩
  have hMH : M ⊆ H := by rw [hM]; exact sdiff_subset
  have hEaX : ∀ v p, s(v, p) ∈ Ea → v ∉ X ∧ p ∉ X := fun v p h => ((hmem v p).mp (a1 h)).2
  have hMdeg : ∀ v, #{p | s(v, p) ∈ H} ≤ #{p | s(v, p) ∈ M} + #{p | s(v, p) ∈ Ea} := by
    intro v
    refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
    have h1 := (mem_filter.mp hp).2
    by_cases h2 : s(v, p) ∈ Ea
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [hM]; exact mem_sdiff.mpr ⟨h1, h2⟩
  have hMX : ∀ v ∈ X, #{p | s(v, p) ∈ Ea} = 0 := by
    intro v hv
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun p _ h => (hEaX v p h).1 hv
  have hMdegv : ∀ v ∉ X, 2 * (k : ℝ) + 2 * (s / 2) ≤ #{p | s(v, p) ∈ M} := by
    intro v hv
    have h1 : (#{p | s(v, p) ∈ S₁} : ℝ) ≤ #{p | s(v, p) ∈ H} := by
      exact_mod_cast card_le_card fun p hp => mem_filter.mpr
        ⟨mem_univ _, hG.sub (mem_filter.mp hp).2⟩
    have h2 : (#{p | s(v, p) ∈ H} : ℝ) ≤ #{p | s(v, p) ∈ M} + #{p | s(v, p) ∈ Ea} := by
      exact_mod_cast hMdeg v
    have h3 := a3 v
    rw [hϱs] at h3
    have h4 := hG.deg v hv
    linarith
  have hMmax : ∀ v, (#{p | s(v, p) ∈ M} : ℝ) ≤ Δ := fun v => by
    refine le_trans ?_ (hG.max v)
    exact_mod_cast card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _, hMH (mem_filter.mp hp).2⟩
  have hMcard : (#M : ℝ) ≤ n * Δ := by
    have h1 := two_card_le_degrees (fun e he => hG.nd e (hMH he)) hMmax
    have h2 : (0 : ℝ) ≤ #M := Nat.cast_nonneg _
    linarith
  obtain ⟨B, b1, b2, b3, b4, b5, b6⟩ := exists_balanced_orientation (k := k) (s := s / 2) (t := t₂)
    (M₂ := n * Δ) (Δ' := Δ') (X := X) hn (fun e he => hG.nd e (hMH he))
    (fun x hx y hy h => hG.noX x hx y hy (hMH h)) (fun v => (card_le_card fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1, hMH (mem_filter.mp hx).2⟩).trans (hG.scat.one v)) (by linarith [N.s4])
    (by
      have : (0 : ℝ) < Δ' := by linarith [N.Δ1]
      exact_mod_cast this)
    (fun v => by
      by_cases hv : v ∈ X
      · have h1 := hMdeg v
        rw [hMX v hv] at h1
        exact (hG.degX v).trans (by simpa using h1)
      · have h1 := hMdegv v hv
        have h2 : ((2 * k : ℕ) : ℝ) ≤ #{p | s(v, p) ∈ M} := by push_cast; linarith
        exact_mod_cast h2) hMdegv (fun v => hnat _ (hMmax v)) (by linarith [N.sd, N.dΔ, N.Δ1]) N.o1
    N.t20 hMcard N.o2 N.o3
  have hBH : Orients B H := ⟨fun x y h => hMH (b1.mem x y h), b1.anti⟩
  -- the regular part
  let small : Finset (Fin n) → Finset (Fin n) → Prop := fun _ C => β * #C ≤ s / 8 / 3
  have hs8 : s / 2 / 4 = s / 8 := by ring
  rw [hs8] at b4 b5
  obtain ⟨S, s0, s1, s2⟩ := exists_regular_subrelation (X := X) (s := s / 8) small b2 b3 b4 b5
    (fun A C h1 h2 => hG.scat.fewInto hBH hG.up N.τ0 hk N.f1 le_rfl h1 (.inl h2) N.β0)
    (fun A C h1 h2 => hG.scat.fewInto hBH.symm hG.up N.τ0 hk N.f1 le_rfl h1 (.inl h2) N.β0)
    fun A C h1 h2 h3 => by
      have hA := card_add_card_compl A
      have hC := card_add_card_compl C
      rw [Fintype.card_fin] at hA hC
      have hsize : ∀ m : ℕ, ¬ β * (m : ℝ) ≤ s / 8 / 3 → ∀ m' : ℕ, m ≤ m' → δ₂ * n ≤ m' := by
        intro m hm m' hmm
        have h4 : (m : ℝ) ≤ m' := by exact_mod_cast hmm
        have h5 : β * (m : ℝ) ≤ β * m' := by gcongr; exact N.β0
        have h6 := N.f2
        by_contra hno
        push Not at hno hm
        have h7 : β * (m' : ℝ) ≤ β * (δ₂ * n) := by gcongr; exact N.β0
        linarith
      have h4 := hsize _ h1 #A (by omega)
      have h5 := hsize _ h2 #C (by omega)
      have h6 := (hG.large A C h4 h5).1
      have h7 := a4 A C h4 h5
      have h8 : pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C ≤
          pairCount (fun x y => s(x, y) ∈ M ∧ x ∉ X ∧ y ∉ X) A C +
            pairCount (fun x y => s(x, y) ∈ Ea) A C := by
        refine pairCount_le_add (fun x y h => ?_) A C
        by_cases c4 : s(x, y) ∈ Ea
        · exact .inr c4
        · refine .inl ⟨?_, h.2⟩
          rw [hM]; exact mem_sdiff.mpr ⟨hG.sub h.1, c4⟩
      have h9 : (pairCount (fun x y => s(x, y) ∈ S₁ ∧ x ∉ X ∧ y ∉ X) A C : ℝ) ≤
          pairCount (fun x y => s(x, y) ∈ M ∧ x ∉ X ∧ y ∉ X) A C +
            pairCount (fun x y => s(x, y) ∈ Ea) A C := by exact_mod_cast h8
      have h10 := b6 A C
      obtain ⟨P, hP⟩ : ∃ P, P = d / n * #A * #C := ⟨_, rfl⟩
      have hP0 : 0 ≤ P := by rw [hP]; positivity
      have e1 : (1 - ε) * d / n * #A * #C = P - ε * P := by rw [hP]; ring
      have e2 : 2 * ϱ * d / n * #A * #C = 2 * ϱ * P := by rw [hP]; ring
      have h11 : 2 * ϱ * P ≤ ε * P := by gcongr; exact N.ϱε
      have h12 : 2 * t₂ ≤ ε / 2 * P := by
        refine N.o4.trans ?_
        calc ε * d / 2 * δ₂ ^ 2 * n = ε / 2 * (d / n * (δ₂ * n) * (δ₂ * n)) := by field_simp
          _ ≤ ε / 2 * P := by
              have hδn : 0 ≤ δ₂ * n := by have := N.δ0; positivity
              rw [hP]; gcongr
      have h13 : 2 * (k : ℝ) * (#A * #C / n) ≤ (1 - 4 * ε) * d * (#A * #C / n) := by
        exact mul_le_mul_of_nonneg_right hG.small (by positivity)
      have e3 : (1 - 4 * ε) * d * (#A * #C / n) = P - 4 * (ε * P) := by rw [hP]; ring
      have h14 : (#A : ℝ) + #C - n ≤ #A * #C / n := by
        rw [le_div_iff₀ hn']
        have c1 : (0 : ℝ) ≤ n - #A := by
          have : (#A : ℝ) ≤ n := by exact_mod_cast (by omega : #A ≤ n)
          linarith
        have c2 : (0 : ℝ) ≤ n - #C := by
          have : (#C : ℝ) ≤ n := by exact_mod_cast (by omega : #C ≤ n)
          linarith
        have := mul_nonneg c1 c2
        linarith
      have h15 : (k : ℝ) * (#A + #C - n) ≤ k * (#A * #C / n) := by gcongr
      have h16 : 0 ≤ ε * P := by positivity
      linarith
  -- the permutations
  obtain ⟨σ, c1, c2, c3, c4, c5⟩ := exists_oriented_permutations b1
    (fun e he => hG.nd e (hMH he)) s0 s1 s2
  have hσH : ∀ i < k, ∀ x, s(x, σ i x) ∈ H := fun i hi x => hMH (c1 i hi x)
  obtain ⟨Ds, d1, d2, d3, d4⟩ := exists_sparse_designated hn hq hG.noX hG.scat.one hG.cyc
      hσH c2 c3 c4
    hlam
  refine ⟨Ea, σ, Ds, a1.trans hE₀S, a2, hσH, c2, c3, c4, fun i hi x h => ?_, d1, d3,
    fun i hi v hv => ?_, d4, c5 Ds d2⟩
  · have h1 := c1 i hi x
    rw [hM] at h1
    exact (mem_sdiff.mp h1).2 h
  · -- few reserve pairs lead to neighbours of `X`
    refine le_trans (card_le_card fun p hp => ?_) (hG.scat.two v hv)
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, hG.sub (hE₀S (a1 h1)), ?_⟩
    have h3 := (hEaX v p h1).2
    by_cases h4 : σ i p ∈ X
    · refine ⟨_, h4, ?_⟩
      rw [Sym2.eq_swap]; exact hσH i hi p
    · by_cases h5 : (σ i)⁻¹ p ∈ X
      · refine ⟨_, h5, ?_⟩
        have h6 := hσH i hi ((σ i)⁻¹ p)
        rwa [show σ i ((σ i)⁻¹ p) = p from (σ i).apply_symm_apply p] at h6
      · exact absurd ⟨h3, h4, h5⟩ h2

/- An exponential beats a linear function. -/
private theorem eventually_linear_exp {a b c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℝ in Filter.atTop, (a * l + b) * Real.exp (-(c * l)) ≤ 1 := by
  have h1 : Filter.Tendsto (fun l : ℝ => (a * l + b) * Real.exp (-(c * l))) Filter.atTop
      (nhds 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp
      (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
    have h4 := (h2.const_mul (a / c)).add (h3.const_mul b)
    simp only [mul_zero, add_zero] at h4
    refine h4.congr fun l => ?_
    simp only [Function.comp_apply, id, pow_one]
    field_simp
  exact (h1.eventually (gt_mem_nhds zero_lt_one)).mono fun l h => le_of_lt h

/- A quadratic lower bound. -/
private theorem log_quad {A C x N l d : ℝ} (hx : 0 ≤ x) (h : 25 / 16 * (A * C) ≤ l * x)
    (hd : 16 / 25 * l ^ 2 ≤ d ^ 2) (hN : 0 ≤ N) (hl : 0 ≤ l) : A * C * (N * l) ≤ x * N * d ^ 2 := by
  have h1 : x * N * (16 / 25 * l ^ 2) ≤ x * N * d ^ 2 := by gcongr
  have h2 : 25 / 16 * (A * C) * (N * l) ≤ l * x * (N * l) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  linarith

/- The first condition for the large sets. -/
private theorem log_large₁ {ϱ C δ₂ l d N : ℝ} (hϱ : 0 < ϱ) (hC : 0 < C) (hδ : 0 < δ₂) (hl : 0 < l)
    (hN : 1 ≤ N) (h : 20000 * C ≤ l * (ϱ * δ₂ ^ 4)) (hd : 16 / 25 * l ^ 2 ≤ d ^ 2) :
    4 * N + 4 ≤ (ϱ * d * δ₂ ^ 2 * N / 20) ^ 2 / (4 * (ϱ * (N * (C * l)))) := by
  have hN0 : 0 < N := by linarith
  have h7 : (ϱ * d * δ₂ ^ 2 * N / 20) ^ 2 / (4 * (ϱ * (N * (C * l)))) =
      ϱ * δ₂ ^ 4 * N * d ^ 2 / (1600 * C * l) := by field_simp; ring
  rw [h7, le_div_iff₀ (by positivity)]
  have h8 := log_quad (A := 12800) (C := C) (N := N) (x := ϱ * δ₂ ^ 4)
    (by positivity) (by linarith) hd hN0.le hl.le
  have h9 : (4 * N + 4) * (1600 * C * l) ≤ (4 * N + 4 * N) * (1600 * C * l) := by gcongr; linarith
  linarith

/- The second condition for the large sets. -/
private theorem log_large₂ {ε C δ₂ l d N : ℝ} (hε : 0 < ε) (hC : 0 < C) (hδ : 0 < δ₂) (hl : 0 < l)
    (hN : 1 ≤ N) (h : 512 * C ≤ l * (ε ^ 2 * δ₂ ^ 4)) (hd : 16 / 25 * l ^ 2 ≤ d ^ 2) :
    5 * N + 4 ≤ (ε * d * δ₂ ^ 2 * N / 4) ^ 2 / (4 * (1 / 2 * (N * (C * l)))) := by
  have hN0 : 0 < N := by linarith
  have h7 : (ε * d * δ₂ ^ 2 * N / 4) ^ 2 / (4 * (1 / 2 * (N * (C * l)))) =
      ε ^ 2 * δ₂ ^ 4 * N * d ^ 2 / (32 * C * l) := by field_simp; ring
  rw [h7, le_div_iff₀ (by positivity)]
  have h8 := log_quad (A := 288) (C := C) (N := N) (x := ε ^ 2 * δ₂ ^ 4)
    (by positivity) (by linarith) hd hN0.le hl.le
  have h9 : (5 * N + 4) * (32 * C * l) ≤ (5 * N + 4 * N) * (32 * C * l) := by gcongr; linarith
  linarith

/-- For the given constants there are positive cut parameters for which the logarithmic stage
inequalities hold at all sufficiently large orders throughout the specified degree range. -/
theorem exists_log_numbers {η₀ C B₀ ε δ : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ ≤ 4 / 5) (hC : 1 ≤ C)
    (hB : 0 < B₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hηε : η₀ ≤ 4 * C * ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ δ₂ δ₃ : ℝ, 0 < δ₂ ∧ 0 < δ₃ ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℝ, 4 / 5 * Real.log n ≤ d →
      d ≤ C * Real.log n → ∃ t₁ t₂ : ℝ, LogNumbers n d (η₀ * Real.log n) (C * Real.log n)
        (B₀ * Real.log n / n) (δ₃ * Real.log n) δ δ₂ ε (η₀ / (8 * C)) t₁ t₂ ⌈C * Real.log n⌉₊ := by
  have hC0 : 0 < C := by linarith
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = η₀ / (8 * C) := ⟨_, rfl⟩
  have hϱ0 : 0 < ϱ := by rw [hϱ]; positivity
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂, δ₂ = min δ (min (δ * (ϱ * η₀ / 2) / (2 * B₀)) (η₀ / (24 * B₀))) :=
      ⟨_, rfl⟩
  obtain ⟨δ₃, hδ₃⟩ : ∃ δ₃, δ₃ = min (δ * (ϱ * η₀ / 2) / 2) (η₀ / 144) := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by rw [hδ₂]; positivity
  have hδ₃0 : 0 < δ₃ := by rw [hδ₃]; positivity
  have h1 : δ₂ ≤ δ := by rw [hδ₂]; exact min_le_left _ _
  have h2 : δ₂ * (2 * B₀) ≤ δ * (ϱ * η₀ / 2) := by
    rw [← le_div_iff₀ (by positivity), hδ₂]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ₂ * (24 * B₀) ≤ η₀ := by
    rw [← le_div_iff₀ (by positivity), hδ₂]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h4 : δ₃ ≤ δ * (ϱ * η₀ / 2) / 2 := by rw [hδ₃]; exact min_le_left _ _
  have h5 : δ₃ ≤ η₀ / 144 := by rw [hδ₃]; exact min_le_right _ _
  have h6 : δ₂ ^ 2 ≤ 1 := pow_le_one₀ hδ₂0.le (h1.trans hδ1)
  rw [← hϱ]
  refine ⟨δ₂, δ₃, hδ₂0, hδ₃0, ?_⟩
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_linear_exp (a := 64 * C) (b := 48)
      (show 0 < ϱ * η₀ ^ 2 / (32 * C) by positivity)),
    hlog.eventually (eventually_linear_exp (a := 64 * C) (b := 48)
      (show 0 < η₀ ^ 2 / (1024 * C) by positivity)),
    hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (112 / η₀),
    hlog.eventually_ge_atTop (20000 * C / (ϱ * δ₂ ^ 4)),
    hlog.eventually_ge_atTop (512 * C / (ε ^ 2 * δ₂ ^ 4)), Filter.eventually_ge_atTop 1]
    with n n1 n2 n3 n4 n5 n6 hn d hd1 hd2
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log n := ⟨_, rfl⟩
  rw [← hl] at n1 n2 n3 n4 n5 n6 hd1 hd2 ⊢
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < l := by linarith
  have hd0 : 0 < d := by linarith
  have hΔ0 : 0 < C * l := by positivity
  have hs : 112 ≤ η₀ * l := by rw [div_le_iff₀ hη0] at n4; linarith
  have hce1 := Nat.le_ceil (C * l)
  have hce2 : ((⌈C * l⌉₊ : ℕ) : ℝ) ≤ 2 * (C * l) := by
    have h7 := Nat.ceil_lt_add_one hΔ0.le
    have h8 : 1 * 1 ≤ C * l := by gcongr
    linarith
  have hce0 : (0 : ℝ) < ((⌈C * l⌉₊ : ℕ) : ℝ) := by linarith
  have hexp : ∀ x c : ℝ, c * l ≤ x → (64 * C * l + 48) * Real.exp (-(c * l)) ≤ 1 →
      16 * (((⌈C * l⌉₊ : ℕ) : ℝ) * (2 : ℕ) + 1) * Real.exp (-x) ≤ 1 := by
    intro x c h7 h8
    refine le_trans ?_ h8
    have h9 : 16 * (((⌈C * l⌉₊ : ℕ) : ℝ) * (2 : ℕ) + 1) ≤ 64 * C * l + 48 := by push_cast; linarith
    gcongr
  have hd2l : 16 / 25 * l ^ 2 ≤ d ^ 2 := by
    calc 16 / 25 * l ^ 2 = (4 / 5 * l) ^ 2 := by ring
      _ ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
  refine ⟨ϱ * d * δ₂ ^ 2 * n / 20, ε * d * δ₂ ^ 2 * n / 4, ⟨by linarith, ?_, hd2, ?_, ?_, hε1, hce1,
    hce2, by positivity, by positivity, hδ₂0, h1, ?_, by positivity, ?_, ?_, ?_, ?_, ?_,
    by positivity, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine le_trans ?_ hd1
    gcongr
  · rw [hϱ]; field_simp
  · rw [hϱ]
    rw [show 2 * (η₀ / (8 * C)) = η₀ / (4 * C) by field_simp; norm_num, div_le_iff₀ (by positivity)]
    linarith
  · refine hexp _ (ϱ * η₀ ^ 2 / (32 * C)) (le_of_eq ?_) n1
    field_simp; norm_num
  · exact log_large₁ hϱ0 hC0 hδ₂0 hl0 hn' ((div_le_iff₀ (by positivity)).mp n5) hd2l
  · calc ϱ * d * δ₂ ^ 2 * n / 20 ≤ ϱ * (C * l) * 1 * n / 20 := by gcongr
      _ ≤ 2 * (ϱ * (n * (C * l))) := by
          have : 0 ≤ ϱ * (n * (C * l)) := by positivity
          linarith
  · have h7 : B₀ * l / n * (δ₂ * n) = δ₂ * (2 * B₀) / 2 * l := by field_simp
    rw [h7]
    have h8 : δ₂ * (2 * B₀) / 2 * l ≤ δ * (ϱ * η₀ / 2) / 2 * l := by gcongr
    have h9 : δ₃ * l ≤ δ * (ϱ * η₀ / 2) / 2 * l := by gcongr
    calc _ ≤ δ * (ϱ * η₀ / 2) / 2 * l + δ * (ϱ * η₀ / 2) / 2 * l := add_le_add h8 h9
      _ = _ := by ring
  · refine le_of_eq ?_; ring
  · refine hexp _ (η₀ ^ 2 / (1024 * C)) ?_ n2
    have h7 : (η₀ * l / 2 / 8) ^ 2 / (4 * (1 / 2 * (2 * (C * l)))) ≤
        (η₀ * l / 2 / 8) ^ 2 / (4 * (1 / 2 * ((⌈C * l⌉₊ : ℕ) : ℝ))) := by gcongr
    refine le_trans (le_of_eq ?_) h7
    field_simp; norm_num
  · exact log_large₂ hε0 hC0 hδ₂0 hl0 hn' ((div_le_iff₀ (by positivity)).mp n6) hd2l
  · calc ε * d * δ₂ ^ 2 * n / 4 ≤ 1 / 10 * (C * l) * 1 * n / 4 := by gcongr
      _ ≤ n * (C * l) := by
          have : 0 ≤ n * (C * l) := by positivity
          linarith
  · refine le_of_eq ?_; ring
  · have h7 : δ₃ * l ≤ η₀ / 144 * l := by gcongr
    linarith
  · have h7 : δ₂ * n * (24 * (B₀ * l / n)) = δ₂ * (24 * B₀) * l := by field_simp
    rw [h7]; gcongr

end MathlibExt.GraphTheory.HamiltonCyclePacking
