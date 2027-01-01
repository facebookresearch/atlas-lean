/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.DirectedHam
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Merge
public import MathlibExt.GraphTheory.HamiltonCyclePacking.ReserveStage

import Mathlib.Tactic

/-!
# A chain of regular reserves
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- A family of `m` permutations, each a single cycle without fixed points. Its unordered pairs
lie in `F` and are distinct across all indices and starting vertices. -/
def HasCycles {n : ℕ} (F : Finset (Sym2 (Fin n))) (m : ℕ) : Prop :=
  ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < m, IsFullCycle (τ i)) ∧ (∀ i < m, ∀ x, s(x, τ i x) ∈ F) ∧
    ∀ i < m, ∀ j < m, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y

/-- On at least three vertices, `m` pairwise edge-disjoint full cycles use exactly `2m` pairs at
every vertex. -/
theorem card_usedPairs {n : ℕ} (hn : 3 ≤ n) {τ : ℕ → Equiv.Perm (Fin n)} {m : ℕ}
    (h1 : ∀ i < m, IsFullCycle (τ i))
    (h2 : ∀ i < m, ∀ j < m, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y) (v : Fin n) :
    #{u | s(v, u) ∈ usedPairs τ m} = 2 * m := by
  classical
  induction m with
  | zero =>
    have : usedPairs τ 0 = ∅ := by simp [usedPairs]
    simp [this]
  | succ m ih =>
    have h3 := ih (fun i hi => h1 i (by omega)) fun i hi j hj => h2 i (by omega) j (by omega)
    have hinv : τ m ((τ m)⁻¹ v) = v := (τ m).apply_symm_apply v
    have h4 : ({u | s(v, u) ∈ usedPairs τ (m + 1)} : Finset (Fin n)) =
        ({u | s(v, u) ∈ usedPairs τ m} : Finset (Fin n)) ∪ {τ m v, (τ m)⁻¹ v} := by
      ext u
      rw [mem_filter, mem_usedPairs_succ, mem_union, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h | ⟨x, hx⟩⟩
        · exact .inl ⟨mem_univ _, h⟩
        · refine .inr ?_
          rcases Sym2.eq_iff.mp hx with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact .inl h.symm
          · exact .inr (by rw [← h]; exact ((τ m).symm_apply_apply x).symm)
      · rintro (h | rfl | rfl)
        · exact ⟨mem_univ _, .inl h.2⟩
        · exact ⟨mem_univ _, .inr ⟨v, rfl⟩⟩
        · exact ⟨mem_univ _, .inr ⟨(τ m)⁻¹ v, by rw [hinv, Sym2.eq_swap]⟩⟩
    have hne : τ m v ≠ (τ m)⁻¹ v := fun h =>
      (h1 m (by omega)).sq_ne hn ((τ m)⁻¹ v) (by rw [hinv, h])
    have hdis : Disjoint ({u | s(v, u) ∈ usedPairs τ m} : Finset (Fin n)) {τ m v, (τ m)⁻¹ v} := by
      rw [disjoint_left]
      intro u hu hu'
      obtain ⟨j, hj, x, hx⟩ := mem_usedPairs.mp (mem_filter.mp hu).2
      rw [mem_insert, mem_singleton] at hu'
      rcases hu' with rfl | rfl
      · have := (h2 j (by omega) m (by omega) x v hx).1
        omega
      · have := (h2 j (by omega) m (by omega) x ((τ m)⁻¹ v)
          (by rw [hx, hinv, Sym2.eq_swap])).1
        omega
    rw [h4, card_union_of_disjoint hdis, h3, card_pair hne]
    ring

/-- Given disjoint regular parts of degrees `2a` and `2c` on at least three vertices with `a`
cycles in their union, there is a `2c`-regular remainder whose packings with disjoint extra pairs
extend by `a` cycles. -/
theorem HasCycles.exists_rest {n a c : ℕ} (hn : 3 ≤ n) {W P : Finset (Sym2 (Fin n))}
    (hW : ∀ v, #{u | s(v, u) ∈ W} = 2 * a) (hP : ∀ v, #{u | s(v, u) ∈ P} = 2 * c)
    (hWP : Disjoint W P) (hc : HasCycles (W ∪ P) a) :
    ∃ W' ⊆ W ∪ P, (∀ v, #{u | s(v, u) ∈ W'} = 2 * c) ∧ ∀ (F : Finset (Sym2 (Fin n))) (m : ℕ),
      Disjoint (W ∪ P) F → HasCycles (W' ∪ F) m → HasCycles (W ∪ P ∪ F) (a + m) := by
  obtain ⟨τ, h1, h2, h3⟩ := hc
  classical
  have hused : usedPairs τ a ⊆ W ∪ P := by
    intro e he
    obtain ⟨i, hi, x, rfl⟩ := mem_usedPairs.mp he
    exact h2 i hi x
  have hdeg : ∀ v, #{u | s(v, u) ∈ (W ∪ P) \ usedPairs τ a} = 2 * c := by
    intro v
    have e1 : #{u | s(v, u) ∈ (W ∪ P) \ usedPairs τ a} + #{u | s(v, u) ∈ usedPairs τ a} =
        #{u | s(v, u) ∈ W} + #{u | s(v, u) ∈ P} := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · congr 1
        ext u
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact mem_union.mp (hused h)
        · intro h
          by_cases h' : s(v, u) ∈ usedPairs τ a
          · exact .inr h'
          · exact .inl ⟨h, h'⟩
      · rw [disjoint_left]
        intro u hu hu'
        exact disjoint_left.mp hWP (mem_filter.mp hu).2 (mem_filter.mp hu').2
      · rw [disjoint_left]
        intro u hu hu'
        exact (mem_sdiff.mp (mem_filter.mp hu).2).2 (mem_filter.mp hu').2
    rw [card_usedPairs hn h1 h3, hW, hP] at e1
    omega
  refine ⟨_, sdiff_subset, hdeg, fun F m hF h => ?_⟩
  obtain ⟨π, p1, p2, p3⟩ := h
  -- the pairs of the second family are new
  have hnew : ∀ i < a, ∀ j < m, ∀ x y, s(x, τ i x) ≠ s(y, π j y) := by
    intro i hi j hj x y hxy
    rcases mem_union.mp (p2 j hj y) with h' | h'
    · exact (mem_sdiff.mp h').2 (mem_usedPairs.mpr ⟨i, hi, x, hxy⟩)
    · exact disjoint_left.mp hF (h2 i hi x) (hxy ▸ h')
  let ν : ℕ → Equiv.Perm (Fin n) := fun i => if i < a then τ i else π (i - a)
  have ν1 : ∀ i, i < a → ν i = τ i := fun i hi => ite_eq_left hi
  have ν2 : ∀ i, ¬ i < a → ν i = π (i - a) := fun i hi => ite_eq_right hi
  refine ⟨ν, fun i hi => ?_, fun i hi x => ?_, fun i hi j hj x y hxy => ?_⟩
  · by_cases h' : i < a
    · rw [ν1 i h']; exact h1 i h'
    · rw [ν2 i h']; exact p1 _ (by omega)
  · by_cases h' : i < a
    · rw [ν1 i h']; exact mem_union_left _ (h2 i h' x)
    · rw [ν2 i h']
      exact union_subset_union_left sdiff_subset (p2 _ (by omega) x)
  · by_cases h' : i < a <;> by_cases h'' : j < a
    · rw [ν1 i h', ν1 j h''] at hxy; exact h3 i h' j h'' x y hxy
    · rw [ν1 i h', ν2 j h''] at hxy; exact absurd hxy (hnew i h' _ (by omega) x y)
    · rw [ν2 i h', ν1 j h''] at hxy; exact absurd hxy.symm (hnew j h'' _ (by omega) y x)
    · rw [ν2 i h', ν2 j h''] at hxy
      have := p3 _ (by omega) _ (by omega) x y hxy
      exact ⟨by omega, this.2⟩

/- One stage of the chain, for all possible rests. -/
private theorem HasCycles.stage {n a c m : ℕ} (hn : 3 ≤ n) {W P F : Finset (Sym2 (Fin n))}
    (hW : ∀ v, #{u | s(v, u) ∈ W} = 2 * a) (hP : ∀ v, #{u | s(v, u) ∈ P} = 2 * c)
    (hWP : Disjoint W P) (hF : Disjoint (W ∪ P) F) {τ : ℕ → Equiv.Perm (Fin n)}
    (h1 : ∀ i < a, IsFullCycle (τ i)) (h2 : ∀ i < a, ∀ x, s(x, τ i x) ∈ W ∪ P)
    (h3 : ∀ i < a, ∀ j < a, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y)
    (h : ∀ W' : Finset (Sym2 (Fin n)), W' ⊆ W ∪ P → (∀ v, #{u | s(v, u) ∈ W'} = 2 * c) →
      HasCycles (W' ∪ F) m) : HasCycles (W ∪ P ∪ F) (a + m) := by
  obtain ⟨W', w1, w2, w3⟩ := HasCycles.exists_rest hn hW hP hWP ⟨τ, h1, h2, h3⟩
  exact w3 F m hF (h W' w1 w2)

open Classical in
/-- For sufficiently large `n`, the stated regularity, disjointness, size and reserve conditions on
the chain give a packing in its union with the input graph. -/
theorem exists_chain_cycles : ∀ᶠ n : ℕ in Filter.atTop, ∀ (m a : ℕ) (W : Finset (Sym2 (Fin n)))
    (Ea Ec : ℕ → Finset (Sym2 (Fin n))) (d : ℕ → ℝ) (c : ℕ → ℕ) (Z : Finset (Fin n)),
    (∀ i ≤ m, Real.log n ^ 30 ≤ d i ∧ d i ≤ n ∧ IsReserve n (Ea i) (Ec i) (d i)) →
    (∀ i < m, (∀ v, #{u | s(v, u) ∈ Ea i ∪ Ec i} = 2 * c i) ∧
      ∀ v, 9 / 10 * d i ≤ #{p | s(v, p) ∈ Ea i}) →
    (∀ e ∈ W, ¬ e.IsDiag) → (∀ i ≤ m, ∀ e ∈ Ea i ∪ Ec i, ¬ e.IsDiag) →
    (∀ v, #{u | s(v, u) ∈ W} = 2 * a) → (∀ i ≤ m, Disjoint W (Ea i ∪ Ec i)) →
    (∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (Ea i ∪ Ec i) (Ea j ∪ Ec j)) → #Z ≤ 1 →
    (0 < m → (a : ℝ) ≤ 101 / 100 * d 0) → (∀ i, i + 1 < m → (c i : ℝ) ≤ 101 / 100 * d (i + 1)) →
    (∀ v ∉ Z, 9 / 10 * d m - 1 ≤ #{p | s(v, p) ∈ Ea m}) →
    (0 < m → (c (m - 1) : ℝ) ≤ 6 / 10 * d m) → (m = 0 → (a : ℝ) ≤ 6 / 10 * d 0) →
    HasCycles (W ∪ (range (m + 1)).biUnion fun i => Ea i ∪ Ec i) (a + ∑ i ∈ range m, c i) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [exists_reserve_cycles, hlog.eventually_ge_atTop (10 ^ 6),
    Filter.eventually_ge_atTop 3] with n hstage hl hn m
  have hbig : ∀ d : ℝ, Real.log n ^ 30 ≤ d → 1000 * Real.log n ≤ d := by
    intro d hd
    have h1 : 1 ≤ Real.log n := by linarith
    calc 1000 * Real.log n ≤ Real.log n * Real.log n := by gcongr; linarith
      _ = Real.log n ^ 2 := by ring
      _ ≤ Real.log n ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
      _ ≤ d := hd
  induction m with
  | zero =>
    intro a W Ea Ec d c Z h1 _ h3 h4 h5 h6 _ h8 _ _ h11 _ h13
    obtain ⟨r1, r2, r3⟩ := h1 0 le_rfl
    have hb := hbig _ r1
    have hW := h6 0 le_rfl
    rw [disjoint_union_right] at hW
    obtain ⟨τ, t1, t2, t3⟩ := hstage a (d 0) a W (Ea 0) (Ec 0) Z r1 r2 (by linarith [h13 rfl]) r3
      h3 h5 hW.1 hW.2 h8 (.inr le_rfl) (fun v hv => by linarith [h11 v hv, h13 rfl])
    exact ⟨τ, by simpa using t1, by simpa using t2, by simpa using t3⟩
  | succ m ih =>
    intro a W Ea Ec d c Z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _
    obtain ⟨r1, r2, r3⟩ := h1 0 (by omega)
    have hb := hbig _ r1
    have hW := h6 0 (by omega)
    have hW' := hW
    rw [disjoint_union_right] at hW'
    have ha := h9 (by omega)
    obtain ⟨τ, t1, t2, t3⟩ := hstage a (d 0) (73 / 100 * (a : ℝ) + 10 * Real.log n) W (Ea 0) (Ec 0)
      ∅ r1 r2 (by linarith) r3 h3 h5 hW'.1 hW'.2 (by simp) (.inl ⟨rfl, le_rfl⟩)
      (fun v _ => by linarith [(h2 0 (by omega)).2 v])
    have hsplit : (range (m + 1 + 1)).biUnion (fun i => Ea i ∪ Ec i) =
        (Ea 0 ∪ Ec 0) ∪ (range (m + 1)).biUnion fun i => Ea (i + 1) ∪ Ec (i + 1) := by
      ext e
      simp only [mem_biUnion, mem_range, mem_union]
      constructor
      · rintro ⟨i, hi, h⟩
        cases i with
        | zero => exact .inl h
        | succ i => exact .inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨0, by omega, h⟩
        · exact ⟨i + 1, by omega, h⟩
    rw [hsplit, ← union_assoc, sum_range_succ', add_comm (∑ i ∈ range m, c (i + 1)), ← add_assoc,
      add_assoc a]
    refine HasCycles.stage hn h5 (h2 0 (by omega)).1 hW ?_ t1 t2 t3 fun W' hW1 hW2 => ?_
    · rw [disjoint_biUnion_right]
      intro i hi
      rw [mem_range] at hi
      rw [disjoint_union_left]
      exact ⟨h6 _ (by omega), h7 0 (by omega) (i + 1) (by omega) (by omega)⟩
    · refine ih (c 0) W' (fun i => Ea (i + 1)) (fun i => Ec (i + 1)) (fun i => d (i + 1))
        (fun i => c (i + 1)) Z (fun i hi => h1 _ (by omega)) (fun i hi => h2 _ (by omega))
        (fun e he => ?_) (fun i hi => h4 _ (by omega)) hW2 (fun i hi => ?_)
        (fun i hi j hj hij => h7 _ (by omega) _ (by omega) (by omega)) h8
        (fun hm => h10 0 (by omega)) (fun i hi => h10 _ (by omega)) h11 (fun hm => ?_)
        fun hm => ?_
      · rcases mem_union.mp (hW1 he) with h | h
        · exact h3 e h
        · exact h4 0 (by omega) e h
      · refine disjoint_of_subset_left hW1 ?_
        rw [disjoint_union_left]
        exact ⟨h6 _ (by omega), h7 0 (by omega) (i + 1) (by omega) (by omega)⟩
      · have h13 := h12 (by omega)
        have e1 : m + 1 - 1 = m - 1 + 1 := by omega
        rw [e1] at h13
        exact h13
      · subst hm
        exact h12 (by omega)

end MathlibExt.GraphTheory.HamiltonCyclePacking
