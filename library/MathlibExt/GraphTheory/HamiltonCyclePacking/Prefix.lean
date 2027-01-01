/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.SuffixLaw
public import MathlibExt.GraphTheory.HamiltonCyclePacking.KeptGap

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Piece
import MathlibExt.GraphTheory.HamiltonCyclePacking.ReserveStage
import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Tactic

/-!
# Joining a prefix of regular reserves to the sparse suffix
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- For large `n`, the stated disjoint regular pieces and finishing reserve give a finish for the
combined chain under the degree and size bounds. -/
theorem prepend_pieces : ∀ᶠ n : ℕ in Filter.atTop, ∀ (m A k : ℕ) (X : Finset (Fin n))
    (G F : Finset (Sym2 (Fin n))) (P : ℕ → Finset (Sym2 (Fin n))) (d : ℕ → ℝ) (c : ℕ → ℕ),
    G ⊆ completeBoard n → F ⊆ G → (∀ i < m, P i ⊆ G) → (∀ i < m, Disjoint (P i) F) →
    (∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i < m, Piece n (P i) (d i) (c (i + 1))) →
    (∀ i < m, Real.log n ^ 30 ≤ d i ∧ d i ≤ n ∧ (c i : ℝ) ≤ 101 / 100 * d i) →
    Finishes G F X A (c m) (c m + k) → ∃ Y ⊆ F ∪ (range m).biUnion P,
      Finishes G Y X A (c 0) (c 0 + (∑ i ∈ range m, c (i + 1)) + k) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [exists_reserve_cycles, hlog.eventually_ge_atTop (10 ^ 6),
    Filter.eventually_ge_atTop 3] with n hstage hl hn m A k X G F
  change 10 ^ 6 ≤ Real.log n at hl
  induction m with
  | zero =>
    intro P d c _ _ _ _ _ _ _ h
    exact ⟨F, subset_union_left, by simpa using h⟩
  | succ m ih =>
    intro P d c hg hf hp hd hd' hpiece hnum hF
    obtain ⟨Y, hy, hY⟩ := ih (fun i => P (i + 1)) (fun i => d (i + 1))
      (fun i => c (i + 1)) hg hf (fun i hi => hp _ (by omega))
      (fun i hi => hd _ (by omega)) (fun i hi j hj hij => hd' _ (by omega) _ (by omega) (by omega))
      (fun i hi => hpiece (i + 1) (by omega)) (fun i hi => hnum (i + 1) (by omega)) hF
    obtain ⟨Ea, Ec, he, hr, hreg, hdeg⟩ := hpiece 0 (by omega)
    obtain ⟨d1, d2, d3⟩ := hnum 0 (by omega)
    have hbg : 1000 * Real.log n ≤ d 0 := by
      calc 1000 * Real.log n ≤ Real.log n * Real.log n := by gcongr; linarith
        _ = Real.log n ^ 2 := by ring
        _ ≤ Real.log n ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := d1
    have hdis : Disjoint (Ea ∪ Ec) Y := by
      refine disjoint_of_subset_left he (disjoint_of_subset_right hy ?_)
      rw [disjoint_union_right, disjoint_biUnion_right]
      exact ⟨hd _ (by omega), fun i hi => hd' 0 (by omega) _ (by rw [mem_range] at hi; omega)
        (by omega)⟩
    have e : c 0 + (∑ i ∈ range (m + 1), c (i + 1)) + k =
        c 0 + (c 1 + (∑ i ∈ range m, c (i + 1 + 1)) + k) := by
          rw [sum_range_succ', Nat.zero_add]; omega
    rw [e]
    refine ⟨(Ea ∪ Ec) ∪ Y, ?_, hY.cons hn (he.trans (hp 0 (by omega))) hdis hreg ?_⟩
    · intro e hh
      rcases mem_union.mp hh with h | h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), he h⟩)
      · rcases mem_union.mp (hy h) with h | h
        · exact mem_union_left _ h
        obtain ⟨i, hi, h1⟩ := mem_biUnion.mp h
        exact mem_union_right _ (mem_biUnion.mpr ⟨i + 1, mem_range.mpr
          (by rw [mem_range] at hi; omega), h1⟩)
    · intro W hw hw' hwd
      obtain ⟨h1, h2⟩ := disjoint_union_right.mp hw'
      exact hstage (c 0) (d 0) (73 / 100 * (c 0 : ℝ) + 10 * Real.log n) W Ea Ec ∅ d1 d2
        (by linarith) hr (fun _ h => not_isDiag_of_mem_completeBoard (hg (hw h))) hwd h1 h2
        (by simp) (.inl ⟨rfl, le_rfl⟩) (fun v _ => by linarith [hdeg v])

variable {n a A k κ : ℕ} {X : Finset (Fin n)} {G F C : Finset (Sym2 (Fin n))}

/-- Under the separation, corrector, degree and slack hypotheses, a finish with input `a` and
output `k` gives `a + k` Hamilton cycles in `G`. -/
theorem Finishes.saturate {q β τ E δ : ℝ} (h : Finishes G F X A a (a + k)) (hap : Apart G X)
    (hf : F ⊆ G) (hg : G ⊆ completeBoard n) (hc : C ⊆ G) (hd : Disjoint C F)
    (hcor : IsCorrector n C q β τ κ) (hq : 0 < q) (hκ : 4 ≤ κ) (hb : 0 ≤ β) (ht : 0 ≤ τ)
    (hE : 1 / 2 ≤ E) (hδ : 0 < δ) (h0 : ∀ v, 2 * (a + k) ≤ #{u | s(v, u) ∈ G})
    (h1 : ∀ v ∉ X, 2 * ((a + k : ℕ) : ℝ) + 4 * A + 2 * δ + 2 ≤ #{u | s(v, u) ∈ G})
    (h2 : ∀ v, (#{u | s(v, u) ∈ G} : ℝ) + 1 ≤ 2 * ((a + k : ℕ) : ℝ) + 2 * E)
    (e1 : 2 * E ≤ q * ((n : ℝ) - 1) / 4) (e2 : E ≤ 3 / 16 * q * κ)
    (e3 : (E / δ + 1) * (β * κ + τ) + E + τ + 1 ≤ q * ((n : ℝ) - 1) / 4) :
    HasCycles G (a + k) := by
  have he (v) := card_nbr_sdiff hf v
  have ht' (v) : (#{u | s(v, u) ∈ G \ F} : ℝ) + #{u | s(v, u) ∈ F} =
      #{u | s(v, u) ∈ G} := by exact_mod_cast he v
  have hx (v) (hv : v ∉ X) : 2 * (a : ℝ) + 2 * δ + 2 ≤ #{u | s(v, u) ∈ G \ F} := by
    have h3 := h.max v
    rw [Nat.add_sub_cancel_left] at h3
    have h4 := Nat.cast_le (α := ℝ) |>.mpr h3
    have h5 := h1 v hv
    push_cast at h4 h5
    linarith [ht' v]
  have hc' : C ⊆ G \ F := fun e he => mem_sdiff.mpr ⟨hc he, disjoint_left.mp hd he⟩
  have hh0 (v) : 2 * a ≤ #{u | s(v, u) ∈ G \ F} := by
    by_cases hv : v ∈ X
    · have := h.atX v hv; have := he v; have := h0 v; omega
    · exact Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith [hx v hv])
  have hh2 (v) : (#{u | s(v, u) ∈ G \ F} : ℝ) + 1 ≤ 2 * a + 2 * E := by
    have h3 := h.min v
    rw [Nat.add_sub_cancel_left] at h3
    have h4 := Nat.cast_le (α := ℝ) |>.mpr h3
    have h5 := h2 v
    push_cast at h4 h5
    linarith [ht' v]
  obtain ⟨W, hw, hw'⟩ := hcor.exists_regular hc' (sdiff_subset.trans hg)
    (X := X) (fun x hx y hy he => hap.adj x hx y hy (mem_sdiff.mp he).1)
    (fun v => (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_sdiff.mp (mem_filter.mp hx).2).1⟩).trans (hap.one v)) hq hκ hb ht hE hδ
    hh0 hx hh2 e1 e2 e3
  · exact (h.pack W (hw.trans sdiff_subset) (disjoint_of_subset_left hw sdiff_disjoint) hw').mono
      (union_subset (hw.trans sdiff_subset) hf)

end MathlibExt.GraphTheory.HamiltonCyclePacking
