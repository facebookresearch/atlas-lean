/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.SuffixParams

import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidPieces
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import Mathlib.Tactic

/-!
# The random suffix host
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset Filter MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n A M : ℕ} {D l η θ ξ ρ u K K' δ ε : ℝ}

/-- A host that supplies the suffix simultaneously for every surrounding graph of bounded degree. -/
def Ready (J : Finset (Sym2 (Fin n))) (A M : ℕ) (Δ : ℝ) : Prop :=
  ∀ G : Finset (Sym2 (Fin n)), G ⊆ completeBoard n → J ⊆ G →
    (∀ v, (#{p | s(v, p) ∈ G} : ℝ) ≤ Δ) → ∀ X : Finset (Fin n),
    (#X : ℝ) ≤ n / 100 → (#X : ℝ) * Δ ≤ A * (n : ℝ) → Apart G X →
    ∀ a : ℕ, A ≤ a → a ≤ M → ∃ F ⊆ J, ∃ k, Finishes G F X A a k ∧ k ≤ 40 * a

private theorem topUp_numbers (hn : (10 ^ 10 : ℝ) ≤ n) (hl : 1 ≤ l) (hD : D ≤ n)
    (hL : 10 ^ 22 * l ≤ D) (hM : 10 ^ 22 * (M : ℝ) ≤ D) :
    ∃ κ : ℕ, 400 * (n : ℝ) ≤ D / n / 2 * (κ : ℝ) ^ 2 ∧
      TopUpSize n κ M (D / n / 2) (4 * (D / n)) (48 * l) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : 0 < D := by linarith
  let κ := ⌈(n : ℝ) / 10 ^ 8⌉₊
  have h1 : (n : ℝ) / 10 ^ 8 ≤ κ := Nat.le_ceil _
  have h2 : (κ : ℝ) ≤ (n : ℝ) / 10 ^ 8 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : D * n / (2 * 10 ^ 16) ≤ D / n / 2 * (κ : ℝ) ^ 2 := by
    calc D * n / (2 * 10 ^ 16) = D / n / 2 * ((n : ℝ) / 10 ^ 8) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have h4 : D / 10 ^ 8 ≤ D / n * κ := by
    calc D / 10 ^ 8 = D / n * ((n : ℝ) / 10 ^ 8) := by field_simp
      _ ≤ _ := by gcongr
  have h5 : D / n * κ ≤ D / 10 ^ 8 + 1 := by
    calc D / n * κ ≤ D / n * ((n : ℝ) / 10 ^ 8 + 1) := by gcongr
      _ = D / 10 ^ 8 + D / n := by field_simp
      _ ≤ _ := by linarith [(div_le_one hn0).mpr hD]
  have h6 : D / n * ((n : ℝ) - 1) = D - D / n := by field_simp
  have h7 := (div_le_one hn0).mpr hD
  have h8 := mul_le_mul_of_nonneg_right (by linarith : 10 ^ 22 ≤ D) hn0.le
  have h9 := mul_le_mul_of_nonneg_right hM hn0.le
  refine ⟨κ, by linarith, by positivity, by positivity, by positivity, ?_, by linarith,
    by linarith, by linarith, by linarith⟩
  exact Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith)

/-- A small list of inequalities that suffice for the probability estimate. -/
structure SuffixSize (n A M : ℕ) (D l η θ ξ ρ u K K' δ ε : ℝ) : Prop where
  params : SuffixParams η θ ξ ρ u K K' δ ε
  hn : 100 ≤ n
  nbig : (10 ^ 10 : ℝ) ≤ n
  log : Real.log n = l
  l1 : 1 ≤ l
  Dn : D ≤ n
  DΔ : 3 * D ≤ l ^ 402
  DL : 10 ^ 22 * l ≤ D
  DM : 10 ^ 22 * (M : ℝ) ≤ D
  Mn : M ≤ n
  A0 : 1000 ≤ A
  Du : 2 * l + 5 ≤ u * D / 1000
  stock : ∀ a : ℕ, A ≤ a → a ≤ M → K' * lateRate a ≤ D ∧
    pr (completeBoard n) (K' * lateRate a / n) (fun P => ¬ Stock P (K' * lateRate a) δ ε) ≤
      1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ)))
  scales : ∀ a : ℕ, A ≤ a → a ≤ M →
    LateScale n a ⌈2 * D⌉₊ D (lateRate a) (l ^ 402) θ ξ ρ u K K' δ ε

/-- Under `SuffixSize`, a board subset of density `D / n` fails readiness for `A`, `M` and degree
bound `l ^ 402` with probability at most
`30 / n³ + exp (-n) + (n + 1) (1 / n³ + 1 / n⁴ + exp (-n))`. -/
theorem SuffixSize.prob (h : SuffixSize n A M D l η θ ξ ρ u K K' δ ε) :
    pr (completeBoard n) (D / n) (fun J => ¬ Ready J A M (l ^ 402)) ≤
      30 / (n : ℝ) ^ 3 + Real.exp (-(n : ℝ)) +
        (n + 1) * (1 / (n : ℝ) ^ 3 + (1 / (n : ℝ) ^ 4 + Real.exp (-(n : ℝ)))) := by
  classical
  have hn := h.hn
  have hl := h.l1
  have hD := h.DL
  have hd : 0 < D := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < D / n := by positivity
  have hp1 := (div_le_one hn0).mpr h.Dn
  have he := div_mul_cancel₀ D hn0.ne'
  have p := h.params
  have hu : 0 < u := by linarith [p.ξ0, p.ξu]
  have hρ : ρ ≤ u := by
    have := mul_le_mul_of_nonneg_left p.K1 p.ρ0.le
    linarith [p.cost, p.ξu, p.ρ0]
  have hhit := pr_not_hitHost (n := n) (by omega) hd h.Dn hu p.uθ p.K1 p.ρ0 hρ
    (by linarith [p.cost, p.ξu, p.ξ0])
    (by linarith [p.inv, p.ξu, p.ξ0,
        show 2 / K = 2 * (1 / K) by ring]) (by rw [h.log]; exact h.Du)
  have hdeg := pr_degree_general hn hp.le hp1 (.inl rfl) (by rw [h.log, he]; linarith)
  rw [he, h.log] at hdeg
  obtain ⟨κ, hk, ht⟩ := topUp_numbers h.nbig hl h.Dn hD h.DM
  have hc := pr_not_corrector_le (n := n) (by omega) ht.q0 (by linarith) ht.k4 hk
    (by rw [h.log]; linarith) (β := 4 * (D / n)) (by linarith) (τ := 48 * l) (by rw [h.log])
  rw [show 2 * (D / n / 2) = D / n by ring] at hc
  let I := Icc A M
  have hk' : 0 < K' := by linarith [p.K'1]
  have hstocks := pr_no_stocks (n := n) I (fun a => K' * lateRate a) hp hp1 (by omega)
    (fun a ha => by
      obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
      have har : 0 < a := by have := h.A0; omega
      rw [he]; exact ⟨by unfold lateRate; positivity, (h.stock a ha1 ha2).1⟩)
    (fun a ha => (h.stock a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2).2)
  have hi : (#I : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show #I ≤ n + 1 by unfold I; rw [Nat.card_Icc]; have := h.Mn; omega)
  refine le_trans (pr_mono hp.le hp1 ?_) ((pr_or_le_add hp.le hp1
    (pr_or_le_add hp.le hp1 (pr_or_le_add hp.le hp1 hdeg hc) hhit) hstocks).trans ?_)
  · intro J hj hno
    by_contra hbad
    rw [not_or, not_not, not_or, not_not, not_or, not_not] at hbad
    obtain ⟨⟨⟨hdeg', hcorr⟩, hhit'⟩, hP⟩ := hbad
    push Not at hdeg'
    have hmax : ∀ v, #{p | s(v, p) ∈ J} ≤ ⌈2 * D⌉₊ := by
      intro v
      have hsq : √(D * l) ≤ D / 100 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        linarith [mul_le_mul_of_nonneg_left hD hd.le, mul_pos hd (by linarith : 0 < l)]
      exact Nat.cast_le (α := ℝ) |>.mp (le_trans (by linarith [(abs_lt.mp (hdeg' v)).2])
        (Nat.le_ceil _))
    apply hno
    intro G hg hJ hΔ X hx hx' hap
    have hdn : (⌈2 * D⌉₊ : ℝ) ≤ l ^ 402 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * D by positivity), h.DΔ]
    exact finishes_of_stock (by omega) h.A0 hg hJ hΔ hmax hx
      (le_trans (mul_le_mul_of_nonneg_left hdn (Nat.cast_nonneg _)) hx') hap hhit' hcorr ht
      (fun a ha hm => hP a (mem_Icc.mpr ⟨ha, hm⟩)) h.scales
  · apply add_le_add
    · have h30 : (0 : ℝ) < 1 / (n : ℝ) ^ 3 := by positivity
      rw [← add_div]
      gcongr; norm_num
    · exact mul_le_mul_of_nonneg_right hi (by positivity)

end MathlibExt.GraphTheory.HamiltonCyclePacking
