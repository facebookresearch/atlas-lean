/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Finish

import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogReserve
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Tactic

/-!
# Assembly of the sparse suffix from a single random host
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n a d : ℕ} {D R Δ θ ξ ρ u K K' δ ε : ℝ}
  {G J B : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}

/-- Numerical and cut information for one value of the input degree. -/
structure LateScale (n a d : ℕ) (D R Δ θ ξ ρ u K K' δ ε : ℝ) : Prop where
  stock : StockSize n K' R θ ρ δ ε
  supply : SupplySize n d D R Δ u ξ ρ K
  room : 110 * R ≤ u * D
  make : ∀ (G Ea E : Finset (Sym2 (Fin n))) (X : Finset (Fin n)), LateCuts Ea R θ ρ →
    HitsTests G Ea E (2 * ρ * R * n) ((θ * n) ^ 2 / 10 ^ 5) (ξ * R * n) →
    (∀ v, (#{p | s(v, p) ∈ Ea} : ℝ) ≤ 101 / 100 * R) →
    (∀ v ∉ X, 95 / 100 * R ≤ #{p | s(v, p) ∈ Ea}) → Disjoint Ea E → Ea ∪ E ⊆ G →
    LateReserve G Ea E X a R

/- A stage usable against any regular graph on the remaining pairs of `G`. -/
private theorem LateScale.choose (hs : LateScale n a d D R Δ θ ξ ρ u K K' δ ε)
    (hn : 3 ≤ n) (hg : G ⊆ completeBoard n) (hj : J ⊆ G)
    (hΔ : ∀ v, (#{p | s(v, p) ∈ G} : ℝ) ≤ Δ) (hd : ∀ v, #{p | s(v, p) ∈ J} ≤ d)
    (hhit : HitHost J D θ ρ u) (hP : ∃ P ⊆ J, Stock P (K' * R) δ ε)
    (hX : (#X : ℝ) ≤ n / 100) (hap : Apart G X)
    (hb : ∀ v ∉ X, (#{p | s(v, p) ∈ B} : ℝ) ≤ 100 * R) (hbc : 2 * (#B : ℝ) ≤ 100 * R * n) :
    ∃ P ⊆ J \ B, (∀ v ∉ X, 95 / 100 * R ≤ #{p | s(v, p) ∈ P}) ∧
      (∀ v, (#{p | s(v, p) ∈ P} : ℝ) ≤ 102 / 100 * R) ∧
      ∀ W ⊆ G, Disjoint W P → (∀ v, #{p | s(v, p) ∈ W} = 2 * a) → HasCycles (W ∪ P) a := by
  obtain ⟨P, hp, hstock⟩ := hP
  obtain ⟨Ea, ha, hcuts, hhi, hlo⟩ := hstock.select hs.stock ((hp.trans hj).trans hg) hb hbc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := hs.supply.r0
  have haJ := ha.trans (sdiff_subset.trans hp)
  have hEa : (#Ea : ℝ) ≤ 2 * R * n := by
    linarith [two_card_le_degrees hcuts.nd hhi, mul_pos hr hn0]
  have hc : (#(Ea ∪ B) : ℝ) ≤ u * D * n / 2 := by
    have h1 : (#(Ea ∪ B) : ℝ) ≤ #Ea + (#B : ℝ) := by exact_mod_cast card_union_le Ea B
    linarith [mul_le_mul_of_nonneg_right hs.room hn0.le, mul_pos hr hn0]
  obtain ⟨E, he, he1, he2⟩ := hhit.exists_closing hs.supply hg hΔ hd haJ hEa hc
  have hdis : Disjoint Ea E := disjoint_left.mpr fun _ h1 h2 =>
    (mem_sdiff.mp (he h2)).2 (mem_union_left _ h1)
  have hsub : Ea ∪ E ⊆ J \ B := union_subset (ha.trans (sdiff_subset_sdiff hp Subset.rfl))
    (he.trans (sdiff_subset_sdiff Subset.rfl subset_union_right))
  have hres := hs.make G Ea E X hcuts he2 hhi hlo hdis (hsub.trans (sdiff_subset.trans hj))
  refine ⟨Ea ∪ E, hsub, fun v hv => ?_, fun v => ?_, fun W hw hw' hwd => ?_⟩
  · rw [card_nbr_union hdis, Nat.cast_add]
    exact (hlo v hv).trans (le_add_of_nonneg_right (by positivity))
  · rw [card_nbr_union hdis, Nat.cast_add]
    linarith [hhi v, he1 v]
  · exact hres.cycles hn hX hap hw
      (fun _ he => not_isDiag_of_mem_completeBoard (hg (hw he))) hwd hw'

/-- The degree scale used for an input of degree `2 a`. -/
noncomputable def lateRate (a : ℕ) : ℝ := 185 / 100 * a

/-- The corrector can tolerate an arbitrary earlier part of the suffix. -/
structure TopUpSize (n κ M : ℕ) (q β τ : ℝ) : Prop where
  q0 : 0 < q
  β0 : 0 ≤ β
  τ0 : 0 ≤ τ
  k4 : 4 ≤ κ
  h1 : 110 * (M : ℝ) ≤ q * ((n : ℝ) - 1) / 8
  h2 : n * (110 * (M : ℝ)) ≤ q * (κ : ℝ) ^ 2 / 8
  h3 : 2 * (M : ℝ) ≤ 3 / 16 * (q / 2) * κ
  h4 : 201 * (β * κ + τ) + 2 * (M : ℝ) + τ ≤ (q / 2) * ((n : ℝ) - 1) / 4

/-- Under the host, corrector, stock and scale hypotheses, for each `A ≤ a ≤ M` some subset of `J`
gives a finish with output at most `40a`. -/
theorem finishes_of_stock {A M κ : ℕ} {q β τ : ℝ}
    (hn : 3 ≤ n) (ha : 1000 ≤ A) (hg : G ⊆ completeBoard n) (hj : J ⊆ G)
    (hΔ : ∀ v, (#{p | s(v, p) ∈ G} : ℝ) ≤ Δ) (hd : ∀ v, #{p | s(v, p) ∈ J} ≤ d)
    (hX : (#X : ℝ) ≤ n / 100) (hx : (#X : ℝ) * d ≤ A * (n : ℝ)) (hap : Apart G X)
    (hhit : HitHost J D θ ρ u) (hc : IsCorrector n J q β τ κ) (ht : TopUpSize n κ M q β τ)
    (hP : ∀ a : ℕ, A ≤ a → a ≤ M → ∃ P ⊆ J, Stock P (K' * lateRate a) δ ε)
    (hs : ∀ a : ℕ, A ≤ a → a ≤ M → LateScale n a d D (lateRate a) Δ θ ξ ρ u K K' δ ε) :
    ∀ a : ℕ, A ≤ a → a ≤ M → ∃ F ⊆ J, ∃ k, Finishes G F X A a k ∧ k ≤ 40 * a := by
  classical
  have hnd : ∀ e ∈ J, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_completeBoard (hg (hj he))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : (1000 : ℝ) ≤ A := by exact_mod_cast ha
  refine exists_finishing_suffix hn ha hj ?_ ?_
  · intro a ha' hm ha2
    have haR : (A : ℝ) ≤ a := by exact_mod_cast ha'
    have haR' : (a : ℝ) ≤ 2 * A := by exact_mod_cast ha2
    let B := pairsTouching J X
    have hb : ∀ v ∉ X, (#{p | s(v, p) ∈ B} : ℝ) ≤ 100 * lateRate a := by
      intro v hv
      have h1 : #{p | s(v, p) ∈ B} ≤ #{x ∈ X | s(x, v) ∈ G} := by
        apply card_le_card
        intro p hp
        obtain ⟨he, x, h1, h2⟩ := mem_pairsTouching.mp (mem_filter.mp hp).2
        rcases Sym2.mem_iff.mp h2 with rfl | rfl
        · exact absurd h1 hv
        · exact mem_filter.mpr ⟨h1, by rw [Sym2.eq_swap]; exact hj he⟩
      have h2 := Nat.cast_le (α := ℝ) |>.mpr (h1.trans (hap.one v))
      unfold lateRate; push_cast at h2; linarith
    have hbc : 2 * (#B : ℝ) ≤ 100 * lateRate a * n := by
      have h1 : (#B : ℝ) ≤ (#X : ℝ) * d := by exact_mod_cast card_pairsTouching_le hd X
      unfold lateRate
      linarith [mul_le_mul_of_nonneg_right haR hn0.le, mul_pos (by linarith : 0 < (A : ℝ)) hn0]
    obtain ⟨P, hp, -, hi, hstage⟩ := (hs a ha' hm).choose hn hg hj hΔ hd hhit (hP a ha' hm)
      hX hap hb hbc
    refine ⟨P, hp.trans sdiff_subset, by omega, by simp, fun v => ?_, fun v hv => ?_, hstage⟩
    · have h1 := hi v
      unfold lateRate at h1
      rw [Nat.sub_self, mul_zero, zero_add]
      exact Nat.cast_le (α := ℝ) |>.mp (by push_cast; linarith)
    · rw [Nat.sub_self, mul_zero, card_eq_zero, filter_eq_empty_iff]
      intro p _ hp'
      obtain ⟨h1, h2⟩ := mem_sdiff.mp (hp hp')
      exact h2 (mem_pairsTouching.mpr ⟨h1, v, hv, Sym2.mem_mk_left _ _⟩)
  · intro a c ha' hm hca F hf hfm
    have haR : (A : ℝ) ≤ a := by exact_mod_cast (show A ≤ a by omega)
    have ham : (a : ℝ) ≤ M := by exact_mod_cast hm
    have hca1 : 100 * (c : ℝ) ≤ 97 * a := by exact_mod_cast (show 100 * c ≤ 97 * a by omega)
    have hca2 : 97 * (a : ℝ) ≤ 100 * c + 100 := by exact_mod_cast
      (show 97 * a ≤ 100 * c + 100 by omega)
    have hfd : ∀ v, (#{p | s(v, p) ∈ F} : ℝ) ≤ 100 * c := fun v => by exact_mod_cast hfm v
    have hbc : 2 * (#F : ℝ) ≤ 100 * lateRate a * n := by
      refine (two_card_le_degrees (fun _ h => hnd _ (hf h)) hfd).trans ?_
      rw [mul_comm (n : ℝ)]
      apply mul_le_mul_of_nonneg_right _ hn0.le
      unfold lateRate; linarith
    have hx0 : (#(∅ : Finset (Fin n)) : ℝ) ≤ n / 100 := by
      simp only [card_empty, Nat.cast_zero]; positivity
    have hap0 : Apart G ∅ := by constructor <;> simp
    obtain ⟨P, hp, -, hhi, hstage⟩ := (hs a (by omega) hm).choose hn hg hj hΔ hd hhit
      (hP a (by omega) hm) hx0 hap0 (B := F) (fun v _ => by unfold lateRate; linarith [hfd v]) hbc
    have hpj := hp.trans sdiff_subset
    have hpf : Disjoint P F := disjoint_left.mpr fun e he => (mem_sdiff.mp (hp he)).2
    have hloss : ∀ v, (#{p | s(v, p) ∈ P ∪ F} : ℝ) ≤ 110 * M := by
      intro v
      rw [card_nbr_union hpf, Nat.cast_add]
      have h1 := hhi v
      unfold lateRate at h1
      linarith [hfd v]
    have hc' := hc.after_loss ht.q0.le hloss
      (fun _ he => hnd _ (union_subset hpj hf he)) ht.h1 ht.h2
    obtain ⟨Y, hy, hyd⟩ := hc'.top_up (hj.trans hg) hpj (half_pos ht.q0) ht.k4 ht.β0 ht.τ0
      (by omega) (by unfold lateRate; linarith : 1000 ≤ lateRate a)
      hhi (c := c) (by unfold lateRate; linarith)
      (by unfold lateRate; linarith) (by unfold lateRate; linarith [ht.h3])
      (by unfold lateRate; linarith [ht.h4])
    refine ⟨P ∪ Y, union_subset hpj (hy.trans sdiff_subset), disjoint_union_left.mpr
      ⟨hpf, disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (hy he)).2 (mem_union_right _ he')⟩,
      hyd, fun W hw hdis hw' => ?_⟩
    exact (hstage W hw (disjoint_of_subset_right subset_union_left hdis) hw').mono
      (union_subset_union Subset.rfl subset_union_left)

end MathlibExt.GraphTheory.HamiltonCyclePacking
