/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Stage
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large outbreaks, for one graph size

The first stage and the bound `survivalPot` give a lower bound for the sum, over a set `G` of
matchings, of the probabilities of a large outbreak (`lower_bound_of_numerics`). The main hypotheses
are numerical conditions on the degrees and, for given `K` and `D`, a lower bound for the proportion
of `G` among the matchings that contain the revealed pairs, at all states that satisfy `Stage` with
the bound `D` and `s ≤ K + 1`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] {v : H → V}
  {β ρ z : ℝ} {x₀ x : V → Fin 3} {F : Finset H}

omit [DecidableEq H] in
-- Few of the initially susceptible vertices of degree `k` have been infected.
private theorem suscDeg_le_add (v : H → V) (x₀ x : V → Fin 3) (k : ℕ) :
    suscDeg v k x₀ ≤ suscDeg v k x + #{i | x₀ i = 0 ∧ x i ≠ 0} := by
  unfold suscDeg
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_cases h : x i = 0
  · exact Or.inl ⟨h, hi.2⟩
  · exact Or.inr ⟨hi.1, h⟩

omit [DecidableEq H] in
private theorem suscDeg_le (hR : Reach v x₀ x F) (k : ℕ) : suscDeg v k x ≤ suscDeg v k x₀ := by
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  refine ⟨?_, hi.2⟩
  by_contra h
  exact hR.notSusc i h hi.1

omit [DecidableEq H] in
-- The number of infective free half-edges is small while few half-edges have been used.
private theorem card_infective_le (hR : Reach v x₀ x F) (M : ℕ) :
    #(F.filter fun h => x (v h) = 1) ≤ ∑ i with i ∉ lowSet v x₀ M, freeDeg v univ i +
      M * (Fintype.card H - #F) := by
  classical
  have h1 : F.filter (fun h => x (v h) = 1) ⊆
      (univ.filter fun h => v h ∉ lowSet v x₀ M) ∪
        (univ.filter fun i => x₀ i = 0 ∧ x i ≠ 0 ∧ freeDeg v univ i ≤ M).biUnion
          fun i => univ.filter fun h => v h = i := by
    intro h hh
    have hh' := (mem_filter.1 hh).2
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
    by_cases h2 : v h ∈ lowSet v x₀ M
    · refine Or.inr ⟨v h, ?_, rfl⟩
      rcases (mem_filter.1 h2).2 with h3 | h3
      · rw [hR.recovered _ h3] at hh'; exact absurd hh' (by decide)
      · exact ⟨h3.1, by rw [hh']; decide, h3.2⟩
    · exact Or.inl h2
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · rw [card_eq_sum_card_fiberwise (f := v) (t := univ.filter fun i => i ∉ lowSet v x₀ M)
      (fun h hh => by simpa using (mem_filter.1 hh).2)]
    refine sum_le_sum fun i _ => card_le_card ?_
    intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    exact hh.2
  · refine card_biUnion_le.trans ?_
    calc ∑ i with x₀ i = 0 ∧ x i ≠ 0 ∧ freeDeg v univ i ≤ M, #(univ.filter fun h => v h = i)
        ≤ ∑ i with x₀ i = 0 ∧ x i ≠ 0 ∧ freeDeg v univ i ≤ M, M :=
          sum_le_sum fun i hi => (mem_filter.1 hi).2.2.2
      _ = #{i | x₀ i = 0 ∧ x i ≠ 0 ∧ freeDeg v univ i ≤ M} * M := by rw [sum_const, smul_eq_mul]
      _ ≤ #{i | x₀ i = 0 ∧ x i ≠ 0} * M := by
          refine Nat.mul_le_mul_right M (card_le_card fun i hi => ?_)
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact ⟨hi.1, hi.2.1⟩
      _ ≤ (Fintype.card H - #F) * M := Nat.mul_le_mul_right M hR.card_infected_le
      _ = _ := mul_comm _ _

-- The mean of `growthFactor` is at most `z` while at most `w` half-edges are not free, under a
-- condition on the numbers of susceptible vertices of low degree.
private theorem sum_growthFactor_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (hz1 : z ≤ 1) {M₁ M : ℕ}
    {w : ℝ}
    (hnum : (1 - z) * Fintype.card H + 1 + ((ρ + β) / (β * z) - 1) *
        (∑ i with i ∉ lowSet v x₀ M, (freeDeg v univ i : ℝ) + M * w) ≤
      ∑ k ∈ range (M₁ + 1), (1 - transGen β ρ z (k - 1)) * (k * (suscDeg v k x₀ - w)))
    (hR : Reach v x₀ x F) (hF : (Fintype.card H : ℝ) - #F ≤ w) (b : H) :
    ∑ h' ∈ F.erase b, growthFactor v β ρ z x F h' ≤ z * ((#F : ℝ) - 1) := by
  set Λ := (ρ + β) / (β * z) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, one_le_div (by positivity)]
    nlinarith
  have hφ := transGen_le_one (z := z) hβ hρ hz hz1
  have hφ0 := transGen_pos (z := z) hβ hρ hz
  have hFN : (#F : ℝ) ≤ Fintype.card H := by exact_mod_cast card_le_univ F
  set w' : ℝ := (Fintype.card H : ℝ) - #F with hw'
  have hw'c : ((Fintype.card H - #F : ℕ) : ℝ) = w' := by
    rw [Nat.cast_sub (card_le_univ F)]
  -- the infective half-edges
  set Y : ℝ := ((#(F.filter fun h => x (v h) = 1) : ℕ) : ℝ) with hY
  set D := ∑ i with i ∉ lowSet v x₀ M, (freeDeg v univ i : ℝ) with hD
  have hYle : Y ≤ D + M * w := by
    have h1 : Y ≤ D + M * w' := by
      rw [← hw'c, hY, hD]
      exact_mod_cast card_infective_le hR M
    have h2 : (M : ℝ) * w' ≤ M * w := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)
    linarith
  -- the susceptible half-edges
  set Sg := ∑ h' ∈ F, (if x (v h') = 0 then 1 - transGen β ρ z (freeDeg v univ (v h') - 1) else 0)
    with hSg
  have hSgle : ∑ k ∈ range (M₁ + 1), (1 - transGen β ρ z (k - 1)) * (k * (suscDeg v k x₀ - w)) ≤
      Sg := by
    calc ∑ k ∈ range (M₁ + 1), (1 - transGen β ρ z (k - 1)) * (k * (suscDeg v k x₀ - w))
        ≤ ∑ k ∈ range (M₁ + 1), (1 - transGen β ρ z (k - 1)) *
            #(F.filter fun h' => x (v h') = 0 ∧ freeDeg v univ (v h') = k) := by
          refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by linarith [hφ (k - 1)])
          rw [card_filter_suscDeg hR.susc]
          push_cast
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 := (suscDeg_le_add v x₀ x k).trans (Nat.add_le_add_left hR.card_infected_le _)
          have h2 : (suscDeg v k x₀ : ℝ) ≤ suscDeg v k x + w' := by
            rw [← hw'c]; exact_mod_cast h1
          linarith
      _ = ∑ h' ∈ F, ∑ k ∈ range (M₁ + 1), (if x (v h') = 0 ∧ freeDeg v univ (v h') = k then
            1 - transGen β ρ z (k - 1) else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Sg := by
          refine sum_le_sum fun h' _ => ?_
          by_cases h0 : x (v h') = 0
          · simp only [h0, true_and, ite_true, sum_ite_eq]
            split_ifs
            · exact le_rfl
            · linarith [hφ (freeDeg v univ (v h') - 1)]
          · simp [h0]
  have hterm : ∀ h' ∈ F, growthFactor v β ρ z x F h' = 1 -
      (if x (v h') = 0 then 1 - transGen β ρ z (freeDeg v univ (v h') - 1) else 0) +
        (if x (v h') = 1 then Λ - 1 else 0) := by
    intro h' _
    unfold growthFactor
    by_cases h0 : x (v h') = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (by rw [h0]; decide),
        hR.susc.freeDeg_eq h0]
      ring
    · rw [ite_eq_right h0, ite_eq_right h0]
      split_ifs <;> ring
  have hall : ∑ h' ∈ F, growthFactor v β ρ z x F h' = #F - Sg + (Λ - 1) * Y := by
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← hSg, ← sum_filter, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hY, mul_comm (Λ - 1)]
  have herase : ∑ h' ∈ F.erase b, growthFactor v β ρ z x F h' ≤
      ∑ h' ∈ F, growthFactor v β ρ z x F h' := by
    refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun h' _ _ => ?_
    unfold growthFactor
    split_ifs
    · exact (hφ0 _).le
    · positivity
    · exact zero_le_one
  rw [hall] at herase
  have h1 : (Λ - 1) * Y ≤ (Λ - 1) * (D + M * w) := mul_le_mul_of_nonneg_left hYle (by linarith)
  have h2 : (1 - z) * #F ≤ (1 - z) * Fintype.card H :=
    mul_le_mul_of_nonneg_left hFN (by linarith)
  linarith

/-! ### The potential under the invariants of the first stage -/

omit [DecidableEq H] in
private theorem card_filter_state (v : H → V) (x₀ : V → Fin 3) (c : Fin 3) :
    #(univ.filter fun h => x₀ (v h) = c) = ∑ i with x₀ i = c, freeDeg v univ i := by
  rw [card_eq_sum_card_fiberwise (f := v) (t := univ.filter fun i => x₀ i = c)
    (fun h hh => by simpa using (mem_filter.1 hh).2)]
  refine sum_congr rfl fun i hi => ?_
  unfold freeDeg
  congr 1
  rw [filter_filter]
  refine filter_congr fun h _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [h]; exact (mem_filter.1 hi).2

omit [DecidableEq H] in
private theorem sum_inertWeight_le {D s : ℕ} {σ₀ : Pairing H} (hst : Stage v x₀ D x F σ₀ s) {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (L : Finset V) :
    ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) ≤
      ∑ i with x₀ i = 2, (freeDeg v univ i : ℝ) +
        γ * ∑ i with x₀ i = 0, (freeDeg v univ i : ℝ) +
          ∑ i with x₀ i = 1, (freeDeg v univ i : ℝ) := by
  have h1 : ∀ h ∈ F, inertWeight L γ (v h) (x (v h)) ≤
      (if x₀ (v h) = 2 then 1 else 0) + (if x₀ (v h) = 0 then γ else 0) +
        (if x₀ (v h) = 1 then 1 else 0) := by
    intro h hh
    have h2 : x₀ (v h) = 0 ∨ x₀ (v h) = 1 ∨ x₀ (v h) = 2 := by
      generalize x₀ (v h) = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h3 := inertWeight_le_one (L := L) hγ1 (v h) (x (v h))
    rcases h2 with h2 | h2 | h2
    · have h4 : x (v h) ≠ 2 := by
        intro h5
        have h6 := hst.spent (v h) h5 (by rw [h2]; decide)
        have h7 : 0 < freeDeg v F (v h) := card_pos.2 ⟨h, mem_filter.2 ⟨hh, rfl⟩⟩
        exact h7.ne' h6
      rw [ite_eq_right (by rw [h2]; decide), ite_eq_left h2, ite_eq_right (by rw [h2]; decide),
        inertWeight, ite_eq_right h4]
      split_ifs <;> linarith
    · rw [ite_eq_right (by rw [h2]; decide), ite_eq_right (by rw [h2]; decide), ite_eq_left h2]
      linarith
    · rw [ite_eq_left h2, ite_eq_right (by rw [h2]; decide), ite_eq_right (by rw [h2]; decide)]
      linarith
  have h2 : ∀ h : H, (0 : ℝ) ≤ (if x₀ (v h) = 2 then 1 else 0) + (if x₀ (v h) = 0 then γ else 0) +
        (if x₀ (v h) = 1 then 1 else 0) := by
    intro h
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · split_ifs <;> norm_num
    · split_ifs
      · exact hγ
      · exact le_rfl
    · split_ifs <;> norm_num
  refine (sum_le_sum h1).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ F)
    fun h _ _ => h2 h).trans (le_of_eq ?_))
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter, sum_const,
    sum_const, sum_const, card_filter_state, card_filter_state, card_filter_state]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  ring

omit [DecidableEq H] in
-- A bound for `survivalPot` under the invariants `Stage`.
private theorem survivalPot_le_of_stage {D s : ℕ} {σ₀ : Pairing H} (hst : Stage v x₀ D x F σ₀ s)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) {M : ℕ} {g : ℕ → ℝ} {gB C e X₀ q : ℝ} (hC : 0 ≤ C)
    (hq : ∀ k ≤ M + 1, scale (Fintype.card H) k #F ≤ q)
    (hg : ∀ k ≤ M, suscDeg v k x₀ * q ≤ g k)
    (hgB : (∑ i with x₀ i = 2, (freeDeg v univ i : ℝ) +
        ρ / (ρ + β) * ∑ i with x₀ i = 0, (freeDeg v univ i : ℝ) +
          ∑ i with x₀ i = 1, (freeDeg v univ i : ℝ)) * q ≤ gB) :
    survivalPot v β ρ z x₀ M g gB C e X₀ x F ≤ growthPot v β ρ z x F +
      (e ^ 2)⁻¹ * ((M + 2) * (C * (Fintype.card H + Fintype.card V))) := by
  have hγ0 : 0 ≤ ρ / (ρ + β) := by positivity
  have hγ1 : ρ / (ρ + β) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hscale0 : ∀ k, 0 ≤ scale (Fintype.card H) k #F := fun k =>
    pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) k
  have hdev : ∀ (G : (V → Fin 3) → Finset H → ℝ) (r : ℕ → ℝ) (g₀ : ℝ), G x F * r #F ≤ g₀ →
      devPot G r g₀ C C x F ≤ C * (Fintype.card H + Fintype.card V) := by
    intro G r g₀ h
    have h1 : max (G x F * r #F - g₀) 0 = 0 := max_eq_right (by linarith)
    have h2 : (#F : ℝ) ≤ Fintype.card H := by exact_mod_cast card_le_univ F
    have h3 : ((#{i | x i ≠ 2} : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    rw [devPot, h1, zero_pow two_ne_zero, zero_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC
  have hB : devPot (inertPot v (lowSet v x₀ M) (ρ / (ρ + β))) (scale (Fintype.card H) 1) gB C C
      x F ≤ C * (Fintype.card H + Fintype.card V) := by
    refine hdev _ _ _ (le_trans ?_ hgB)
    have h1 := sum_inertWeight_le hst hγ0 hγ1 (lowSet v x₀ M)
    have h2 : (0 : ℝ) ≤ ∑ h ∈ F, inertWeight (lowSet v x₀ M) (ρ / (ρ + β)) (v h) (x (v h)) :=
      sum_nonneg fun h _ => inertWeight_nonneg hγ0 _ _
    have h3 : inertPot v (lowSet v x₀ M) (ρ / (ρ + β)) x F ≤
        ∑ h ∈ F, inertWeight (lowSet v x₀ M) (ρ / (ρ + β)) (v h) (x (v h)) := by
      unfold inertPot; linarith
    calc _ ≤ (∑ h ∈ F, inertWeight (lowSet v x₀ M) (ρ / (ρ + β)) (v h) (x (v h))) *
          scale (Fintype.card H) 1 #F := mul_le_mul_of_nonneg_right h3 (hscale0 1)
      _ ≤ _ := mul_le_mul h1 (hq 1 (by omega)) (hscale0 1) (h2.trans h1)
  have hS : ∀ k ∈ range (M + 1), devPot (fun x _ => (suscDeg v k x : ℝ))
      (scale (Fintype.card H) k) (g k) C C x F ≤ C * (Fintype.card H + Fintype.card V) := by
    intro k hk
    have hk' : k ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hk)
    refine hdev _ _ _ (le_trans ?_ (hg k hk'))
    have h1 : (suscDeg v k x : ℝ) ≤ suscDeg v k x₀ := by exact_mod_cast suscDeg_le hst.reach k
    exact mul_le_mul h1 (hq k (by omega)) (hscale0 k) (Nat.cast_nonneg _)
  have hlaw : lawPot v β ρ x₀ M g gB C x F ≤ (M + 2) * (C * (Fintype.card H + Fintype.card V)) := by
    unfold lawPot
    refine (add_le_add hB (sum_le_sum hS)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  unfold survivalPot
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hlaw (by positivity))
  split_ifs
  · exact le_rfl
  · exact (growthPot_pos hβ hρ hz x F).le

/-! ### Simple graphs under the invariants of the first stage -/

omit [Fintype V] in
private theorem card_joinedPairs_le {D s : ℕ} {σ₀ : Pairing H} (hst : Stage v x₀ D x F σ₀ s) :
    #(joinedPairs v σ₀ F) ≤ 2 * s * D ^ 2 := by
  have h1 : joinedPairs v σ₀ F ⊆ Fᶜ.biUnion fun g =>
      (F.filter fun h => v h = v g) ×ˢ (F.filter fun h => v h = v (σ₀.1 g)) := by
    intro e he
    obtain ⟨he1, g, hg, hg1, hg2⟩ := mem_filter.1 he
    have he2 := mem_product.1 he1
    exact mem_biUnion.2 ⟨g, mem_compl.2 hg, mem_product.2
      ⟨mem_filter.2 ⟨he2.1, hg1.symm⟩, mem_filter.2 ⟨he2.2, hg2.symm⟩⟩⟩
  have h2 : #Fᶜ = 2 * s := by
    have := hst.used
    rw [card_compl]; omega
  calc #(joinedPairs v σ₀ F) ≤ ∑ g ∈ Fᶜ, #((F.filter fun h => v h = v g) ×ˢ
        (F.filter fun h => v h = v (σ₀.1 g))) := (card_le_card h1).trans card_biUnion_le
    _ ≤ ∑ _g ∈ Fᶜ, D ^ 2 := by
        refine sum_le_sum fun g hg => ?_
        have hg' := mem_compl.1 hg
        rw [card_product, sq]
        exact Nat.mul_le_mul (hst.deg g hg') (hst.deg _ (hst.closed.apply_notMem hg'))
    _ = 2 * s * D ^ 2 := by rw [sum_const, smul_eq_mul, h2]

omit [DecidableEq H] in
private theorem card_samePairs_le (v : H → V) (F : Finset H) :
    #(samePairs v F) ≤ ∑ i, freeDeg v univ i ^ 2 := by
  classical
  have h1 : samePairs v F ⊆ univ.biUnion fun i =>
      (F.filter fun h => v h = i) ×ˢ (F.filter fun h => v h = i) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    have he3 := mem_product.1 he1
    exact mem_biUnion.2 ⟨v e.1, mem_univ _, mem_product.2
      ⟨mem_filter.2 ⟨he3.1, rfl⟩, mem_filter.2 ⟨he3.2, he2.symm⟩⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
  rw [card_product, sq]
  exact Nat.mul_le_mul (freeDeg_mono (subset_univ F) i) (freeDeg_mono (subset_univ F) i)

/-- **A proportion of the matchings bounded below is simple**, under the invariants of the first
stage: let `Stage v x₀ D x F σ₀ s` hold with `s ≤ K`. Let `Δ` bound the numbers of half-edges of the
vertices and `S` the sum of their squares, and let `4 < X ≤ N - 2 K`, where `N` is the number of
half-edges. If `2 (Δ + 2 K D ^ 2) / (X - 1) + 4 Δ S / ((X - 1) (X - 3)) ≤ 1 / 16`, then among the
matchings that agree with `σ₀` outside `F`, a proportion at least
`exp (-4 ((S + 2 K D ^ 2) / (X - 1) + S ^ 2 / ((X - 1) (X - 3))))` lies in `G`, for every set `G`
that contains all simple matchings. -/
theorem exp_mul_card_le_of_stage {D s K : ℕ} {σ₀ : Pairing H} (hst : Stage v x₀ D x F σ₀ s)
    (hs : s ≤ K) {Δ S : ℝ} (hΔ : ∀ i, (freeDeg v univ i : ℝ) ≤ Δ)
    (hS : ∑ i, (freeDeg v univ i : ℝ) ^ 2 ≤ S) {X : ℝ} (hX4 : 4 < X)
    (hX : X + 2 * K ≤ Fintype.card H)
    (hsmall : 2 * (Δ + 2 * K * D ^ 2) / (X - 1) + 4 * (Δ * S) / ((X - 1) * (X - 3)) ≤ 1 / 16)
    (G : Finset (Pairing H)) (hG : ∀ σ, SimplePairing v σ → σ ∈ G) :
    Real.exp (-4 * ((S + 2 * K * D ^ 2) / (X - 1) + S ^ 2 / ((X - 1) * (X - 3)))) *
      #(Pairing.agree σ₀ F) ≤ #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G) := by
  have hF : X ≤ #F := by
    have h1 := hst.used
    have h2 : (#F : ℝ) + 2 * s = Fintype.card H := by exact_mod_cast h1
    have h3 : (s : ℝ) ≤ K := by exact_mod_cast hs
    linarith
  have hF4 : 4 < #F := by exact_mod_cast hX4.trans_le hF
  have hX1 : 0 < X - 1 := by linarith
  have hX3 : 0 < X - 3 := by linarith
  have hF1 : 0 ≤ (#F : ℝ) - 1 := by linarith
  have hF3 : 0 ≤ (#F : ℝ) - 3 := by linarith
  have hS0 : 0 ≤ S := (sum_nonneg fun i _ => sq_nonneg _).trans hS
  have hB : (#(joinedPairs v σ₀ F) : ℝ) ≤ 2 * K * D ^ 2 := by
    have h1 := (card_joinedPairs_le hst).trans
      (Nat.mul_le_mul_right (D ^ 2) (Nat.mul_le_mul_left 2 hs))
    exact_mod_cast h1
  have hS' : (#(samePairs v F) : ℝ) ≤ S := by
    refine le_trans ?_ hS
    exact_mod_cast card_samePairs_le v F
  have hΔ' : ∀ i, (#(F.filter fun h => v h = i) : ℝ) ≤ Δ := fun i =>
    (Nat.cast_le.2 (freeDeg_mono (v := v) (subset_univ F) i)).trans (hΔ i)
  have hB0 : (0 : ℝ) ≤ 2 * K * D ^ 2 := by positivity
  by_cases hV : Nonempty V
  · obtain ⟨i₀⟩ := hV
    have hΔ0 : 0 ≤ Δ := (Nat.cast_nonneg _).trans (hΔ i₀)
    have h1 := exp_mul_card_le_card_simple v hst.closed hst.simple hF4 hΔ' hB hS' (by
      refine le_trans (add_le_add ?_ ?_) hsmall
      · gcongr
      · gcongr) G fun σ _ => hG σ
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)) h1
    refine mul_le_mul_of_nonpos_left (add_le_add ?_ ?_) (by norm_num)
    · gcongr
    · gcongr
  · exfalso
    obtain ⟨h, _⟩ := card_pos.1 (show 0 < #F by omega)
    exact hV ⟨v h⟩

/-! ### The lower bound, under numerical conditions -/

/-- **Large outbreaks, for one graph size.** Let `β > 0`, `ρ ≥ 0` and `0 < z < 1`. Let
`p σ x ∈ [0, 1]` be `1` if at most `m` vertices are susceptible in `x`, and satisfy
`fixedGen v β ρ σ (p σ) x = 0` otherwise. Suppose that some vertex infective in `x₀` has a
half-edge, and that for all `x`, `F`, `σ₀` and `s ≤ K + 1` with `Stage v x₀ D x F σ₀ s`, among the
matchings that agree with `σ₀` outside `F`, a proportion at least `2 κ₀` lies in `G`. Suppose also
the numerical conditions of the statement, on the constants of the first stage, of the law of large
numbers and of the potential under the invariants `Stage`. Then the sum of `p σ x₀` over the
matchings of `G` is at least `κ₀ r ^ (K + 1)` times the number of all matchings. -/
theorem lower_bound_of_numerics (hβ : 0 < β) (hρ : 0 ≤ ρ) (hz : 0 < z) (hz1 : z < 1)
    (G : Finset (Pairing H)) (p : Pairing H → (V → Fin 3) → ℝ) {m : ℝ}
    (hp0 : ∀ σ x, 0 ≤ p σ x) (hp1 : ∀ σ x, p σ x ≤ 1)
    (hpT : ∀ σ x, (#{i | x i = 0} : ℝ) ≤ m → p σ x = 1)
    (hp : ∀ σ x, ¬ (#{i | x i = 0} : ℝ) ≤ m → fixedGen v β ρ σ (p σ) x = 0)
    -- the first stage
    {D K k₀ : ℕ} {κ₀ c r δ : ℝ} (hκ₀ : 0 ≤ κ₀) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hrc : r * (ρ * K + β * (K * D)) ≤ β * c) (hc0 : 0 ≤ c) (hk₀ : 3 ≤ k₀) (hk₀D : k₀ ≤ D)
    (hδK : transGen β ρ z 1 ^ K ≤ δ) (hδD : transGen β ρ z D ≤ δ)
    (hc : c * Fintype.card H + 2 * K * k₀ ≤ k₀ * suscDeg v k₀ x₀)
    (hstart : ∃ i, x₀ i = 1 ∧ 0 < freeDeg v univ i)
    (hG : ∀ x F σ₀ s, Stage v x₀ D x F σ₀ s → s ≤ K + 1 →
      2 * κ₀ * #(Pairing.agree σ₀ F) ≤ #((Pairing.agree σ₀ F).filter fun σ => σ ∈ G))
    -- the law of large numbers
    {M M₁ M₂ : ℕ} {g : ℕ → ℝ} {gB C R e a b q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hN : 4 ≤ a ^ 2 * Fintype.card H) (hRa : (2 / a) ^ (M + 1) ≤ R)
    (hC : ((4 + M) * R) ^ 2 ≤ C) (hg0 : ∀ k, 0 ≤ g k) (hgB0 : 0 ≤ gB) (he : 0 < e)
    (hnum : (1 - z) * Fintype.card H + 1 + ((ρ + β) / (β * z) - 1) *
        (∑ i with i ∉ lowSet v x₀ M₂, (freeDeg v univ i : ℝ) +
          M₂ * ((1 - b ^ 2) * Fintype.card H)) ≤
      ∑ k ∈ range (M₁ + 1), (1 - transGen β ρ z (k - 1)) *
        (k * (suscDeg v k x₀ - (1 - b ^ 2) * Fintype.card H)))
    (hmid : ∀ t : ℝ, a < t → t ^ 2 * Fintype.card H ≤ b ^ 2 * Fintype.card H →
      t * (gB + e) + 1 + ∑ k ∈ range (M + 1), β / (ρ + β) * (k * (t ^ k * (g k + e))) +
        ∑ i with i ∉ lowSet v x₀ M, (freeDeg v univ i : ℝ) < t ^ 2 * Fintype.card H)
    (hend : ∑ k ∈ range (M + 1), a ^ k * (g k + e) + #{i | x₀ i = 0 ∧ M < freeDeg v univ i} ≤ m)
    -- the potential under the invariants `Stage`
    (haK : a ^ 2 * Fintype.card H + 2 * (K + 1) < Fintype.card H)
    (hq : ∀ k ≤ M + 1, scale (Fintype.card H) k (Fintype.card H - 2 * (K + 1)) ≤ q)
    (hg : ∀ k ≤ M, suscDeg v k x₀ * q ≤ g k)
    (hgB : (∑ i with x₀ i = 2, (freeDeg v univ i : ℝ) +
        ρ / (ρ + β) * ∑ i with x₀ i = 0, (freeDeg v univ i : ℝ) +
          ∑ i with x₀ i = 1, (freeDeg v univ i : ℝ)) * q ≤ gB)
    (hκ : δ + (e ^ 2)⁻¹ * ((M + 2) * (C * (Fintype.card H + Fintype.card V))) ≤ κ₀)
    (σ₀ : Pairing H) :
    κ₀ * r ^ (K + 1) * Fintype.card (Pairing H) ≤ ∑ σ ∈ G, p σ x₀ := by
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
  have h1 := stage_lower_bound (v := v) (x₀ := x₀) (D := D) (K := K) (k₀ := k₀) (κ₀ := κ₀)
    (c := c) (r := r) (δ := δ) hβ hρ hz hz1.le G p hp0 hp hκ₀ hr hr1 hrc hk₀ hk₀D hδK hδD
    ?_ ?_ ?_ hstart σ₀
  · rw [Pairing.agree_univ, card_univ, filter_univ_mem] at h1
    exact h1
  · intro x F σ₀ s hst hs hxT
    have h2 := hG x F σ₀ s hst hs
    rw [sum_congr rfl fun σ _ => hpT σ x hxT, sum_const, nsmul_eq_mul, mul_one]
    have h3 : 0 ≤ κ₀ * #(Pairing.agree σ₀ F) := mul_nonneg hκ₀ (Nat.cast_nonneg _)
    linarith
  · intro x F σ₀ s hst hs hgr
    have hused : (#F : ℝ) + 2 * s = Fintype.card H := by exact_mod_cast hst.used
    have hsK : (s : ℝ) ≤ K + 1 := by exact_mod_cast hs
    have h2 := hG x F σ₀ s hst hs
    have h3 := sum_one_sub_le_survivalPot (v := v) (x₀ := x₀) (β := β) (ρ := ρ) (z := z) (M := M)
      (g := g) (gB := gB) (C := C) (e := e) (R := R) (X₀ := b ^ 2 * Fintype.card H) hβ hρ hz p hp0
      hpT hp ha ha1 hN hRa hC hg0 hgB0 he
      (fun x F hR hF b' _ _ => sum_growthFactor_le hβ hρ hz hz1.le hnum hR (by linarith) b')
      hmid hend x F σ₀ hst.closed hst.reach (by linarith)
    have hN0 : 0 < Fintype.card H := by
      rcases Nat.eq_zero_or_pos (Fintype.card H) with h | h
      · rw [h] at hN; norm_num at hN
      · exact h
    have hNK : 2 * (K + 1) < Fintype.card H := by
      have h4 : (0 : ℝ) ≤ a ^ 2 * Fintype.card H := by positivity
      have h5 : (2 * (K + 1) : ℝ) < Fintype.card H := by linarith
      exact_mod_cast h5
    have h4 := survivalPot_le_of_stage (e := e) (X₀ := b ^ 2 * Fintype.card H) hst hβ hρ hz hC0
      (fun k hk => (scale_le_scale hN0 (by omega) (by have := hst.used; omega)).trans (hq k hk))
      hg hgB
    have h5 : survivalPot v β ρ z x₀ M g gB C e (b ^ 2 * Fintype.card H) x F ≤ κ₀ := by
      linarith
    have h6 : (0 : ℝ) ≤ #(Pairing.agree σ₀ F) := Nat.cast_nonneg _
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    have h8 : (#((Pairing.agree σ₀ F).filter fun σ => σ ∈ G) : ℝ) -
        ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ x ≤ ∑ σ ∈ Pairing.agree σ₀ F, (1 - p σ x) := by
      calc (#((Pairing.agree σ₀ F).filter fun σ => σ ∈ G) : ℝ) -
          ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, p σ x =
            ∑ σ ∈ Pairing.agree σ₀ F with σ ∈ G, (1 - p σ x) := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => by
            linarith [hp1 σ x]
    linarith
  · intro x F σ₀ s hst hs
    have hused : (#F : ℝ) + 2 * s = Fintype.card H := by exact_mod_cast hst.used
    have hsK : (s : ℝ) ≤ K := by exact_mod_cast hs
    have h2 := (suscDeg_le_add v x₀ x k₀).trans (Nat.add_le_add_left hst.reach.card_infected_le _)
    have h3 : Fintype.card H - #F = 2 * s := by have := hst.used; omega
    rw [h3] at h2
    have h4 : (suscDeg v k₀ x₀ : ℝ) ≤ suscDeg v k₀ x + 2 * s := by exact_mod_cast h2
    have h5 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
    have h6 : c * ((#F : ℝ) - 1) ≤ c * Fintype.card H :=
      mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg _; linarith) hc0
    have h7 := mul_le_mul_of_nonneg_left h4 h5
    have h8 : (k₀ : ℝ) * s ≤ k₀ * K := mul_le_mul_of_nonneg_left hsK h5
    nlinarith

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
