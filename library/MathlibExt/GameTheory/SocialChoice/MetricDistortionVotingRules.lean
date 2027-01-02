/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import MathlibExt.GameTheory.SocialChoice.WeightedUncoveredSet
import Mathlib.Tactic.Linarith

/-!
# Copeland winners, weak majorities and distortion at most three

For a finite electorate of `n` voters, candidate `a` weakly defeats `b` when at least `n / 2`
voters rank `a` above `b`, that is, `n ≤ 2 * (supporters σ a b).card` with
`MathlibExt.GameTheory.SocialChoice.CondorcetCycle.supporters`. The uncovered set under weak
defeat is the weighted uncovered set
`MathlibExt.GameTheory.SocialChoice.MetricDistortion.weightedUncoveredSet` at `λ = 1 / 2`.

* For a finite set of candidates, `mem_weightedUncoveredSet_half_of_mem_winners_copelandScore`
  shows that every Copeland winner lies in that uncovered set.
* For every pseudometric consistent with the profile,
  `socialCost_le_three_mul_of_le_two_mul_card_supporters` shows that a candidate that weakly
  defeats another has at most three times its social cost.
* For a finite nonempty set of candidates, `distortion_le_three_of_le_two_mul_card_supporters`
  shows that a rule that always chooses a candidate weakly defeating every other candidate has
  metric distortion at most `3`.
* With two candidates, `le_two_mul_card_supporters_of_mem_winners_copelandScore_fin_two` shows
  that every Copeland winner weakly defeats the other candidate, and
  `distortion_le_three_of_mem_winners_copelandScore_fin_two` that every rule choosing Copeland
  winners has metric distortion at most `3`.
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortionVotingRules

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters MajorityPrefers)
open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice (copelandScore winners mem_supporters not_majority_both)
open scoped ENNReal

variable {V C : Type*}

-- Half of the electorate, written with real numbers or with natural numbers.
private theorem half_mul_le_iff (n k : ℕ) : (1 / 2 : ℝ) * n ≤ k ↔ n ≤ 2 * k := by
  constructor
  · intro h
    have h' : (n : ℝ) ≤ 2 * k := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (n : ℝ) ≤ 2 * k := by exact_mod_cast h
    linarith

-- Without a weak majority for `a` over `b ≠ a`, a strict majority ranks `b` above `a`.
private theorem majorityPrefers_of_not_le [Fintype V] (σ : Profile C V) {a b : C} (h : a ≠ b)
    (hn : ¬ Fintype.card V ≤ 2 * (supporters σ a b).card) : MajorityPrefers σ b a := by
  have hsum := card_supporters_add_card_supporters σ h
  change Fintype.card V < 2 * (supporters σ b a).card
  omega

theorem mem_weightedUncoveredSet_half_of_mem_winners_copelandScore [Fintype C] [DecidableEq C]
    [Fintype V] {σ : Profile C V} {w : C} (hw : w ∈ winners (copelandScore σ)) :
    w ∈ weightedUncoveredSet σ (1 / 2) := by
  classical
  intro z hzw
  by_contra hcon
  simp only [not_or, not_exists, not_and, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    half_mul_le_iff] at hcon
  obtain ⟨hwz, hy⟩ := hcon
  have hzbw : MajorityPrefers σ z w := majorityPrefers_of_not_le σ hzw.symm hwz
  -- `z` beats `w` and every candidate that `w` beats.
  have hW : insert w (Finset.univ.filter fun b => MajorityPrefers σ w b) ⊆
      Finset.univ.filter fun b => MajorityPrefers σ z b := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases hb with rfl | hb
    · exact hzbw
    · have hbw : b ≠ w := by
        rintro rfl
        exact not_majority_both σ b b hb hb
      have hbz : b ≠ z := by
        rintro rfl
        exact not_majority_both σ b w hzbw hb
      exact majorityPrefers_of_not_le σ hbz (hy b hbw hbz (Nat.le_of_lt hb))
  -- Every candidate that beats `z` beats `w`, and `z` beats `w`.
  have hL : insert z (Finset.univ.filter fun b => MajorityPrefers σ b z) ⊆
      Finset.univ.filter fun b => MajorityPrefers σ b w := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases hb with rfl | hb
    · exact hzbw
    · have hbz : b ≠ z := by
        rintro rfl
        exact not_majority_both σ b b hb hb
      have hwb : w ≠ b := by
        rintro rfl
        exact not_majority_both σ w z hb hzbw
      refine majorityPrefers_of_not_le σ hwb fun hwb' => ?_
      exact hy b hwb.symm hbz hwb' (Nat.le_of_lt hb)
  have hwn : w ∉ Finset.univ.filter fun b => MajorityPrefers σ w b := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => not_majority_both σ w w h h
  have hzn : z ∉ Finset.univ.filter fun b => MajorityPrefers σ b z := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => not_majority_both σ z z h h
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_le_card hL
  rw [Finset.card_insert_of_notMem hwn] at h1
  rw [Finset.card_insert_of_notMem hzn] at h2
  have hmax : copelandScore σ z ≤ copelandScore σ w := by
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw z
  unfold copelandScore at hmax
  omega

theorem socialCost_le_three_mul_of_le_two_mul_card_supporters [Fintype V] {σ : Profile C V}
    {d : PseudoMetric (V ⊕ C) ℝ} (hc : IsConsistent σ d) {w o : C}
    (h : Fintype.card V ≤ 2 * (supporters σ w o).card) :
    socialCost d w ≤ 3 * socialCost d o := by
  classical
  set S := supporters σ w o with hSdef
  have hmem : ∀ v, v ∈ S ↔ (σ v).lt w o := fun v => by rw [hSdef, mem_supporters]
  -- Each voter of `S` bounds `d(o, w)` by twice her distance to `o`.
  have hD : ∀ v ∈ S, d (.inr o) (.inr w) ≤ 2 * d (.inl v) (.inr o) := by
    intro v hv
    have hvw := dist_le_dist_of_lt hc ((hmem v).1 hv)
    have htri := d.triangle (.inr o) (.inl v) (.inr w)
    rw [d.symm (.inr o) (.inl v)] at htri
    linarith
  -- Voters of `S` are as close to `w` as to `o`; the others pay at most `d(o, w)` more.
  have hpoint : ∀ v ∈ (Finset.univ : Finset V),
      d (.inl v) (.inr w) ≤ d (.inl v) (.inr o) + if v ∈ Sᶜ then d (.inr o) (.inr w) else 0 := by
    intro v _
    by_cases hv : v ∈ S
    · have hv' : v ∉ Sᶜ := by simpa using hv
      simp only [hv', ↓reduceIte, add_zero]
      exact dist_le_dist_of_lt hc ((hmem v).1 hv)
    · have hv' : v ∈ Sᶜ := by simpa using hv
      simp only [hv', ↓reduceIte]
      exact d.triangle (.inl v) (.inr o) (.inr w)
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have hcard : Sᶜ.card ≤ S.card := by
    rw [Finset.card_compl]
    omega
  have hDnn : 0 ≤ d (.inr o) (.inr w) := d.nonneg _ _
  have hS2 : (S.card : ℝ) * d (.inr o) (.inr w) ≤ ∑ v ∈ S, 2 * d (.inl v) (.inr o) := by
    have h' := Finset.card_nsmul_le_sum S (fun v => 2 * d (.inl v) (.inr o)) _ hD
    rwa [nsmul_eq_mul] at h'
  rw [← Finset.mul_sum] at hS2
  have hsub : ∑ v ∈ S, d (.inl v) (.inr o) ≤ ∑ v, d (.inl v) (.inr o) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => d.nonneg _ _
  have hcardR : (Sᶜ.card : ℝ) * d (.inr o) (.inr w) ≤ (S.card : ℝ) * d (.inr o) (.inr w) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hDnn
  change ∑ v, d (.inl v) (.inr w) ≤ 3 * ∑ v, d (.inl v) (.inr o)
  linarith

-- A cost ratio is at most `3` when the numerator is at most three times the denominator.
private theorem costRatio_ofReal_le_three {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 3 * y) :
    costRatio (ENNReal.ofReal x) (ENNReal.ofReal y) ≤ 3 := by
  rw [costRatio]
  split_ifs with h0
  · norm_num
  · rcases eq_or_lt_of_le hy with hy0 | hy0
    · exfalso
      rw [← hy0] at h
      exact h0 ⟨ENNReal.ofReal_eq_zero.2 (by linarith), by rw [← hy0, ENNReal.ofReal_zero]⟩
    · refine ENNReal.div_le_of_le_mul ?_
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal h

theorem distortion_le_three_of_le_two_mul_card_supporters [Fintype V] [Finite C] [Nonempty C]
    (f : Profile C V → C)
    (hf : ∀ σ z, z ≠ f σ → Fintype.card V ≤ 2 * (supporters σ (f σ) z).card) :
    distortion f ≤ 3 := by
  unfold distortion
  refine iSup_le fun σ => iSup_le fun d => iSup_le fun hc => ?_
  obtain ⟨o, ho⟩ := Finite.exists_min (socialCost d)
  have hinf : (⨅ c, ENNReal.ofReal (socialCost d c)) = ENNReal.ofReal (socialCost d o) :=
    le_antisymm (iInf_le _ o) (le_iInf fun c => ENNReal.ofReal_le_ofReal (ho c))
  rw [hinf]
  have hnn : 0 ≤ socialCost d o := by
    unfold socialCost
    exact Finset.sum_nonneg fun v _ => d.nonneg _ _
  refine costRatio_ofReal_le_three hnn ?_
  by_cases h : o = f σ
  · rw [h] at hnn ⊢
    linarith
  · exact socialCost_le_three_mul_of_le_two_mul_card_supporters hc (hf σ o h)

theorem le_two_mul_card_supporters_of_mem_winners_copelandScore_fin_two [Fintype V]
    {σ : Profile (Fin 2) V} {w : Fin 2} (hw : w ∈ winners (copelandScore σ)) {z : Fin 2}
    (hz : z ≠ w) : Fintype.card V ≤ 2 * (supporters σ w z).card := by
  have hU := mem_weightedUncoveredSet_half_of_mem_winners_copelandScore hw z hz
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half_mul_le_iff] at hU
  rcases hU with h | ⟨y, hyw, hyz, -, -⟩
  · exact h
  · exact absurd (by omega : y = w ∨ y = z) (by simp [hyw, hyz])

theorem distortion_le_three_of_mem_winners_copelandScore_fin_two [Fintype V]
    (f : Profile (Fin 2) V → Fin 2) (hf : ∀ σ, f σ ∈ winners (copelandScore σ)) :
    distortion f ≤ 3 :=
  distortion_le_three_of_le_two_mul_card_supporters f fun σ _ hz =>
    le_two_mul_card_supporters_of_mem_winners_copelandScore_fin_two (hf σ) hz

end MathlibExt.GameTheory.SocialChoice.MetricDistortionVotingRules
