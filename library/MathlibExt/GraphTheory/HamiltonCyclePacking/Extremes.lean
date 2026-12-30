/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Basic
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Law

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Isolated vertices below the connectivity threshold
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open SimpleGraph MeasureTheory Measure unitInterval ProbabilityTheory Filter Topology

open Classical in
/-- The probability that `G(n, p)` contains `⌊δ / 2⌋` pairwise edge-disjoint Hamiltonian spanning
subgraphs, where `δ` is its minimum degree. -/
noncomputable def packProb (n : ℕ) (p : I) : ℝ :=
  (binomialRandom (Fin n) p).real {G | HasHamPacking G (G.minDegree / 2)}

/-- If `B` has probability at most `ε` and every graph outside `B` admits the required packing,
then `packProb n p ≥ 1 - ε`. -/
theorem le_packProb_of_compl {n : ℕ} {p : I} {ε : ℝ} (B : Set (SimpleGraph (Fin n)))
    (hB : (binomialRandom (Fin n) p).real B ≤ ε)
    (h : ∀ G : SimpleGraph (Fin n), G ∉ B → ∀ [DecidableRel G.Adj],
      HasHamPacking G (G.minDegree / 2)) : 1 - ε ≤ packProb n p := by
  classical
  have h1 : (binomialRandom (Fin n) p).real Bᶜ = 1 - (binomialRandom (Fin n) p).real B :=
    probReal_compl_eq_one_sub .of_discrete
  have h2 : (binomialRandom (Fin n) p).real Bᶜ ≤ packProb n p :=
    measureReal_mono fun G hG => h G hG
  linarith

/-- For every graph order and edge probability the packing probability is at most one. -/
theorem packProb_le_one (n : ℕ) (p : I) : packProb n p ≤ 1 := measureReal_le_one

private theorem no_isolated_bound {n : ℕ} (hn : 1 ≤ n) (p : I) (hp : (p : ℝ) < 1) :
    (binomialRandom (Fin n) p).real {G | ∀ v, ∃ e ∈ starPairs v, e ∈ G.edgeSet} ≤
      1 / (n * (1 - p : ℝ) ^ (n - 1)) + p / (1 - p) := by
  classical
  set q : ℝ := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by have := p.2.1; linarith
  let E (v : Fin n) : Set (SimpleGraph (Fin n)) := {G | ∀ e ∈ starPairs v, e ∉ G.edgeSet}
  have hdiag (v : Fin n) : ∀ e ∈ starPairs v, ¬ e.IsDiag := fun e he => (mem_starPairs.mp he).2
  have h1 (v : Fin n) : (binomialRandom (Fin n) p).real (E v) = q ^ (n - 1) := by
    have := prob_cylinder p ∅ (starPairs v) (by simp) (hdiag v) (by simp)
    simpa [E, card_starPairs] using this
  have h2 (u v : Fin n) (huv : u ≠ v) :
      (binomialRandom (Fin n) p).real (E u ∩ E v) = q ^ (2 * n - 3) := by
    have := prob_cylinder p ∅ (starPairs u ∪ starPairs v) (by simp)
      (fun e he => (Finset.mem_union.mp he).elim (hdiag u e) (hdiag v e)) (by simp)
    rw [card_starPairs_union huv] at this
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      Finset.card_empty, pow_zero, one_mul] at this
    rw [← this]
    congr 1
    ext G
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun h e he => he.elim (h.1 e) (h.2 e), fun h => ⟨fun e he => h e (.inl he),
      fun e he => h e (.inr he)⟩⟩
  have hsm := second_moment (binomialRandom (Fin n) p) E
  have hset : {G : SimpleGraph (Fin n) | ∀ i, G ∉ E i} =
      {G | ∀ v, ∃ e ∈ starPairs v, e ∈ G.edgeSet} := by
    ext G
    simp [E]
  rw [hset] at hsm
  set P := (binomialRandom (Fin n) p).real {G | ∀ v, ∃ e ∈ starPairs v, e ∈ G.edgeSet}
  set a := q ^ (n - 1) with ha
  have ha0 : 0 < a := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ∑ i, (binomialRandom (Fin n) p).real (E i) = n * a := by simp [h1]
  rw [hm] at hsm
  have hb : ∑ i, ∑ j, (binomialRandom (Fin n) p).real (E i ∩ E j) ≤
      n * a + n ^ 2 * (a ^ 2 / q) := by
    have hterm (i j : Fin n) : (binomialRandom (Fin n) p).real (E i ∩ E j) ≤
        (if i = j then a else 0) + a ^ 2 / q := by
      split_ifs with hij
      · subst hij
        rw [Set.inter_self, h1]
        have : 0 ≤ a ^ 2 / q := by positivity
        linarith
      · rw [h2 i j hij, zero_add, le_div_iff₀ hq0, ha, ← pow_mul, ← pow_succ]
        have : 2 ≤ n := by
          rcases Nat.lt_or_ge n 2 with h' | h'
          · exact absurd (Fin.ext (by omega)) hij
          · exact h'
        exact (congrArg (q ^ ·) (by omega)).le
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then a else 0) + a ^ 2 / q) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by
          simp [Finset.sum_add_distrib]
          ring
  have hna : 0 < (n * a : ℝ) ^ 2 := by positivity
  have hmain : P * (n * a) ^ 2 ≤ (1 / (n * a) + p / q) * (n * a) ^ 2 := by
    have hpq : (p : ℝ) / q = 1 / q - 1 := by
      field_simp
      linarith
    have : (1 / (n * a) + p / q) * (n * a) ^ 2 =
        n * a + n ^ 2 * (a ^ 2 / q) - (n * a) ^ 2 := by
      rw [hpq]
      field_simp
      ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_right hmain hna

/-- For each `ε > 0` and all sufficiently large `n`, the packing probability is at least `1 - ε`
whenever `0 ≤ p ≤ 0.9 log n / n`. -/
theorem packProb_low (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : I, (p : ℝ) ≤ (9 / 10) * Real.log n / n → 1 - ε ≤ packProb n p := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 20) (ε / 2) by positivity)),
    hpow.eventually_ge_atTop (2 / ε), eventually_ge_atTop 1] with n h1 h2 h3 p hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hln : Real.log n / n < 1 / 20 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hln2 : Real.log n / n < ε / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ (9 / 10) * (Real.log n / n) := by rw [← mul_div_assoc]; exact hp
  have hq : (19 / 20 : ℝ) ≤ 1 - p := by nlinarith
  refine le_packProb_of_compl {G | ∀ v, ∃ e ∈ starPairs v, e ∈ G.edgeSet} ?_ ?_
  · refine (no_isolated_bound h3 p (by linarith)).trans ?_
    have hnp : (n : ℝ) * (p / (1 - p)) ≤ (19 / 20) * Real.log n := by
      have h4 : (p : ℝ) / (1 - p) ≤ (18 / 19) * (Real.log n / n) := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.log n / n := by positivity
        nlinarith
      calc (n : ℝ) * (p / (1 - p)) ≤ n * ((18 / 19) * (Real.log n / n)) := by gcongr
        _ = (18 / 19) * Real.log n := by field_simp
        _ ≤ _ := by nlinarith
    have hpw : (n : ℝ) ^ (1 / 20 : ℝ) ≤ n * (1 - p : ℝ) ^ (n - 1) := by
      have h5 : Real.exp (-(n * (p / (1 - p)))) ≤ (1 - p : ℝ) ^ (n - 1) := by
        have h6 : Real.exp (-(p / (1 - p) : ℝ)) ≤ 1 - p := by
          have h7 : (1 - p : ℝ)⁻¹ ≤ Real.exp (p / (1 - p)) := by
            have : (1 - p : ℝ)⁻¹ = p / (1 - p) + 1 := by
              field_simp
              ring
            rw [this]
            exact Real.add_one_le_exp _
          rw [Real.exp_neg]
          exact inv_le_of_inv_le₀ (by linarith) h7
        calc Real.exp (-(n * (p / (1 - p)))) = Real.exp (-(p / (1 - p) : ℝ)) ^ n := by
              rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ (1 - p : ℝ) ^ n := by gcongr
          _ ≤ (1 - p : ℝ) ^ (n - 1) :=
              pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      calc (n : ℝ) ^ (1 / 20 : ℝ) = n * Real.exp (-((19 / 20) * Real.log n)) := by
            rw [Real.rpow_def_of_pos hn0]
            nth_rewrite 2 [← Real.exp_log hn0]
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ n * Real.exp (-(n * (p / (1 - p)))) := by gcongr
        _ ≤ _ := by gcongr
    have h8 : 1 / (n * (1 - p : ℝ) ^ (n - 1)) ≤ ε / 2 := by
      have h9 : 2 / ε ≤ n * (1 - p : ℝ) ^ (n - 1) := le_trans h2 hpw
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h9)]
      rw [div_le_iff₀ hε] at h9
      linarith
    have h10 : (p : ℝ) / (1 - p) ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ Real.log n / n := by positivity
      nlinarith
    linarith
  · intro G hG _
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hG
    obtain ⟨v, hv⟩ := hG
    have hdeg : G.degree v = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [mem_neighborFinset] at hu
      exact hv s(v, u) (mem_starPairs.mpr ⟨by simp, by simpa using hu.ne⟩) hu
    have hmin : G.minDegree = 0 := Nat.le_zero.mp (hdeg ▸ G.minDegree_le_degree v)
    rw [hmin]
    exact hasHamPacking_zero G

end MathlibExt.GraphTheory.HamiltonCyclePacking
