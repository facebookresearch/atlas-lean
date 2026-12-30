/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extremes
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Isolated

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Edge probabilities for which the complement still has many isolated vertices
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open SimpleGraph MeasureTheory Measure unitInterval ProbabilityTheory Filter Topology

private theorem hasHamPacking_of_counts {n K t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, n ≤ G.degree v + K) (V : Finset (Fin n)) (hV : ∀ u ∈ V, ∀ x, x ≠ u → G.Adj x u)
    (hVc : K + 2 * t + 1 ≤ V.card) (ht : 8 ≤ t) (hKt : 40 * K * n ≤ t ^ 2)
    (hn : 4 * t + 4 * K + 10 ≤ n) : HasHamPacking G (G.minDegree / 2) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hδ : n ≤ G.minDegree + K := by rw [hv₀]; exact hdeg v₀
  have hδn : G.minDegree ≤ n - 1 := by
    rw [hv₀]
    have := G.degree_lt_card_verts v₀
    rw [Fintype.card_fin] at this; omega
  set r := G.minDegree / 2 with hr
  set d := n - 1 - 2 * r with hd
  set h := r - t with hh
  obtain ⟨U, hUV, hUc⟩ := Finset.exists_subset_card_eq (show d + 1 + 2 * t ≤ V.card by omega)
  have key : HasHamPacking G (h + t) := by
    refine hasHamPacking_of_universal (d := d) G U (fun u hu => hV u (hUV hu)) (fun x => ?_) hUc
      (by omega) (by omega) (by omega) ht (by omega) ?_
    · have := G.minDegree_le_degree x
      omega
    · have h1 : d ≤ K := by omega
      have h2 : 2 * h ≤ n := by omega
      calc 80 * d * h = 40 * d * (2 * h) := by ring
        _ ≤ 40 * K * n := by gcongr
        _ ≤ _ := hKt
  have : h + t = r := by omega
  rwa [this] at key

private theorem prob_large_codegree {n : ℕ} (hn : 1 ≤ n) (p : I) (K : ℕ) :
    (binomialRandom (Fin n) p).real {G | ∃ v, ∃ T ⊆ starPairs v, T.card = K ∧
      ∀ e ∈ T, e ∉ G.edgeSet} ≤ n * (Real.exp (4 * (n * (1 - p))) / 4 ^ K) := by
  classical
  have hq : (0 : ℝ) ≤ 1 - p := by have := p.2.2; linarith
  have hset : {G : SimpleGraph (Fin n) | ∃ v, ∃ T ⊆ starPairs v, T.card = K ∧
      ∀ e ∈ T, e ∉ G.edgeSet} = ⋃ v, {G | ∃ T ⊆ starPairs v, T.card = K ∧
      ∀ e ∈ T, e ∉ G.edgeSet} := by
    ext G; simp
  rw [hset]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h1 : ∀ v : Fin n, (binomialRandom (Fin n) p).real {G | ∃ T ⊆ starPairs v, T.card = K ∧
      ∀ e ∈ T, e ∉ G.edgeSet} ≤ Real.exp (4 * (n * (1 - p))) / 4 ^ K := by
    intro v
    refine (prob_missing_ge p (starPairs v) (fun e he => (mem_starPairs.mp he).2) K).trans ?_
    rw [card_starPairs, le_div_iff₀ (by positivity)]
    have h2 : ((n - 1).choose K : ℝ) ≤ (n : ℝ) ^ K / K.factorial := by
      refine (Nat.choose_le_pow_div K (n - 1)).trans ?_
      gcongr
      exact Nat.sub_le _ _
    calc ((n - 1).choose K : ℝ) * (1 - p) ^ K * 4 ^ K
        ≤ (n : ℝ) ^ K / K.factorial * (1 - p) ^ K * 4 ^ K := by gcongr
      _ = (4 * (n * (1 - p))) ^ K / K.factorial := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _
  refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
  simp

open Classical in
private theorem prob_few_universal {n : ℕ} (hn : 1 ≤ n) (p : I) (hp : 0 < (p : ℝ)) :
    (binomialRandom (Fin n) p).real {G | ((Finset.univ.filter fun v =>
      ∀ e ∈ starPairs v, e ∈ G.edgeSet).card : ℝ) ≤ n * (p : ℝ) ^ (n - 1) / 2} ≤
      4 / (n * (p : ℝ) ^ (n - 1)) + 4 * ((1 - p) / p) := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  let E (v : Fin n) : Set (SimpleGraph (Fin n)) := {G | ∀ e ∈ starPairs v, e ∈ G.edgeSet}
  have hdiag (v : Fin n) : ∀ e ∈ starPairs v, ¬ e.IsDiag := fun e he => (mem_starPairs.mp he).2
  have h1 (v : Fin n) : (binomialRandom (Fin n) p).real (E v) = (p : ℝ) ^ (n - 1) := by
    have := prob_cylinder p (starPairs v) ∅ (hdiag v) (by simp) (by simp)
    simpa [E, card_starPairs] using this
  have h2 (u v : Fin n) (huv : u ≠ v) :
      (binomialRandom (Fin n) p).real (E u ∩ E v) = (p : ℝ) ^ (2 * n - 3) := by
    have := prob_cylinder p (starPairs u ∪ starPairs v) ∅
      (fun e he => (Finset.mem_union.mp he).elim (hdiag u e) (hdiag v e)) (by simp) (by simp)
    rw [card_starPairs_union huv] at this
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.card_empty, pow_zero, mul_one] at this
    rw [← this]
    congr 1
    ext G
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun h e he => he.elim (h.1 e) (h.2 e), fun h => ⟨fun e he => h e (.inl he),
      fun e he => h e (.inr he)⟩⟩
  have hsm := second_moment_half (binomialRandom (Fin n) p) E
  set a := (p : ℝ) ^ (n - 1) with ha
  have ha0 : 0 < a := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ∑ i, (binomialRandom (Fin n) p).real (E i) = n * a := by simp [h1]
  rw [hm] at hsm
  have hset : {G : SimpleGraph (Fin n) | ((Finset.univ.filter fun v =>
      ∀ e ∈ starPairs v, e ∈ G.edgeSet).card : ℝ) ≤ n * a / 2} =
      {G : SimpleGraph (Fin n) | ((Finset.univ.filter fun i => G ∈ E i).card : ℝ) ≤
        n * a / 2} := by
    ext G
    simp only [E, Set.mem_ofPred_eq]
  rw [hset]
  set P := (binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) |
    ((Finset.univ.filter fun i => G ∈ E i).card : ℝ) ≤ n * a / 2} with hP
  have hsm' : P * (n * a) ^ 2 ≤ 4 * (∑ i, ∑ j, (binomialRandom (Fin n) p).real (E i ∩ E j) -
      (n * a) ^ 2) := by convert hsm
  have hb : ∑ i, ∑ j, (binomialRandom (Fin n) p).real (E i ∩ E j) ≤
      n * a + n ^ 2 * (a ^ 2 / p) := by
    have hterm (i j : Fin n) : (binomialRandom (Fin n) p).real (E i ∩ E j) ≤
        (if i = j then a else 0) + a ^ 2 / p := by
      split_ifs with hij
      · subst hij
        rw [Set.inter_self, h1]
        have : 0 ≤ a ^ 2 / p := by positivity
        linarith
      · rw [h2 i j hij, zero_add, le_div_iff₀ hp, ha, ← pow_mul, ← pow_succ]
        have : 2 ≤ n := by
          rcases Nat.lt_or_ge n 2 with h' | h'
          · exact absurd (Fin.ext (by omega)) hij
          · exact h'
        exact (congrArg ((p : ℝ) ^ ·) (by omega)).le
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then a else 0) + a ^ 2 / p) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by
          simp [Finset.sum_add_distrib]
          ring
  have hna : 0 < (n * a : ℝ) ^ 2 := by positivity
  have hmain : P * (n * a) ^ 2 ≤ (4 / (n * a) + 4 * ((1 - p) / p)) * (n * a) ^ 2 := by
    have : (4 / (n * a) + 4 * ((1 - p) / p)) * (n * a) ^ 2 =
        4 * (n * a + n ^ 2 * (a ^ 2 / p) - (n * a) ^ 2) := by
      field_simp
      ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_right hmain hna

open Classical in
private theorem hasHamPacking_of_good {n K t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h1 : ¬ ∃ v, ∃ T ⊆ starPairs v, T.card = K ∧ ∀ e ∈ T, e ∉ G.edgeSet)
    (h2 : K + 2 * t + 1 ≤ (Finset.univ.filter fun v => ∀ e ∈ starPairs v, e ∈ G.edgeSet).card)
    (ht : 8 ≤ t) (hKt : 40 * K * n ≤ t ^ 2) (hn : 4 * t + 4 * K + 10 ≤ n) :
    HasHamPacking G (G.minDegree / 2) := by
  refine hasHamPacking_of_counts (K := K) (t := t) G (fun v => ?_) _ ?_ h2 ht hKt hn
  · by_contra hlt
    push Not at hlt
    let S : Finset (Sym2 (Fin n)) := (starPairs v).filter fun e => e ∉ G.edgeSet
    have h3 : (starPairs v).card = G.degree v + S.card := by
      have h4 := Finset.card_filter_add_card_filter_not (s := starPairs v)
        (fun e => e ∈ G.edgeSet)
      rw [← h4]
      congr 1
      rw [← G.card_incidenceFinset_eq_degree]
      congr 1
      ext e
      simp only [Finset.mem_filter, mem_starPairs, mem_incidenceFinset,
        incidenceSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h5, -⟩, h6⟩; exact ⟨h6, h5⟩
      · rintro ⟨h5, h6⟩; exact ⟨⟨h6, G.not_isDiag_of_mem_edgeSet h5⟩, h5⟩
    rw [card_starPairs] at h3
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show K ≤ S.card by omega)
    exact h1 ⟨v, T, hT.trans (Finset.filter_subset _ _), hTc,
      fun e he => (Finset.mem_filter.mp (hT he)).2⟩
  · intro u hu x hxu
    have h3 := (Finset.mem_filter.mp hu).2 s(u, x) (mem_starPairs.mpr ⟨by simp, by
      simpa using hxu.symm⟩)
    have h4 : G.Adj u x := by simpa using h3
    exact h4.symm

/- Polynomial comparisons used for `packProb_high`. -/
private theorem high_numerics₁ (ε : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
    40 * (10 * Real.log n + 1) ≤ (n : ℝ) ^ (1 / 500 : ℝ) ∧
    Real.log n * (n : ℝ) ^ (1 / 2 : ℝ) ≤ n ∧ 1000000 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
    100 / ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
    8 ≤ (n : ℝ) ^ (502 / 1000 : ℝ) ∧
    10 * Real.log n + 1 + 2 * ((n : ℝ) ^ (502 / 1000 : ℝ) + 1) + 1 ≤
      (n : ℝ) ^ (505 / 1000 : ℝ) / 2 ∧
    4 * ((n : ℝ) ^ (502 / 1000 : ℝ) + 1) + 4 * (10 * Real.log n + 1) + 10 ≤ n := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlogr (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 < c) :
      ∀ᶠ n : ℕ in atTop, Real.log n ≤ c * (n : ℝ) ^ s := by
    have := (isLittleO_log_rpow_atTop hs).bound hc
    filter_upwards [hcast.eventually this, eventually_ge_atTop 1] with n h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_of_eq (by rw [abs_of_nonneg (by positivity)])))
  have hpow (s : ℝ) (hs : 0 < s) (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ s :=
    ((tendsto_rpow_atTop hs).comp hcast).eventually_ge_atTop c
  filter_upwards [hlogr (1 / 500) (by norm_num) (1 / 1000) (by norm_num),
    hlogr (1 / 2) (by norm_num) 1 (by norm_num),
    hpow (1 / 500) (by norm_num) 1000, hpow (1 / 1000) (by norm_num) 1000,
    hpow (1 / 2) (by norm_num) 1000000, hpow (1 / 2) (by norm_num) (100 / ε),
    eventually_ge_atTop 1] with n e1 e2 e3 e4 e5 e6 hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
    rw [← Real.rpow_add hn0]; norm_num
  have g1 : (n : ℝ) ^ (502 / 1000 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 500 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have g2 : (n : ℝ) ^ (505 / 1000 : ℝ) =
      (n : ℝ) ^ (502 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 500 : ℝ)) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  have g3 : 1000000 * 1000 ≤ (n : ℝ) ^ (502 / 1000 : ℝ) := by rw [g1]; gcongr
  have g4 : 1000000 * (n : ℝ) ^ (502 / 1000 : ℝ) ≤ (n : ℝ) ^ (505 / 1000 : ℝ) := by
    rw [g2, mul_comm]
    have : (1000000 : ℝ) = 1000 * 1000 := by norm_num
    rw [this]; gcongr
  have g5 : Real.log n ≤ (n : ℝ) ^ (502 / 1000 : ℝ) := by
    calc Real.log n ≤ 1 / 1000 * (n : ℝ) ^ (1 / 500 : ℝ) := e1
      _ ≤ 1 * (n : ℝ) ^ (1 / 500 : ℝ) := by gcongr; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 500 : ℝ) := by gcongr; linarith
      _ = _ := g1.symm
  have g6 : 1000 * (n : ℝ) ^ (502 / 1000 : ℝ) ≤ n := by
    have : (n : ℝ) = (n : ℝ) ^ (502 / 1000 : ℝ) * (n : ℝ) ^ (498 / 1000 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    nth_rewrite 2 [this]
    rw [mul_comm]
    gcongr
    calc (1000 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := e4
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
  refine ⟨hn1, by linarith, ?_, e5, e6, by linarith, by linarith, by linarith⟩
  calc Real.log n * (n : ℝ) ^ (1 / 2 : ℝ)
      ≤ 1 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    _ = n := by rw [one_mul, hsqrt]

/- The lower bound for the expected number of universal vertices. -/
private theorem universal_mean_lower {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h : (n : ℝ) * ((1 - p) / p) ≤ (495 / 1000) * Real.log n) :
    (n : ℝ) ^ (505 / 1000 : ℝ) ≤ n * p ^ (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 : Real.exp (-(n * ((1 - p) / p))) ≤ p ^ (n - 1) := by
    have h6 : Real.exp (-((1 - p) / p)) ≤ p := by
      have h7 : p⁻¹ ≤ Real.exp ((1 - p) / p) := by
        have : p⁻¹ = (1 - p) / p + 1 := by field_simp; ring
        rw [this]
        exact Real.add_one_le_exp _
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ hp0 h7
    calc Real.exp (-(n * ((1 - p) / p))) = Real.exp (-((1 - p) / p)) ^ n := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ p ^ n := by gcongr
      _ ≤ p ^ (n - 1) := pow_le_pow_of_le_one hp0.le hp1 (by omega)
  calc (n : ℝ) ^ (505 / 1000 : ℝ) = n * Real.exp (-((495 / 1000) * Real.log n)) := by
        rw [Real.rpow_def_of_pos hn0]
        nth_rewrite 2 [← Real.exp_log hn0]
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ n * Real.exp (-(n * ((1 - p) / p))) := by gcongr
    _ ≤ _ := by gcongr

/- All numerical facts used for `packProb_high`. -/
private theorem high_numerics₂ (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
    ∀ p : ℝ, p ≤ 1 → 1 - p ≤ (49 / 100) * Real.log n / n → ∃ K t : ℕ, 0 < p ∧
      4 * ((1 - p) / p) ≤ ε / 4 ∧ 4 / (n * p ^ (n - 1)) ≤ ε / 4 ∧
      n * (Real.exp (4 * (n * (1 - p))) / 4 ^ K) ≤ ε / 2 ∧
      ((K + 2 * t + 1 : ℕ) : ℝ) ≤ n * p ^ (n - 1) / 2 ∧ 8 ≤ t ∧ 40 * K * n ≤ t ^ 2 ∧
      4 * t + 4 * K + 10 ≤ n := by
  filter_upwards [high_numerics₁ ε] with n ⟨hn1, e1, e2, e3, e4, e5, e6, e7⟩
  refine ⟨hn1, fun p hp1 hp => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg n
  have hLexp : Real.exp L = n := Real.exp_log hn0
  have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
    rw [← Real.rpow_add hn0]; norm_num
  have hsq0 : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hLn : L / n ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ hn0 hsq0, one_mul]; exact e2
  have hq : 1 - p ≤ (49 / 100) * (L / n) := by rw [← mul_div_assoc]; exact hp
  have hq1 : 1 - p ≤ 1 / 1000000 := by
    have : 1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 1000000 := by gcongr
    linarith
  have hp0 : 0 < p := by linarith
  have hqε : 4 * ((1 - p) / p) ≤ ε / 4 := by
    have h1 : (1 - p) / p ≤ 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hp0]
      have : (0 : ℝ) < 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have h2 : 1 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ ε / 100 := by
      rw [div_le_div_iff₀ hsq0 (by norm_num)]
      rw [div_le_iff₀ hε] at e4
      linarith
    linarith
  have hnq : (n : ℝ) * ((1 - p) / p) ≤ (495 / 1000) * L := by
    have h1 : (1 - p) / p ≤ (495 / 1000) * (L / n) := by
      rw [div_le_iff₀ hp0]
      have : 0 ≤ L / n := by positivity
      nlinarith
    calc (n : ℝ) * ((1 - p) / p) ≤ n * ((495 / 1000) * (L / n)) := by gcongr
      _ = _ := by field_simp
  have hpown := universal_mean_lower hn1 hp0 hp1 hnq
  refine ⟨⌈10 * L⌉₊, ⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊, hp0, hqε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h4 : 100 / ε ≤ n * p ^ (n - 1) := by
      refine e4.trans (le_trans ?_ hpown)
      exact Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
    have h5 : 0 < n * p ^ (n - 1) := by positivity
    rw [div_le_iff₀ hε] at h4
    rw [div_le_div_iff₀ h5 (by norm_num)]
    linarith
  · have hK1 : 10 * L ≤ ⌈10 * L⌉₊ := Nat.le_ceil _
    have h2 : Real.exp (4 * (n * (1 - p))) ≤ Real.exp (2 * L) := by
      refine Real.exp_le_exp.mpr ?_
      have : (n : ℝ) * (1 - p) ≤ n * ((49 / 100) * (L / n)) := by gcongr
      have h3 : (n : ℝ) * ((49 / 100) * (L / n)) = (49 / 100) * L := by field_simp
      linarith
    have h3 : Real.exp (4 * L) ≤ (4 : ℝ) ^ ⌈10 * L⌉₊ := by
      have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
      calc Real.exp (4 * L) ≤ Real.exp ⌈10 * L⌉₊ := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 ^ ⌈10 * L⌉₊ := by rw [← Real.exp_nat_mul]; simp
        _ ≤ _ := by gcongr
    have h4 : (n : ℝ) * (Real.exp (4 * (n * (1 - p))) / 4 ^ ⌈10 * L⌉₊) ≤ 1 / n := by
      calc (n : ℝ) * (Real.exp (4 * (n * (1 - p))) / 4 ^ ⌈10 * L⌉₊)
          ≤ n * (Real.exp (2 * L) / Real.exp (4 * L)) := by gcongr
        _ = Real.exp L * (Real.exp (2 * L) / Real.exp (4 * L)) := by rw [hLexp]
        _ = Real.exp (-L) := by rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
        _ = 1 / n := by rw [Real.exp_neg, hLexp, one_div]
    refine h4.trans ?_
    have h5 : (100 / ε : ℝ) ≤ n := by
      calc (100 / ε : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := e4
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
        _ = n := hsqrt
    rw [div_le_iff₀ hε] at h5
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    linarith
  · have hK2 : (⌈10 * L⌉₊ : ℝ) ≤ 10 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have ht2 : (⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) ^ (502 / 1000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    linarith
  · have ht1 : (n : ℝ) ^ (502 / 1000 : ℝ) ≤ ⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊ := Nat.le_ceil _
    exact_mod_cast e5.trans ht1
  · have hK2 : (⌈10 * L⌉₊ : ℝ) ≤ 10 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have ht1 : (n : ℝ) ^ (502 / 1000 : ℝ) ≤ ⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊ := Nat.le_ceil _
    have g1 : (n : ℝ) ^ (502 / 1000 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have h1 : ((40 * ⌈10 * L⌉₊ * n : ℕ) : ℝ) ≤ ((⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊ ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h2 : (40 * ⌈10 * L⌉₊ : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) := by linarith
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) := by linarith
      calc (40 * ⌈10 * L⌉₊ * n : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) * n := by gcongr
        _ ≤ ((n : ℝ) ^ (502 / 1000 : ℝ)) ^ 2 := by
            rw [g1, mul_pow, sq ((n : ℝ) ^ (1 / 2 : ℝ)), hsqrt, sq]
            have h8 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
              (show (0 : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) by positivity) h3) hn0.le
            linarith
        _ ≤ _ := by gcongr
    exact_mod_cast h1
  · have hK2 : (⌈10 * L⌉₊ : ℝ) ≤ 10 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have ht2 : (⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) ^ (502 / 1000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : ((4 * ⌈(n : ℝ) ^ (502 / 1000 : ℝ)⌉₊ + 4 * ⌈10 * L⌉₊ + 10 : ℕ) : ℝ) ≤ n := by
      push_cast
      linarith
    exact_mod_cast h1

/-- For each `ε > 0`, eventually `packProb n p ≥ 1 - ε` for every edge probability with `n (1 -
p) ≤ 0.49 log n`. -/
theorem packProb_high (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : I, 1 - (p : ℝ) ≤ (49 / 100) * Real.log n / n →
      1 - ε ≤ packProb n p := by
  classical
  filter_upwards [high_numerics₂ ε hε] with n ⟨hn1, hn⟩ p hp
  obtain ⟨K, t, hp0, h1, h2, h3, h4, h5, h6, h7⟩ := hn p p.2.2 hp
  refine le_packProb_of_compl ({G | ∃ v, ∃ T ⊆ starPairs v, T.card = K ∧
    ∀ e ∈ T, e ∉ G.edgeSet} ∪ {G | ((Finset.univ.filter fun v =>
    ∀ e ∈ starPairs v, e ∈ G.edgeSet).card : ℝ) ≤ n * (p : ℝ) ^ (n - 1) / 2}) ?_ ?_
  · refine (measureReal_union_le _ _).trans ?_
    have h8 := prob_large_codegree hn1 p K
    have h9 := prob_few_universal hn1 p hp0
    have h9' : (binomialRandom (Fin n) p).real {G | ((Finset.univ.filter fun v =>
      ∀ e ∈ starPairs v, e ∈ G.edgeSet).card : ℝ) ≤ n * (p : ℝ) ^ (n - 1) / 2} ≤
      4 / (n * (p : ℝ) ^ (n - 1)) + 4 * ((1 - p) / p) := by convert h9
    linarith
  · intro G hG inst
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hG
    refine hasHamPacking_of_good (K := K) (t := t) G hG.1 ?_ h5 h6 h7
    have h8 : ((K + 2 * t + 1 : ℕ) : ℝ) < ((Finset.univ.filter fun v =>
      ∀ e ∈ starPairs v, e ∈ G.edgeSet).card : ℝ) := lt_of_le_of_lt h4 (by
        have h10 := hG.2
        convert h10)
    have h9 := (Nat.cast_lt.mp h8).le
    convert h9

end MathlibExt.GraphTheory.HamiltonCyclePacking
