/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.TestCount

import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogReserve
import Mathlib.Tactic

/-!
# A supply of closing pairs resilient to previous losses
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset Filter MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {G J Ea B : Finset (Sym2 (Fin n))} {D R θ ρ K ξ u : ℝ}

/- Logarithmic cost of counting the tests and rotation graphs. -/
private theorem test_cost {I N : ℝ} {t : ℕ} (hK : 1 ≤ K)
    (hI : I ≤ Real.exp (ξ * N / 100))
    (ht : (t : ℝ) * K ≤ ξ * N / 100) {M : ℝ} (hm : M / K ≤ ξ * N / 100)
    (hz : ξ * N / 1000 ≥ n) (hn : 1 ≤ n) :
    I * (K ^ t * Real.exp (M / K) * (2 * Real.exp (-(ξ * N / 8)))) ≤ Real.exp (-(n : ℝ)) := by
  have hk : 0 < K := by linarith
  have hk1 : K ^ t ≤ Real.exp (ξ * N / 100) := by
    calc K ^ t ≤ Real.exp K ^ t := by gcongr; linarith [Real.add_one_le_exp K]
      _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr ht
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc _ ≤ Real.exp (ξ * N / 100) * (Real.exp (ξ * N / 100) * Real.exp (ξ * N / 100) *
        (Real.exp 1 * Real.exp (-(ξ * N / 8)))) := by gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith

/-- A large host has a hitting property even for tests using its own pairs. -/
def HitHost (J : Finset (Sym2 (Fin n))) (D θ ρ u : ℝ) : Prop :=
  HitsTests (completeBoard n) J J (2 * ρ * D * n) ((θ * n) ^ 2 / 10 ^ 5) (u * D * n)

open Classical in
private theorem RotationTest.help_subset (w : RotationTest n) (Q : Finset (Sym2 (Fin n))) :
    w.help Q ⊆ completeBoard n := filter_subset _ _

/-- For `1 ≤ n`, `0 < D ≤ n` and the stated test-size, density and counting bounds, a random board
subset at rate `D / n` fails `HitHost` with probability at most `exp (-n)`. -/
theorem pr_not_hitHost (hn : 1 ≤ n) (hd : 0 < D) (hdn : D ≤ n) (hu : 0 < u)
    (huθ : 4 * u ≤ θ ^ 2 / 10 ^ 5) (hK : 1 ≤ K) (hρ : 0 < ρ) (hρu : ρ ≤ u)
    (hsize : 2 * ρ * K ≤ u / 100) (hs : 1 / K ≤ u / 100)
    (hcnt : 2 * Real.log n + 5 ≤ u * D / 1000) :
    pr (completeBoard n) (D / n) (fun J => ¬ HitHost J D θ ρ u) ≤ Real.exp (-(n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h0 : 0 < D / n := by positivity
  have h1 := (div_le_one hn0).mpr hdn
  have hboard := card_completeBoard_le n
  obtain ⟨I, hi, hi'⟩ := exists_rotation_tests (G := completeBoard n) hn1
    (by simpa only [sq] using hboard) (fun x => Nat.cast_le.mpr ((card_filter_le _ _).trans
      (by simp)))
  let t := ⌊2 * ρ * D * n⌋₊
  have ht : (t : ℝ) ≤ 2 * ρ * D * n := Nat.floor_le (by positivity)
  have avail : ∀ w ∈ I, ∀ Q ⊆ completeBoard n, #Q ≤ t → (θ * n) ^ 2 / 10 ^ 5 ≤ #(w.help Q) →
      2 * (u * (D * n)) ≤ D / n * (#(w.help Q ∩ completeBoard n) - (#Q : ℝ)) := by
    intro w _ Q _ hq hb
    rw [inter_eq_left.mpr (w.help_subset Q)]
    have hq' : (#Q : ℝ) ≤ 2 * u * n * n := by
      exact (Nat.cast_le.mpr hq).trans (ht.trans (by gcongr))
    have hb' := mul_le_mul_of_nonneg_right huθ (sq_nonneg (n : ℝ))
    calc 2 * (u * (D * n)) = D / n * (2 * u * n * n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hlog := Real.log_nonneg hn1
  have hln := mul_le_mul_of_nonneg_right hcnt hn0.le
  have hz : u * (D * n) / 1000 ≥ n := by linarith [mul_nonneg hlog hn0.le]
  refine le_trans (pr_mono h0.le h1 ?_) ((pr_not_self_hits_le h0.le h1 (by positivity) hK I hi
    avail).trans (test_cost hK (hi'.trans (Real.exp_le_exp.mpr ?_))
      ?_ ?_ hz hn))
  · intro J _ hno h
    apply hno
    intro w hw Q hq hqt hb
    rw [mul_assoc u]
    exact h w hw Q hq (Nat.cast_le.mpr (Nat.le_floor hqt)) hb
  · linarith [mul_pos hu (mul_pos hd hn0)]
  · have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ K by linarith)
    linarith [mul_le_mul_of_nonneg_right hsize (mul_pos hd hn0).le]
  · calc D / n * #(completeBoard n) / K ≤ D / n * (n : ℝ) ^ 2 / K := by gcongr
      _ = 1 / K * (D * n) := by field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hs (mul_pos hd hn0).le]

/- Removing a small number of pairs from a hitting host leaves enough for any one thinning. -/
private theorem HitHost.after_loss (h : HitHost J D θ ρ u) (hG : G ⊆ completeBoard n) (ha : Ea ⊆ J)
    (hρ : 0 < ρ) (hr0 : 0 ≤ R) (hr : R ≤ D) (hb : (#B : ℝ) ≤ u * D * n / 2) :
    HitsTests G Ea (J \ B) (⌊2 * ρ * R * n⌋₊ : ℕ) ((θ * n) ^ 2 / 10 ^ 5) (u * D * n / 2) := by
  intro w hw Q hq hqt hc
  have hw' : w.On (completeBoard n) := ⟨fun x => hG (hw.1 x), hw.2.1.trans hG, hw.2.2⟩
  have ht : (#Q : ℝ) ≤ 2 * ρ * D * n := by
    exact hqt.trans ((Nat.floor_le (by positivity : 0 ≤ 2 * ρ * R * n)).trans (by gcongr))
  have h1 := h w hw' Q (hq.trans ha) ht hc
  have h2 : w.help Q ∩ J ⊆ (w.help Q ∩ (J \ B)) ∪ B := by
    intro e he
    by_cases h : e ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp he).1,
        mem_sdiff.mpr ⟨(mem_inter.mp he).2, h⟩⟩)
  have h3 : (#(w.help Q ∩ J) : ℝ) ≤ #(w.help Q ∩ (J \ B)) + (#B : ℝ) := by
    exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
  linarith

/-- Hypotheses for thinning a host of degree scale `D` down to a closing pool at scale `R`. The
whole graph has maximum degree at most `Δ`. -/
structure SupplySize (n d : ℕ) (D R Δ u ξ ρ K : ℝ) : Prop where
  n0 : 1 ≤ n
  r0 : 0 < R
  rD : R ≤ D
  dm : (d : ℝ) ≤ 3 * D
  Δ1 : 1 ≤ Δ
  ξ0 : 0 < ξ
  ξu : 4000 * ξ ≤ u
  p0 : 0 < ρ
  K1 : 1 ≤ K
  cost : 2 * ρ * K ≤ ξ / 100
  inv : 2 / K ≤ ξ / 100
  entropy : 2 * Real.log Δ + 5 ≤ ξ * R / 1000
  loc : 16 * ((d : ℝ) * 2 + 1) * Real.exp (-(R / 16000)) ≤ 1

/-- Under the supply, degree and containment bounds, the host outside `B` contains a closing set of
maximum degree at most `R / 100` meeting the tests at threshold `ξ R n`. -/
theorem HitHost.exists_closing {d : ℕ} {Δ : ℝ} (h : HitHost J D θ ρ u)
    (hs : SupplySize n d D R Δ u ξ ρ K) (hG : G ⊆ completeBoard n)
    (hg : ∀ v, (#{p | s(v, p) ∈ G} : ℝ) ≤ Δ)
    (hd : ∀ v, #{p | s(v, p) ∈ J} ≤ d) (ha : Ea ⊆ J) (ha' : (#Ea : ℝ) ≤ 2 * R * n)
    (hb : (#B : ℝ) ≤ u * D * n / 2) :
    ∃ E ⊆ J \ B, (∀ v, (#{p | s(v, p) ∈ E} : ℝ) ≤ R / 100) ∧
      HitsTests G Ea E (2 * ρ * R * n) ((θ * n) ^ 2 / 10 ^ 5) (ξ * R * n) := by
  classical
  have hne := hs.n0
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hne
  have hn0 : (0 : ℝ) < n := by linarith
  have hR := hs.r0
  have hD := hR.trans_le hs.rD
  have hx := hs.ξ0
  have hρ := hs.p0
  have hK := hs.K1
  have hK0 : 0 < K := by linarith
  have hnd : ∀ e ∈ G, ¬ e.IsDiag := fun e he => not_isDiag_of_mem_completeBoard (hG he)
  have hdg := two_card_le_degrees (E := G) hnd hg
  obtain ⟨I, hi, hi'⟩ := exists_rotation_tests hs.Δ1
    (by linarith [Nat.cast_nonneg (α := ℝ) #G] : (#G : ℝ) ≤ Δ * n) hg
  let p := R / (1000 * D)
  have hp : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := by unfold p; rw [div_le_one (by positivity)]; linarith [hs.rD]
  have hc := hs.entropy
  have hlog := Real.log_nonneg hs.Δ1
  have hln := mul_le_mul_of_nonneg_right hc hn0.le
  have hz : ξ * (R * n) / 1000 ≥ n := by linarith [mul_nonneg hlog hn0.le]
  have hhit := h.after_loss hG ha hρ hR.le hs.rD hb
  have hprob : pr (J \ B) p (fun E => ¬ HitsTests G Ea E (⌊2 * ρ * R * n⌋₊ : ℕ)
      ((θ * n) ^ 2 / 10 ^ 5) (ξ * (R * n))) ≤ Real.exp (-(n : ℝ)) := by
    have ht : (⌊2 * ρ * R * n⌋₊ : ℝ) ≤ 2 * ρ * R * n := Nat.floor_le (by positivity)
    have hu : 2 * (ξ * (R * n)) ≤ p * (u * D * n / 2) := by
      have he : p * (u * D * n / 2) = u * (R * n) / 2000 := by unfold p; field_simp; ring
      rw [he]
      linarith [mul_le_mul_of_nonneg_right hs.ξu (mul_pos hR hn0).le]
    refine (pr_not_hits_le hp.le hp1 (by positivity) hK I hi hhit hu).trans
      (test_cost hK (hi'.trans (Real.exp_le_exp.mpr ?_)) ?_ ?_ hz hne)
    · linarith [mul_pos hx (mul_pos hR hn0)]
    · linarith [mul_le_mul_of_nonneg_right ht hK0.le,
        mul_le_mul_of_nonneg_right hs.cost (mul_pos hR hn0).le]
    · calc (#Ea : ℝ) / K ≤ 2 * R * n / K := by gcongr
        _ = 2 / K * (R * n) := by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hs.inv (mul_pos hR hn0).le]
  let J' := J \ B
  have hd' : ∀ v, #(pairsAt J' v) ≤ d := by
    intro v
    rw [card_pairsAt]
    exact (card_le_card fun p hp => mem_filter.mpr
      ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hp).2).1⟩).trans (hd v)
  have hpd : p * d ≤ R / 250 := by
    calc p * d ≤ p * (3 * D) := by gcongr; exact hs.dm
      _ = 3 * R / 1000 := by unfold p; field_simp
      _ ≤ _ := by linarith
  have hloc : 16 * ((d : ℝ) * 2 + 1) * Real.exp (-((R / 1000) ^ 2 / (4 * (R / 250)))) ≤ 1 := by
    have he : (R / 1000) ^ 2 / (4 * (R / 250)) = R / 16000 := by field_simp; ring
    rw [he]; exact hs.loc
  obtain ⟨E, he, he1, he2⟩ := exists_balanced_subset (E := J') hp.le hp1
    (show 0 < R / 250 by positivity) (show 0 < R / 1000 by positivity) (by linarith)
    (pairsAt J') (fun _ => filter_subset _ _) hd' hpd (card_mem_pairsAt J')
    (by push_cast; exact hloc)
    (fun E => HitsTests G Ea E (⌊2 * ρ * R * n⌋₊ : ℕ) ((θ * n) ^ 2 / 10 ^ 5) (ξ * (R * n)))
    (by rw [Fintype.card_fin]; omega) (by simpa using hprob)
  refine ⟨E, he, fun v => ?_, fun w hw Q hq ht hlarge => ?_⟩
  · have h1 := (abs_lt.mp (he1 v)).2
    rw [inter_pairsAt he, card_pairsAt] at h1
    have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (hd' v)) hp.le
    linarith
  · rw [mul_assoc ξ]
    exact he2 w hw Q hq (Nat.cast_le.mpr (Nat.le_floor ht)) hlarge

end MathlibExt.GraphTheory.HamiltonCyclePacking
