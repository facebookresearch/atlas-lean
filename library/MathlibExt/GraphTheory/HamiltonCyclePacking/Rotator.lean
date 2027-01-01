/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ThinRotation
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MidPieces

import MathlibExt.GraphTheory.HamiltonCyclePacking.Regularize
import Mathlib.Tactic

/-!
# Small certificates of expansion in the unused reserve
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {n : ℕ} {E Q : Finset (Sym2 (Fin n))} {U X : Finset (Fin n)}

/-- Parameters used to thin the unused pairs. -/
structure ThinSize (n r : ℕ) (θ ρ R : ℝ) : Prop where
  pos : 0 < R
  n0 : 0 < n
  th0 : 0 < θ
  th1 : θ ≤ 1
  p0 : 0 < ρ
  p1 : ρ ≤ 1
  N : 10000 ≤ θ * n
  d : 10000 ≤ ρ * (θ * R)
  rR : (r : ℝ) ≤ 2 * R
  small : 16 * ((r : ℝ) * 2 + 1) *
    Real.exp (-((ρ * (θ * R) / 50) ^ 2 / (4 * (ρ * (2 * R))))) ≤ 1
  large : 4 * (n : ℝ) + 4 ≤ (ρ * (ρ * (θ * R)) * (θ * n) / 10 ^ 8) ^ 2 /
    (4 * (ρ * (n * (2 * R))))

/-- Under the degree, cut, pivot and size bounds, `E` contains a rotator of at most `2 ρ R n` pairs
with threshold `(θ n)² / 10 ^ 5`. -/
theorem exists_rotator {r : ℕ} {R θ ρ : ℝ} (hs : ThinSize n r θ ρ R)
    (he : ∀ e ∈ E, ¬ e.IsDiag) (hr : ∀ v, #{p | s(v, p) ∈ E} ≤ r)
    (hU : θ * n / 10 ≤ #U) (hdeg : ∀ v ∉ X, θ * R / 4 ≤ #{p ∈ U | s(v, p) ∈ E})
    (hup : UpperPairs (fun x y => s(x, y) ∈ E) (4 * R / n) (ρ * (θ * R) / 10000))
    (hbig : ∀ H C : Finset (Fin n), (∀ v ∈ H, v ∉ X) → C ⊆ U → θ * n / 1000 ≤ #H →
      θ * n / 100 ≤ #C → θ * R * (θ * n) / 10 ^ 6 ≤
        (pairCount (fun x y => s(x, y) ∈ E) H C : ℝ)) :
    ∃ Q ⊆ E, (#Q : ℝ) ≤ 2 * ρ * R * n ∧ Rotator X U Q ((θ * n) ^ 2 / 10 ^ 5) := by
  have h0 := hs.p0
  have h1 := hs.p1
  have hR := hs.pos
  have hθ := hs.th0
  have hθ1 := hs.th1
  have hn := hs.n0
  let d := ρ * (θ * R)
  let N := θ * n
  let b := ρ * d * N / 10 ^ 8
  have hd : 0 < d := by unfold d; positivity
  have hN : 0 < N := by unfold N; positivity
  have hne : (0 : ℝ) < n := by exact_mod_cast hn
  have hd1 : d ≤ ρ * R := by unfold d; gcongr; nlinarith
  have hN1 : N ≤ (n : ℝ) := mul_le_of_le_one_left hne.le hθ1
  have hb : b ≤ ρ * R * n / 10 ^ 8 := by
    unfold b
    refine div_le_div_of_nonneg_right (mul_le_mul ?_ hN1 hN.le (by positivity)) (by norm_num)
    exact (mul_le_of_le_one_left hd.le h1).trans hd1
  obtain ⟨Q, hq, hq1, hq2⟩ := exists_pivot_thinning (E := E) hn (by positivity : 0 < 2 * R)
    h0 h1 he U hr hs.rR (show 0 < d / 50 by positivity) (by linarith [mul_pos h0 hR])
    (show 0 < b by unfold b; positivity) (by linarith [show 0 < ρ * R * n by positivity])
    hs.small hs.large
  refine ⟨Q, hq, ?_, rotator_of_bounds hs.N hs.d hU (fun v hv => ?_) ?_ ?_⟩
  · have hcnt : ∀ S : Finset (Sym2 (Fin n)), (∀ e ∈ S, ¬ e.IsDiag) →
        pairCount (fun x y => s(x, y) ∈ S) univ univ = 2 * #S := by
      intro S heS
      rw [pairCount_eq_sum, ← sum_pairDeg heS]
      refine sum_congr rfl fun v _ => ?_
      rw [pairDeg_eq_card_nbrs]
      congr!
    have hcut := (abs_le.mp (hq2 univ univ)).2
    rw [hcnt Q (fun e h => he e (hq h)), hcnt E he] at hcut
    have hc := two_card_le_degrees he fun v => (Nat.cast_le.mpr (hr v)).trans hs.rR
    push_cast at hcut
    linarith [mul_le_mul_of_nonneg_left hc h0.le, show 0 < ρ * R * n by positivity]
  · have h := (abs_lt.mp (hq1 v)).1
    have h' := mul_le_mul_of_nonneg_left (hdeg v hv) h0.le
    change d / 5 ≤ _
    unfold d at *
    linarith
  · have eq : 4 * (ρ * (θ * R)) / (θ * n) = ρ * (4 * R / n) := by field_simp
    rw [eq]
    let L := ρ * N / 10000
    have hL : 0 ≤ L := by unfold L; positivity
    have e1 : 4 * R / n * L = 4 * d / 10000 := by unfold L N d; field_simp
    refine thin_upper h0 (by positivity) hL hq hup hq2 ?_ ?_ ?_
    · rw [e1]; change 4 * d / 10000 + d / 10000 ≤ d / 1000; linarith
    · rw [e1]; change ρ * (d / 10000) + 4 * d / 10000 ≤ d / 1000
      nlinarith
    · rw [e1]
      unfold b L
      linarith [show 0 < ρ * d * N by positivity]
  · intro H C hx hc hH hC
    have hcut := (abs_le.mp (hq2 H C)).1
    have h1' := mul_le_mul_of_nonneg_left (hbig H C hx hc hH hC) h0.le
    have h2' : ρ * (θ * R * (θ * n) / 10 ^ 6) = d * N / 10 ^ 6 := by unfold d N; ring
    rw [h2'] at h1'
    have h3' : ρ * d * N ≤ d * N := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hd.le h1) hN.le
    apply Nat.cast_pos (α := ℝ) |>.mp
    unfold b at hcut
    linarith [mul_pos hd hN]

end MathlibExt.GraphTheory.HamiltonCyclePacking
