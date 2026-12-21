/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.Lorentzian
import MathlibExt.Geometry.Hyperbolic.CausalEigenvector

/-!
# Negative Killing energy where the Killing field is spacelike

Killing energy in a time-oriented Lorentzian vector space of signature `(-,+,…,+)`,
proved from the Lorentzian-space API: a spacelike `ξ` admits a future timelike `p` with
negative energy, a future timelike `ξ` gives positive energy on every nonzero future causal
`p`, and a nonzero future null `ξ` gives nonnegative energy on every future causal `p`,
and for nonzero `p` equality holds exactly when `p` lies on the positive ray of `ξ`.

Sources: G. J. Galloway, *Notes on Lorentzian causality*, §1.1, Definition 1.1 and
Proposition 1.1, Eq. (1.5), https://www.math.miami.edu/~galloway/vienna-course-notes.pdf.
The null equality case follows from equality in the spatial Cauchy–Schwarz inequality.
R. Penrose and R. M. Floyd, *Extraction of rotational energy from a black hole*,
Nature Physical Science 229 (1971), 177–179, https://doi.org/10.1038/physci229177a0.
R. M. Wald, *General Relativity* (1984), Chapter 12,
https://doi.org/10.7208/chicago/9780226870373.001.0001.
-/

namespace MathlibExt.Physics

open MathlibExt.Hyperbolic

/-- Killing energy in a time-oriented Lorentzian vector space of signature `(-,+,…,+)`.
We use a time-oriented orthonormal frame: `Minkowski n` has dimension `n + 1`, so `1 ≤ n`
expresses dimension at least two. The positive first coordinate chooses the future orientation.
The closed future causal cone includes zero, and `E p = -lorentzForm p ξ`.

1. A spacelike `ξ` admits a future timelike `p` with `E p < 0`.
2. A future timelike `ξ` gives `E p > 0` for every nonzero future causal `p`.
3. A nonzero future null `ξ` gives `E p ≥ 0` for every future causal `p`; for nonzero `p`,
   equality holds exactly when `p` is a positive multiple of `ξ`.

This pointwise result is the kinematic core of the Penrose process.

Sources: G. J. Galloway, *Notes on Lorentzian causality*, §1.1, Definition 1.1 and
Proposition 1.1, Eq. (1.5), https://www.math.miami.edu/~galloway/vienna-course-notes.pdf.
The null equality case follows from equality in the spatial Cauchy–Schwarz inequality.
R. Penrose and R. M. Floyd, *Extraction of rotational energy from a black hole*,
Nature Physical Science 229 (1971), 177–179, https://doi.org/10.1038/physci229177a0.
Galloway, Penrose and Floyd, and Wald assume at least one spatial dimension (`1 ≤ n`); the
broader statement for every `n : ℕ` (including `n = 0`, where the spacelike clause is vacuous) is
derived here.

R. M. Wald, *General Relativity* (1984), Chapter 12,
https://doi.org/10.7208/chicago/9780226870373.001.0001. -/
public theorem negativeKillingEnergy (n : ℕ) (ξ : Minkowski n) :
    let E : Minkowski n → ℝ := fun p => -lorentzForm p ξ
    let futureCausal : Minkowski n → Prop := fun p => lorentzForm p p ≤ 0 ∧ 0 ≤ p.1
    (IsSpacelike ξ → ∃ p : Minkowski n, IsFutureTimelike p ∧ E p < 0) ∧
    (IsFutureTimelike ξ → ∀ p : Minkowski n, p ≠ 0 → futureCausal p → 0 < E p) ∧
    (ξ ≠ 0 → IsLightlike ξ → 0 < ξ.1 → ∀ p : Minkowski n, futureCausal p →
      0 ≤ E p ∧ (p ≠ 0 → (E p = 0 ↔ ∃ a : ℝ, 0 < a ∧ p = a • ξ)))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro hξ
    have hlt : (0 : ℝ) < lorentzForm ξ ξ := hξ
    rw [lorentzForm_self] at hlt
    have hsq : ξ.1 ^ 2 < ‖ξ.2‖ ^ 2 := by linarith
    have hn := norm_nonneg ξ.2
    have hN2pos : (0 : ℝ) < ‖ξ.2‖ ^ 2 := by nlinarith [sq_nonneg ξ.1]
    have hNne : ‖ξ.2‖ ≠ 0 := fun h => by simp [h] at hN2pos
    have hNpos : (0 : ℝ) < ‖ξ.2‖ := lt_of_le_of_ne hn (Ne.symm hNne)
    have habs : |ξ.1| < ‖ξ.2‖ := abs_lt_of_sq_lt_sq hsq hn
    have ht_lt : ξ.1 < ‖ξ.2‖ := lt_of_le_of_lt (le_abs_self _) habs
    have ht_gt : -‖ξ.2‖ < ξ.1 := (abs_lt.mp habs).1
    set N : ℝ := ‖ξ.2‖ with hNdef
    set t : ℝ := ξ.1 with htdef
    have hNpos' : (0 : ℝ) < N := hNpos
    have hN2pos' : (0 : ℝ) < N ^ 2 := hN2pos
    have ht_lt' : t < N := ht_lt
    have ht_gt' : -N < t := ht_gt
    have hlo_hi : t / N ^ 2 < 1 / N := by
      rw [div_lt_div_iff₀ hN2pos' hNpos', one_mul]
      have hmul : t * N < N * N := mul_lt_mul_of_pos_right ht_lt' hNpos'
      rwa [← pow_two] at hmul
    have hneg_lo : -1 / N < t / N ^ 2 := by
      rw [div_lt_div_iff₀ hNpos' hN2pos']
      have hmul : -N * N < t * N := mul_lt_mul_of_pos_right ht_gt' hNpos'
      have heq : (-1 : ℝ) * N ^ 2 = -N * N := by ring
      rw [heq]
      exact hmul
    set c : ℝ := (t / N ^ 2 + 1 / N) / 2 with hcdef
    have hc_lo : t / N ^ 2 < c := by rw [hcdef]; linarith
    have hc_hi : c < 1 / N := by rw [hcdef]; linarith
    have h_left : -(1 / N) < c := by
      have htrans : -1 / N < c := lt_trans hneg_lo hc_lo
      rwa [neg_div] at htrans
    have habs_c : |c| < 1 / N := abs_lt.mpr ⟨h_left, hc_hi⟩
    have hnorm : ‖c • ξ.2‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |c| * ‖ξ.2‖ < (1 / N) * N :=
            mul_lt_mul_of_pos_right habs_c hNpos'
        _ = 1 := one_div_mul_cancel (ne_of_gt hNpos')
    have hp : IsFutureTimelike (1, c • ξ.2) := (isFutureTimelike_iff _).mpr hnorm
    refine ⟨(1, c • ξ.2), hp, ?_⟩
    change -lorentzForm (1, c • ξ.2) ξ < 0
    have hinner : inner ℝ (c • ξ.2) ξ.2 = c * ‖ξ.2‖ ^ 2 := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp
    have hform : lorentzForm (1, c • ξ.2) ξ = c * ‖ξ.2‖ ^ 2 - ξ.1 := by
      rw [lorentzForm_apply]
      simp [hinner]
    have hmul2 : ξ.1 < c * ‖ξ.2‖ ^ 2 := by
      have h1 : (t / N ^ 2) * N ^ 2 < c * N ^ 2 :=
        mul_lt_mul_of_pos_right hc_lo hN2pos'
      rw [div_mul_cancel₀ _ (ne_of_gt hN2pos')] at h1
      simpa [hNdef, htdef] using h1
    linarith [hform, hmul2]
  · intro hξ p hp0 hfc
    have hfc' : lorentzForm p p ≤ 0 ∧ 0 ≤ p.1 := hfc
    obtain ⟨hpq, hp1⟩ := hfc'
    have hξ1pos : (0 : ℝ) < ξ.1 := hξ.2
    have hξnorm : ‖ξ.2‖ < ξ.1 := (isFutureTimelike_iff ξ).mp hξ
    have hsq_le : ‖p.2‖ ^ 2 ≤ p.1 ^ 2 := by
      have h := hpq
      rw [lorentzForm_self] at h
      linarith
    have hnorm_le : ‖p.2‖ ≤ p.1 := by
      have h := abs_le_of_sq_le_sq hsq_le hp1
      rwa [abs_of_nonneg (norm_nonneg p.2)] at h
    have hp1pos : (0 : ℝ) < p.1 := by
      rcases eq_or_lt_of_le hp1 with h0 | hpos
      · exfalso
        have hp1z : p.1 = 0 := h0.symm
        have hnorm0 : ‖p.2‖ = 0 :=
          le_antisymm (by simpa [hp1z] using hnorm_le) (norm_nonneg _)
        have hsnd0 : p.2 = 0 := norm_eq_zero.mp hnorm0
        exact hp0 (Prod.ext hp1z hsnd0)
      · exact hpos
    change (0 : ℝ) < -lorentzForm p ξ
    have hc : inner ℝ p.2 ξ.2 ≤ ‖p.2‖ * ‖ξ.2‖ := real_inner_le_norm p.2 ξ.2
    have hmul : ‖p.2‖ * ‖ξ.2‖ < p.1 * ξ.1 := by
      rcases eq_or_lt_of_le (norm_nonneg p.2) with h0 | hpos
      · have h0' : ‖p.2‖ = 0 := h0.symm
        rw [h0', zero_mul]
        exact mul_pos hp1pos hξ1pos
      · calc ‖p.2‖ * ‖ξ.2‖ < ‖p.2‖ * ξ.1 :=
              mul_lt_mul_of_pos_left hξnorm hpos
          _ ≤ p.1 * ξ.1 := mul_le_mul_of_nonneg_right hnorm_le hξ1pos.le
    have hform : lorentzForm p ξ = inner ℝ p.2 ξ.2 - p.1 * ξ.1 := lorentzForm_apply p ξ
    linarith [hform, hc, hmul]
  · intro hξ0 hξl hξ1 p hfc
    have hfc' : lorentzForm p p ≤ 0 ∧ 0 ≤ p.1 := hfc
    obtain ⟨hpq, hp1⟩ := hfc'
    have hξnorm : ‖ξ.2‖ = ξ.1 := by rw [hξl.norm_snd, abs_of_pos hξ1]
    have hsq_le : ‖p.2‖ ^ 2 ≤ p.1 ^ 2 := by
      have h := hpq
      rw [lorentzForm_self] at h
      linarith
    have hnorm_le : ‖p.2‖ ≤ p.1 := by
      have h := abs_le_of_sq_le_sq hsq_le hp1
      rwa [abs_of_nonneg (norm_nonneg p.2)] at h
    have hc : inner ℝ p.2 ξ.2 ≤ ‖p.2‖ * ‖ξ.2‖ := real_inner_le_norm p.2 ξ.2
    have hmul : ‖p.2‖ * ‖ξ.2‖ ≤ p.1 * ξ.1 :=
      mul_le_mul hnorm_le (le_of_eq hξnorm) (norm_nonneg _) hp1
    have hform : lorentzForm p ξ = inner ℝ p.2 ξ.2 - p.1 * ξ.1 := lorentzForm_apply p ξ
    have hle : lorentzForm p ξ ≤ 0 := by linarith [hform, hc, hmul]
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ -lorentzForm p ξ
      linarith [hle]
    · intro hp0
      change (-lorentzForm p ξ = 0 ↔ ∃ a : ℝ, 0 < a ∧ p = a • ξ)
      constructor
      · intro heq
        have hzero : lorentzForm p ξ = 0 := neg_eq_zero.mp heq
        have hp1pos : (0 : ℝ) < p.1 := by
          rcases eq_or_lt_of_le hp1 with h0 | hpos
          · exfalso
            have hp1z : p.1 = 0 := h0.symm
            have hnorm0 : ‖p.2‖ = 0 :=
              le_antisymm (by simpa [hp1z] using hnorm_le) (norm_nonneg _)
            have hsnd0 : p.2 = 0 := norm_eq_zero.mp hnorm0
            exact hp0 (Prod.ext hp1z hsnd0)
          · exact hpos
        have hinner_eq : inner ℝ p.2 ξ.2 = p.1 * ξ.1 := by linarith [hform, hzero]
        have hc_le : inner ℝ p.2 ξ.2 ≤ ‖p.2‖ * ξ.1 := by
          calc inner ℝ p.2 ξ.2 ≤ ‖p.2‖ * ‖ξ.2‖ := hc
            _ = ‖p.2‖ * ξ.1 := by rw [hξnorm]
        have hle2 : p.1 * ξ.1 ≤ ‖p.2‖ * ξ.1 := by rw [← hinner_eq]; exact hc_le
        have hp_le : p.1 ≤ ‖p.2‖ := le_of_mul_le_mul_right hle2 hξ1
        have hnorm_eq : ‖p.2‖ = p.1 := le_antisymm hnorm_le hp_le
        have hpl : IsLightlike p := by
          have h : lorentzForm p p = 0 := by
            rw [lorentzForm_self, hnorm_eq, sub_self]
          exact h
        have hsym : lorentzForm ξ p = 0 := by rw [lorentzForm_comm]; exact hzero
        exact IsLightlike.exists_pos_smul_eq_of_lorentzForm_eq_zero hξl hξ1 hpl hp1pos hsym
      · rintro ⟨a, ha, rfl⟩
        have hz : lorentzForm ξ ξ = 0 := hξl
        have hform2 : lorentzForm (a • ξ) ξ = 0 := by simp [hz]
        rw [hform2, neg_zero]

end MathlibExt.Physics
