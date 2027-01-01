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
  intro E futureCausal
  have hnorm {p : Minkowski n} (hp : futureCausal p) : ‖p.2‖ ≤ p.1 := by
    have h := hp.1
    rw [lorentzForm_self] at h
    exact (sq_le_sq₀ (norm_nonneg _) hp.2).mp (by linarith)
  have hpos {p : Minkowski n} (hp0 : p ≠ 0) (hp : futureCausal p) : 0 < p.1 :=
    hp.2.lt_of_ne fun h =>
      hp0 (Prod.ext h.symm (norm_le_zero_iff.mp ((hnorm hp).trans h.ge)))
  have hE (p : Minkowski n) : E p = p.1 * ξ.1 - inner ℝ p.2 ξ.2 := by
    simp only [E, lorentzForm_apply, neg_sub]
  refine ⟨fun hξ => ?_, fun hξ p hp0 hp => ?_, fun _ hξl hξ1 p hp => ?_⟩
  · -- The pairing of `ξ` with `(2 * ‖ξ.2‖ - ξ.1, ξ.2)` is `(‖ξ.2‖ - ξ.1) ^ 2`.
    rw [IsSpacelike, lorentzForm_self] at hξ
    have hlt : ξ.1 < ‖ξ.2‖ :=
      (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq (sub_pos.mp hξ) (norm_nonneg _))
    refine ⟨(2 * ‖ξ.2‖ - ξ.1, ξ.2), (isFutureTimelike_iff _).mpr (by linarith), ?_⟩
    rw [hE, real_inner_self_eq_norm_sq]
    linarith [pow_pos (sub_pos.mpr hlt) 2]
  · have hlt := mul_lt_mul_of_pos_left ((isFutureTimelike_iff ξ).mp hξ) (hpos hp0 hp)
    have hle := mul_le_mul_of_nonneg_right (hnorm hp) (norm_nonneg ξ.2)
    linarith [hE p, real_inner_le_norm p.2 ξ.2]
  · have hinner := real_inner_le_norm p.2 ξ.2
    rw [hξl.norm_snd, abs_of_pos hξ1] at hinner
    have hle := mul_le_mul_of_nonneg_right (hnorm hp) hξ1.le
    refine ⟨by linarith [hE p], fun hp0 => ⟨fun h => ?_, ?_⟩⟩
    · have heq : ‖p.2‖ = p.1 :=
        (hnorm hp).antisymm (le_of_mul_le_mul_right (by linarith [hE p]) hξ1)
      have hpl : IsLightlike p := by rw [IsLightlike, lorentzForm_self, heq, sub_self]
      exact hξl.exists_pos_smul_eq_of_lorentzForm_eq_zero hξ1 hpl (hpos hp0 hp)
        ((lorentzForm_comm ξ p).trans (neg_eq_zero.mp h))
    · rintro ⟨a, -, rfl⟩
      have hz : lorentzForm ξ ξ = 0 := hξl
      simp [E, hz]

end MathlibExt.Physics
