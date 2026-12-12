/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Domains.Biology.Dynamics.LooplessFluxNotContainsLoopIffCertificates

/-!
# Loops of an internal flux scale and depend only on its sign vector

`WantedExt.Biology.SignCompatibleInternalCycleWanted.containsLoop_smul_and_sign_invariance`
says that every positive multiple of a loop of an internal flux is again a loop of that flux,
and that `WantedExt.Biology.LooplessFluxWanted.ContainsLoop` depends only on the sign vector
of the flux. Positive scaling preserves nonzero-ness, the kernel condition (by
`Matrix.mulVec_smul`) and the sign pattern (by the private fact
`WantedExt.Biology.SignCompatibleInternalCycleWanted.sign_smul_pos` that `Real.sign` is
unchanged by a positive scalar, proved by trichotomy on the unscaled entry `t`); sign-vector
invariance keeps the same witness `x`, moves the matching-sign disjunct by transitivity with
the assumed sign equality (or its symmetric form), and keeps the zero-sign disjunct as it is.

## Main results

* `WantedExt.Biology.SignCompatibleInternalCycleWanted.containsLoop_smul_and_sign_invariance`:
  positive multiples of loops are loops, and containing a loop depends only on the sign vector.

Source: D. De Martino, F. Capuani, M. Mori, A. De Martino and E. Marinari, "Counting and
correcting thermodynamically infeasible flux cycles in genome-scale metabolic networks",
Metabolites 3 (2013), 946–966, Section 1, Equation (3), and Section 2.2.4, Figure 2 and
Equations (8)–(11), doi:10.3390/metabo3040946. The source gives the loop criterion on active
internal reactions; it does not state the positive-scaling and equal-sign-vector conclusions
for arbitrary finite real matrices and flux vectors in this form.
-/

@[expose] public section

namespace WantedExt.Biology.SignCompatibleInternalCycleWanted

open Matrix
open WantedExt.Biology.LooplessFluxWanted (ContainsLoop)

/-- `WantedExt.Biology.SignCompatibleInternalCycleWanted.sign_smul_pos`: `Real.sign` of a real
is unchanged by scaling with a positive scalar. -/
private theorem sign_smul_pos {c t : ℝ} (hc : 0 < c) :
    Real.sign (c • t) = Real.sign t := by
  rw [smul_eq_mul]
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc h), Real.sign_of_neg h]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos (mul_pos hc h), Real.sign_of_pos h]

/-- **Loops of an internal flux scale and depend only on its sign vector.** For the internal
stoichiometric matrix `A` and an internal flux `v`, every positive multiple `c • x` of a loop
`x` of `v` (a nonzero kernel vector `A *ᵥ x = 0` with `Real.sign (x i)` equal to
`Real.sign (v i)` or `0` for every `i`) is again a loop of `v`, and whether `v` contains a loop
depends only on its sign vector: if `Real.sign (v i) = Real.sign (w i)` for every `i`, then
`ContainsLoop A v ↔ ContainsLoop A w`.

Sources: D. De Martino, F. Capuani, M. Mori, A. De Martino and E. Marinari, "Counting and correcting
thermodynamically infeasible flux cycles in genome-scale metabolic networks", Metabolites 3 (2013),
946–966, Section 1, Equation (3), and Section 2.2.4, Figure 2 and Equations (8)–(11),
doi:10.3390/metabo3040946. The source gives the loop criterion on active internal reactions; it does
not state the positive-scaling and equal-sign-vector conclusions for arbitrary finite real matrices
and flux vectors in this form. -/
public theorem containsLoop_smul_and_sign_invariance {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (∀ (c : ℝ) (x : Fin n → ℝ), 0 < c →
      x ≠ 0 → A *ᵥ x = 0 → (∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0) →
        c • x ≠ 0 ∧ A *ᵥ (c • x) = 0 ∧
          ∀ i, Real.sign ((c • x) i) = Real.sign (v i) ∨ Real.sign ((c • x) i) = 0) ∧
    (∀ w : Fin n → ℝ, (∀ i, Real.sign (v i) = Real.sign (w i)) →
      (ContainsLoop A v ↔ ContainsLoop A w))
    := by
  constructor
  · intro c x hc hx0 hAx hsign
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      have hi0 : x i ≠ 0 := by simpa using hi
      have hci : c * x i ≠ 0 := mul_ne_zero (ne_of_gt hc) hi0
      exact Function.ne_iff.mpr ⟨i, by simpa [Pi.smul_apply, smul_eq_mul] using hci⟩
    · rw [Matrix.mulVec_smul, hAx, smul_zero]
    · intro i
      rw [Pi.smul_apply, sign_smul_pos hc]
      exact hsign i
  · intro w hsignw
    constructor
    · rintro ⟨x, hx0, hAx, hsign⟩
      refine ⟨x, hx0, hAx, fun i => ?_⟩
      rcases hsign i with h | h
      · exact Or.inl (h.trans (hsignw i))
      · exact Or.inr h
    · rintro ⟨x, hx0, hAx, hsign⟩
      refine ⟨x, hx0, hAx, fun i => ?_⟩
      rcases hsign i with h | h
      · exact Or.inl (h.trans (hsignw i).symm)
      · exact Or.inr h

end WantedExt.Biology.SignCompatibleInternalCycleWanted
