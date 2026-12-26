/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.Ring.RingNF

/-!
# Vanishing coefficients in a relation with powers of `1 - X²`

If polynomials `V₀, …, Vₘ ∈ ℚ[X]` satisfy `Vⱼ(1) = 1` and `∑ⱼ cⱼ (1 - X²)^(m-j) Vⱼ = 0`, then all
`cⱼ = 0`: the summands vanish at `X = 1` to the pairwise distinct orders `m - j` (as `1 + X` and
`Vⱼ` do not vanish there), so they are linearly independent.
-/

@[expose] public section

namespace Polynomial

/-- If `Vⱼ(1) = 1` for `j ≤ m` and `∑ⱼ cⱼ (1 - X²)^(m-j) Vⱼ = 0`, then every `cⱼ` with `j ≤ m` is zero. -/
theorem eq_zero_of_sum_C_mul_one_sub_X_sq_pow_mul_eq_zero
    (m : ℕ)
    (V : ℕ → Polynomial ℚ)
    (c : ℕ → ℚ)
    (hV : ∀ j ≤ m, Polynomial.eval 1 (V j) = 1)
    (hrel :
      Finset.sum (Finset.range (m + 1)) (fun j =>
          Polynomial.C (c j) *
            (1 - Polynomial.X ^ 2) ^ (m - j) * V j) = 0) :
    ∀ j ≤ m, c j = 0 := by
  induction m generalizing V c with
  | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst j
      have hV0 : Polynomial.eval 1 (V 0) = 1 := hV 0 (by omega)
      have h :=
        congrArg (Polynomial.evalRingHom (R := ℚ) 1) hrel
      simpa [Finset.sum_range_succ, hV0] using h
  | succ m ih =>
      have hprefix_eval :
          (Polynomial.evalRingHom (R := ℚ) 1)
              (Finset.sum (Finset.range (m + 1)) (fun j =>
                Polynomial.C (c j) *
                  (1 - Polynomial.X ^ 2) ^ (m + 1 - j) * V j)) = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hne : m + 1 - j ≠ 0 := by
          have hjbound := Finset.mem_range.mp hj
          omega
        simp [hne]
      rw [Finset.sum_range_succ] at hrel
      have hc_top : c (m + 1) = 0 := by
        have h :=
          congrArg (Polynomial.evalRingHom (R := ℚ) 1) hrel
        simp only [map_add, map_zero] at h
        rw [hprefix_eval] at h
        have hVtop : Polynomial.eval 1 (V (m + 1)) = 1 :=
          hV (m + 1) (by omega)
        simpa [hVtop] using h
      have hprefix_zero :
          Finset.sum (Finset.range (m + 1)) (fun j =>
              Polynomial.C (c j) *
                (1 - Polynomial.X ^ 2) ^ (m + 1 - j) * V j) = 0 := by
        simpa [hc_top] using hrel
      have hfactor :
          Finset.sum (Finset.range (m + 1)) (fun j =>
              Polynomial.C (c j) *
                (1 - Polynomial.X ^ 2) ^ (m + 1 - j) * V j) =
            (1 - Polynomial.X ^ 2) *
              Finset.sum (Finset.range (m + 1)) (fun j =>
                Polynomial.C (c j) *
                  (1 - Polynomial.X ^ 2) ^ (m - j) * V j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hexp : m + 1 - j = (m - j) + 1 := by
          have hjbound := Finset.mem_range.mp hj
          omega
        rw [hexp, pow_succ]
        ring
      rw [hfactor] at hprefix_zero
      have hPne :
          (1 - Polynomial.X ^ 2 : Polynomial ℚ) ≠ 0 := by
        intro hzero
        have h :=
          congrArg
            (fun p : Polynomial ℚ => Polynomial.eval 0 p)
            hzero
        simp at h
      have hsmallrel :
          Finset.sum (Finset.range (m + 1)) (fun j =>
              Polynomial.C (c j) *
                (1 - Polynomial.X ^ 2) ^ (m - j) * V j) = 0 := by
        let _ : NoZeroDivisors ℚ[X] := Polynomial.noZeroDivisors_iff.mpr inferInstance
        rcases mul_eq_zero.mp hprefix_zero with hzero | hzero
        · exact (hPne hzero).elim
        · exact hzero
      have hlow : ∀ j ≤ m, c j = 0 :=
        ih V c (fun j hj => hV j (by omega)) hsmallrel
      intro j hj
      by_cases htop : j = m + 1
      · subst j
        exact hc_top
      · exact hlow j (by omega)

end Polynomial
