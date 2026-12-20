/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/RademacherEnfloType.lean` (leanprover/lean-eval, revision
38361be884302c7edce1908c4aef8296eb2cb27e), based on
`AnnalsChallenge/AnnalsOfMathematics/2020-192-2-RademacherEnfloType.lean` (v1.0.0).
Copyright (c) 2025 David Ledvinka. All rights reserved.
Copyright 2026 Lean FRO, LLC.
Authors: David Ledvinka (lean-eval submission).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The adapted portion is the statement of `theorem_1_1`. ATLAS moved it here from
`WantedExt/Analysis/RademacherEnfloTypeWanted.lean` with the same name and statement.

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. lean-eval ships no `NOTICE` file.
-/

module

public import MathlibExt.Analysis.RademacherEnfloType.Pisier

/-!
# Rademacher type and Enflo type coincide

Ivanisvili, van Handel and Volberg proved that a Banach space of Rademacher type $p$ has Enflo
type $p$, answering a question of Enflo from 1978. For $1 \le p \le 2$ the type constants
satisfy $T^R_p(X) \le T^E_p(X) \le \frac{\pi}{\sqrt 2} T^R_p(X)$.

The first inequality tests Enflo type on linear functions $f(\varepsilon) = \sum_j
\varepsilon_j x_j$. The second is the dimension-free Pisier inequality of
`MathlibExt.Analysis.RademacherEnfloType.Pisier`, after the expectations are written as
averages over the cube.

## References

* P. Ivanisvili, R. van Handel and A. Volberg, *Rademacher type and Enflo type coincide*,
  Ann. of Math. (2) 192 (2020), 665–678.
-/

set_option autoImplicit false

public section

namespace MathlibExt.Analysis.RademacherEnfloTypeWanted

namespace RademacherEnfloType

open Function MeasureTheory ProbabilityTheory Measure NNReal Finset

open scoped ENNReal

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

-- Enflo type tested on linear functions gives Rademacher type with the same constant.
theorem IsEnfloType.isRademacherType {C : ℝ≥0∞} {p : ℝ} (h : IsEnfloType X C p) :
    IsRademacherType X C p := by
  intro n hn x
  set f : (Fin n → ({-1, 1} : Set ℤ)) → X := fun ε ↦ ∑ j, signReal (ε j) • x j with hf
  have hneg : ∀ ε, f (-ε) = -f ε := by
    intro ε
    simp only [hf, Pi.neg_apply, signReal_neg, neg_smul, Finset.sum_neg_distrib]
  have hhalf : ∀ ε, (1 / (2 : ℝ)) • (f ε - f (-ε)) = f ε := by
    intro ε
    rw [hneg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hD : ∀ j ε, D j f ε = signReal (ε j) • x j := by
    intro j ε
    have hsplit : ∀ η : Fin n → ({-1, 1} : Set ℤ),
        f η = signReal (η j) • x j + ∑ k ∈ Finset.univ.erase j, signReal (η k) • x k := by
      intro η
      simp only [hf]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ k ∈ Finset.univ.erase j, signReal (update ε j (-ε j) k) • x k
        = ∑ k ∈ Finset.univ.erase j, signReal (ε k) • x k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [D, hsplit ε, hsplit (update ε j (-ε j)), hrest, update_self, signReal_neg]
    rw [add_sub_add_right_eq_sub, neg_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have key := h n hn f
  simp only [hhalf, hD] at key
  have hnorm : ∀ j (ε : Fin n → ({-1, 1} : Set ℤ)), ‖signReal (ε j) • x j‖ₑ = ‖x j‖ₑ := by
    intro j ε
    rw [eNorm_smul, ← ofReal_norm (signReal (ε j)), Real.norm_eq_abs, abs_signReal,
      ENNReal.ofReal_one, one_mul]
  simp only [hnorm, lintegral_const, measure_univ, mul_one] at key
  exact key

-- Rademacher type with a finite constant `C` gives Enflo type with constant `π / √2 * C`.
theorem IsRademacherType.isEnfloType {C : ℝ≥0∞} {p : ℝ} (h1p : 1 ≤ p) (hp2 : p ≤ 2)
    (hC : C ≠ ⊤) (h : IsRademacherType X C p) :
    IsEnfloType X ((pi / sqrt 2) * C) p := by
  intro n _ f
  have hp0 : 0 ≤ p := by linarith
  have hK : 0 ≤ C.toReal ^ p := by positivity
  have key := pisier_inequality h1p hp2 hK (IsRademacherType.average_le hC (by linarith) h) f
  have hc : ((pi : ℝ≥0∞) / (sqrt 2 : ℝ≥0)) = ENNReal.ofReal (Real.pi / Real.sqrt 2) := by
    rw [← ENNReal.coe_div (by simp), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_div,
      NNReal.coe_real_pi, Real.coe_sqrt, NNReal.coe_ofNat]
  simp only [lintegral_enorm_rpow_eq_ofReal hp0]
  have hterm : ∀ j, 0 ≤ (2 ^ n : ℝ)⁻¹ * ∑ y, ‖D j f y‖ ^ p := fun j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : 0 ≤ ∑ j, (2 ^ n : ℝ)⁻¹ * ∑ y, ‖D j f y‖ ^ p :=
    Finset.sum_nonneg fun j _ ↦ hterm j
  rw [hc, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (x := Real.pi / Real.sqrt 2 * C.toReal) (by positivity) hp0,
    ← ENNReal.ofReal_sum_of_nonneg
      (f := fun j ↦ (2 ^ n : ℝ)⁻¹ * ∑ y, ‖D j f y‖ ^ p) (fun j _ ↦ hterm j),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (key.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]

/--
**Comparison of Rademacher and Enflo type constants.** For every real Banach space $X$ and every
real number $p$ with $1 \le p \le 2$, the Rademacher type constant and the Enflo type constant
of $X$ satisfy $T^R_p(X) \le T^E_p(X) \le \frac{\pi}{\sqrt{2}}\, T^R_p(X)$.

Source: P. Ivanisvili, R. van Handel, and A. Volberg, `Rademacher type and Enflo type coincide`, Annals of Math, 192 (2) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-2-RademacherEnfloType.lean Via leanprover/lean-eval@38361be, problem `annals_rademacher_enflo_type`.
-/
public theorem theorem_1_1 (p : ℝ) (h1p : 1 ≤ p) (hp2 : p ≤ 2) :
    TR X p ≤ TE X p ∧ TE X p ≤ (pi / sqrt 2) * TR X p := by
  refine ⟨sInf_le_sInf fun C hC ↦ IsEnfloType.isRademacherType X hC, ?_⟩
  have hc0 : ((pi : ℝ≥0∞) / (sqrt 2 : ℝ≥0)) ≠ 0 := by
    simp [ENNReal.div_eq_zero_iff, NNReal.pi_ne_zero]
  have hct : ((pi : ℝ≥0∞) / (sqrt 2 : ℝ≥0)) ≠ ⊤ := by
    simp [ENNReal.div_eq_top]
  rw [mul_comm, ← ENNReal.div_le_iff hc0 hct]
  refine le_sInf fun C hC ↦ ?_
  rcases eq_or_ne C ⊤ with rfl | hCt
  · exact le_top
  rw [ENNReal.div_le_iff hc0 hct, mul_comm]
  exact sInf_le (IsRademacherType.isEnfloType X h1p hp2 hCt hC)

end RademacherEnfloType

end MathlibExt.Analysis.RademacherEnfloTypeWanted
