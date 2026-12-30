/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.ExactSteganography
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for steganography in an answer whose law is kept

* An answer with $1001$ values, one of them of probability $1/2$, can hide at most $1$ bit: every
  scheme has $K \le 2$.
* For the same answer, $K = 2$ is attained by the blocks made of the value of probability $1/2$ and
  of the other values.

Both examples assume, on a probability space, a measurable answer whose value $0$ has probability
$1/2$; the first also assumes the hypotheses of the bound: a measurable message uniform on $K$
values, independent of a measurable key on a finite set, and a decoder that recovers the message
with the key almost surely.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.Steganography

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.LanguageModels.Steganography

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An answer with $1001$ values, one of them of probability $1/2$, can hide at most $1$ bit: every
scheme has $K \le 2$. -/
example {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {K : ℕ}
    {M : Ω → Fin K} {S : Ω → κ} {Y : Ω → Fin 1001} (D : Fin 1001 → κ → Fin K)
    (hM : Measurable M) (hS : Measurable S) (hY : Measurable Y)
    (hMunif : ∀ m, P.real (M ⁻¹' {m}) = 1 / K) (hind : IndepFun M S P)
    (hdec : ∀ᵐ ω ∂P, D (Y ω) (S ω) = M ω) (hY0 : P.real (Y ⁻¹' {0}) = 1 / 2) :
    K ≤ 2 := by
  have h := (measureReal_le_inv_card D hM hS hY hMunif hind hdec).1 0
  rw [hY0] at h
  rcases Nat.eq_zero_or_pos K with hK | hK
  · omega
  · have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_le_div_iff₀ (by norm_num) hKr] at h
    have : (K : ℝ) ≤ 2 := by linarith
    exact_mod_cast this

/-- For the same answer, $K = 2$ is attained by the blocks made of the value of probability $1/2$
and of the other values. -/
example {Y : Ω → Fin 1001} (hY : Measurable Y) (hY0 : P.real (Y ⁻¹' {0}) = 1 / 2) :
    ∃ (M : Ω → Fin 2) (S : Ω → Unit) (D : Fin 1001 → Unit → Fin 2), Measurable M ∧
      (∀ m, P.real (M ⁻¹' {m}) = 1 / 2) ∧ IndepFun M S P ∧ ∀ ω, D (Y ω) (S ω) = M ω := by
  have h := exists_scheme_of_blocks (P := P) (K := 2) hY (fun v => if v = 0 then 0 else 1) ?_
  · simpa using h
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have : (Y ⁻¹' ((fun v : Fin 1001 => if v = 0 then (0 : Fin 2) else 1) ⁻¹' {0})) =
        Y ⁻¹' {0} := by
      ext ω; simp
    rw [this, hY0]
    norm_num
  · have : (Y ⁻¹' ((fun v : Fin 1001 => if v = 0 then (0 : Fin 2) else 1) ⁻¹' {1})) =
        (Y ⁻¹' {0})ᶜ := by
      ext ω; simp
    rw [this, measureReal_compl (hY (measurableSet_singleton 0)), probReal_univ, hY0]
    norm_num

end CSLibExtTest.MachineLearning.LanguageModels.Steganography
