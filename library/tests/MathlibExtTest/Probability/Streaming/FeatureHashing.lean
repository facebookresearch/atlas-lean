/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Streaming.FeatureHashing
import Mathlib.Tactic.NormNum

/-!
# Tests for feature hashing

* $x = y = (1, 1)$: the inner product of the hashed vectors has the mean $2$ and the variance $4/m$.
* $x = (1, 0)$ and $y = (0, 1)$: the mean $0$ and the variance $1/m$.
* One bucket and $x = y$: the variance is that of the squared sketch of Alon, Matias and Szegedy.

The examples assume measurable signs $\pm 1$ of mean $0$, pairwise and 4-wise independent,
measurable buckets that two coordinates share with probability $1/m$ (which holds for one bucket),
and signs independent of the buckets.
-/

namespace MathlibExtTest.Probability.Streaming.FeatureHashing

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Streaming.AMS
  MathlibExt.Probability.Streaming.FeatureHashing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- $x = y = (1, 1)$: the mean $2$ and the variance $4/m$. -/
example {m : ℕ} {ε : Fin 2 → Ω → ℝ} {h : Fin 2 → Ω → Fin m} (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hmean : ∀ j, μ[ε j] = 0)
    (hpair : Pairwise fun j k => IndepFun (ε j) (ε k) μ) (hfour : FourWiseIndependent ε μ)
    (hh : ∀ j, Measurable (h j)) (hcoll : ∀ j k, j ≠ k → μ.real {ω | h j ω = h k ω} = 1 / m)
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) :
    ∫ ω, ∑ b, hashed ε h 1 ω b * hashed ε h 1 ω b ∂μ = 2 ∧
      Var[fun ω => ∑ b, hashed ε h 1 ω b * hashed ε h 1 ω b; μ] = 4 / m := by
  refine ⟨?_, ?_⟩
  · rw [integral_inner_hashed hε hsign hmean hpair hh hindep]
    norm_num
  · rw [variance_inner_hashed hε hsign hmean hfour hh hcoll hindep]
    have h0 : #{x : Fin 2 | ¬x = 0} = 1 := by decide
    have h1 : #{x : Fin 2 | ¬x = 1} = 1 := by decide
    norm_num [Finset.sum_filter, Fin.sum_univ_two, h0, h1]

/-- $x = (1, 0)$ and $y = (0, 1)$: the mean $0$ and the variance $1/m$. -/
example {m : ℕ} {ε : Fin 2 → Ω → ℝ} {h : Fin 2 → Ω → Fin m} (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hmean : ∀ j, μ[ε j] = 0)
    (hpair : Pairwise fun j k => IndepFun (ε j) (ε k) μ) (hfour : FourWiseIndependent ε μ)
    (hh : ∀ j, Measurable (h j)) (hcoll : ∀ j k, j ≠ k → μ.real {ω | h j ω = h k ω} = 1 / m)
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) :
    ∫ ω, ∑ b, hashed ε h ![1, 0] ω b * hashed ε h ![0, 1] ω b ∂μ = 0 ∧
      Var[fun ω => ∑ b, hashed ε h ![1, 0] ω b * hashed ε h ![0, 1] ω b; μ] = 1 / m := by
  refine ⟨?_, ?_⟩
  · rw [integral_inner_hashed hε hsign hmean hpair hh hindep]
    norm_num [Fin.sum_univ_two]
  · rw [variance_inner_hashed hε hsign hmean hfour hh hcoll hindep]
    norm_num [Finset.sum_filter, Fin.sum_univ_two]

/-- One bucket and $x = y$: the variance of the squared sketch of Alon, Matias and Szegedy. -/
example {d : ℕ} {ε : Fin d → Ω → ℝ} {h : Fin d → Ω → Fin 1} (hε : ∀ j, Measurable (ε j))
    (hsign : ∀ j ω, ε j ω = 1 ∨ ε j ω = -1) (hmean : ∀ j, μ[ε j] = 0)
    (hfour : FourWiseIndependent ε μ) (hh : ∀ j, Measurable (h j))
    (hindep : IndepFun (fun ω j => ε j ω) (fun ω j => h j ω) μ) (x : Fin d → ℝ) :
    Var[fun ω => ∑ b, hashed ε h x ω b * hashed ε h x ω b; μ] =
      variance (fun ω => (∑ i, x i * ε i ω) ^ 2) μ := by
  have hcoll : ∀ j k, j ≠ k → μ.real {ω | h j ω = h k ω} = 1 / (1 : ℕ) := by
    intro j k _
    have : {ω | h j ω = h k ω} = Set.univ := Set.eq_univ_of_forall fun ω => Subsingleton.elim _ _
    rw [this, probReal_univ]
    norm_num
  rw [variance_inner_hashed hε hsign hmean hfour hh hcoll hindep,
    variance_sq_weightedSum hε hsign hmean hfour x, Nat.cast_one, div_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_ne' Finset.univ j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end MathlibExtTest.Probability.Streaming.FeatureHashing
