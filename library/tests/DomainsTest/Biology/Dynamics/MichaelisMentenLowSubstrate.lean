/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MichaelisMentenLowSubstrate
import Domains.Biology.Dynamics.MichaelisMenten.Trajectories

/-!
# Tests for pseudo-first-order Michaelis–Menten kinetics at low substrate

All examples except the two on the infimum take `k₁ = k₋₁ = k₂ = e₀ = 1`, so `K_S = 1`, `K_M = 2`,
`K = 1` and `(K_M - e₀)² + 4 K_S e₀ = 5`:

* the rates are `(3 ∓ √5)/2`; their sum is `3` and their product `1` (minus the trace and the
  determinant of the matrix of the linear system), and the slow rate is positive and below the fast
  one;
* for `s₀ = 1/2` the explicit pair starts at `(1/2, 0)`, and its substrate and complex are positive
  at `t = 1`;
* non-vacuity: a Michaelis–Menten solution with `(s, c, e)(0) = (1/2, 0, 1)` exists, and for all
  `t ≥ 0` its substrate lies between the lower and upper substrates, `|s - s*| ≤ 3/4` and
  `|c - c*| ≤ 1/2`;
* the uniform-error theorem, for the one-point parameter set `{(1, 1, 1, 1)}`, gives a constant `C`
  with `|(s - s*)/s₀| ≤ C s₀` for every `s₀ ∈ (0, 1/2]`, every Michaelis–Menten solution with
  `(s, c, e)(0) = (s₀, 0, 1)` and all `t ≥ 0`;
* the infimum of `k₂/k₁` over the empty parameter set is `0`, and over a nonempty compact parameter
  set with positive coordinates it is attained;
* the timescale statement gives `1/3 ≤ (3 - √5)/2 ≤ 13/27` (here `ε = 4/9`), and the matrix of the
  linear system maps `(1 + √5, 2)` to `-(3 - √5)/2` times itself.
-/

open Real

namespace DomainsTest.Biology.Dynamics.MichaelisMentenLowSubstrate

open MathlibExt.Biology.Dynamics.MichaelisMenten
open Domains.Biology.Dynamics.MichaelisMentenLowSubstrate

private lemma michaelisConstant_one : michaelisConstant 1 1 1 = 2 := by
  rw [michaelisConstant]
  norm_num

/-! ### The rates -/

example : slowRate 1 1 2 1 = (3 - √5) / 2 := by
  norm_num [slowRate_def]
  ring

example : fastRate 1 1 2 1 = (3 + √5) / 2 := by
  norm_num [fastRate_def]
  ring

/-- With $k_1 = 1$, $K_S = 1$, $K_M = 2$ and $e_0 = 1$, the two rates add up to $3$ and multiply to
$1$; these are minus the trace and the determinant of the matrix
$\begin{pmatrix} -1 & 1 \\ 1 & -2 \end{pmatrix}$ of the linear system. -/
example : slowRate 1 1 2 1 + fastRate 1 1 2 1 = 3 ∧ slowRate 1 1 2 1 * fastRate 1 1 2 1 = 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · norm_num [slowRate_def, fastRate_def]
    ring
  · norm_num [slowRate_def, fastRate_def]
    nlinarith [h5]

example : 0 < slowRate 1 (1 / 1) (michaelisConstant 1 1 1) 1 ∧
    slowRate 1 (1 / 1) (michaelisConstant 1 1 1) 1 <
      fastRate 1 (1 / 1) (michaelisConstant 1 1 1) 1 :=
  slowRate_pos_lt_fastRate one_pos one_pos one_pos one_pos

/-! ### The explicit pair -/

example : linearSubstrate 1 1 2 1 (1 / 2) 0 = 1 / 2 ∧ linearComplex 1 1 2 1 (1 / 2) 0 = 0 := by
  have h := (isLinearSolution_explicit (k₂ := 1) one_pos one_pos one_pos (1 / 2)).2
  rwa [michaelisConstant_one, div_one] at h

/-- With $k_1 = 1$, $K_S = 1$, $K_M = 2$, $e_0 = 1$ and $s_0 = 1/2$, the explicit complex is
positive at $t = 1$. -/
example : 0 < linearComplex 1 1 2 1 (1 / 2) 1 := by
  have h5 : (0 : ℝ) < √5 := by positivity
  rw [linearComplex_def]
  norm_num [slowRate_def, fastRate_def]
  linarith

/-- With $k_1 = 1$, $K_S = 1$, $K_M = 2$, $e_0 = 1$ and $s_0 = 1/2$, the explicit substrate is
positive at $t = 1$. -/
example : 0 < linearSubstrate 1 1 2 1 (1 / 2) 1 := by
  have h5 : (1 : ℝ) < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [linearSubstrate_def]
  norm_num
  apply add_pos <;> apply mul_pos <;> first | linarith | positivity

/-! ### Non-vacuity of the comparison theorems -/

example : ∃ s c e p : ℝ → ℝ, IsSolution 1 1 1 s c e p ∧ s 0 = 1 / 2 ∧ c 0 = 0 ∧ e 0 = 1 ∧
    ∀ t, 0 ≤ t →
      (linearSubstrate 1 1 (2 + 1 / 2) 1 (1 / 2) t ≤ s t ∧
        s t ≤ linearSubstrate 1 (1 + 1 / 2) 2 1 (1 / 2) t) ∧
      |s t - linearSubstrate 1 1 2 1 (1 / 2) t| ≤ 3 / 4 ∧
      |c t - linearComplex 1 1 2 1 (1 / 2) t| ≤ 1 / 2 := by
  obtain ⟨s, c, e, p, h, hs, hc, he, -, -, -, -, -⟩ :=
    exists_isSolution_nonneg (k₁ := 1) (kb := 1) (k₂ := 1) zero_le_one zero_le_one zero_le_one
      (s₀ := 1 / 2) (c₀ := 0) (e₀ := 1) (p₀ := 0) (by norm_num) le_rfl zero_le_one le_rfl
  refine ⟨s, c, e, p, h, hs, hc, he, fun t ht => ?_⟩
  have hw := (sandwich one_pos one_pos one_pos one_pos (by norm_num) h hs hc he ht).1
  have hb := abs_sub_explicit_le one_pos one_pos one_pos one_pos (by norm_num) (by norm_num) h hs
    hc he ht
  simp only [michaelisConstant_one, div_one] at hw hb
  norm_num at hb
  exact ⟨hw, hb⟩

example : ∃ C : ℝ, ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ 1 / 2 →
    ∀ s c e p : ℝ → ℝ, IsSolution 1 1 1 s c e p → s 0 = s₀ → c 0 = 0 → e 0 = 1 →
      ∀ t, 0 ≤ t → |(s t - linearSubstrate 1 1 2 1 s₀ t) / s₀| ≤ C * s₀ := by
  obtain ⟨C, hC⟩ := exists_uniform_error {![1, 1, 1, 1]} isCompact_singleton (by
    intro π hπ i
    rw [Set.mem_singleton_iff] at hπ
    subst hπ
    fin_cases i <;> norm_num)
  refine ⟨C, fun s₀ hs₀ hs₀' s c e p h hs hc he t ht => ?_⟩
  have hK : sInf ((fun π : Fin 4 → ℝ => π 3 / π 1) '' {![1, 1, 1, 1]}) = 1 := by
    simp
  have := (hC ![1, 1, 1, 1] rfl s₀ hs₀ (by rw [hK]; linarith) s c e p (by simpa using h) hs hc
    (by simpa using he) t ht).1
  simpa [michaelisConstant_one] using this

/-- For the empty set of parameter vectors $\pi = (e_0, k_1, k_{-1}, k_2)$, the infimum of
$k_2/k_1$ over it is $0$. -/
example : sInf ((fun π : Fin 4 → ℝ => π 3 / π 1) '' (∅ : Set (Fin 4 → ℝ))) = 0 := by
  simp

/-- For a nonempty compact set $M \subseteq \mathbb{R}^4$ of parameter vectors
$\pi = (e_0, k_1, k_{-1}, k_2)$ with all coordinates positive, the infimum of $k_2/k_1$ over $M$
is attained at a point of $M$. -/
example (M : Set (Fin 4 → ℝ)) (hM : IsCompact M) (hne : M.Nonempty)
    (hpos : ∀ π ∈ M, ∀ i, 0 < π i) :
    ∃ π ∈ M, π 3 / π 1 = sInf ((fun π : Fin 4 → ℝ => π 3 / π 1) '' M) := by
  have hf : ContinuousOn (fun π : Fin 4 → ℝ => π 3 / π 1) M :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun π hπ => (hpos π hπ 1).ne'
  obtain ⟨π, hπ, hmin⟩ := hM.exists_isMinOn hne hf
  have hleast : IsLeast ((fun π : Fin 4 → ℝ => π 3 / π 1) '' M) (π 3 / π 1) := by
    refine ⟨⟨π, hπ, rfl⟩, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact hmin hσ
  exact ⟨π, hπ, hleast.csInf_eq.symm⟩

/-! ### Timescale separation -/

example : 1 / 3 ≤ (3 - √5) / 2 ∧ (3 - √5) / 2 ≤ 13 / 27 := by
  have h := (timescale_separation (k₁ := 1) (kb := 1) (k₂ := 1) (e₀ := 1) one_pos one_pos one_pos
    one_pos).1
  simp only [michaelisConstant_one, div_one] at h
  have hr : slowRate 1 1 2 1 = (3 - √5) / 2 := by
    norm_num [slowRate_def]
    ring
  rw [hr] at h
  norm_num at h
  exact h

example : substrateRate 1 1 (1 + √5) 2 1 = -((3 - √5) / 2) * (1 + √5) ∧
    complexRate 1 1 1 (1 + √5) 2 1 = -((3 - √5) / 2) * 2 := by
  have h := (timescale_separation (k₁ := 1) (kb := 1) (k₂ := 1) (e₀ := 1) one_pos one_pos one_pos
    one_pos).2.1
  have hr : slowRate 1 1 2 1 = (3 - √5) / 2 := by
    norm_num [slowRate_def]
    ring
  simp only [michaelisConstant_one, div_one, hr] at h
  norm_num at h ⊢
  exact h

end DomainsTest.Biology.Dynamics.MichaelisMentenLowSubstrate
