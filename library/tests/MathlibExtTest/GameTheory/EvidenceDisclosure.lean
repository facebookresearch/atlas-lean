/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvidenceDisclosure
import Mathlib.Tactic

/-! # Tests for the disclosure of evidence to a judge

The first examples take three equally likely types of qualities $0$, $1$ and $2$ and an advocate
that surely has evidence; the prior probabilities $1/3$ are positive and the silent sets $\{0\}$
and $\{0, 1\}$ are nonempty, as the characterization of equilibria assumes. Silence of the lowest
type with the estimate $0$ is an equilibrium, while silence of the two lowest types is not,
whatever the estimate. The last examples take Dye's model with quality uniform on $[0, 1]$ and no
evidence with probability $\varepsilon = 1/4$, then $\varepsilon = 1/2$, both in $(0, 1)$ as the
characterization of thresholds assumes: for $\varepsilon = 1/4$ the estimate after silence at the
threshold $1/3$ is $1/3$, and $1/3$ is the unique equilibrium threshold; for $\varepsilon = 1/2$
the unique equilibrium threshold is $\sqrt{2} - 1$. -/

open MathlibExt.GameTheory.EvidenceDisclosure

namespace MathlibExtTest.GameTheory.EvidenceDisclosure

/-- With three equally likely types of qualities $0$, $1$ and $2$, silence of the lowest type with
the estimate $0$ is an equilibrium. -/
example : IsDisclosureEquilibrium (fun _ : Fin 3 => (1 : ℝ) / 3) (fun i => (i : ℝ)) {0} 0 := by
  rw [isDisclosureEquilibrium_iff (fun _ => by norm_num) (Finset.singleton_nonempty 0)]
  intro i hi
  rw [Finset.mem_singleton] at hi
  subst hi
  exact ⟨by simp, fun j => by positivity⟩

/-- With three equally likely types of qualities $0$, $1$ and $2$, silence of the two lowest types
is an equilibrium for no estimate after silence. -/
example (a : ℝ) :
    ¬ IsDisclosureEquilibrium (fun _ : Fin 3 => (1 : ℝ) / 3) (fun i => (i : ℝ)) {0, 1} a := by
  rw [isDisclosureEquilibrium_iff (fun _ => by norm_num) (by simp)]
  intro h
  have h0 := (h 0 (by simp)).1
  have h1 := (h 1 (by simp)).1
  norm_num at h0 h1
  linarith

/-- In Dye's model with no evidence with probability $1/4$, the estimate after silence at the
threshold $1/3$ is $1/3$. -/
example : dyeMean (1 / 4) (1 / 3) = 1 / 3 := by
  rw [dyeMean, integral_id, integral_id]
  norm_num

/-- In Dye's model with no evidence with probability $1/4$, the threshold $1/3$ is an equilibrium,
and it is the only one. -/
example : IsDyeEquilibrium (1 / 4) (1 / 3) ∧ ∀ t, IsDyeEquilibrium (1 / 4) t → t = 1 / 3 := by
  have hs : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := isDyeEquilibrium_iff (ε := 1 / 4) (by norm_num) (by norm_num)
  rw [hs] at h
  refine ⟨(h _).2 (by norm_num), fun t ht => ?_⟩
  rw [(h t).1 ht]
  norm_num

/-- In Dye's model with no evidence with probability $1/2$, the unique equilibrium threshold is
$\sqrt{2} - 1$. -/
example : IsDyeEquilibrium (1 / 2) (√2 - 1) ∧ ∀ t, IsDyeEquilibrium (1 / 2) t → t = √2 - 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have hs : √(1 / 2 : ℝ) = √2 / 2 := by
    rw [show (1 / 2 : ℝ) = (√2 / 2) ^ 2 by rw [div_pow, h2]; norm_num, Real.sqrt_sq (by positivity)]
  have he : √2 / 2 / (1 + √2 / 2) = √2 - 1 := by
    rw [div_eq_iff (by positivity)]
    nlinarith
  have h := isDyeEquilibrium_iff (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [hs, he] at h
  exact ⟨(h _).2 rfl, fun t ht => (h t).1 ht⟩

end MathlibExtTest.GameTheory.EvidenceDisclosure
