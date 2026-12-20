/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.WeightedUncoveredSet

/-!
# Tests for weighted uncovered sets

* In the Condorcet cycle of three voters on three candidates (voter $i$ ranks
  $i \succ i + 1 \succ i + 2$, mod $3$), candidate $0$ lies in the $\varphi$-weighted uncovered
  set: two voters rank $0$ above $1$, and two voters rank $1$ above $2$.
* Rules selecting from the $\varphi$-weighted uncovered set have distortion at most $2 + \sqrt 5$,
  and for $\lambda = \varphi$ some election has such a rule with distortion above $4$.
-/

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle

private theorem sqrt_five_lt : √5 < 7 / 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem two_lt_sqrt_five : 2 < √5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- In the Condorcet cycle, candidate $0$ lies in the $\varphi$-weighted uncovered set. -/
example : (0 : Fin 3) ∈ weightedUncoveredSet condorcetProfile ((√5 - 1) / 2) := by
  have h1 := sqrt_five_lt
  have h2 := two_lt_sqrt_five
  intro b hb
  have hb' : b = 1 ∨ b = 2 := by
    fin_cases b <;> simp_all
  rcases hb' with rfl | rfl
  · left
    rw [condorcet_card01]
    norm_num
    linarith
  · right
    refine ⟨1, by decide, by decide, ?_, ?_⟩
    · rw [condorcet_card01]
      norm_num
      linarith
    · rw [condorcet_card12]
      norm_num
      linarith

/-- Rules selecting from the $\varphi$-weighted uncovered set, for three voters and three
candidates, have distortion at most $2 + \sqrt 5$. -/
example (f : Profile (Fin 3) (Fin 3) → Fin 3)
    (hf : ∀ σ, f σ ∈ weightedUncoveredSet σ ((√5 - 1) / 2)) :
    distortion f ≤ ENNReal.ofReal (2 + √5) :=
  (weightedUncoveredSet_nonempty_and_distortion_le (V := Fin 3) (C := Fin 3)).2.1 f hf

/-- For $\lambda = \varphi$, some election has a rule selecting from the weighted uncovered set
with distortion above $4$. -/
example : ∃ (V' : Type) (_ : Fintype V') (f : Profile (Fin 3) V' → Fin 3),
    (∀ σ, f σ ∈ weightedUncoveredSet σ ((√5 - 1) / 2)) ∧ ENNReal.ofReal 4 < distortion f := by
  have h1 := sqrt_five_lt
  have h2 := two_lt_sqrt_five
  exact (weightedUncoveredSet_nonempty_and_distortion_le (V := Fin 3) (C := Fin 3)).2.2.2 _
    ⟨by linarith, by linarith⟩ 4 (by linarith)

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
