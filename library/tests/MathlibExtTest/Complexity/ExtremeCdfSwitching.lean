/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExtremeCdfSwitching
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set

example (F G : ℕ → ℝ) (n : ℕ) (f : Monotone F) (g : Monotone G)
    (hf : ∀ i,F i∈Icc (0:ℝ) 1) (hg : ∀ i,G i∈Icc (0:ℝ) 1)
    (endp : ∀ i≥n,F i=1 ∧ G i=1) (h₀ : F 0<G 0) (h₁ : F 1<G 1) (sep : G 0≤F 1) :
    ∃ a b : ℕ → ℝ,Monotone a ∧ Monotone b ∧ (∀ i,a i*b i=F i*G i) ∧
      (a,b)≠(fun i => min (F i) (G i),fun i => max (F i) (G i)) ∧
      (a,b)≠(fun i => max (F i) (G i),fun i => min (F i) (G i)) := by
  obtain ⟨a,b,fit,h,k⟩ := (extreme_cdf_switching n F G f g hf hg endp).2 0
    (by simpa [min_eq_left h₁.le,max_eq_right h₀.le] using sep)
    ⟨0,le_rfl,by simpa [min_eq_left h₀.le,max_eq_right h₀.le] using h₀⟩
    ⟨1,by decide,by simpa [min_eq_left h₁.le,max_eq_right h₁.le] using h₁⟩
  exact ⟨a,b,fit.1.1,fit.2.1.1,fun i => (fit.2.2 i).1,h,k⟩
