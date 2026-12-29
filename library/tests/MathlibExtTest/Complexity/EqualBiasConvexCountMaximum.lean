/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EqualBiasConvexCountMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {n : ℕ} (hn : 0<n) (q : ℝ) (hq : q∈Set.Icc (0:ℝ) 1) (p : Fin n → ℝ)
    (ok : ∀ i,p i∈Set.Icc (0:ℝ) 1) (mass : (∑ i,p i)=n*q) (ne : p≠fun _ => q) :
    let J := fun t : Fin n → ℝ => ∑ S : Finset (Fin n),
      (∏ i,if i∈S then t i else 1-t i)*(S.card:ℝ)^2
    J p<J (fun _ => q) := by
  intro J; let f := fun j : ℕ => (j:ℝ)^2
  have curv j : 2*f (j+1)<f j+f (j+2) := by dsimp only [f]; push_cast; linarith
  obtain ⟨le,crit⟩ := equal_bias_convex_count_maximum hn q hq f (fun k => (curv k).le)
  exact lt_of_le_of_ne (le _ ⟨ok,mass⟩) (fun eq => ne ((crit curv _ ⟨ok,mass⟩).mp eq))
