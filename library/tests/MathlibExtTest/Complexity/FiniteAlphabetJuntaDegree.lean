/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteAlphabetJuntaDegree
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open Classical in
example {A B : Type} [Fintype A] [Finite B] [Nonempty A]
    (p : A → ℝ) (b : Module.Basis B ℝ (A → ℝ)) (zero : B) (unit : ∀ a, b zero a = 1)
    (orth : ∀ i j, (∑ x, p x * b i x * b j x) = if i = j then 1 else 0) (f : (Fin 3 → A) → ℝ) :=
  (finite_alphabet_junta_degree p b zero unit orth 3 1 f).2
