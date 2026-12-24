/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.PermutationCompletion.Boundary
import Mathlib.Tactic

/-! # Marked completions, finite observations and missing inverse coordinates -/

noncomputable section
open Set Function Filter Topology UniformSpace Topology.PermutationCompletion
namespace PermutationCompletionTest
local notation "P" => Equiv.Perm ℕ
local notation "B" => ℕ → ℕ
local notation "J" => {f : ℕ → ℕ // Injective f}
attribute [local instance] PiNat.metricSpaceNatNat forward

example (p q r : P) : dist (r * p) (r * q) = dist p q := left_dist ..
example (p q : P) (n : ℕ) : dist p q ≤ (1 / 2 : ℝ)^n ↔ ∀ i < n, p i = q i := forward_prefix ..
example (p : P) : forward_chart (p : Completion P) = mark p := chart_read p
example (p : P) : forward_chart.symm (mark p) = (p : Completion P) := inverse_read p
example (x y : Completion P) : dist (forward_chart x) (forward_chart y) = dist x y :=
  forward_chart.dist_eq x y
example : DenseRange mark := dense_mark
example : closure (range (fun p : P => (p : B))) = {f : B | Injective f} := closure_permutations
example (n i : ℕ) (h : i < n) : cycle n i = i + 1 := cycle_inside n i h
example (n : ℕ) : cycle n n = 0 := cycle_end n
example (n i : ℕ) (h : n < i) : cycle n i = i := cycle_outside n i h
example (n : ℕ) : (cycle n).symm 0 = n := inv_zero n
example : CauchySeq cycle := escaping_inverse.1
example : ¬ CauchySeq (fun n => (cycle n).symm) := escaping_inverse.2.2
example : ¬ CompleteSpace P := successor_limit.2.2
example : letI := bilateral; CompleteSpace P := bilateral_complete.1
example : letI := bilateral; ¬ CauchySeq cycle := cycles_not_bilateral
example : Continuous (fun p : P => p.symm) ∧ ¬ UniformContinuous (fun p : P => p.symm) :=
  inversion_test
example (u : ℕ → P) : CauchySeq u ↔ ∀ i, ∃ v, ∀ᶠ n in atTop, u n i = v := (stabilization u).1
example (u : ℕ → P) (f : B) (lim : Tendsto (fun n => feed (u n)) atTop (𝓝 f)) (y : ℕ) :
    Tendsto (fun n => (u n).symm y) atTop atTop ↔ y ∉ range f := inverse_escape lim y
example (f : J) : ∃ u : ℕ → P, (∀ n, {i | u n i ≠ i}.Finite) ∧
    Tendsto (fun n => mark (u n)) atTop (𝓝 f) := finitary_approx f
example (f : J) : (∃ g : J → B, (∀ p, g (mark p) = feed p.symm) ∧ ContinuousAt g f) ↔
    Surjective f.val := extension_at f

end PermutationCompletionTest
