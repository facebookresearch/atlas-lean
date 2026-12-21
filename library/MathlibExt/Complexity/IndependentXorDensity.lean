/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **XOR of independent draws has the convolved density.**
Let $p,q$ be nonnegative densities of mean one relative to the uniform law on $n$ bits.
Their normalized convolution is another such density. For every real test its expectation
under this density is the test average on the bitwise XOR of independent draws from
$p$ and $q$. In the sign encoding, XOR is coordinatewise multiplication.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Propositions 1.25–1.26, p. 30. -/
theorem independent_xor_density {n : ℕ} (p q : BoolCube n → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (mp : (𝔼 x, p x) = 1) (mq : (𝔼 y, q y) = 1) :
    (∀ z, 0 ≤ boolConv p q z) ∧ (𝔼 z, boolConv p q z) = 1 ∧
      ∀ test : BoolCube n → ℝ, (𝔼 z, boolConv p q z * test z) =
        𝔼 x, 𝔼 y, p x * q y * test (cubeMul x y) := by
  have law (g : BoolCube n → ℝ) : (𝔼 z, boolConv p q z*g z) =
      𝔼 x, 𝔼 y, p x*q y*g (cubeMul x y) := by
    simp_rw [boolConv,expect_mul]; rw [expect_comm]; apply expect_congr rfl; intro x _
    have shift := expect_comp_cubeMul (fun y => p x*q y*g (cubeMul y x)) x
    simpa only [cubeMul_cubeMul_self,cubeMul_comm x] using shift
  refine ⟨fun z => expect_nonneg fun x _ => mul_nonneg (hp _) (hq _),?_,law⟩
  simpa only [mul_one, ← mul_expect,mq,mp] using law (fun _ => 1)

end BooleanCube
