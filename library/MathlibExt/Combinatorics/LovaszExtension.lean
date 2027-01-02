/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Lovász extension on the unit cube

A single threshold is shared by all coordinates. The value of the extension is the integral
of the set function evaluated on the resulting upper level sets.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LovaszExtensionWanted

open Classical in
/-- **Lovász extension of a set function.** For a finite ground set $E$ and a real set function
$f$ with $f(\emptyset)=0$, its Lovász extension on $[0,1]^E$ is
$$\hat f(x)=\int_0^1 f(\{e\in E : t\le x_e\})\,dt.$$
The integral is with respect to Lebesgue measure and the upper level sets include equality.
All coordinates are compared with the same threshold $t$, not sampled independently.
The condition $f(\emptyset)=0$ is the source normalization and is required by this
interface; the finite-interval integral can be formed without using that proof. No
submodularity assumption is needed.

Source: F. Bach, *Learning with Submodular Functions: A Convex Optimization Perspective*,
[§3.1, Definition 3.1, p. 16](https://arxiv.org/pdf/1111.6453v2#page=18) defines the extension
for normalized set functions. [Proposition 3.1(b),(i), p. 19](https://arxiv.org/pdf/1111.6453v2#page=21)
gives the upper-level integral on the nonnegative orthant and the common uniform-threshold
representation on the cube; part (f) gives its values at characteristic vectors. -/
public noncomputable def lovaszExtension (E : Type*) [Fintype E] (f : Finset E → ℝ)
    (h_empty : f ∅ = 0) :
    {g : (E → Set.Icc (0 : ℝ) 1) → ℝ //
      ∀ x, g x = ∫ t in (0 : ℝ)..1, f (Finset.univ.filter fun e => t ≤ (x e : ℝ))} := by
  clear h_empty
  exact ⟨fun x ↦ ∫ t in (0 : ℝ)..1, f (Finset.univ.filter fun e ↦ t ≤ (x e : ℝ)), fun _ ↦ rfl⟩

end MathlibExt.Combinatorics.LovaszExtensionWanted
