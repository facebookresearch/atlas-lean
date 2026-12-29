/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Separation of normalized Euclidean directions

In a family of closed Euclidean balls with a common point, take that point as the
origin. If neither of two balls contains the other's center, the center vectors
`x` and `y` satisfy `0 < ‖x‖ < ‖x - y‖` and `0 < ‖y‖ < ‖x - y‖`.

These inequalities keep the two unit directions at least one unit apart in
Euclidean distance, even when the center vectors have different lengths. This
separation lets one study the directions on a single sphere when bounding the
size of the family.

## References

- [Juha Kinnunen, *Real Analysis*, Aalto University, 2026
  (§4.1, Lemma 4.4 on p. 88, its justification and Lemma 4.5 on p. 89)][kinnunen2026real].
-/
