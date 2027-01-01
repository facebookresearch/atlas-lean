/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Kolmogorov.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Conditional Kolmogorov complexity

A *conditional decompressor* is a partial function `D` taking a description `p` and a condition
`y`, both binary strings, to a binary string. The complexity `KGiven D x y` of `x` given `y` with
respect to `D` is the length of a shortest description of `x` under the condition `y`, and `⊤`
when there is none. A partial recursive conditional decompressor `V` is optimal
(`IsOptimalConditional V`) when it is beaten by no partial recursive conditional decompressor by
more than an additive constant.

## Main definitions

- `KGiven`, `IsOptimalConditional`.

## Main results

- `KGiven_eq`, `isOptimalConditional_iff`: the two definitions unfolded, for use in other
  modules.

## References

* A. Shen, *Around Kolmogorov complexity: basic notions and results*, arXiv:1504.04955v1, 2015,
  Section 12.
-/

public section

set_option autoImplicit false

namespace Cslib.Kolmogorov

/-- **Conditional complexity with respect to a conditional decompressor.** Let $D$ be a partial
function taking a description $p$ and a condition $y$, both binary strings, to a binary string.
For binary strings $x$ and $y$, the complexity $K_D(x \mid y)$ of $x$ given $y$ with respect to
$D$ is the least length $|p|$ of a binary string $p$ such that $D(p, y)$ is defined and equals
$x$, and $K_D(x \mid y) = \infty$ when there is no such $p$.

Source: A. Shen, *Around Kolmogorov complexity: basic notions and results*, arXiv:1504.04955v1,
2015, Section 12 (the definition of $C_D(x \mid y)$, p. 11). -/
noncomputable def KGiven (D : List Bool → List Bool →. List Bool) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : x ∈ D p y), (p.length : ℕ∞)

/-- **Optimal conditional decompressors.** A partial function $V$ taking a description and a
condition, both binary strings, to a binary string is an optimal conditional decompressor when
$V$ is partial recursive and for every partial recursive such function $D$ there is a natural
number $c$ with $K_V(x \mid y) \le K_D(x \mid y) + c$ for all binary strings $x$ and $y$, where
$K_D(x \mid y)$ is the conditional complexity `KGiven D x y`.

Source: A. Shen, *Around Kolmogorov complexity: basic notions and results*, arXiv:1504.04955v1,
2015, Section 12 (the definition of conditional decompressors and Theorem 9, p. 11). -/
def IsOptimalConditional (V : List Bool → List Bool →. List Bool) : Prop :=
  Partrec₂ V ∧ ∀ D : List Bool → List Bool →. List Bool, Partrec₂ D →
    ∃ c : ℕ, ∀ x y : List Bool, KGiven V x y ≤ KGiven D x y + c

/-- **Unfolding the conditional complexity.** Let $D$ be a partial function taking a description
and a condition, both binary strings, to a binary string, and let $x$ and $y$ be binary strings.
Then $K_D(x \mid y)$ is the infimum, in $\mathbb{N} \cup \{\infty\}$, of the lengths $|p|$ of
the binary strings $p$ such that $D(p, y)$ is defined and equals $x$.

Source: derived here. -/
theorem KGiven_eq (D : List Bool → List Bool →. List Bool) (x y : List Bool) :
    KGiven D x y = ⨅ (p : List Bool) (_ : x ∈ D p y), (p.length : ℕ∞) := by
  rw [KGiven]

/-- **Unfolding optimality of a conditional decompressor.** A partial function $V$ taking a
description and a condition, both binary strings, to a binary string is an optimal conditional
decompressor exactly when $V$ is partial recursive and for every partial recursive such function
$D$ there is a natural number $c$ with $K_V(x \mid y) \le K_D(x \mid y) + c$ for all binary strings
$x$ and $y$.

Source: derived here. -/
theorem isOptimalConditional_iff (V : List Bool → List Bool →. List Bool) :
    IsOptimalConditional V ↔ Partrec₂ V ∧ ∀ D : List Bool → List Bool →. List Bool, Partrec₂ D →
      ∃ c : ℕ, ∀ x y : List Bool, KGiven V x y ≤ KGiven D x y + c :=
  Iff.rfl

end Cslib.Kolmogorov
