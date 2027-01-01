/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Kolmogorov.Conditional
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Symmetry of information for Kolmogorov complexity (wanted)

Optimal conditional decompressors exist. For an optimal conditional decompressor `V`, the
Kolmogorov complexity of the pair description of `x` and `y` equals the conditional complexity of
`x` given `y` plus the complexity of `y`, up to an error term logarithmic in the complexities of
`x` and `y`.
-/

public section

namespace Cslib.Kolmogorov

/-- **Optimal conditional decompressors exist.** There is a partial function $V$ taking a
description and a condition, both binary strings, to a binary string that is an optimal
conditional decompressor: $V$ is partial recursive, and for every partial recursive such function
$D$ there is a natural number $c$ with $K_V(x \mid y) \le K_D(x \mid y) + c$ for all binary strings
$x$ and $y$.

Source: A. Shen, *Around Kolmogorov complexity: basic notions and results*, arXiv:1504.04955v1,
2015, Section 12, Theorem 9 (p. 11). -/
public theorem_wanted exists_isOptimalConditional :
    ∃ V : List Bool → List Bool →. List Bool, IsOptimalConditional V

/-- **Symmetry of information.** Let $K$ be Kolmogorov complexity with respect to the universal
description method, let $\langle x, y\rangle = 1^{|x|} 0 x y$ be the pair description of binary
strings $x$ and $y$, and let $V$ be an optimal conditional decompressor, with
$K(x \mid y) = K_V(x \mid y)$. Then there is a real number $c$ such that for all binary strings
$x$ and $y$ the conditional complexity $K(x \mid y)$ is finite and
$$\bigl|K(\langle x, y\rangle) - K(x \mid y) - K(y)\bigr| \le c \log_2\bigl(K(x) + K(y) + 2\bigr).$$

Source: A. Shen, *Around Kolmogorov complexity: basic notions and results*, arXiv:1504.04955v1,
2015, Section 13, Theorem 11 (p. 12, proof pp. 12–14), stated there with the error term
$O(\log C(x) + \log C(y))$ for any optimal decompressor, any optimal conditional decompressor and
any computable injective encoding of pairs (Section 11, p. 10), and Section 12, Theorem 10(a)
(p. 11), which bounds the conditional complexity of $x$ given $y$ by the complexity of $x$ plus a
constant. -/
public theorem_wanted exists_abs_K_pairDescribe_sub_KGiven_sub_K_le
    {V : List Bool → List Bool →. List Bool} (hV : IsOptimalConditional V) :
    ∃ c : ℝ, ∀ x y : List Bool, KGiven V x y ≠ ⊤ ∧
      |(K (pairDescribe x y) : ℝ) - ((KGiven V x y).toNat : ℝ) - (K y : ℝ)| ≤
        c * Real.logb 2 ((K x : ℝ) + K y + 2)

end Cslib.Kolmogorov
