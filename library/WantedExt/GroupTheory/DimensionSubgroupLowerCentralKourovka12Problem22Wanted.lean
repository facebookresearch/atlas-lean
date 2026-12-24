/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Dimension subgroups modulo the lower central series (Kourovka Notebook Problem 12.22)

Kourovka Notebook, Archive of Solved Problems, Problem 12.22 (N. D. Gupta, Yu. V. Kuz'min): let
`Δ(G)` be the augmentation ideal of `ℤG` and `D_n(G) = G ∩ (1 + Δⁿ(G)) ⊇ γ_n(G)`. (a) Is `D_n(G) /
γ_n(G)` central in `G / γ_n(G)`? (b) Does `D_n(G) / γ_n(G)` have exponent dividing 2?

Proved targets (`dimensionQuotientCentral_refuted`) are re-exported via the module header
above.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.Ideal.Operations
public import MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22DimensionQuotientCentralRefuted

@[expose] public section

namespace MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.22 (N. D.
Gupta, Yu. V. Kuz'min). UnsolvedMath record UM-00700841 (`KOU-12.22`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

`Δ(G)` is the `ℤ`-span of the `g - 1` in `MonoidAlgebra ℤ G` and `Δⁿ` its `n`-th power as a
`ℤ`-submodule, the span of `n`-fold products, which is the two-sided ideal power. `γ_n(G)` is `(⊤ :
Subgroup G).lowerCentralSeries (n - 1)` and `n ≥ 1`. Centrality and exponent 2 are stated
elementwise, without quotients: commutators `x g x⁻¹ g⁻¹` and squares `x²` of `x ∈ D_n(G)` lie in
`γ_n(G)`.
-/

/-- **Gupta–Kuz'min exponent question (Kourovka 12.22(b)).** The statement that for every group
$G$, every $n \ge 1$ and every element $x$ of the $n$-th dimension subgroup $D_n(G)$, the square
$x^2$ lies in $\gamma_n(G)$, the $n$-th term of the lower central series of $G$, indexed so that
$\gamma_1(G) = G$ and $\gamma_{k+1}(G) = [\gamma_k(G), G]$. Equivalently, the image of $D_n(G)$ in
$G/\gamma_n(G)$ has exponent dividing $2$. -/
def dimensionQuotientExponentTwo : Prop :=
  ∀ (G : Type) [Group G] (n : ℕ), 1 ≤ n → ∀ x : G, MemDimensionSubgroup n x →
    x ^ 2 ∈ (⊤ : Subgroup G).lowerCentralSeries (n - 1)

/--
**Dimension quotients need not have exponent dividing 2.** There exist a group $G$, an integer
$n \ge 1$ and an element $x$ of the $n$-th dimension subgroup $D_n(G)$ such that $x^2$ does not lie
in $\gamma_n(G)$, the $n$-th term of the lower central series of $G$ (indexed so that
$\gamma_1(G) = G$). That is, the answer to Kourovka Problem 12.22(b) is negative: the image of
$D_n(G)$ in $G/\gamma_n(G)$ need not have exponent dividing $2$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.22 (N. D.
Gupta, Yu. V. Kuz'min); resolution: N. D. Gupta and Yu. V. Kuz'min, J. Pure Appl. Algebra 104, no. 1
(1995), 191-197 (part a); L. Bartholdi and R. Mikhailov, J. Topology 16, no. 2 (2023), 822-853 (part
b), Kourovka Archive, Problem 12.22: "a) No, not always; moreover, `D_n(G)/γ_n(G)` need not be
contained in any term of the upper central series of `G/γ_n(G)` with fixed number" and "b) No, not
always", https://arxiv.org/abs/1401.0300v49.
-/
public theorem_wanted dimensionQuotientExponentTwo_refuted : ¬ dimensionQuotientExponentTwo

end MathlibExt.GroupTheory.DimensionSubgroupLowerCentralKourovka12Problem22Wanted
