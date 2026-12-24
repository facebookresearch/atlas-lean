/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Asymmetric tropical Fermat–Weber sets: target statements

Target statements about the asymmetric tropical Fermat–Weber set `FW(V)` of Comăneci and Joswig:
the converse of even splitting, the polytrope form of `FW(V)`, its dimension bound and strong
duality with the transportation problem.
-/

public section

namespace WantedExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber

open MathlibExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber

/-- A point `u` of the hyperplane `H` of coordinate sum zero that evenly splits the sites lies in
the Fermat–Weber set `FW(V)`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 15 (p. 11). -/
public theorem_wanted mem_fermatWeberSet_of_evenlySplits {ι : Type*} [Fintype ι] {m : ℕ}
    (v : Fin m → ι → ℝ) {u : ι → ℝ} (hu : u ∈ zeroSumHyperplane ι) (h : EvenlySplits v u) :
    u ∈ fermatWeberSet v

/-- With at least one site, the Fermat–Weber set `FW(V)` is a bounded polytrope in the hyperplane
`H` of coordinate sum zero. The hypothesis `0 < m` excludes the empty family of sites, for which
every point of `H` minimizes the empty sum.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 4 (p. 6). -/
public theorem_wanted isBoundedPolytrope_fermatWeberSet {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 0 < m) (v : Fin m → ι → ℝ) : IsBoundedPolytrope (fermatWeberSet v)

/-- For `m` sites in `ℝ^ι` with `n ≥ 1` coordinates, the dimension of the Fermat–Weber set
`FW(V)`, that of its affine span, is at most `gcd(m, n) - 1`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 7 (p. 7). -/
public theorem_wanted finrank_vectorSpan_fermatWeberSet_add_one_le {ι : Type*} [Fintype ι]
    [Nonempty ι] {m : ℕ} (v : Fin m → ι → ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (fermatWeberSet v)) + 1 ≤ Nat.gcd m (Fintype.card ι)

/-- If the number `m` of sites and the number `n` of coordinates are coprime, the Fermat–Weber set
`FW(V)` has at most one point.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), Theorem 7 (p. 7). -/
public theorem_wanted fermatWeberSet_subsingleton_of_coprime {ι : Type*} [Fintype ι] {m : ℕ}
    (v : Fin m → ι → ℝ) (h : Nat.Coprime m (Fintype.card ι)) : (fermatWeberSet v).Subsingleton

/-- Strong duality between the Fermat–Weber linear program (4) and the transportation problem (5):
for every point `u` of the Fermat–Weber set `FW(V)` there is `y ≥ 0` with row sums `n` (one row
per site) and column sums `m` (one column per coordinate) and
`∑ₛⱼ yₛⱼ vₛⱼ = n ∑ₛ maxⱼ (vₛⱼ - uⱼ)`.

Source: A. Comăneci and M. Joswig, *Tropical medians by transportation*, arXiv:2205.00036v2
(2023), linear programs (4) (p. 6) and (5) (p. 9) and the proof of Theorem 15 (p. 11). -/
public theorem_wanted exists_transportPlan_of_mem_fermatWeberSet {ι : Type*} [Fintype ι]
    {m : ℕ} (v : Fin m → ι → ℝ) {u : ι → ℝ} (hu : u ∈ fermatWeberSet v) :
    ∃ y : Fin m → ι → ℝ, (∀ s j, 0 ≤ y s j) ∧ (∀ s, ∑ j, y s j = Fintype.card ι) ∧
      (∀ j, ∑ s, y s j = m) ∧ ∑ s, ∑ j, y s j * v s j = Fintype.card ι * ∑ s, ⨆ j, (v s j - u j)

end WantedExt.Combinatorics.Optimization.AsymmetricTropicalFermatWeber
