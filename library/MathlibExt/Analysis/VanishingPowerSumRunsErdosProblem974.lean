/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Power sums with infinitely many runs of zeros (Erdős Problem 974)

Erdős Problem 974: let `z_1, …, z_n ∈ ℂ` be a sequence such that `z_1 = 1`. Suppose that the
sequence of `s_k = ∑_{1 ≤ i ≤ n} z_i^k` contains infinitely many `(n - 1)`-tuples of consecutive
values of `s_k` which are all `0`. Then (essentially) `z_j = e(j/n)`, where `e(x) = e^{2πix}`.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import MathlibExt.Analysis.VanishingPowerSumRuns.Interpolation
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Power sums with infinitely many runs of zeros

The proof first establishes the two-run version for tuples with no
distinctness hypothesis. The separation of the two starts is a common
exponent for the entries. Applying the factorization to the later run
ensures a positive start even when the tuple has a single entry.

The even-degree phase is the constant term of the monic polynomial with
these roots. A phase of one would make the distinguished root multiple.
-/

@[expose] public section

namespace MathlibExt.Analysis.VanishingPowerSumRunsErdosProblem974Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #974, https://www.erdosproblems.com/974 (status PROVED
(LEAN)). UnsolvedMath record UM-30007105 (`EP-974`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

'Essentially' is made precise by the classification recorded on erdosproblems.com: for odd `n` the
`z_i` are exactly the `n`-th roots of unity; for even `n` they are the vertices of two regular
`(n/2)`-gons with the same circumscribed circle centred at the origin, that is, since `z_1 = 1`, the
`(n/2)`-th roots of `1` together with the `(n/2)`-th roots of some `c ≠ 1` with `‖c‖ = 1`
(`IsTuranConfiguration`). The numbers are indexed by `Fin (n + 1)`, so that there are `n + 1` of
them and the runs have `n` zeros (`s_k = ⋯ = s_{k+n-1} = 0`), which avoids the empty case. Compared
with the formal-conjectures statement `ErdosProblems/974.lean` (`erdos_974`, equivalent; no code
imported).
-/

/-- The configuration in Tijdeman's theorem, a configuration on the unit circle: if `n` is odd, the
values of `z` are exactly the `n`-th roots of unity; if `n` is even, they are the vertices of two
distinct regular `(n / 2)`-gons inscribed in the unit circle, one of them the `(n / 2)`-th roots of
unity and the other the `(n / 2)`-th roots of some `c ≠ 1` with `‖c‖ = 1`. These are not in general
configurations of roots of unity: for `n = 2` the predicate allows `{1, c}` for any such `c`. For
`n > 0` the prescribed set has exactly `n` elements, so the `z i` are distinct. -/
def IsTuranConfiguration {n : ℕ} (z : Fin n → ℂ) : Prop :=
  (Odd n → Set.range z = {ζ : ℂ | ζ ^ n = 1}) ∧
    (Even n → ∃ c : ℂ, ‖c‖ = 1 ∧ c ≠ 1 ∧
      Set.range z = {ζ : ℂ | ζ ^ (n / 2) = 1} ∪ {ζ : ℂ | ζ ^ (n / 2) = c})

/-- Erdős Problem 974 (Turán's conjecture), for the `n + 1` numbers `z 0, …, z n` (indexed by
`Fin (n + 1)`) with `z 0 = 1`: if infinitely many `k` start a run of `n` consecutive vanishing power
sums `s_k = ⋯ = s_{k+n-1} = 0`, where `s_k = ∑ i, z i ^ k`, then the `z i` form the configuration of
`IsTuranConfiguration`. For `n = 0` the run is empty and the hypothesis holds trivially. -/
def vanishingPowerSumRunsConfiguration : Prop :=
  ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), z 0 = 1 →
    {k : ℕ | ∀ j < n, ∑ i, z i ^ (k + j) = 0}.Infinite → IsTuranConfiguration z

open Polynomial MathlibExt.Analysis.TuranRuns

/-- Two distinct starts already force the configuration, including for the
one-entry tuple whose runs are empty. -/
theorem configuration_of_two_runs {n k l : ℕ} {z : Fin (n + 1) → ℂ}
    (h0 : z 0 = 1) (hk : Run z k) (hl : Run z l) (hkl : k < l) :
    IsTuranConfiguration z := by
  have hu := norm_of_two_runs h0 hk hl hkl
  have hs := nodes_shape h0 hl ((Nat.zero_le k).trans_lt hkl) hu
  constructor
  · intro ho
    ext x
    rw [← nodes_zero_iff, hs.1 ho]
    simp [sub_eq_zero]
  · intro he
    have hshape := hs.2 he
    refine ⟨(nodes z).eval 0, nodes_norm hu, ?_, ?_⟩
    · intro h
      have hn : (D (nodes z)).eval (z 0) ≠ 0 := by
        rw [nodes_D, h0, one_mul]
        exact cofactor_ne h0 hl 0
      apply hn
      rw [h0, hshape, D_mul, h]
      simp
    · ext x
      rw [← nodes_zero_iff, congrArg (Polynomial.eval x) hshape]
      simp [sub_eq_zero, mul_eq_zero]

/--
Resolved true: Tijdeman's published theorem treats distinct `z_1, …, z_N` with `z_1 = 1` (here
`N = n + 1`): already two runs of `N - 1` vanishing power sums force the configuration (the `N`-th
roots of unity for odd `N`, two regular `(N/2)`-gons inscribed in the unit circle for even `N`). The
statement here does not assume distinctness but follows from the distinct case: for `N ≥ 2` every
run starts at a positive index, since `s_0 = N ≠ 0`, and one run with a positive start already
forces the `z_i` to be distinct and nonzero (otherwise its first power sums give a square
Vandermonde system in the distinct nonzero values that would force the value `1` to have weight
`0`); the case `N = 2` is then direct, and Tijdeman's theorem gives the rest. erdosproblems.com/974
lists the problem as proved and credits a proof of the two-run statement without distinctness to Hu,
Tang and Zhang. Source: T. F. Bloom, Erdős Problems, Problem #974, https://www.erdosproblems.com/974
(status PROVED (LEAN)); resolution: R. Tijdeman, On a conjecture of Turán and Erdős, Indag. Math.
(1966), 374-383, for distinct `z_i`, erdosproblems.com/974: true even with two such runs; for odd n
the z_i are the n-th roots of unity, for even n the vertices of two regular (n/2)-gons with the same
circumscribed circle centred at the origin; first proved by Tijdeman, with an independent proof by
Hu, Tang and Zhang in the comments (whose Proposition 1 removes Tijdeman's assumption that the z_i
are distinct), https://www.erdosproblems.com/974.
-/
theorem vanishingPowerSumRunsConfiguration_holds : vanishingPowerSumRunsConfiguration := by
  intro n z h0 hs
  obtain ⟨k, hk, _⟩ := hs.exists_gt 0
  obtain ⟨l, hl, hkl⟩ := hs.exists_gt k
  exact configuration_of_two_runs h0 hk hl hkl

end MathlibExt.Analysis.VanishingPowerSumRunsErdosProblem974Wanted
