/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Proofs of ten conjectures from the OEIS

Statements from Sela Fried, "Proofs of Ten Conjectures From the OEIS", *Journal of Integer
Sequences* 29 (2026), Article 26.1.8
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Fried/fried21.html>).

The two remaining targets are Theorem 14 and Corollary 15 on regions cut by cevians and their
intersection points. The imports include the intersection counts for two fans (Theorem 16 and
Corollary 17) and the region count for two equal fans (Corollary 21). Theorems 18 and 20 and
Corollary 19 stay blocked (see the source audit table).

Proved in `MathlibExt.Combinatorics.Enumerative.FriedAlternatingBinomialIdentity`, which this
module imports: Lemma 1 (`fried_alternating_binomial_identity`) and Theorem 2
(`coeff_diag_trinomial_product_eq_franel`).
Theorem 7 (a binomial sum modulo `4`, `bala_binomial_sum_odd_imp_mod_four`) and Theorem 8
(the Bala–Somos parity conjectures, `bala_somos_partition_parity`) are proved in
`MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour`, which this
module imports.
Lemma 11 is proved in `MathlibExt.Combinatorics.Enumerative.CeilCotSingleton`.
Theorem 13 (A285273) is proved in `MathlibExt.Combinatorics.Enumerative.RepeatingDecimalRatio`.
`exists_sq_near_triangular_beatty_sqrt_two` (triangular numbers near squares along `⌊n√2⌋`) is
proved in `MathlibExt.Combinatorics.Enumerative.TriangularNearSquareBeattySqrtTwo`, which this
module imports.
-/
module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Connected.Clopen
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Enumerative.ArithProgCountDivisorSummatory
public import MathlibExt.Combinatorics.Enumerative.CeilCotSingleton
public import MathlibExt.Combinatorics.Enumerative.FriedAlternatingBinomialIdentity
public import MathlibExt.Combinatorics.Enumerative.RepeatingDecimalRatio
public import MathlibExt.Combinatorics.Enumerative.TriangularNearSquareBeattySqrtTwo
public import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesBalaBinomialSumOddImpModFour
public import MathlibExt.NumberTheory.Digits.DecimalDigitInsertion
public import MathlibExt.Combinatorics.Enumerative.TenOeisConjecturesTwoFanRegionCountDiag
public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersections
public import MathlibExt.Combinatorics.Enumerative.TwoFanIntersectionsDiag

namespace MetaMathlibExt

@[expose] public section

/-- **Zakharov's conjecture on regions cut by cevians.** Let $A$, $B$, $C$ be affinely independent
points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment joining a vertex
of $T$ to a point of the open side opposite it. The regions cut out by cevians
$c_1, \dots, c_n$ are the connected components of the interior of $T$ minus
$c_1 \cup \dots \cup c_n$. Then for every $n \ge 0$, the maximum number of regions cut out by
$n$ cevians (not necessarily distinct) is $\lceil (n+1)(n+2)/3 \rceil$ (A007980).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Theorem 14 (`jis-2026-26.1.8-thm-14`). -/
public theorem_wanted cevian_max_regions (A B C : ℝ × ℝ) (hT : AffineIndependent ℝ ![A, B, C])
    (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    IsGreatest {r : ℕ | ∃ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) ∧
        Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = r}
      ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊

/-- **Zakharov's conjecture on intersection points of cevians.** Let $A$, $B$, $C$ be affinely
independent points of $\mathbb{R}^2$ and $T$ the triangle they span; a cevian is a segment
joining a vertex of $T$ to a point of the open side opposite it. Let $n \ge 0$ and let
$c_1, \dots, c_n$ be cevians such that the interior of $T$ minus $c_1 \cup \dots \cup c_n$ has
exactly $\lceil (n+1)(n+2)/3 \rceil$ connected components. Then the number of points of the
interior of $T$ that lie on $c_i$ and on $c_j$ for some $i \ne j$ is $\lfloor n^2/3 \rfloor$
(A000212).

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Corollary 15 (`jis-2026-26.1.8-cor-15`). -/
public theorem_wanted cevian_max_regions_intersection_count (A B C : ℝ × ℝ)
    (hT : AffineIndependent ℝ ![A, B, C]) (n : ℕ) :
    let T := convexHull ℝ {A, B, C}
    let IsCevian : Set (ℝ × ℝ) → Prop := fun c =>
      (∃ P ∈ openSegment ℝ B C, c = segment ℝ A P) ∨ (∃ P ∈ openSegment ℝ C A, c = segment ℝ B P) ∨
        ∃ P ∈ openSegment ℝ A B, c = segment ℝ C P
    ∀ c : Fin n → Set (ℝ × ℝ), (∀ i, IsCevian (c i)) →
      Nat.card (ConnectedComponents ↥(interior T \ ⋃ i, c i)) = ⌈((n + 1) * (n + 2) : ℚ) / 3⌉₊ →
        {X | X ∈ interior T ∧ ∃ i j, i ≠ j ∧ X ∈ c i ∧ X ∈ c j}.ncard = n ^ 2 / 3

end

end MetaMathlibExt
