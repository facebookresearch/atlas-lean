/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.HurwitzQuaternionGreedy
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedyNeNormPreimage
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
public import MathlibExt.NumberTheory.HurwitzNormCountAsymptotic
public import MathlibExt.NumberTheory.HurwitzDisjointProgressions
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds

/-!
# Avoiding 3-term geometric progressions in Hurwitz quaternions: wishlist

Source: Megumi Asada, Bruce Fang, Eva Fourakis, Sarah Manski, Nathan McNew, Steven J. Miller,
Gwyneth Moreland, Ajmain Yamin, and Sindy Xin Zhang, *Avoiding 3-Term Geometric Progressions
in Hurwitz Quaternions*, Journal of Integer Sequences 27 (2024), Article 24.7.7
(arXiv:1807.07605).

The remaining statements concern the upper density of a union of norm intervals, disjoint
geometric progressions with a common ratio of norm two, and quaternions of square norm that
are not a Hurwitz unit times a square. Here `S(N)` consists of nonzero Hurwitz quaternions
of norm at most `N`; the upper density uses the limsup of the proportions in `S(N)`.
-/

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))
set_option quotPrecheck false in
/-- `A ⊆ Q_Hur` contains no triple `(a, ar, ar²)` with `a, r ≠ 0` and `r` a non-unit. -/
local notation "GPFree" A:max => A ⊆ 𝐇 ∧ ∀ a ∈ 𝐇, ∀ r ∈ 𝐇, a ≠ 0 → r ≠ 0 →
  Quaternion.normSq r ≠ 1 → ¬ (a ∈ A ∧ a * r ∈ A ∧ a * r ^ 2 ∈ A)
set_option quotPrecheck false in
/-- `Gq` is the quaternion greedy set `G₃*(Q_Hur ∖ {0})`, pinned by its defining recursion. -/
local notation "IsQuaternionGreedy" Gq:max => ∀ q : Quaternion ℚ, q ∈ Gq ↔
  (q ∈ 𝐇 ∧ q ≠ 0 ∧ ¬ ∃ a ∈ Gq, ∃ r ∈ 𝐇, r ≠ 0 ∧ Quaternion.normSq r ≠ 1 ∧
    a * r ∈ Gq ∧ q = a * r ^ 2)
set_option quotPrecheck false in
/-- `Q = U R²` for a unit `U ∈ Q_Hur` and some `R ∈ Q_Hur` of norm `r`. -/
local notation "IsUnitMulSq" Q:max r:max => ∃ U ∈ 𝐇, Quaternion.normSq U = 1 ∧
  ∃ R ∈ 𝐇, Quaternion.normSq R = ((r : ℕ) : ℚ) ∧ Q = U * R ^ 2

/-- **Upper density of Hurwitz quaternions with norms in a lacunary union of intervals.** Let
$Q_{\mathrm{Hur}}$ be the set of Hurwitz quaternions, the rational quaternions whose four
coordinates are all integers or all lie in $\mathbb{Z} + \tfrac12$, and let $\mathrm{Nm}(q)$ be
the sum of the squares of the coordinates of $q$. For $N \in \mathbb{N}$ let $S(N)$ be the set of
nonzero $q \in Q_{\mathrm{Hur}}$ with $\mathrm{Nm}(q) \le N$, and define the upper density of a
set $A$ of quaternions as $\limsup_{N \to \infty} |A \cap S(N)| / |S(N)|$. For a natural number
$M$ let $T_M$ be the set of positive integers in $(M/48, M/45] \cup (M/40, M/36] \cup
(M/32, M/27] \cup (M/24, M/12] \cup (M/9, M/8] \cup (M/4, M]$, and let
$\mathcal{S} = \bigcup_{i \ge 1} T_{N_i}$ with $N_i = 48^{2^i}$. Then the set of
$q \in Q_{\mathrm{Hur}}$ with $\mathrm{Nm}(q) \in \mathcal{S}$ has upper density
$17665627/18662400$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Lemma 10 (the set `𝒮` from Section 4.1). -/
public theorem_wanted upperDensity_hurwitz_norm_in_interval_union :
    Filter.limsup (fun N : ℕ => ρ (𝐒ᴳ (Set.ofPred fun n : ℕ => 0 < n ∧
        ∃ i : ℕ, 1 ≤ i ∧
          let M : ℚ := ((48 ^ (2 ^ i) : ℕ) : ℚ)
          (M / 48 < n ∧ (n : ℚ) ≤ M / 45) ∨ (M / 40 < n ∧ (n : ℚ) ≤ M / 36) ∨
            (M / 32 < n ∧ (n : ℚ) ≤ M / 27) ∨ (M / 24 < n ∧ (n : ℚ) ≤ M / 12) ∨
            (M / 9 < n ∧ (n : ℚ) ≤ M / 8) ∨ (M / 4 < n ∧ (n : ℚ) ≤ M))) N) Filter.atTop =
      17665627 / 18662400

/-- **Hurwitz quaternions of square norm that are not a unit times a square.** A Hurwitz
quaternion is a quaternion whose four rational coordinates are either all integers or all halves
of odd integers; its norm is the sum of the squares of its coordinates, and a Hurwitz unit is a
Hurwitz quaternion of norm $1$. Let $r$ be a positive integer that is not a sum of three squares
of integers, or that is divisible by an odd integer greater than $24$. Then some Hurwitz
quaternion $Q$ of norm $r^2$ cannot be written as $Q = UR^2$ with $U$ a Hurwitz unit and $R$ a
Hurwitz quaternion of norm $r$. If $r$ is not a sum of three squares of integers, then $Q = r$,
viewed as a quaternion with zero imaginary part, is such a quaternion.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Proposition 20. -/
public theorem_wanted exists_hurwitz_norm_sq_not_unit_mul_sq (r : ℕ) (hr : 0 < r)
    (h : (¬ ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2) ∨ ∃ m : ℕ, Odd m ∧ 24 < m ∧ m ∣ r) :
    (∃ Q ∈ 𝐇, Quaternion.normSq Q = ((r ^ 2 : ℕ) : ℚ) ∧ ¬ IsUnitMulSq Q r) ∧
      ((¬ ∃ a b c : ℕ, r = a ^ 2 + b ^ 2 + c ^ 2) →
        ¬ IsUnitMulSq ((r : ℚ) : Quaternion ℚ) r)

end

end MetaMathlibExt
