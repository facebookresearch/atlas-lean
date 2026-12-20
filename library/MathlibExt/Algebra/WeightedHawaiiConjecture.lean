/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A quartic counterexample to the weighted Hawaii conjecture

For `p(x) = (x² + 4)(x + 4)(x - 1)`, exactly two of the zeros of `p` are non-real,
whereas `(4 - 1)(p′)² - 4 p p″ = 3(x - 6)²(3x + 2)²` has four real zeros counted
with multiplicity.

## References

* M. Tyaglov and M. J. Atia, *On the number of non-real zeroes of a homogeneous differential
  polynomial and a generalisation of the Laguerre inequalities*, J. Math. Anal. Appl. 494 (2021),
  124652, <https://doi.org/10.1016/j.jmaa.2020.124652>.
* O. Katkova, M. Tyaglov and A. Vishnyakova, *Some generalizations of the Hawaii conjecture and
  beyond*, Complex Anal. Oper. Theory 19 (2025), Theorem C, <https://arxiv.org/abs/2406.00686>.

Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 11 (B. Shapiro). UnsolvedMath record UM-02200018
(`AMR-021-0018`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Algebra.WeightedHawaiiConjectureAMR21Problem0018Wanted

open Polynomial

/-- Shapiro's Conjecture 11, Conjecture 1.4 of Katkova, Tyaglov and Vishnyakova ("Hawaiian"
conjecture for `G₁`): for every real polynomial `p` of degree `k ≥ 2` all of whose real zeros are
simple (`p.roots.Nodup`; non-real zeros are arbitrary), the number of real zeros of
`G₁ = (k - 1) (p')² - k p p''` is at most the number of non-real zeros of `p`, both counted with
multiplicity.
Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 11, (1.10); O. Katkova, M. Tyaglov and A. Vishnyakova, Some
generalizations of the Hawaii conjecture and beyond, Complex Anal. Oper. Theory 19 (2025), DOI
10.1007/s11785-025-01664-z, arXiv:2406.00686, Conjecture 1.4, (1.8). -/
def weightedHawaiiConjecture : Prop :=
  ∀ p : ℝ[X], 2 ≤ p.natDegree → p.roots.Nodup →
    Multiset.card (((p.natDegree : ℝ) - 1) • derivative p ^ 2 -
        (p.natDegree : ℝ) • (p * derivative (derivative p))).roots ≤
      Multiset.card ((p.map (algebraMap ℝ ℂ)).roots.filter fun z => z.im ≠ 0)

/--
Resolved false: `p(x) = (x² + 4)(x + 4)(x - 1)` has degree 4, simple real zeros `-4` and `1`, and at
most two non-real zeros, while `G₁ = 3(p′)² - 4 p p″ = 3(x - 6)²(3x + 2)²` has four real zeros
counted with multiplicity, so the conjecture fails for `p`.
Source: B. Shapiro, Problems around polynomials: the good, the bad and the ugly..., Arnold Math. J.
1 (2015), arXiv:1503.05295, Conjecture 11; O. Katkova, M. Tyaglov and A. Vishnyakova, Some
generalizations of the Hawaii conjecture and beyond, Complex Anal. Oper. Theory 19 (2025), DOI
10.1007/s11785-025-01664-z, arXiv:2406.00686, Conjecture 1.4 (B. Shapiro); resolution: M. Tyaglov
and M. J. Atia, On the number of non-real zeroes of a homogeneous differential polynomial and a
generalisation of the Laguerre inequalities, J. Math. Anal. Appl. 494 (2021), no. 2, 124652, DOI
10.1016/j.jmaa.2020.124652, the count of four real zeros (Katkova–Tyaglov–Vishnyakova, Theorem C,
for their quartic (2.1) with `a = 2`); and Katkova–Tyaglov–Vishnyakova, §3, (3.16), the
factorisation, as `G₁ = 4 H_{3/4}[p]` with `H_κ[p] = κ(p′)² - p p″` (1.2).
-/
public theorem weightedHawaiiConjecture_refuted : ¬ weightedHawaiiConjecture := by
  classical
  intro h
  let q : ℝ[X] := X ^ 2 + C 4
  let l : ℝ[X] := X + C 4
  let r : ℝ[X] := X - C 1
  let p := q * l * r
  have hq : q.Monic := monic_X_pow_add_C 4 (by decide)
  have hl : l.Monic := monic_X_add_C 4
  have hr : r.Monic := monic_X_sub_C 1
  have hpdeg : p.natDegree = 4 := by
    dsimp only [p]
    rw [(hq.mul hl).natDegree_mul hr, hq.natDegree_mul hl]
    norm_num only [q, l, r, natDegree_X_pow_add_C, natDegree_X_add_C, natDegree_X_sub_C]
  have hqroots : q.roots = 0 := by
    refine roots_eq_zero_iff_eq_zero_or_not_isRoot.mpr (Or.inr ?_)
    intro x hx
    rw [IsRoot.def] at hx
    norm_num [q] at hx
    nlinarith only [hx, sq_nonneg x]
  have hpsimple : p.roots.Nodup := by
    have hleft : l.roots = {(-4 : ℝ)} := roots_X_add_C 4
    have hright : r.roots = {(1 : ℝ)} := roots_X_sub_C 1
    dsimp only [p]
    rw [roots_mul ((hq.mul hl).mul hr).ne_zero, roots_mul (hq.mul hl).ne_zero, hqroots,
      hleft, hright, zero_add]
    norm_num [Multiset.singleton_add]
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hnonreal : ((p.map f).roots.filter fun z => z.im ≠ 0).card ≤ 2 := by
    have hleft : (l.map f).roots = {(-4 : ℂ)} := by simp [l, f]
    have hright : (r.map f).roots = {(1 : ℂ)} := by
      change ((X - C (1 : ℝ)).map f).roots = {(1 : ℂ)}
      rw [Polynomial.map_sub, map_X, map_C, map_one, roots_X_sub_C]
    have hreals : ((({(-4 : ℂ)} : Multiset ℂ) + {1}).filter fun z => z.im ≠ 0) = 0 := by
      norm_num [Multiset.filter_add, Multiset.filter_singleton]
    dsimp only [p]
    rw [Polynomial.map_mul, Polynomial.map_mul,
      roots_mul (((hq.map f).mul (hl.map f)).mul (hr.map f)).ne_zero,
      roots_mul ((hq.map f).mul (hl.map f)).ne_zero, hleft, hright, add_assoc,
      Multiset.filter_add, hreals, add_zero]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      (by simpa [q] using card_roots_map_le_natDegree (f := f) q)
  have hp' : derivative p = C 4 * X ^ 3 + C 9 * X ^ 2 + C 12 := by
    norm_num [p, q, l, r, derivative_mul, derivative_add, derivative_sub, derivative_X_pow,
      derivative_X, derivative_C, C_ofNat]; ring
  have hp'' : derivative (derivative p) = C 12 * X ^ 2 + C 18 * X := by
    rw [hp']
    norm_num [derivative_add, derivative_C_mul, derivative_C, derivative_X_pow, C_ofNat]; ring
  have hg : ((p.natDegree : ℝ) - 1) • derivative p ^ 2 -
      (p.natDegree : ℝ) • (p * derivative (derivative p)) =
      C 3 * ((X - C 6) ^ 2 * (C 3 * X + C 2) ^ 2) := by
    rw [hpdeg, hp'', hp']
    norm_num [smul_eq_C_mul, p, q, l, r, C_ofNat]; ring
  have hs : C (3 : ℝ) * X + C 2 = C 3 * (X + C (2 / 3)) := by
    rw [mul_add, ← C_mul]
    norm_num
  have hs0 : C (3 : ℝ) * X + C 2 ≠ 0 := by
    rw [hs]
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (X_add_C_ne_zero _)
  have hcount : (((p.natDegree : ℝ) - 1) • derivative p ^ 2 -
      (p.natDegree : ℝ) • (p * derivative (derivative p))).roots.card = 4 := by
    rw [hg, roots_C_mul _ (by norm_num), roots_mul
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ hs0)),
      roots_pow, roots_pow, roots_X_sub_C, hs, roots_C_mul _ (by norm_num), roots_X_add_C]
    simp
  have bound := h p (by rw [hpdeg]; decide) hpsimple
  exact (by omega : ¬ 4 ≤ 2) ((hcount ▸ bound).trans hnonreal)

end MathlibExt.Algebra.WeightedHawaiiConjectureAMR21Problem0018Wanted
