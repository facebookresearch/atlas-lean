/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.Analysis.Meromorphic.RiemannSphere

/-! # Degrees of finite fibers of rational functions -/

public section

open Set Filter Polynomial
open scoped Topology

namespace Polynomial

private lemma level_roots {K : Type*} [Field K] {p q : K[X]} (hpq : IsCoprime p q)
    {w : K} (hw : p ≠ C w * q) (z : K) :
    z ∈ (p - C w * q).roots ↔ q.eval z ≠ 0 ∧ p.eval z / q.eval z = w := by
  rw [mem_roots (sub_ne_zero.mpr hw)]
  simp only [IsRoot, eval_sub, eval_mul, eval_C, sub_eq_zero]
  constructor
  · intro h
    have ho : p.eval z ≠ 0 ∨ q.eval z ≠ 0 := by
      simpa only [coe_aeval_eq_eval] using aeval_ne_zero_of_isCoprime hpq z
    have hqz : q.eval z ≠ 0 := fun hq => (ho.resolve_right (not_not.mpr hq)) (by simp [h, hq])
    exact ⟨hqz, (div_eq_iff hqz).mpr h⟩
  · rintro ⟨hq, h⟩; exact (div_eq_iff hq).mp h

private lemma order_level_infty {p q : ℂ[X]} (hq : q ≠ 0) {w : ℂ} (hw : p ≠ C w * q) :
    meromorphicOrderAt (fun u : ℂ => p.eval u⁻¹ / q.eval u⁻¹ - w) 0 =
      (((q.natDegree : ℤ) - (p - C w * q).natDegree : ℤ) : WithTop ℤ) := by
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero q.meromorphicAt_eval_comp_inv).mp
    (by rw [meromorphicOrderAt_eval_comp_inv hq]; exact WithTop.coe_ne_top)
  apply Eq.trans (meromorphicOrderAt_congr
    (f₂ := fun u : ℂ => (p - C w * q).eval u⁻¹ / q.eval u⁻¹) ?_)
  · exact meromorphicOrderAt_eval_div_comp_inv (sub_ne_zero.mpr hw) hq
  · filter_upwards [hne] with u hu
    rw [eval_sub, eval_mul, eval_C, sub_div, mul_div_cancel_right₀ _ hu]

/-- **Degree of a finite rational fiber, including its part at infinity.** Let $p,q$ be
coprime complex polynomials, and fix $w\in\mathbb C$ with $p\ne wq$. The roots
of $p-wq$ are exactly the finite points where $q(z)\ne0$ and $p(z)/q(z)=w$. Their number,
counted with multiplicity, plus the positive part of the order at $u=0$ of
$p(1/u)/q(1/u)-w$, equals $\max(\deg p,\deg q)$, taking the natural degree of zero to be zero.
The case of a rational function, $q\ne0$, is the special case of interest; if $q=0$,
coprimality makes $p$ a nonzero constant and both sides are zero.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.5,
Exercise 11.5.4, p. 171, asks for finiteness of the zeros and singularities of a nonzero rational
function, and at most $n$ distinct zeros for a polynomial of degree $n>0$. Its hint suggests
moving a root to the origin and inducting on degree. The fiber count with multiplicities at finite
points and infinity is derived here. -/
theorem rational_fiber_card_add_order_infty {p q : ℂ[X]} (hpq : IsCoprime p q)
    {w : ℂ} (hw : p ≠ C w * q) :
    (∀ z : ℂ, z ∈ (p - C w * q).roots ↔ q.eval z ≠ 0 ∧ p.eval z / q.eval z = w) ∧
      (p - C w * q).roots.card +
        (meromorphicOrderAt (fun u : ℂ => p.eval u⁻¹ / q.eval u⁻¹ - w) 0).untop₀.toNat =
          max p.natDegree q.natDegree := by
  refine ⟨level_roots hpq hw, ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp (isCoprime_zero_right.mp hpq)
    simp only [mul_zero, sub_zero, roots_C, Multiset.card_zero, eval_C, eval_zero, div_zero,
      zero_sub, natDegree_C, natDegree_zero, max_self, zero_add]
    by_cases hw0 : w = 0
    · subst hw0
      simp [meromorphicOrderAt_const]
    · simp [meromorphicOrderAt_const, hw0]
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, order_level_infty hq hw, WithTop.untop₀_coe]
  by_cases hp : q.natDegree < p.natDegree
  · rw [natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le w q).trans_lt hp)]
    omega
  · have hle := natDegree_sub_le_of_le (p := p) (q := C w * q) (le_of_not_gt hp)
      (natDegree_C_mul_le w q)
    rw [max_self] at hle
    omega

/-- **The only possible exceptional finite level of a polynomial quotient.** Let $p,q$
be polynomials over an algebraically closed field, put $d=\max(\deg p,\deg q)$
(using natural degrees), and fix a scalar $w$ with $p\ne wq$. The polynomial $p-wq$ has fewer
than $d$ roots counted with multiplicity exactly when the coefficient $q_d$ is nonzero and
$w=p_d/q_d$. This is an algebraic statement about the level polynomial, without a coprimality
assumption. The quotient case $q\ne0$ is the special case of interest; if $q=0$, then $p\ne0$
and neither side holds.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/), v6.3, §11.5,
Exercise 11.5.4, p. 171, asks for a polynomial zero bound, with a hint to translate a root
and induct. The exceptional level and the multiplicity criterion are derived here. -/
theorem level_roots_card_lt_max_degree_iff {K : Type*} [Field K] [IsAlgClosed K]
    {p q : K[X]} {w : K} (hw : p ≠ C w * q) :
    let d := max p.natDegree q.natDegree
    (p - C w * q).roots.card < d ↔ q.coeff d ≠ 0 ∧ w = p.coeff d / q.coeff d := by
  intro d
  let r := p - C w * q
  have hr : r ≠ 0 := sub_ne_zero.mpr hw
  have hrd : r.natDegree ≤ d := natDegree_sub_le_of_le le_rfl (natDegree_C_mul_le w q)
  have htop : p.coeff d ≠ 0 ∨ q.coeff d ≠ 0 := by
    by_cases h : q.natDegree < p.natDegree
    · left
      have hp : p ≠ 0 := fun e => by simp [e] at h
      simpa [d, max_eq_left h.le] using (leadingCoeff_ne_zero.mpr hp)
    · rcases eq_or_ne q 0 with rfl | hq
      · left
        have hp : p ≠ 0 := by simpa using hw
        simpa [d] using (leadingCoeff_ne_zero.mpr hp)
      · right; simpa [d, max_eq_right (le_of_not_gt h)] using (leadingCoeff_ne_zero.mpr hq)
  change r.roots.card < d ↔ _
  rw [← (IsAlgClosed.splits r).natDegree_eq_card_roots]
  have he : r.natDegree < d ↔ r.coeff d = 0 := by
    refine ⟨coeff_eq_zero_of_natDegree_lt, fun h => lt_of_le_of_ne hrd ?_⟩
    rintro hdeg
    exact (leadingCoeff_ne_zero.mpr hr) (by simpa only [← hdeg, coeff_natDegree] using h)
  rw [he]; change (p - C w * q).coeff d = 0 ↔ _
  rw [coeff_sub, coeff_C_mul, sub_eq_zero]
  constructor
  · intro h
    have hqd : q.coeff d ≠ 0 := fun e => (htop.resolve_right (not_not.mpr e)) (by simp [h, e])
    exact ⟨hqd, (eq_div_iff hqd).mpr h.symm⟩
  · rintro ⟨hqd, h⟩; exact ((eq_div_iff hqd).mp h).symm

end Polynomial
