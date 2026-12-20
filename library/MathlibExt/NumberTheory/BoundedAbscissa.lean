/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Uniqueness of rational abscissa data from field samples

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 6, Lemma 6.19.
-/

namespace Polynomial

/-- **Reconstruction of a reduced rational abscissa from samples.**
Let $K$ be a field and $u,v,w,t\in K[X]$, with $u,v$ coprime and $w,t$ coprime.
Suppose both denominators $v,t$ are monic and all four polynomials have degree at most $d$.
If $u/v$ and $w/t$ agree on more than $2d$ distinct elements of $K$ at which both denominators
are nonzero, then $u=w$ and $v=t$. In particular these samples determine the normalized
rational formula for the abscissa of a point map; no ordinate samples are needed for this claim.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 6](https://math.mit.edu/classes/18.783/2025/LectureNotes6.pdf), Fall 2025, proof of Lemma 6.19, p. 7. The sample threshold stated here follows from the degree bound on the cross-products. -/
public theorem bounded_abscissa_reconstruction {K : Type*} [Field K] (u v w t : K[X])
    (huv : IsCoprime u v) (hwt : IsCoprime w t) (hv : v.Monic) (ht : t.Monic) (d : ℕ)
    (du : u.natDegree ≤ d) (dv : v.natDegree ≤ d) (dw : w.natDegree ≤ d) (dt : t.natDegree ≤ d)
    (S : Finset K) (hS : 2 * d < S.card)
    (samples : ∀ x ∈ S, v.eval x ≠ 0 ∧ t.eval x ≠ 0 ∧ u.eval x / v.eval x = w.eval x / t.eval x) :
    u = w ∧ v = t := by
  have he : u*t = w*v := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
    · intro x hx; obtain ⟨h₁,h₂,eq⟩ := samples x hx
      simpa only [eval_mul] using (div_eq_div_iff h₁ h₂).mp eq
    · have := natDegree_mul_le (p := u) (q := t)
      have := natDegree_mul_le (p := w) (q := v); omega
  have h₁ : v ∣ t := huv.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left v w)
  have h₂ : t ∣ v := hwt.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left t u)
  obtain rfl : v = t := eq_of_monic_of_associated hv ht (associated_of_dvd_dvd h₁ h₂)
  exact ⟨mul_right_cancel₀ hv.ne_zero he,rfl⟩

end Polynomial
