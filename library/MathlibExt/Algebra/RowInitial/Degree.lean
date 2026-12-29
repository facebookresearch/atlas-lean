/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Nonvanishing under a tagged substitution

Tag each substituted variable by a common indeterminate. The tag separates total
degrees, so that a common shift of the variable weights is harmless.
-/

open MvPolynomial Finset

namespace RowInitial

variable {σ K : Type*} [CommSemiring K] (o : MonomialOrder σ)

/-- In a finite sum of polynomials over a commutative semiring, suppose one nonzero summand
has strictly larger leading exponent than every other nonzero summand in the order `o`.
The sum is nonzero and has that summand's leading exponent. -/
public lemma degree_sum_of_unique {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (p : ι → MvPolynomial σ K) (hn : p i ≠ 0)
    (hlt : ∀ j ∈ s, j ≠ i → p j ≠ 0 → o.toSyn (o.degree (p j)) < o.toSyn (o.degree (p i))) :
    (∑ j ∈ s, p j) ≠ 0 ∧ o.degree (∑ j ∈ s, p j) = o.degree (p i) := by
  classical
  have hc : (∑ j ∈ s, p j).coeff (o.degree (p i)) ≠ 0 := by
    rw [coeff_sum, sum_eq_single_of_mem i hi]
    · exact o.coeff_degree_ne_zero_iff.mpr hn
    · intro j hj hji
      by_cases hz : p j = 0
      · simp [hz]
      · exact o.coeff_eq_zero_of_lt (hlt j hj hji hz)
  refine ⟨fun h => hc (by simp [h]), o.toSyn.injective ?_⟩
  refine le_antisymm (o.degree_sum_le.trans (Finset.sup_le fun j hj => ?_))
    (o.le_degree (mem_support_iff.mpr hc))
  by_cases hji : j = i
  · rw [hji]
  by_cases hz : p j = 0
  · rw [hz, o.degree_zero, map_zero, ← o.bot_eq_zero]
    exact bot_le
  exact (hlt j hj hji hz).le

variable (B : σ → MvPolynomial σ K)

/-- Substitute `B x` for `x` with one extra indeterminate tracking total degree. -/
@[expose] public noncomputable def tagged :
    MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
  eval₂Hom (Polynomial.C.comp C) (fun x => Polynomial.C (B x) * Polynomial.X)

private lemma tagged_monomial (m : σ →₀ ℕ) (c : K) :
    tagged B (monomial m c) = Polynomial.C (C c * ∏ x ∈ m.support, B x ^ m x) *
      Polynomial.X ^ (∑ x ∈ m.support, m x) := by
  rw [tagged, eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod]
  simp only [mul_pow, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
    map_pow, mul_assoc]

private lemma weight_sum (m : σ →₀ ℕ) (t : o.syn) :
    (∑ x ∈ m.support, m x • (o.toSyn (Finsupp.single x 1) + t)) =
      o.toSyn m + (∑ x ∈ m.support, m x) • t := by
  simp only [smul_add, sum_add_distrib, sum_smul, ← map_nsmul, ← map_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [show (∑ x ∈ m.support, Finsupp.single x (m x)) = m from m.sum_single]

private lemma weight_prod_le (m : σ →₀ ℕ) (c : K) (t : o.syn)
    (h : ∀ x, o.toSyn (o.degree (B x)) ≤ o.toSyn (Finsupp.single x 1) + t) :
    o.toSyn (o.degree (C c * ∏ x ∈ m.support, B x ^ m x)) ≤
      o.toSyn m + (∑ x ∈ m.support, m x) • t := by
  apply o.toSyn_degree_mul_le.trans
  rw [o.degree_C, map_zero, zero_add, ← weight_sum]
  apply o.degree_prod_le.trans
  rw [map_sum]
  apply sum_le_sum
  intro x _
  exact (o.degree_pow_le _).trans (by rw [map_nsmul]; exact nsmul_le_nsmul_right (h x) _)

variable [Nontrivial K] [NoZeroDivisors K]

private lemma weight_prod_eq (m : σ →₀ ℕ) {c : K} (hc : c ≠ 0) (t : o.syn)
    (h : ∀ x ∈ m.support, B x ≠ 0 ∧ o.toSyn (o.degree (B x)) = o.toSyn (Finsupp.single x 1) + t) :
    let q := C c * ∏ x ∈ m.support, B x ^ m x
    q ≠ 0 ∧ o.toSyn (o.degree q) = o.toSyn m + (∑ x ∈ m.support, m x) • t := by
  have hn : ∀ x ∈ m.support, B x ^ m x ≠ 0 := fun x hx => pow_ne_zero _ (h x hx).1
  have hp := prod_ne_zero_iff.mpr hn
  have hc' : (C c : MvPolynomial σ K) ≠ 0 := by simpa using hc
  refine ⟨mul_ne_zero hc' hp, ?_⟩
  rw [o.degree_mul hc' hp, o.degree_C, zero_add, o.degree_prod hn, map_sum, ← weight_sum]
  apply sum_congr rfl
  intro x hx
  rw [o.degree_pow, map_nsmul, (h x hx).2]

/-- Let `f` be a nonzero polynomial over a nontrivial commutative semiring without zero
divisors. Suppose the weight of `B x` in the monomial order `o` is at most the weight of
`x` plus a common shift `t` for every variable `x`. If each variable of the leading monomial
of `f` has a nonzero image attaining this bound, then `tagged B f` is nonzero. -/
public theorem tagged_ne_zero {f : MvPolynomial σ K} (hf : f ≠ 0) (t : o.syn)
    (hle : ∀ x, o.toSyn (o.degree (B x)) ≤ o.toSyn (Finsupp.single x 1) + t)
    (he : ∀ x ∈ (o.degree f).support, B x ≠ 0 ∧
      o.toSyn (o.degree (B x)) = o.toSyn (Finsupp.single x 1) + t) : tagged B f ≠ 0 := by
  classical
  let M := o.degree f
  let D (m : σ →₀ ℕ) := ∑ x ∈ m.support, m x
  let q (m : σ →₀ ℕ) := C (f.coeff m) * ∏ x ∈ m.support, B x ^ m x
  let p (m) := if D M = D m then q m else 0
  have hM : p M = q M := ite_eq_left rfl
  obtain ⟨hn, hw⟩ := weight_prod_eq o B M (o.coeff_degree_ne_zero_iff.mpr hf) t he
  have hs : ∑ m ∈ f.support, p m ≠ 0 := by
    refine (degree_sum_of_unique o (o.degree_mem_support hf) p (hM.symm ▸ hn) ?_).1
    intro m hm hne hp
    have hd : D M = D m := by by_contra h; simp [p, h] at hp
    rw [show p m = q m from ite_eq_left hd, show p (o.degree f) = q M from hM, hw]
    apply (weight_prod_le o B m _ t hle).trans_lt
    change o.toSyn m + D m • t < o.toSyn M + D M • t
    rw [hd]
    exact add_lt_add_left ((o.le_degree hm).lt_of_ne (o.toSyn.injective.ne hne)) _
  intro hz
  have hzero := congrArg (fun z : Polynomial (MvPolynomial σ K) => z.coeff (D M)) hz
  change (tagged B f).coeff (D M) = (0 : Polynomial (MvPolynomial σ K)).coeff (D M) at hzero
  rw [f.as_sum, map_sum (tagged B), Polynomial.finsetSum_coeff] at hzero
  apply hs
  simpa only [tagged_monomial, Polynomial.coeff_C_mul_X_pow, p, D, q, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] using hzero

end RowInitial
