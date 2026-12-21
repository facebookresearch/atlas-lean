/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Protocols.SecretSharing.Shamir

/-!
# Shamir threshold secret sharing
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open _root_.Polynomial (C X monomial)

private theorem sharingPolynomial_eq_sum {F : Type*} [Field F] (z : F) {t : ℕ}
    (r : Fin t → F) :
    Polynomial.sharingPolynomial z (Polynomial.tailPolynomial t r) =
      C z + ∑ k : Fin t, C (r k) * X ^ (k.val + 1) := by
  change C z + X * (∑ k : Fin t, monomial k (r k)) = _
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← _root_.Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
  ac_rfl

private theorem eval_zero_eq_weighted_sum {F ι : Type*} [Field F] [DecidableEq ι]
    (S : Finset ι) (x : ι → F) (p : _root_.Polynomial F) (hx : Set.InjOn x S)
    (hd : p.degree < (S.card : WithBot ℕ)) :
    p.eval 0 = ∑ i ∈ S, (∏ j ∈ S.erase i, x j / (x j - x i)) * p.eval (x i) := by
  have hfactor (a b : F) : (a - b)⁻¹ * (0 - b) = b / (b - a) := by
    rw [← neg_sub a b]
    simp only [zero_sub, div_eq_mul_inv, inv_neg, mul_neg, mul_comm]
  calc
    p.eval 0 = (Lagrange.interpolate S x fun i => p.eval (x i)).eval 0 :=
      congrArg (fun q : _root_.Polynomial F => q.eval 0) (Lagrange.eq_interpolate hx hd)
    _ = _ := by
      simp only [Lagrange.interpolate_apply, _root_.Polynomial.eval_finsetSum,
        _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, Lagrange.basis,
        _root_.Polynomial.eval_prod, Lagrange.basisDivisor, _root_.Polynomial.eval_sub,
        _root_.Polynomial.eval_X, hfactor]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Shamir threshold secret sharing.** Over a finite field, let `m` parties have
pairwise distinct, nonzero evaluation points and let the threshold `t` satisfy `t < m`,
as bundled in `params : Params F (Fin m)`, with `t = params.threshold`.
The field then has more than `m` elements. Sample the coefficient vector uniformly,
form `f(X) = z + ∑ k : Fin t, r k * X^(k + 1)`, and give party `i` the share `f(α i)`.
The zero-based entry `r k` is the source's coefficient `rₖ₊₁`.

Every coalition `S` with at least `t + 1` parties reconstructs `z = f(0)` by the
weighted sum of its shares, with weights `∏ j ∈ S.erase i, α j / (α j - α i)`.
The canonical scheme uses uniform randomness, authorizes exactly these coalitions,
and gives all smaller coalitions identical view distributions for every pair of secrets.

Sources: A. Shamir, "How to Share a Secret", Communications of the ACM, 1979;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
theorem shamirThresholdSecretSharing {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (params : Params F (Fin m)) :
    m < Fintype.card F ∧
    let ss := scheme params
    ss.gen = Cslib.Probability.PMF.uniformOfFintype (Randomness params) ∧
      (∀ (z : F) (r : Randomness params),
        let f := Polynomial.sharingPolynomial z (Polynomial.tailPolynomial params.threshold r)
        f = _root_.Polynomial.C z +
          ∑ k : Fin params.threshold,
            _root_.Polynomial.C (r k) * _root_.Polynomial.X ^ (k.val + 1) ∧
        (∀ i : Fin m, ss.share r z i = f.eval (params.point i)) ∧
        f.eval 0 = z ∧
        ∀ (S : Finset (Fin m)), params.threshold + 1 ≤ S.card →
          ss.reconstruct S (ss.view S r z) = z ∧
          z = ∑ i ∈ S,
            (∏ j ∈ S.erase i, params.point j / (params.point j - params.point i)) *
              f.eval (params.point i)) ∧
      (∀ S : Finset (Fin m), ss.authorized S ↔ params.threshold + 1 ≤ S.card) ∧
      (∀ (S : Finset (Fin m)), S.card ≤ params.threshold → ∀ z₀ z₁ : F,
        viewDistOf ss.gen ss.share S z₀ = viewDistOf ss.gen ss.share S z₁) := by
  have hm : Fintype.card (Fin m) < Fintype.card F :=
    Fintype.card_lt_of_injective_of_notMem params.point params.point_injective (b := 0)
      (fun ⟨i, hi⟩ => params.point_nonzero i hi)
  refine ⟨by simpa using hm, rfl, ?_, scheme_authorized_iff params, ?_⟩
  · intro z r
    let f := Polynomial.sharingPolynomial z (Polynomial.tailPolynomial params.threshold r)
    have hz : f.eval 0 = z := by simp [f]
    refine ⟨sharingPolynomial_eq_sum z r, fun _ => rfl, hz, ?_⟩
    intro S hS
    refine ⟨(scheme params).reconstruct_view_eq_secret r z hS, hz.symm.trans ?_⟩
    apply eval_zero_eq_weighted_sum S params.point f params.point_injective.injOn
    exact (Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ z params.threshold r).trans_le
      (by exact_mod_cast hS)
  · intro S hS
    exact (scheme params).view_indist S (by rw [scheme_authorized_iff]; omega)

end Cslib.Crypto.Protocols.SecretSharing.Shamir
