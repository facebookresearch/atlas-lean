/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFQEqExp

/-!
# A fixed number of cycles of equal length

Apply the cycle-weighted formula over the polynomial ring `R[q]` and take the coefficient
of `q^k`. This singles out the permutations with exactly `k` cycles on one side and the
`k`-th divided power on the other.
-/

namespace MetaMathlibExt

open PowerSeries

-- In exp(q F) the j-th summand is homogeneous of degree j in the marker q.
private lemma coeff_marked_exp {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]
    (F : PowerSeries R) (hF : constantCoeff F = 0) (n k : ℕ) :
    (coeff n (subst (C Polynomial.X * PowerSeries.map Polynomial.C F)
      (exp (Polynomial R)))).coeff k = ((k.factorial : ℚ)⁻¹) • coeff n (F ^ k) := by
  let T := C Polynomial.X * PowerSeries.map Polynomial.C F
  have hs : HasSubst T := by
    apply HasSubst.of_constantCoeff_zero'
    unfold T
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map Polynomial.C F),
      coeff_map, coeff_zero_eq_constantCoeff_apply, hF, map_zero, mul_zero]
  rw [coeff_subst' hs]
  let c := (Polynomial.lcoeff R k).toAddMonoidHom
  refine (c.map_finsum (coeff_subst_finite' hs (exp (Polynomial R)) n)).trans ?_
  have term (j : ℕ) : c (coeff j (exp (Polynomial R)) • coeff n (T ^ j)) =
      ((j.factorial : ℚ)⁻¹) • (if k = j then coeff n (F ^ j) else 0) := by
    rw [coeff_exp, one_div, smul_eq_mul, ← Algebra.smul_def, map_rat_smul]
    unfold T
    rw [mul_pow, ← map_pow, coeff_C_mul, ← map_pow, coeff_map, mul_comm]
    exact congrArg (((j.factorial : ℚ)⁻¹) • ·) (Polynomial.coeff_C_mul_X_pow _ _ _)
  simp_rw [term]
  rw [finsum_eq_single _ k]
  · simp
  · intro j hj
    simp [Ne.symm hj]

/-- **Excedance generating function of permutations with $k$ cycles, all of length $r$.** Let
$R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r$, $k$ be natural numbers with
$r \ge 2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be
the number of points $i$ with $\sigma(i) > i$, and let
$A_{r-1}(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations of
$\{0, \dots, r-2\}$. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points
counted as cycles of length one) have length exactly $r$, and let $A^{(r)}_k(x,u)$ be the same
series with the inner sum restricted to the permutations with exactly $k$ cycles. Then
$$A^{(r)}_k(x,u) = \frac{1}{k!} \left(\frac{x A_{r-1}(x)\, u^r}{r!}\right)^k,$$
and for every formal power series $L$ in $u$ over $R$ with $L(0) = 0$ and
$\exp L = A^{(r)}(x,u)$ also $A^{(r)}_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 22 (`jis-2025-25.5.7-thm-22`). -/
public theorem rCyclePermEGF_cycleCount_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r k : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) •
          (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
            PowerSeries.X ^ r) ^ k ∧
    ∀ L : PowerSeries R, PowerSeries.constantCoeff L = 0 →
      PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1 →
      permExcedanceCycleEGF (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
        ((k.factorial : ℚ)⁻¹) • L ^ k := by
  let F := C (((r.factorial : ℚ)⁻¹) •
    (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) * X ^ r
  have hF : constantCoeff F = 0 := by simp [F, show r ≠ 0 by omega]
  have marked : permExcedanceCycleEGF (IsRCyclePerm r) (Polynomial.C x) Polynomial.X =
      subst (C Polynomial.X * PowerSeries.map Polynomial.C F) (exp (Polynomial R)) := by
    rw [rCyclePermEGF_q_eq_exp _ _ r hr]
    simp only [F, map_mul, map_C, map_pow, map_X, map_rat_smul, map_sum]
  have fixed : permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • F ^ k := by
    ext n
    rw [coeff_smul, ← coeff_marked_exp F hF, ← marked, coeff_permExcedanceCycleEGF,
      coeff_permExcedanceCycleEGF, ← Polynomial.lcoeff_apply, map_rat_smul,
      Polynomial.lcoeff_apply, Polynomial.finsetSum_coeff, ← Finset.filter_filter,
      Finset.sum_filter]
    simp only [one_pow, mul_one, ← map_pow Polynomial.C, Polynomial.coeff_C_mul_X_pow, eq_comm]
  refine ⟨fixed, ?_⟩
  intro L hL0 hL
  -- Differentiate the equality of exponentials and cancel their common unit factor.
  have he : subst L (exp R) = subst F (exp R) := by
    rw [hL, rCyclePermEGF_q_eq_exp x 1 r hr, map_one, one_mul]
  have hsub := HasSubst.of_constantCoeff_zero' hF
  have hLF : L = F := by
    have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
    apply derivative.ext _ (hL0.trans hF.symm)
    have hd := congrArg (derivative (R := R)) he
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL0), derivative_subst hsub,
      derivative_exp, he] at hd
    have hu : IsUnit (subst F (exp R)) := by
      rw [← coe_substAlgHom hsub]
      exact (isUnit_exp R).map _
    exact hu.mul_left_cancel hd
  rwa [hLF]

end MetaMathlibExt
