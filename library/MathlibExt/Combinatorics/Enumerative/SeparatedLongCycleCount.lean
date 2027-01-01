/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRAssociatedPermEGFFirstPointsQIterateDerivative

/-!
# Counting long cycles with separated marked points

Use a polynomial variable to count cycles. The distinguished cycles contribute one power each;
taking the coefficient of the remaining degree in the exponential gives a divided power.

## References

* [I.-N. M. Rakotoson and F. Rakotondrajao, *Associated Stirling Eulerian Numbers and Their
  $q$-Analogues* (Theorems 37 and 38)][rakotoson2025associated].
-/

namespace MetaMathlibExt

open PowerSeries

variable {R : Type*} [instR : CommRing R] [instQ : Algebra ℚ R]

private lemma map_permEGF_one (P : ∀ n, Equiv.Perm (Fin n) → Prop)
    [instP : ∀ n, DecidablePred (P n)]
    (x : R) : map Polynomial.C (permExcedanceCycleEGF P x 1) =
      permExcedanceCycleEGF P (Polynomial.C x) 1 := by
  ext1 n
  simp [coeff_permExcedanceCycleEGF, map_rat_smul]

private lemma coeff_selected_derivative (P : ∀ n, Equiv.Perm (Fin n) → Prop)
    [instP : ∀ n, DecidablePred (P n)] (x : R) (s n k : ℕ) :
    (coeff n ((derivative (R := Polynomial R))^[s]
      (permExcedanceCycleEGF P (Polynomial.C x) Polynomial.X))).coeff k =
    coeff n ((derivative (R := R))^[s] (permExcedanceCycleEGF
      (fun m σ => P m σ ∧ cycleQuotientCount σ = k) x 1)) := by
  rw [coeff_iterate_derivative, coeff_iterate_derivative, ← nsmul_eq_mul, ← nsmul_eq_mul,
    ← Polynomial.lcoeff_apply, map_nsmul, Polynomial.lcoeff_apply]
  congr 1
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF, ← Polynomial.lcoeff_apply,
    map_rat_smul, Polynomial.lcoeff_apply, Polynomial.finsetSum_coeff]
  simp only [one_pow, mul_one, ← map_pow Polynomial.C, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_filter, ite_and]
  simp only [eq_comm (a := k)]

-- In the substitution F(qL), only the k-th summand has marker degree k.
omit instQ in
private lemma coeff_marker_subst (F L : PowerSeries R) (hL : constantCoeff L = 0) (n k : ℕ) :
    (coeff n (subst (C Polynomial.X * map Polynomial.C L) (map Polynomial.C F))).coeff k =
      coeff k F * coeff n (L ^ k) := by
  let T := C Polynomial.X * map Polynomial.C L
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' (by
    simp [T, ← coeff_zero_eq_constantCoeff_apply, hL, coeff_zero_eq_constantCoeff_apply L])
  let c := (Polynomial.lcoeff R k).toAddMonoidHom
  rw [coeff_subst' hs]
  refine (c.map_finsum (coeff_subst_finite' hs (map Polynomial.C F) n)).trans ?_
  have term (j : ℕ) : c (coeff j (map Polynomial.C F) • coeff n (T ^ j)) =
      if k = j then coeff j F * coeff n (L ^ j) else 0 := by
    simp only [T, coeff_map, smul_eq_mul, mul_pow, ← map_pow, coeff_C_mul]
    rw [mul_left_comm, ← map_mul, mul_comm]
    exact Polynomial.coeff_C_mul_X_pow _ _ _
  simp_rw [term]
  rw [finsum_eq_single _ k]
  · simp
  · intro j hj
    simp [Ne.symm hj]

private lemma coeff_marked_product (B L : PowerSeries R) (hL : constantCoeff L = 0)
    (n s k : ℕ) (hk : s ≤ k) :
    (coeff n (C (Polynomial.X ^ s) * (map Polynomial.C B *
      subst (C Polynomial.X * map Polynomial.C L) (exp (Polynomial R))))).coeff k =
    coeff n (B * ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s))) := by
  rw [coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left hk, coeff_mul, coeff_mul,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro ij _
  rw [coeff_map, Polynomial.coeff_C_mul, ← map_exp (f := Polynomial.C (R := R)),
    coeff_marker_subst _ L hL, coeff_exp, coeff_smul, one_div, Algebra.smul_def]

/-- **Iterated derivative for $k$ cycles longer than $r$ with $s$ points in distinct cycles.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r$, $s$, $k$ be natural
numbers with $r \ge 1$ and $s \le k$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$\operatorname{exc}(\sigma)$ be the number of points $i$ with $\sigma(i) > i$, let
$A_n(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed over all permutations of
$\{0, \dots, n-1\}$, and let $A(x,u) = \sum_{n \ge 0} A_n(x) u^n/n!$. Let $A^r(x,u)$ be the
series $\sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$ with the inner sum
over the permutations of $\{0, \dots, n-1\}$ all of whose cycles (fixed points counted as
cycles of length one) have length greater than $r$, and let $[A^r_k(x,u)]_s$ be the same
series with the inner sum further restricted to the permutations that have exactly $k$ cycles
and whose points among $0, \dots, s-1$ lie in pairwise distinct cycles. If $L$ is a formal
power series in $u$ over $R$ with $L(0) = 0$ and $\exp L = A^r(x,u)$, then the $s$-th formal
derivative in $u$ satisfies
$$\frac{\partial^s}{\partial u^s} [A^r_k(x,u)]_s =
x^s \left(A(x,u) - \sum_{n=0}^{r-1} \frac{A_n(x)\, u^n}{n!}\right)^s \frac{L^{k-s}}{(k-s)!}.$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 37 (`jis-2025-25.5.7-thm-37`). -/
public theorem rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative
    {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r s k : ℕ) (hr : 1 ≤ r) (hk : s ≤ k)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
            cycleQuotientCount σ = k) x 1) =
      PowerSeries.C (x ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ n ∈ Finset.range r,
          PowerSeries.C (((n.factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ) * PowerSeries.X ^ n) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  let B := C (x ^ s) *
    (permExcedanceCycleEGF (fun _ _ => True) x 1 - ∑ i ∈ Finset.range r,
      C (((i.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ) * X ^ i) ^ s
  have hzero : constantCoeff (map Polynomial.C L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hL0,
      map_zero]
  have hexp : subst (map Polynomial.C L) (exp (Polynomial R)) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) (Polynomial.C x) 1 := by
    rw [← map_permEGF_one, ← hL, ← map_exp (f := Polynomial.C (R := R))]
    exact (map_subst (h := Polynomial.C) (HasSubst.of_constantCoeff_zero' hL0) (exp R)).symm
  have h := rAssociatedPermEGF_firstPoints_q_iterate_derivative (Polynomial.C x) Polynomial.X
    r s hr (map Polynomial.C L) hzero hexp
  have hmarked : (derivative (R := Polynomial R))^[s] (permExcedanceCycleEGF
      (fun n σ => IsRAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ)
      (Polynomial.C x) Polynomial.X) = C (Polynomial.X ^ s) * (map Polynomial.C B *
        subst (C Polynomial.X * map Polynomial.C L) (exp (Polynomial R))) := by
    rw [h]
    dsimp only [B]
    simp only [map_mul, map_C, map_sub, map_pow, map_sum, map_X, map_permEGF_one, map_rat_smul]
    ring
  ext n
  rw [← coeff_selected_derivative, hmarked, coeff_marked_product B L hL0 n s k hk]

/-- **Permutations with $k$ cycles, all of length greater than $r$, by excedances.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$ and $r, k \in \mathbb{N}$. For a permutation
$\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and
$c(\sigma)$ the number of cycles of $\sigma$, fixed points included. Let
$A^r(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points
included, as cycles of length $1$) have length greater than $r$, and let $A^r_k(x,u)$ be the same
series with the inner sum further restricted to the $\sigma$ with $c(\sigma) = k$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A^r(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A^r_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 34 (`jis-2025-25.5.7-thm-34`). -/
public theorem rAssociatedPermEGF_cycleCount_eq {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (r k : ℕ) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRAssociatedCyclePerm r) x 1) :
    permExcedanceCycleEGF (fun n σ => IsRAssociatedCyclePerm r n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • L ^ k := by
  cases r with
  | zero =>
    have hpos (n : ℕ) (σ : Equiv.Perm (Fin n)) : IsRAssociatedCyclePerm 0 n σ :=
      ⟨fun _ _ => zero_lt_one, fun _ hm =>
        zero_lt_one.trans (Equiv.Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hm))⟩
    simpa [permExcedanceCycleEGF, hpos] using permEGF_cycleCount_eq x k L hL0 (by
      simpa [permExcedanceCycleEGF, hpos] using hL)
  | succ r =>
    -- With no distinguished points the separation condition is vacuous.
    simpa [permExcedanceCycleEGF, FirstPointsInDistinctCycles] using
      rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative x (r + 1) 0 k
        (Nat.succ_pos _) (Nat.zero_le _) L hL0 hL

end MetaMathlibExt
