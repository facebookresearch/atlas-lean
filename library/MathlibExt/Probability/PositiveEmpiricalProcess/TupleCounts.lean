/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Count multisets of tuples

Sums over tuples $y \in \Omega^n$ weighted by $\prod_j \mu(y_j)$ of a function of the count
multiset of $y$ are sums over multisets weighted by the multinomial mass. Splitting a tuple of
length $K N$ into $K$ blocks of length $N$ bounds such a sum for a subadditive function.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The count multiset of a tuple of length $n$ has size $n$. -/
public theorem sum_count {n : ℕ} (y : Fin n → Ω) : ∑ x, count y x = n := by
  simpa [count] using
    (Finset.card_eq_sum_card_fiberwise (f := y) (s := univ) (t := univ) (by simp)).symm

/-- For a finite set $\Omega$, an integer $n \ge 0$, a tuple
$y = (y_0, \dots, y_{n-1}) \in \Omega^n$ and a function $g : \Omega \to R$ into a commutative
semiring $R$, $\sum_{x \in \Omega} \operatorname{count}(y)(x)\, g(x) = \sum_{j=0}^{n-1} g(y_j)$,
where $\operatorname{count}(y)(x)$ is the number of indices $j$ with $y_j = x$. -/
public theorem sum_count_mul {R : Type*} [CommSemiring R] {n : ℕ} (y : Fin n → Ω) (g : Ω → R) :
    ∑ x, (count y x : R) * g x = ∑ j, g (y j) := by
  rw [← Finset.sum_fiberwise' univ y g]
  simp [count, sum_const, nsmul_eq_mul]

/-- A product along a tuple is a product of powers indexed by its count multiset. -/
private theorem prod_eq_prod_pow_count {M : Type*} [CommMonoid M] {n : ℕ} (y : Fin n → Ω)
    (f : Ω → M) : ∏ j, f (y j) = ∏ x, f x ^ count y x := by
  rw [← Finset.prod_fiberwise' univ y f]
  simp [count, prod_const]

/-- The number of tuples of length $n$ with count multiset $W$ is the multinomial coefficient
of $W$. -/
private theorem card_count_eq {n : ℕ} {W : Ω → ℕ} (hW : W ∈ piAntidiag univ n) :
    #{y : Fin n → Ω | count y = W} = Nat.multinomial univ W := by
  let e : (Ω → ℕ) ≃ (Ω →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hmon : ∀ V : Ω → ℕ,
      (∏ x, (MvPolynomial.X x : MvPolynomial Ω ℕ) ^ V x) = MvPolynomial.monomial (e V) 1 := by
    intro V
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_pow]
    rfl
  have h1 : (∑ x, (MvPolynomial.X x : MvPolynomial Ω ℕ)) ^ n =
      ∑ y : Fin n → Ω, MvPolynomial.monomial (e (count y)) 1 := by
    rw [Fintype.sum_pow]
    exact sum_congr rfl fun y _ ↦ by rw [prod_eq_prod_pow_count, hmon]
  have h2 : (∑ x, (MvPolynomial.X x : MvPolynomial Ω ℕ)) ^ n =
      ∑ V ∈ piAntidiag univ n, MvPolynomial.monomial (e V) (Nat.multinomial univ V) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine sum_congr rfl fun V _ ↦ ?_
    rw [hmon, ← nsmul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have h := congrArg (fun p : MvPolynomial Ω ℕ ↦ p.coeff (e W)) (h1.symm.trans h2)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, e.apply_eq_iff_eq] at h
  rw [Finset.sum_ite_eq_of_mem _ _ _ hW, Finset.sum_boole] at h
  simpa [eq_comm] using h

/-- For a finite set $\Omega$, weights $\mu : \Omega \to \mathbb{R}$, $n \in \mathbb{N}$ and a
function $F$ from multisets over $\Omega$ to $\mathbb{R}$,
$\sum_{y \in \Omega^n} \bigl(\prod_{j} \mu(y_j)\bigr)
F(\operatorname{count}(y)) = \sum_{W} \frac{n!}{\prod_x W(x)!} \prod_x \mu(x)^{W(x)} F(W)$, where
$\operatorname{count}(y)$ is the multiset of the entries of $y$ (its multiplicity at $x$ is the
number of indices $j$ with $y_j = x$), and the sum on the right runs over the multisets $W$ over
$\Omega$ with $\sum_x W(x) = n$. -/
public theorem sum_prod_mul_eq_sum_multinomialMass (μ : Ω → ℝ) (n : ℕ) (F : (Ω → ℕ) → ℝ) :
    ∑ y : Fin n → Ω, (∏ j, μ (y j)) * F (count y) =
      ∑ W ∈ piAntidiag univ n, multinomialMass μ n W * F W := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := piAntidiag univ n) (g := count)
    (fun y _ ↦ by simp [mem_piAntidiag, sum_count])]
  refine sum_congr rfl fun W hW ↦ ?_
  rw [sum_congr rfl fun y hy ↦ by rw [prod_eq_prod_pow_count, (mem_filter.1 hy).2], sum_const,
    card_count_eq hW, nsmul_eq_mul, multinomialMass]
  have hspec := Nat.multinomial_spec univ W
  rw [(mem_piAntidiag.1 hW).1] at hspec
  have hne : (∏ x, ((W x)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun x _ ↦ Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hm : (Nat.multinomial univ W : ℝ) = (n ! : ℝ) / ∏ x, ((W x)! : ℝ) := by
    refine eq_div_of_mul_eq hne ?_
    exact_mod_cast (mul_comm _ _).trans hspec
  rw [hm, mul_assoc]

/-- For a finite set $\Omega$, weights $\mu : \Omega \to \mathbb{R}$ and $n \in \mathbb{N}$, the
multinomial masses $\frac{n!}{\prod_x W(x)!} \prod_x \mu(x)^{W(x)}$ of the multisets $W$ over
$\Omega$ with $\sum_x W(x) = n$ sum to $(\sum_x \mu(x))^n$. -/
public theorem sum_multinomialMass (μ : Ω → ℝ) (n : ℕ) :
    ∑ W ∈ piAntidiag univ n, multinomialMass μ n W = (∑ x, μ x) ^ n := by
  have h := sum_prod_mul_eq_sum_multinomialMass μ n fun _ ↦ 1
  simp only [mul_one] at h
  rw [← h, Fintype.sum_pow]

omit [DecidableEq Ω] in
/-- Multinomial masses of nonnegative weights are nonnegative. -/
public theorem multinomialMass_nonneg {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (n : ℕ) (W : Ω → ℕ) :
    0 ≤ multinomialMass μ n W :=
  mul_nonneg (by positivity) (prod_nonneg fun x _ ↦ pow_nonneg (hμ x) _)

omit [Fintype Ω] in
/-- The count multiset of a concatenation is the sum of the count multisets. -/
private theorem count_append {a b : ℕ} (u : Fin a → Ω) (v : Fin b → Ω) :
    count (Fin.append u v) = count u + count v := by
  ext x
  simp only [count, Pi.add_apply, card_filter]
  rw [Fin.sum_univ_add]
  simp

omit [DecidableEq Ω] in
/-- For a probability vector the products along tuples of length $m$ sum to one. -/
private theorem sum_prod_eq_one {μ : Ω → ℝ} (hμ1 : ∑ x, μ x = 1) (m : ℕ) :
    ∑ y : Fin m → Ω, ∏ j, μ (y j) = 1 := by
  rw [← Fintype.sum_pow, hμ1, one_pow]

/-- The $\mu$-average of a subadditive $F$ over count multisets of tuples of length
$a + b$ is at most the sum of the averages over lengths $a$ and $b$. -/
private theorem sum_prod_mul_count_add_le {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (F : (Ω → ℕ) → ℝ) (hF : ∀ A B, F (A + B) ≤ F A + F B) (a b : ℕ) :
    ∑ y : Fin (a + b) → Ω, (∏ j, μ (y j)) * F (count y) ≤
      ∑ y : Fin a → Ω, (∏ j, μ (y j)) * F (count y) +
        ∑ y : Fin b → Ω, (∏ j, μ (y j)) * F (count y) := by
  have hc : ∀ (u : Fin a → Ω) (v : Fin b → Ω),
      count (Fin.appendEquiv a b (u, v)) = count u + count v := count_append
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  simp only [hc, Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  calc ∑ u : Fin a → Ω, ∑ v : Fin b → Ω,
        (∏ i, μ (u i)) * (∏ i, μ (v i)) * F (count u + count v)
      ≤ ∑ u : Fin a → Ω, ∑ v : Fin b → Ω,
          (∏ i, μ (u i)) * (∏ i, μ (v i)) * (F (count u) + F (count v)) := by
        gcongr with u _ v _
        · exact mul_nonneg (prod_nonneg fun i _ ↦ hμ0 _) (prod_nonneg fun i _ ↦ hμ0 _)
        · exact hF _ _
    _ = _ := by
        simp only [mul_add, sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun u _ ↦ ?_
          calc ∑ v : Fin b → Ω, (∏ i, μ (u i)) * (∏ i, μ (v i)) * F (count u)
              = ∑ v : Fin b → Ω, (∏ i, μ (u i)) * F (count u) * ∏ i, μ (v i) :=
                sum_congr rfl fun v _ ↦ by ring
            _ = (∏ i, μ (u i)) * F (count u) := by rw [← mul_sum, sum_prod_eq_one hμ1, mul_one]
        · rw [sum_comm]
          refine sum_congr rfl fun v _ ↦ ?_
          calc ∑ u : Fin a → Ω, (∏ i, μ (u i)) * (∏ i, μ (v i)) * F (count v)
              = (∑ u : Fin a → Ω, ∏ i, μ (u i)) * ((∏ i, μ (v i)) * F (count v)) := by
                rw [sum_mul]
                exact sum_congr rfl fun u _ ↦ by ring
            _ = (∏ i, μ (v i)) * F (count v) := by rw [sum_prod_eq_one hμ1, one_mul]

/-- For a probability vector $\mu$, a subadditive function $F$ of multisets and $K > 0$, the
$\mu$-average of $F$ over count multisets of tuples of length $K N$ is at most $K$ times the
average over tuples of length $N$. -/
public theorem sum_prod_mul_count_le_mul {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (F : (Ω → ℕ) → ℝ) (hF : ∀ A B, F (A + B) ≤ F A + F B) (K N : ℕ) (hK : 0 < K) :
    ∑ y : Fin (K * N) → Ω, (∏ j, μ (y j)) * F (count y) ≤
      K * ∑ y : Fin N → Ω, (∏ j, μ (y j)) * F (count y) := by
  induction K, hK using Nat.le_induction with
  | base => rw [Nat.one_mul, Nat.cast_one, one_mul]
  | succ K hK ih =>
    rw [Nat.succ_mul]
    refine (sum_prod_mul_count_add_le hμ0 hμ1 F hF _ _).trans ?_
    push_cast
    linarith

omit [DecidableEq Ω] in
/-- The score is subadditive in the multiset. -/
public theorem score_add_le (Λ : Finset (Ω → ℝ≥0)) (A B : Ω → ℕ) :
    score Λ (A + B) ≤ score Λ A + score Λ B := by
  unfold score
  refine Finset.sup_le fun l hl ↦ ?_
  simp only [Pi.add_apply, Nat.cast_add, add_mul, sum_add_distrib]
  exact add_le_add (le_sup (f := fun l ↦ ∑ x, (A x : ℝ≥0) * l x) hl)
    (le_sup (f := fun l ↦ ∑ x, (B x : ℝ≥0) * l x) hl)

end MathlibExt.PositiveEmpiricalProcess
