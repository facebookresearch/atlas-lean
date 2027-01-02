/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq

/-!
# Exponential generating function of permutations with bounded cycle lengths

The excedance-weighted generating function of permutations with cycle lengths at most
`r`, for `2 ≤ r`, is the exponential of the bounded circular-permutation generating
function. The proof converts the counting recurrence to a differential equation and
uses uniqueness with a prescribed constant coefficient.

For `1 ≤ r`, differentiating `s` times when the first `s` points lie in distinct cycles
leaves an EGF indexed by the unmarked points. Splitting off the cycle of the first marked
point gives one factor of the derivative of the circular EGF at each induction step.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 11.
-/

namespace MetaMathlibExt

/-- **Uniqueness for a linear differential equation of power series.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and let $a, f, g \in R[[X]]$. If $f' = a f$ and $g' = a g$, and $f$ and $g$
have the same constant coefficient, then $f = g$. -/
public theorem powerSeries_eq_of_derivative_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (a f g : PowerSeries R) (hf : PowerSeries.derivative f = a * f)
    (hg : PowerSeries.derivative g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  classical
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hp : PowerSeries.coeff n (a * f) = PowerSeries.coeff n (a * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hpn := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have h := congrArg (PowerSeries.coeff n) hf
      have h' := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at h h'
      have he : PowerSeries.coeff (n + 1) f * (n + 1) =
          PowerSeries.coeff (n + 1) g * (n + 1) := h.trans (hp.trans h'.symm)
      have hu : IsUnit (n + 1 : R) := by
        have hq : IsUnit (n + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
        simpa only [map_add, map_natCast, map_one] using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel he

/-- **A power series solving $A' = F' A$ is $\exp F$.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and let $F, A \in R[[X]]$, where $F$ has constant coefficient $0$ and $A$ has
constant coefficient $1$. If $A' = F' A$, then $A = \exp F$, the substitution of $F$ into the
exponential series $\sum_{n \ge 0} X^n/n!$. -/
public theorem eq_subst_exp_of_derivative_eq_derivative_mul {R : Type*} [CommRing R]
    [Algebra ℚ R]
    (F A : PowerSeries R) (hF : PowerSeries.constantCoeff F = 0)
    (hA : PowerSeries.constantCoeff A = 1)
    (hd : PowerSeries.derivative A = PowerSeries.derivative F * A) :
    A = PowerSeries.subst F (PowerSeries.exp R) := by
  apply powerSeries_eq_of_derivative_eq_mul (PowerSeries.derivative F) A _ hd
  · rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF),
      PowerSeries.derivative_exp, mul_comm]
  · rw [hA]
    symm
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF
      (PowerSeries.exp R)).trans (by simp)

private theorem weighted_convolution {R α β : Type*} [CommRing R]
    (s : Finset α) (t : Finset β) (e : α → ℕ) (f : β → ℕ)
    (x : R) (n : ℕ) (hbound : ∀ a ∈ s, ∀ b ∈ t, e a + f b ≤ n) :
    ∑ m ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (m + 1),
        ((s.filter (fun a => e a = i)).card : R) *
        ((t.filter (fun b => f b = m - i)).card : R)) * x ^ m =
      (∑ a ∈ s, x ^ e a) * ∑ b ∈ t, x ^ f b := by
  classical
  have hcard (m : ℕ) :
      ∑ i ∈ Finset.range (m + 1),
        (s.filter (fun a => e a = i)).card *
        (t.filter (fun b => f b = m - i)).card =
      ((s ×ˢ t).filter (fun p => e p.1 + f p.2 = m)).card := by
    let u := (s ×ˢ t).filter (fun p => e p.1 + f p.2 = m)
    have hu : (u : Set (α × β)).MapsTo (fun p => e p.1) (Finset.range (m + 1)) := by
      intro p hp
      simp only [u, Finset.mem_coe, Finset.mem_filter] at hp
      apply Finset.mem_range.mpr
      change e p.1 < m + 1
      omega
    rw [Finset.card_eq_sum_card_fiberwise hu]
    apply Finset.sum_congr rfl
    intro i hi
    have him := Finset.mem_range.mp hi
    rw [← Finset.card_product]
    congr 1
    ext p
    simp only [u, Finset.mem_filter, Finset.mem_product]
    grind
  calc
    _ = ∑ m ∈ Finset.range (n + 1),
        (((s ×ˢ t).filter (fun p => e p.1 + f p.2 = m)).card : R) * x ^ m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← hcard m, Nat.cast_sum]
      simp only [Nat.cast_mul]
    _ = ∑ p ∈ s ×ˢ t, x ^ (e p.1 + f p.2) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_fiberwise_of_maps_to'
          (s := s ×ˢ t) (t := Finset.range (n + 1))
          (g := fun p => e p.1 + f p.2)
          (fun p hp => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (hbound p.1 (Finset.mem_product.mp hp).1
              p.2 (Finset.mem_product.mp hp).2))) (fun m => x ^ m)
    _ = _ := by
      simp only [pow_add, Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm

private theorem rMinus_weight_succ {R : Type*} [CommRing R]
    (x : R) (r n : ℕ) (hr : 2 ≤ r) :
    ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r (n + 1)),
        x ^ excedanceCount (n + 1) σ =
      ∑ j ∈ Finset.Icc 1 (r - 1), (n.choose j : R) *
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + 1)) =>
          0 < j + 1 ∧ ∀ i k, σ.SameCycle i k), x ^ excedanceCount (j + 1) σ) *
        (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r (n - j)),
          x ^ excedanceCount (n - j) σ) +
      ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm r n),
        x ^ excedanceCount n σ := by
  classical
  let S (k : ℕ) := Finset.univ.filter (IsRMinusAssociatedCyclePerm r k)
  let C (k : ℕ) := Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
    0 < k ∧ ∀ i l, σ.SameCycle i l)
  have hfit (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
      excedanceCount (k + 1) σ ≤ k := by
    have hs : Finset.univ.filter (fun i : Fin (k + 1) => i < σ i) ⊆
        Finset.univ.erase (Fin.last k) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro he
      subst i
      exact (not_lt_of_ge (Fin.le_last _)) hi
    simpa only [excedanceCount, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] using Finset.card_le_card hs
  have hw (k N : ℕ) (s : Finset (Equiv.Perm (Fin k)))
      (hs : ∀ σ ∈ s, excedanceCount k σ ≤ N) :
      ∑ m ∈ Finset.range (N + 1),
        ((s.filter (fun σ => excedanceCount k σ = m)).card : R) * x ^ m =
      ∑ σ ∈ s, x ^ excedanceCount k σ := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_fiberwise_of_maps_to'
        (fun σ hσ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs σ hσ)))
        (fun m => x ^ m)
  have hnfit (σ : Equiv.Perm (Fin n)) : excedanceCount n σ ≤ n := by
    simpa only [excedanceCount, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i : Fin n => i < σ i)
  calc
    _ = ∑ m ∈ Finset.range (n + 1),
        (rMinusAssociatedStirlingEulerian r (n + 1) m : R) * x ^ m :=
      (hw (n + 1) n (S (n + 1)) (fun σ _ => hfit n σ)).symm
    _ = ∑ m ∈ Finset.range (n + 1),
        ((∑ j ∈ Finset.Icc 1 (r - 1), (n.choose j : R) *
          ∑ i ∈ Finset.range (m + 1), (circularEulerian (j + 1) i : R) *
            (rMinusAssociatedStirlingEulerian r (n - j) (m - i) : R)) +
          (rMinusAssociatedStirlingEulerian r n m : R)) * x ^ m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [rMinusAssociatedStirlingEulerian_succ r n m hr]
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    _ = (∑ j ∈ Finset.Icc 1 (r - 1), (n.choose j : R) *
          ∑ m ∈ Finset.range (n + 1),
            (∑ i ∈ Finset.range (m + 1), (circularEulerian (j + 1) i : R) *
              (rMinusAssociatedStirlingEulerian r (n - j) (m - i) : R)) * x ^ m) +
        ∑ σ ∈ S n, x ^ excedanceCount n σ := by
      rw [← hw n n (S n) (fun σ _ => hnfit σ)]
      simp only [S, rMinusAssociatedStirlingEulerian, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjn : j ≤ n
      · have hb : ∀ σ ∈ C (j + 1), ∀ τ ∈ S (n - j),
            excedanceCount (j + 1) σ + excedanceCount (n - j) τ ≤ n := by
          intro σ _ τ _
          have hσ := hfit j σ
          have hτ : excedanceCount (n - j) τ ≤ n - j := by
            simpa only [excedanceCount, Finset.card_univ, Fintype.card_fin] using
              Finset.card_filter_le Finset.univ (fun i : Fin (n - j) => i < τ i)
          omega
        have hc := weighted_convolution (C (j + 1)) (S (n - j))
          (excedanceCount (j + 1)) (excedanceCount (n - j)) x n hb
        simpa only [C, S, Finset.filter_filter, circularEulerian,
          rMinusAssociatedStirlingEulerian, mul_assoc] using
          congrArg (fun a : R => (n.choose j : R) * a) hc
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < j)]
        simp

/-- **Factorial weights of consecutive indices.** Let $R$ be a commutative $\mathbb{Q}$-algebra,
$n \in \mathbb{N}$ and $a \in R$. Then
$$\frac{1}{(n+1)!}\, a \cdot (n + 1) = \frac{1}{n!}\, a.$$ -/
public theorem inv_factorial_succ_smul_mul_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a : R) :
    (((n + 1).factorial : ℚ)⁻¹) • a * (n + 1) = ((n.factorial : ℚ)⁻¹) • a := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_exp R)
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_exp] at h
  simpa only [Algebra.smul_def, one_div, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun c => c * a) h

/-- **Product of two factorial weights.** Let $R$ be a commutative $\mathbb{Q}$-algebra, let
$j \le n$ be natural numbers and let $a, b \in R$. Then
$$\frac{1}{j!}\, a \cdot \frac{1}{(n-j)!}\, b = \frac{1}{n!} \binom{n}{j}\, a\, b.$$ -/
public theorem inv_factorial_smul_mul_inv_factorial_sub_smul {R : Type*} [CommRing R]
    [Algebra ℚ R]
    (n j : ℕ) (hj : j ≤ n) (a b : R) :
    (((j.factorial : ℚ)⁻¹) • a) * ((((n - j).factorial : ℚ)⁻¹) • b) =
      ((n.factorial : ℚ)⁻¹) • ((n.choose j : R) * a * b) := by
  have hc : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hjf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj : ((n - j).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - j)
  have hq : (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
    field_simp
    nlinarith [hc]
  simp only [Algebra.smul_def]
  calc
    _ = algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹) * (a * b) := by
      rw [map_mul]
      ring
    _ = _ := by rw [hq, map_mul, map_natCast]; ring

private theorem derivative_circular_bounded {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.derivative
      (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) =
      1 + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C (((j.factorial : ℚ)⁻¹) •
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + 1)) =>
            0 < j + 1 ∧ ∀ i k, σ.SameCycle i k), x ^ excedanceCount (j + 1) σ)) *
          PowerSeries.X ^ j := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF]
  simp only [one_pow, mul_one, map_add, map_sum, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul_X_pow]
  cases n with
  | zero =>
    have hp (σ : Equiv.Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
    simp [hr, hp, excedanceCount]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    by_cases hn : n + 1 + 1 ≤ r
    · have hj : n + 1 ∈ Finset.Icc 1 (r - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (n + 1)]
      · simp only [hn, and_true, ite_true]
        exact inv_factorial_succ_smul_mul_succ (n + 1) _
      · intro j _ hje
        exact ite_eq_right (by omega)
      · exact fun h => (h hj).elim
    · have he : ∀ j ∈ Finset.Icc 1 (r - 1), n + 1 ≠ j := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        omega
      simp only [hn, and_false, Finset.filter_false,
        Finset.sum_empty, smul_zero, zero_mul]
      symm
      exact Finset.sum_eq_zero (fun j hj => ite_eq_right (he j hj))

private theorem derivative_rMinus {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.derivative (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) =
      PowerSeries.derivative
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) *
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 := by
  classical
  rw [derivative_circular_bounded x r (by omega), add_mul, one_mul, Finset.sum_mul]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF,
    one_pow, mul_one, map_add, map_sum, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  rw [inv_factorial_succ_smul_mul_succ, rMinus_weight_succ x r n hr, smul_add, Finset.smul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hjn : j ≤ n
  · simp only [hjn, ite_true]
    exact (inv_factorial_smul_mul_inv_factorial_sub_smul n j hjn _ _).symm
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j)]
    simp only [hjn, ite_false, Nat.cast_zero, zero_mul, smul_zero, mul_zero]

@[expose] public section

/-- **Exponential generating function of permutations with cycle lengths at most $r$.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r \ge 2$ be a natural number. For a
permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances
(indices $i$ with $\sigma(i) > i$), and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements. Then
$$A^{r-}(x,u) = \exp\left(u + x \sum_{j=1}^{r-1} \frac{A_j(x)\, u^{j+1}}{(j+1)!}\right),$$
where $\exp$ of a series with zero constant term is its substitution into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 11 (`jis-2025-25.5.7-thm-11`). -/
public theorem rMinusAssociatedPermEGF_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 =
      PowerSeries.subst
        (PowerSeries.X + ∑ j ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C ((((j + 1).factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) *
            PowerSeries.X ^ (j + 1))
        (PowerSeries.exp R)
    := by
  rw [← circularRMinusPermEGF_eq x r (by omega)]
  apply eq_subst_exp_of_derivative_eq_derivative_mul
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [coeff_permExcedanceCycleEGF]
  · have hp : IsRMinusAssociatedCyclePerm r 0 (1 : Equiv.Perm (Fin 0)) := by
      simp [IsRMinusAssociatedCyclePerm]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [coeff_permExcedanceCycleEGF, Finset.filter_singleton, hp, excedanceCount]
  · exact derivative_rMinus x r hr

/-! ### Marking separated points -/

private theorem coeff_iterate_derivative_permEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x : R) (s n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF P x 1)) =
      ((n.factorial : ℚ)⁻¹) • ∑ σ ∈ Finset.univ.filter (P (n + s)),
        x ^ excedanceCount (n + s) σ := by
  induction s generalizing n with
  | zero => simp [coeff_permExcedanceCycleEGF]
  | succ s ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih,
      inv_factorial_succ_smul_mul_succ, show n + 1 + s = n + s.succ by omega]

private theorem derivative_marked_cycle {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.derivative
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1) =
      1 + ∑ j ∈ Finset.Icc 1 (r - 1),
        PowerSeries.C (((j.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin j), x ^ excedanceCount j σ)) * PowerSeries.X ^ j := by
  rw [circularRMinusPermEGF_eq x r hr, map_add, PowerSeries.derivative_X, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
    PowerSeries.derivative_X_pow_succ, ← mul_assoc, ← map_mul, inv_factorial_succ_smul_mul_succ]

/-- **Derivative formula for permutations with cycle lengths at most $r$ and separated first
points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let $r, s$ be natural
numbers with $r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for
its number of excedances (indices $i$ with $\sigma(i) > i$), and let
$A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Say that the first $s$ points of $\sigma$ are
separated when the points $i < \min(s, n)$ lie in pairwise distinct cycles. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let $F(u)$ be the same series with the inner sum restricted to those
$\sigma$ whose first $s$ points are separated. Then the $s$-th derivative of $F$ with respect to
$u$ is
$$F^{(s)}(u) = \left(1 + x \sum_{i=1}^{r-1} \frac{A_i(x)\, u^i}{i!}\right)^s A^{r-}(x,u).$$

The paper states $r \ge 2$; the case $r = 1$ also holds (both sides are $\exp(u)$), while for
$r = 0$ and $s = 1$ the identity fails (the left side is $0$, the right side $1$).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 17 (`jis-2025-25.5.7-thm-17`). -/
public theorem rMinusAssociatedPermEGF_firstPoints_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (r s : ℕ) (hr : 1 ≤ r) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ)
          x 1) =
      (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) ^ s *
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1 := by
  rw [← derivative_marked_cycle x r hr]
  induction s with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    congr 1
    funext n σ
    simp [FirstPointsInDistinctCycles]
  | succ s ih =>
    rw [pow_succ', mul_assoc, ← ih]
    apply PowerSeries.ext
    intro n
    rw [coeff_iterate_derivative_permEGF, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Nat.add_assoc n s 1,
      rMinusFirstPoints_weight_succ x r n s, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF, inv_factorial_succ_smul_mul_succ,
      coeff_iterate_derivative_permEGF,
      inv_factorial_smul_mul_inv_factorial_sub_smul n j
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    simp only [one_pow, mul_one]

end

end MetaMathlibExt
