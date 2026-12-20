/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
public import Mathlib.Algebra.Polynomial.Derivative


/-!
# Signed excedance sum with separated first points

This module defines the condition that the first points occupy distinct cycles and proves
the signed excedance identity by insertion of the largest point and a polynomial recurrence.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Corollary 49.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

/-- **First points in distinct cycles.** For natural numbers $s$ and $n$, a permutation $\sigma$
of $\{0, 1, \dots, n-1\}$ has its first $s$ points in distinct cycles when any two points
$i, j < s$ that lie in the same cycle of $\sigma$ are equal. When $n < s$, only the points below
$n$ are constrained.

This is the side condition of the paper's $(r^-,k,s)$-, $(r^+,\star,s)$-, $((r),k,s)$-cycle and
$s$-fixed-points permutations.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Section 1 (definitions of `(r^-,k,s)`-cycle and
`s`-fixed-points permutations). -/
public def FirstPointsInDistinctCycles (s n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (i : ℕ) < s → (j : ℕ) < s → σ.SameCycle i j → i = j

public instance (s n : ℕ) : DecidablePred (FirstPointsInDistinctCycles s n) :=
  fun σ => by unfold FirstPointsInDistinctCycles; infer_instance

private noncomputable def liftLast {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  e.extendDomain (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).toEquivRange

private theorem liftLast_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLast e i.castSucc = (e i).castSucc := by
  change e.extendDomain (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).toEquivRange
    ((Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).toEquivRange i) = _
  rw [Equiv.Perm.extendDomain_apply_image]
  rfl

private theorem liftLast_last {n : ℕ} (e : Equiv.Perm (Fin n)) :
    liftLast e (Fin.last n) = Fin.last n := by
  unfold liftLast
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨i, hi⟩
  have h := congrArg Fin.val hi
  simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at h
  exact i.isLt.ne h

private theorem liftLast_cycles {n : ℕ} (e : Equiv.Perm (Fin n)) :
    cycleQuotientCount (liftLast e) = cycleQuotientCount e + 1 := by
  classical
  rw [cycleQuotientCount_eq, cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints,
    Equiv.Perm.card_fixedPoints]
  simp only [liftLast, Equiv.Perm.cycleType_extendDomain, Fintype.card_fin]
  have h := e.sum_cycleType_le
  simp only [Fintype.card_fin] at h
  omega

private noncomputable def insertLast {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (Fin.last n) (e i).castSucc * liftLast e

private theorem liftLast_sameCycle {n : ℕ} (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    (liftLast e).SameCycle i.castSucc j.castSucc ↔ e.SameCycle i j := by
  change (e.extendDomain (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).toEquivRange).SameCycle
    ((Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).toEquivRange i)
    ((Fin.castSuccEmb : Fin n ↪ Fin (n + 1)).toEquivRange j) ↔ _
  exact Equiv.Perm.sameCycle_extendDomain

private theorem liftLast_not_sameCycle_last {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    ¬ (liftLast e).SameCycle (Fin.last n) i.castSucc := by
  intro h
  have hi := congrArg Fin.val (h.eq_of_left (liftLast_last e))
  simp only [Fin.val_last, Fin.val_castSucc] at hi
  exact i.isLt.ne' hi

private theorem insertLast_cycles {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleQuotientCount (insertLast e i) = cycleQuotientCount e := by
  have h := cycleQuotientCount_swap_mul_of_not_sameCycle
    (liftLast_not_sameCycle_last e (e i))
  rw [← insertLast, liftLast_cycles] at h
  omega

private theorem insertLast_sameCycle {n : ℕ} (e : Equiv.Perm (Fin n)) (i j k : Fin n) :
    (insertLast e i).SameCycle j.castSucc k.castSucc ↔ e.SameCycle j k := by
  change (Equiv.Perm.SameCycle.setoid (insertLast e i)) j.castSucc k.castSucc ↔ _
  rw [insertLast, sameCycle_setoid_swap_mul_of_not_sameCycle
    (liftLast_not_sameCycle_last e (e i)), sup_sameCycle_setoid_swap_iff]
  change (liftLast e).SameCycle j.castSucc k.castSucc ∨
    ((liftLast e).SameCycle j.castSucc (Fin.last n) ∧
      (liftLast e).SameCycle (e i).castSucc k.castSucc) ∨
    ((liftLast e).SameCycle j.castSucc (e i).castSucc ∧
      (liftLast e).SameCycle (Fin.last n) k.castSucc) ↔ _
  have hj : ¬ (liftLast e).SameCycle j.castSucc (Fin.last n) :=
    fun h => liftLast_not_sameCycle_last e j h.symm
  simp [hj, liftLast_not_sameCycle_last e k, liftLast_sameCycle]

private theorem firstPoints_extend_iff {n : ℕ} (s : ℕ) (hs : s ≤ n)
    (e : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin (n + 1)))
    (hg : ∀ i j : Fin n, g.SameCycle i.castSucc j.castSucc ↔ e.SameCycle i j) :
    FirstPointsInDistinctCycles s (n + 1) g ↔ FirstPointsInDistinctCycles s n e := by
  constructor
  · intro h i j hi hj hij
    exact Fin.castSucc_injective n (h i.castSucc j.castSucc hi hj ((hg i j).mpr hij))
  · intro h i j hi hj hij
    let a : Fin n := ⟨i, lt_of_lt_of_le hi hs⟩
    let b : Fin n := ⟨j, lt_of_lt_of_le hj hs⟩
    have hab : a = b := h a b hi hj ((hg a b).mp hij)
    exact Fin.ext (congrArg (fun v : Fin n => (v : ℕ)) hab)

private theorem liftLast_excedances {n : ℕ} (e : Equiv.Perm (Fin n)) :
    excedanceCount (n + 1) (liftLast e) = excedanceCount n e := by
  rw [excedanceCount_eq_sum, Fin.sum_univ_castSucc]
  simp [liftLast_apply, liftLast_last, excedanceCount_eq_sum]

private theorem insertLast_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    insertLast e i j.castSucc = if j = i then Fin.last n else (e j).castSucc := by
  rw [insertLast, Equiv.Perm.mul_apply, liftLast_apply]
  by_cases h : j = i
  · simp [h]
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · simp [h]
    · exact Fin.ne_of_lt (Fin.castSucc_lt_last _)
    · exact fun he => h (e.injective (Fin.castSucc_injective n he))

private theorem insertLast_last {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    insertLast e i (Fin.last n) = (e i).castSucc := by
  simp [insertLast, liftLast_last]

private theorem insertLast_excedances {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    excedanceCount (n + 1) (insertLast e i) =
      excedanceCount n e + if i < e i then 0 else 1 := by
  rw [excedanceCount_eq_sum, Fin.sum_univ_castSucc]
  simp only [insertLast_last, not_lt_of_ge (Fin.le_last _), ite_false, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      if j.castSucc < insertLast e i j.castSucc then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if j < e j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [insertLast_apply, Finset.ne_of_mem_erase hj]
  rw [hsum, insertLast_apply]
  simp only [Fin.castSucc_lt_last, ↓reduceIte]
  rw [excedanceCount_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  split_ifs <;> omega

private theorem rotate_symm_succ {n : ℕ} (i : Fin n) :
    (finRotate (n + 1)).symm i.succ = i.castSucc := by
  apply (finRotate (n + 1)).injective
  rw [Equiv.apply_symm_apply]
  exact (finRotate_of_lt i.isLt).symm

private theorem rotate_symm_zero (n : ℕ) :
    (finRotate (n + 1)).symm 0 = Fin.last n := by
  apply (finRotate (n + 1)).injective
  rw [Equiv.apply_symm_apply, finRotate_last]

/-- For `n : ℕ`, `p : Fin (n + 1)` and `e : Equiv.Perm (Fin n)`, conjugating
`decomposeFin.symm (p, e)` by `finRotate (n + 1)` gives `liftLast e` followed by
`Equiv.swap (Fin.last n) ((finRotate (n + 1)).symm p)`. -/
private theorem rotated_decomposeFin {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    (finRotate (n + 1))⁻¹ * Equiv.Perm.decomposeFin.symm (p, e) * finRotate (n + 1) =
      Equiv.swap (Fin.last n) ((finRotate (n + 1)).symm p) * liftLast e := by
  apply Equiv.ext
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (finRotate (n + 1)).symm
      (Equiv.Perm.decomposeFin.symm (p, e) (finRotate (n + 1) (Fin.last n))) = _
    rw [finRotate_last, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply,
      liftLast_last, Equiv.swap_apply_left]
  · change (finRotate (n + 1)).symm
      (Equiv.Perm.decomposeFin.symm (p, e) (finRotate (n + 1) k.castSucc)) = _
    have hr : finRotate (n + 1) k.castSucc = k.succ := finRotate_of_lt k.isLt
    rw [hr, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply, liftLast_apply,
      ← rotate_symm_zero, ← rotate_symm_succ, (finRotate (n + 1)).symm.injective.swap_apply]

private theorem rotated_fixed {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (finRotate (n + 1))⁻¹ * Equiv.Perm.decomposeFin.symm (0, e) * finRotate (n + 1) =
      liftLast e := by
  rw [rotated_decomposeFin, rotate_symm_zero, Equiv.swap_self]
  exact one_mul (liftLast e)

private theorem rotated_insert {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    (finRotate (n + 1))⁻¹ * Equiv.Perm.decomposeFin.symm ((e i).succ, e) *
        finRotate (n + 1) = insertLast e i := by
  rw [rotated_decomposeFin, rotate_symm_succ, insertLast]

private theorem sum_insertLast {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Equiv.Perm (Fin (n + 1)) → R) :
    ∑ g, f g = ∑ e : Equiv.Perm (Fin n), (f (liftLast e) + ∑ i, f (insertLast e i)) := by
  classical
  calc
    _ = ∑ g, f ((finRotate (n + 1))⁻¹ * g * finRotate (n + 1)) := by
      simpa only [Equiv.permCongr_eq_mul, Equiv.Perm.inv_def, Equiv.symm_symm] using
        ((Equiv.permCongr (finRotate (n + 1)).symm).sum_comp f).symm
    _ = ∑ e : Equiv.Perm (Fin n), ∑ p : Fin (n + 1),
        f ((finRotate (n + 1))⁻¹ * Equiv.Perm.decomposeFin.symm (p, e) *
          finRotate (n + 1)) := by
      rw [← Equiv.Perm.decomposeFin.symm.sum_comp
        (fun g => f ((finRotate (n + 1))⁻¹ * g * finRotate (n + 1))),
        Fintype.sum_prod_type_right]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Fin.sum_univ_succ, rotated_fixed]
      congr 1
      rw [← Equiv.sum_comp e (fun p => f ((finRotate (n + 1))⁻¹ *
        Equiv.Perm.decomposeFin.symm (p.succ, e) * finRotate (n + 1)))]
      simp only [rotated_insert]

/-- **Cycle and excedance polynomial with separated first points.** For a commutative ring $R$,
natural numbers $n$ and $s$ and $q \in R$, this is the polynomial over $R$
$\sum_{\sigma} q^{c(\sigma)} X^{e(\sigma)}$, summed over the permutations $\sigma$ of
$\{0, \dots, n-1\}$ in which any two points below $s$ that lie in the same cycle are equal
(`FirstPointsInDistinctCycles s n`); here $c(\sigma)$ is the number of cycles of $\sigma$, fixed
points included, and $e(\sigma)$ the number of points $i$ with $\sigma(i) > i$. -/
public noncomputable def firstPointsPolynomial {R : Type*} [CommRing R]
    (n s : ℕ) (q : R) : R[X] :=
  ∑ e : Equiv.Perm (Fin n), if FirstPointsInDistinctCycles s n e then
    C (q ^ cycleQuotientCount e) * X ^ excedanceCount n e else 0

/-- Over a commutative semiring `R`, for `p : R[X]` and `m : ℕ`,
`p * derivative (p ^ m) = C (m : R) * p ^ m * derivative p`. -/
private theorem mul_derivative_pow {R : Type*} [CommSemiring R] (p : R[X]) (m : ℕ) :
    p * derivative (p ^ m) = C (m : R) * p ^ m * derivative p := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private theorem insertLast_power_sum {R : Type*} [CommRing R] (n : ℕ)
    (e : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (X : R[X]) ^ (excedanceCount n e + if i < e i then 0 else 1) =
      C (n : R) * X * X ^ excedanceCount n e +
        X * (1 - X) * derivative (X ^ excedanceCount n e : R[X]) := by
  classical
  let k := excedanceCount n e
  have hd : X * derivative (X ^ k : R[X]) = C (k : R) * X ^ k := by
    rw [mul_derivative_pow X k, derivative_X, mul_one]
  have hsum : (∑ i : Fin n, (X : R[X]) ^ (k + if i < e i then 0 else 1)) =
      C (k : R) * X ^ k +
        C (((Finset.univ.filter fun i : Fin n => ¬ i < e i).card : ℕ) : R) * X ^ (k + 1) := by
    calc
      _ = ∑ i : Fin n, if i < e i then (X : R[X]) ^ k else X ^ (k + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ = _ := by
        simp [Finset.sum_ite, nsmul_eq_mul, k, excedanceCount]
  have hcard : k + (Finset.univ.filter fun i : Fin n => ¬ i < e i).card = n := by
    simp only [k, excedanceCount]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hc : C (k : R) +
      C (((Finset.univ.filter fun i : Fin n => ¬ i < e i).card : ℕ) : R) = C (n : R) := by
    rw [← map_add, ← Nat.cast_add, hcard]
  change (∑ i : Fin n, (X : R[X]) ^ (k + if i < e i then 0 else 1)) =
    C (n : R) * X * X ^ k + X * (1 - X) * derivative (X ^ k : R[X])
  rw [hsum, pow_succ]
  have hd' : X * (1 - X) * derivative (X ^ k : R[X]) =
      (1 - X) * (C (k : R) * X ^ k) := by
    calc
      _ = (1 - X) * (X * derivative (X ^ k : R[X])) := by ring
      _ = _ := by rw [hd]
  rw [← hc, hd']
  ring

/-- **Insertion recurrence for the separated-first-points polynomial.** Let $R$ be a commutative
ring, $q \in R$ and $s \le n$ natural numbers, and write $P_m$ for
`firstPointsPolynomial m s q`. Then $P_{n+1} = (q + nX) P_n + X(1-X) P_n'$, where $P_n'$ is the
formal derivative of $P_n$. -/
public theorem firstPointsPolynomial_succ {R : Type*} [CommRing R]
    (n s : ℕ) (hs : s ≤ n) (q : R) :
    firstPointsPolynomial (n + 1) s q =
      (C q + C (n : R) * X) * firstPointsPolynomial n s q +
        X * (1 - X) * derivative (firstPointsPolynomial n s q) := by
  classical
  rw [firstPointsPolynomial, sum_insertLast n]
  calc
    _ = ∑ e : Equiv.Perm (Fin n),
        ((C q + C (n : R) * X) *
          (if FirstPointsInDistinctCycles s n e then
            C (q ^ cycleQuotientCount e) * X ^ excedanceCount n e else 0) +
        X * (1 - X) * derivative
          (if FirstPointsInDistinctCycles s n e then
            C (q ^ cycleQuotientCount e) * X ^ excedanceCount n e else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      have hf := firstPoints_extend_iff s hs e (liftLast e) (liftLast_sameCycle e)
      have hi (i : Fin n) :=
        firstPoints_extend_iff s hs e (insertLast e i) (insertLast_sameCycle e i)
      simp only [hf, hi, liftLast_cycles, liftLast_excedances, insertLast_cycles,
        insertLast_excedances]
      by_cases he : FirstPointsInDistinctCycles s n e
      · simp only [he, ite_true, ← Finset.mul_sum, insertLast_power_sum,
          derivative_C_mul, pow_succ, map_mul]
        ring
      · simp [he]
    _ = _ := by
      simp only [firstPointsPolynomial, derivative_sum, Finset.mul_sum,
        Finset.sum_add_distrib]

/-- **Distinct cycles for all points force the identity.** For a permutation $e$ of
$\{0, \dots, s-1\}$, the points below $s$ lie in pairwise distinct cycles of $e$ if and only
if $e$ is the identity.

Source: derived here. -/
public theorem firstPoints_all_iff (s : ℕ) (e : Equiv.Perm (Fin s)) :
    FirstPointsInDistinctCycles s s e ↔ e = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro i
    exact (h i (e i) i.isLt (e i).isLt ⟨1, rfl⟩).symm
  · rintro rfl i j _ _ hij
    exact Equiv.Perm.sameCycle_one.mp hij

/-- **Initial value of the separated-first-points polynomial.** For a commutative ring $R$, a
natural number $s$ and $q \in R$, `firstPointsPolynomial s s q` is the constant polynomial
$q^s$. -/
public theorem firstPointsPolynomial_initial {R : Type*} [CommRing R]
    (s : ℕ) (q : R) : firstPointsPolynomial s s q = C (q ^ s) := by
  classical
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin s)) = s :=
    (cycleQuotientCount_one (α := Fin s)).trans (Fintype.card_fin s)
  simp [firstPointsPolynomial, firstPoints_all_iff, hc, excedanceCount]

private theorem firstPointsPolynomial_closed_succ {R : Type*} [CommRing R]
    (n s : ℕ) :
    firstPointsPolynomial ((n + 1) + s) s (-((s : R) + 1)) =
      C ((-((s : R) + 1)) ^ s) *
        (X * C ((s : R) ^ (n + 1)) - C (((s : R) + 1) ^ (n + 1))) * (X - 1) ^ n := by
  induction n with
  | zero =>
    rw [show (0 + 1) + s = s + 1 by omega,
      firstPointsPolynomial_succ s s le_rfl, firstPointsPolynomial_initial]
    simp only [derivative_C, mul_zero, add_zero]
    simp [C_pow]
    ring
  | succ n ih =>
    rw [show (n + 1 + 1) + s = ((n + 1) + s) + 1 by omega,
      firstPointsPolynomial_succ ((n + 1) + s) s (by omega), ih]
    have hd : (X - 1) * derivative ((X - 1) ^ n : R[X]) =
        C (n : R) * (X - 1) ^ n := by
      rw [mul_derivative_pow (X - 1) n, derivative_sub, derivative_X, derivative_one, sub_zero,
        mul_one]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X,
      mul_zero, zero_mul, add_zero, sub_zero]
    simp only [Nat.cast_add, Nat.cast_one, C_pow, C_add, C_neg, C_1]
    have hd' (p : R[X]) : X * (1 - X) * (p * derivative ((X - 1) ^ n)) =
        -X * p * C (n : R) * (X - 1) ^ n := by
      calc
        _ = -X * p * ((X - 1) * derivative ((X - 1) ^ n)) := by ring
        _ = _ := by rw [hd]; ring
    rw [mul_add, hd']
    ring

/-- **Signed excedance sum with weight $-(s+1)$ over permutations with separated first points.**
Let $R$ be a commutative ring, $x \in R$ and $n \ge 1$, $s \ge 0$ integers. For a permutation
$\sigma$ write $e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$) and
$c(\sigma)$ for its number of cycles, fixed points included. Summing over the permutations
$\sigma$ of $\{0, \dots, n+s-1\}$ in which the points $0, \dots, s-1$ lie in pairwise distinct
cycles,
$\sum_{\sigma} x^{e(\sigma)} (-(s+1))^{c(\sigma)} = (-1)^s (s+1)^s (x s^n - (s+1)^n) (x-1)^{n-1}$.

The hypothesis $n \ge 1$ makes $(x-1)^{n-1}$ a polynomial.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 49 (`jis-2025-25.5.7-cor-49`). -/
public theorem firstPoints_excedance_cycle_sum_neg_succ {R : Type*} [CommRing R]
    (x : R) (n s : ℕ) (hn : 1 ≤ n) :
    ∑ σ ∈ Finset.univ.filter (FirstPointsInDistinctCycles s (n + s)),
        x ^ excedanceCount (n + s) σ * (-((s : R) + 1)) ^ cycleQuotientCount σ =
      (-1) ^ s * ((s : R) + 1) ^ s * (x * (s : R) ^ n - ((s : R) + 1) ^ n) * (x - 1) ^ (n - 1)
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := congrArg (Polynomial.eval x) (firstPointsPolynomial_closed_succ (R := R) m s)
  simp only [firstPointsPolynomial, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, eval_sub, eval_one, ← Finset.sum_filter] at h
  conv_rhs at h => rw [neg_pow]
  simpa only [Nat.succ_eq_add_one, Nat.add_one_sub_one, mul_comm, mul_left_comm, mul_assoc] using h


end

end MetaMathlibExt
