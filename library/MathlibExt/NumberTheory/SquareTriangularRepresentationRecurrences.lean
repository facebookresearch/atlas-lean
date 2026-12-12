/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Finite.Sigma
import all MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences
import all MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences
import all MathlibExt.NumberTheory.GlaisherOverpartitionDivisors
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorPowRecursion

/-!
# Divisor recurrences for representations by squares and triangular numbers

Grouping by the complete vector of coordinate weights identifies the coefficients of
each theta power with the ordered representation counts. The series-divisor power rule then lifts
the one-coordinate recurrences to all powers.
-/

open Finset PowerSeries
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

private abbrev Fiber {α : Type*} (w : α → ℕ) (i : ℕ) := {a : α // w a = i}
private abbrev Reps {α : Type*} (w : α → ℕ) (m n : ℕ) := {x : Fin m → α // ∑ j, w (x j) = n}

private noncomputable def weightSeries {α : Type*} (w : α → ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun i ↦ (Nat.card (Fiber w i) : ℤ)

-- Group representations by their whole vector of coordinate weights.
private lemma coeff_reps {α : Type*} (w : α → ℕ) (hf : ∀ i, Finite (Fiber w i)) (m n : ℕ) :
    coeff n (weightSeries w ^ m) = (Nat.card (Reps w m n) : ℤ) := by
  classical
  let A := finsuppAntidiag (univ : Finset (Fin m)) n
  let F (l : A) := (j : Fin m) → Fiber w (l.val j)
  let tag (x : Reps w m n) : A := ⟨Finsupp.equivFunOnFinite.symm (w ∘ x.val),
    mem_finsuppAntidiag.mpr ⟨x.prop, subset_univ _⟩⟩
  have pack {l l' : A} (h : l = l') (y : F l) (z : F l')
      (eq : ∀ i, (y i).val = (z i).val) : (⟨l, y⟩ : Sigma F) = ⟨l', z⟩ := by
    subst l'; exact congrArg (Sigma.mk l) (funext fun i ↦ Subtype.ext (eq i))
  let e : Reps w m n ≃ Σ l : A, F l :=
    { toFun := fun x ↦ ⟨tag x, fun j ↦ ⟨x.val j, rfl⟩⟩
      invFun := fun ⟨l, y⟩ ↦ ⟨fun j ↦ (y j).val, by
        simpa only [(y _).prop] using (mem_finsuppAntidiag.mp l.prop).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨l, y⟩
        have he : Finsupp.equivFunOnFinite.symm (fun j ↦ w (y j).val) = l.val := by
          ext j; exact (y j).prop
        exact pack (Subtype.ext he) _ _ (fun _ ↦ rfl) }
  let (l : A) (j : Fin m) : Finite (Fiber w (l.val j)) := hf _
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]
  rw [show weightSeries w ^ m = ∏ _ : Fin m, weightSeries w by simp, coeff_prod]
  change ∑ l ∈ A, _ = ∑ l : A, _
  rw [← Finset.sum_attach]
  apply sum_congr rfl; intro l _
  simp [F, weightSeries, Nat.card_pi]

local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
local notation "σdiv" k:max m:max => (if k ∣ m then ((σ 1 (m / k) : ℕ) : ℤ) else 0)
local notation "dD" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ)
local notation "dC" m:max => ∑ d ∈ Nat.divisors m with Even d, (d : ℤ)
local notation "dF" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (d - 1) * (d : ℤ)

private lemma signed_divisors (i : ℕ) : (dF i) = σ₁ i - 4 * σdiv 2 i := by
  have hF : dF i = σ₁ i - 2 * dC i := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [sign_pred d (Nat.pos_of_mem_divisors hd)]
    rcases Nat.even_or_odd d with he | ho
    · simp [he, Nat.not_odd_iff_even.mpr he]; ring
    · simp [ho, Nat.not_even_iff_odd.mpr ho]
  rw [hF, even_divisor_sigma]; ring

private abbrev sq (z : ℤ) := z.natAbs ^ 2
private abbrev tri (x : ℕ) := x * (x + 1) / 2

private lemma sq_cast (z : ℤ) : ((sq z : ℕ) : ℤ) = z ^ 2 := by
  simp only [sq, Nat.cast_pow, Int.natAbs_sq]

private lemma finite_square (i : ℕ) : Finite (Fiber sq i) := by
  apply Set.Finite.to_subtype (s := {z : ℤ | sq z = i})
  apply (Set.finite_Icc (-(i : ℤ)) (i : ℤ)).subset
  intro z hz
  have e : sq z = i := hz
  apply abs_le.mp
  simpa only [← e, ← sq_cast, Int.natCast_natAbs] using (Int.natAbs_le_self_sq z)

private lemma tri_le (x : ℕ) : x ≤ tri x := by
  have h : 2 * x ≤ x * (x + 1) := by nlinarith only [Nat.le_mul_self x]
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

private lemma finite_triangle (i : ℕ) : Finite (Fiber tri i) := by
  apply Set.Finite.to_subtype (s := {x : ℕ | tri x = i})
  apply (Set.finite_Iic i).subset
  intro x hx
  exact (tri_le x).trans_eq hx

private lemma square_single (i : ℕ) : coeff i (weightSeries sq) =
    ((Set.ncard {z : ℤ | z ^ 2 = (i : ℤ)} : ℕ) : ℤ) := by
  simp only [weightSeries, coeff_mk, ← Nat.card_coe_set_eq]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro z; change sq z = i ↔ z ^ 2 = (i : ℤ)
  rw [← sq_cast]; exact_mod_cast Iff.rfl (a := sq z = i)

local notation "rsq" k:max m:max =>
  ((Set.ncard (Set.ofPred fun x : Fin k → ℤ => ∑ i, x i ^ 2 = ((m : ℕ) : ℤ)) : ℕ) : ℤ)
local notation "ttri" k:max m:max =>
  ((Set.ncard (Set.ofPred fun x : Fin k → ℕ => ∑ i, x i * (x i + 1) / 2 = m) : ℕ) : ℤ)

private lemma square_series : weightSeries sq = squareThetaSeries := by
  ext i; rw [square_single, coeff_squareThetaSeries_eq_ncard]

private lemma triangle_series : weightSeries tri = triangularThetaSeries := by
  ext i
  have eq : {x : ℕ | tri x = i} = ↑((range (i + 1)).filter fun x ↦ tri x = i) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range]
    exact ⟨fun h ↦ ⟨by have := tri_le x; omega, h⟩, And.right⟩
  simp only [weightSeries, triangularThetaSeries, coeff_mk, ← Set.ncard_coe_finset, ← eq]; rfl

private lemma square_power (m n : ℕ) : coeff n (squareThetaSeries ^ m) = rsq m n := by
  rw [← square_series, coeff_reps _ finite_square, ← Nat.card_coe_set_eq]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro x; change (∑ j, sq (x j)) = n ↔ ∑ j, x j ^ 2 = (n : ℤ)
  simp_rw [← sq_cast, ← Nat.cast_sum, Nat.cast_inj]

private lemma triangular_power (m n : ℕ) : coeff n (triangularThetaSeries ^ m) = ttri m n := by
  rw [← triangle_series]; exact coeff_reps _ finite_triangle _ _

/-- **Recurrences for sums of squares and sums of triangular numbers.** Let $m \ge 1$ be an
integer. For $n \ge 0$, let $r_m(n)$ be the number of $x \in \mathbb{Z}^m$ with
$x_1^2 + \dots + x_m^2 = n$, and let $t_m(n)$ be the number of $x \in \mathbb{Z}_{\ge 0}^m$ with
$\sum_{i=1}^{m} x_i(x_i+1)/2 = n$. Let $\sigma$ be the sum-of-divisors function, and set
$\sigma(j/2) = 0$ when $j$ is odd. Then for every $n \ge 0$,
$$n\,r_m(n) = m \sum_{j=1}^{n} 2(-1)^{j+1}\bigl(\sigma(j) - \sigma(j/2)\bigr)\,r_m(n-j)$$
and
$$n\,t_m(n) = m \sum_{j=1}^{n} \bigl(\sigma(j) - 4\sigma(j/2)\bigr)\,t_m(n-j).$$

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 11
(`jis-2024-24.1.6-thm-11`). -/
public theorem sum_squares_triangular_power_recurrences (m : ℕ) (hm : 0 < m)
    (n : ℕ) :
    (n : ℤ) * rsq m n = (m : ℤ) * ∑ j ∈ Finset.Icc 1 n,
      2 * (-1) ^ (j + 1) * ((σ₁ j) - σdiv 2 j) * rsq m (n - j) ∧
    (n : ℤ) * ttri m n = (m : ℤ) * ∑ j ∈ Finset.Icc 1 n,
      ((σ₁ j) - 4 * σdiv 2 j) * ttri m (n - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hs (i : ℕ) : (i : ℤ) * coeff i squareThetaSeries = ∑ j ∈ Icc 1 i,
      2 * (-1) ^ (j + 1) * ((σ₁ j) - σdiv 2 j) * coeff (i - j) squareThetaSeries := by
    simp_rw [coeff_squareThetaSeries_eq_ncard, (glaisher_divisors_series_divisor_recurrences i).2.2.2.2.2.1]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [oddCofactorSum]
    ring
  have ht (i : ℕ) : (i : ℤ) * coeff i triangularThetaSeries = ∑ j ∈ Icc 1 i,
      ((σ₁ j) - 4 * σdiv 2 j) * coeff (i - j) triangularThetaSeries := by
    simp only [← triangle_series, weightSeries, coeff_mk]
    simp_rw [← signed_divisors]
    exact (glaisher_divisors_series_divisor_recurrences i).2.2.2.2.2.2.1
  exact ⟨by simpa only [square_power] using series_divisor_pow_recursion _ _ hs (k + 1) n,
    by simpa only [triangular_power] using series_divisor_pow_recursion _ _ ht (k + 1) n⟩

end MetaMathlibExt
