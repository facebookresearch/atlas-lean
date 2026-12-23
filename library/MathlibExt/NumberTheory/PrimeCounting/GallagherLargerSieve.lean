/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Gallagher's larger sieve

Count congruent ordered pairs in each occupied residue class, then sum over moduli with the
von Mangoldt weight. Counting instead by the difference of the pair bounds this sum from above.

## References

* E. S. Croot III and C. Elsholtz, [*On variants of the larger sieve*](https://ecroot.math.gatech.edu/gallagher.pdf),
  29 September 2003, Theorem 2 and its proof, pp. 2–4.
-/

namespace MathlibExt.NumberTheory

open Finset ArithmeticFunction

private lemma collision_lower (A : Finset ℕ) (q v : ℕ) (hv : 0 < v)
    (hocc : (A.image (· % q)).card ≤ v) :
    (A.card : ℝ) ^ 2 * (vonMangoldt q / v) ≤
      ∑ a ∈ A, ∑ b ∈ A, if b % q = a % q then vonMangoldt q else 0 := by
  let T := A.image (· % q)
  let F := fun r => (A.filter (fun a => a % q = r)).card
  have hsum : (∑ r ∈ T, (F r : ℝ)) = A.card := by
    exact_mod_cast (card_eq_sum_card_image (· % q) A).symm
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun r => (F r : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum] at hcs
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hbound : (A.card : ℝ) ^ 2 / v ≤ ∑ r ∈ T, (F r : ℝ) ^ 2 := by
    apply (div_le_iff₀ hv').2
    rw [mul_comm]
    have hsize : (T.card : ℝ) ≤ v := Nat.cast_le.mpr hocc
    exact hcs.trans (mul_le_mul_of_nonneg_right hsize (sum_nonneg fun r _ => sq_nonneg _))
  calc
    _ = ((A.card : ℝ) ^ 2 / v) * vonMangoldt q := by ring
    _ ≤ (∑ r ∈ T, (F r : ℝ) ^ 2) * vonMangoldt q :=
      mul_le_mul_of_nonneg_right hbound vonMangoldt_nonneg
    _ = ∑ r ∈ T, ∑ a ∈ A with a % q = r, (F (a % q) : ℝ) * vonMangoldt q := by
      rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
      calc
        _ = ∑ _a ∈ A with _a % q = r, (F r : ℝ) * vonMangoldt q := by
          simp only [sum_const, nsmul_eq_mul]; change _ = (F r : ℝ) * _; ring
        _ = _ := sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    _ = ∑ a ∈ A, (F (a % q) : ℝ) * vonMangoldt q :=
      sum_fiberwise_of_maps_to (fun _ ha => mem_image_of_mem _ ha) _
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter]; simp [F]

private lemma collision_weight_le {a b N : ℕ} (S : Finset ℕ) (hab : a < b) (hb : b ≤ N) :
    (∑ q ∈ S, if a % q = b % q then vonMangoldt q else 0) ≤ Real.log N := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ q ∈ (b - a).divisors, vonMangoldt q := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro q hq
      exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hab.le).mp (mem_filter.mp hq).2, by omega⟩
    _ = _ := vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt hab)
      (by exact_mod_cast (Nat.sub_le b a).trans hb)

/-- **Gallagher's larger sieve.** Let $N$ be a positive integer, let $A\subseteq\{1,\ldots,N\}$
(possibly empty), and let $S$ be any finite set of natural numbers. Let
$\nu:\mathbb N\to\mathbb N$. For every $q\in S$, suppose $\nu(q)\ge1$ and $A$ meets at most
$\nu(q)$ residue classes modulo $q$. Write $\Lambda$ for the von Mangoldt function. If
$D=\sum_{q\in S}\Lambda(q)/\nu(q)-\log N>0$, then
$|A|\le(\sum_{q\in S}\Lambda(q)-\log N)/D$.

Croot–Elsholtz, *On variants of the larger sieve*, Theorem 2 (the printed statement has $\nu(p)$;
the proof uses $\nu(q)$), assumes $S$ consists of prime powers; the statement for any finite set
$S \subseteq \mathbb{N}$ is proved here (since $\Lambda(q) = 0$ outside prime powers). The
hypothesis `_hN : 1 ≤ N` keeps $\log N$ well defined on positive integers. -/
public theorem gallagher_larger_sieve {N : ℕ} (_hN : 1 ≤ N) (A S : Finset ℕ) (ν : ℕ → ℕ)
    (hA : A ⊆ Icc 1 N) (hν : ∀ q ∈ S, 0 < ν q)
    (hocc : ∀ q ∈ S, (A.image (· % q)).card ≤ ν q)
    (hD : 0 < (∑ q ∈ S, vonMangoldt q / ν q) - Real.log N) :
    (A.card : ℝ) ≤ ((∑ q ∈ S, vonMangoldt q) - Real.log N) /
      ((∑ q ∈ S, vonMangoldt q / ν q) - Real.log N) := by
  let L := Real.log N
  let V := ∑ q ∈ S, vonMangoldt q
  let D := ∑ q ∈ S, vonMangoldt q / ν q
  change (A.card : ℝ) ≤ (V - L) / (D - L)
  apply (le_div_iff₀ hD).2
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hDV : D ≤ V := sum_le_sum fun q hq =>
      div_le_self vonMangoldt_nonneg (by exact_mod_cast hν q hq)
    simp only [card_empty, Nat.cast_zero, zero_mul]; change 0 < D - L at hD; linarith
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have henergy : (A.card : ℝ) ^ 2 * D ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ q ∈ S, if b % q = a % q then vonMangoldt q else 0 := by
    rw [show (A.card : ℝ) ^ 2 * D = _ from mul_sum _ _ _ , sum_comm_cycle]
    exact sum_le_sum fun q hq => collision_lower A q _ (hν q hq) (hocc q hq)
  have hupper (a : ℕ) (ha : a ∈ A) :
      (∑ b ∈ A, ∑ q ∈ S, if b % q = a % q then vonMangoldt q else 0) ≤
        V - L + A.card * L := by
    calc
      _ ≤ ∑ b ∈ A, ((if b = a then V - L else 0) + L) := by
        refine sum_le_sum fun b hb => ?_
        rcases lt_trichotomy b a with h | rfl | h
        · simpa [h.ne] using collision_weight_le S h (mem_Icc.mp (hA ha)).2
        · simp [V]
        · simpa [h.ne', eq_comm (a := b % _) (b := a % _)] using
            collision_weight_le S h (mem_Icc.mp (hA hb)).2
      _ = _ := by simp [sum_add_distrib, ha]
  have hh := henergy.trans (sum_le_sum hupper)
  simp only [sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left (a := (A.card : ℝ)) _ hpos
  nlinarith

end MathlibExt.NumberTheory
