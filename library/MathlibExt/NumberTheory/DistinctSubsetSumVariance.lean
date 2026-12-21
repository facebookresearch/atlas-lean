/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bound the size of a set with distinct subset sums by its second moment

## References

* L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 7, pp. 64–65, inequality (3) and the centered subset-sum argument.
-/

namespace Finset

private abbrev weight (s : Finset ℕ) := ∑ a ∈ s, a

private lemma second_moment (s : Finset ℕ) :
    ∑ t ∈ s.powerset, (2 * (weight t : ℝ) - weight s)^2 =
      (2 : ℝ)^s.card * ∑ a ∈ s, (a : ℝ)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert a s ha ih =>
    have step (t : Finset ℕ) (ht : t ∈ s.powerset) :
        (2 * (weight t : ℝ) - weight (insert a s))^2 +
        (2 * (weight (insert a t) : ℝ) - weight (insert a s))^2 =
        2 * (2 * (weight t : ℝ) - weight s)^2 + 2 * (a : ℝ)^2 := by
      have hat : a ∉ t := fun h ↦ ha ((mem_powerset.mp ht) h)
      simp only [weight, sum_insert ha, sum_insert hat, Nat.cast_add]; ring
    rw [sum_powerset_insert ha, ← sum_add_distrib, sum_congr rfl step, sum_add_distrib,
      ← mul_sum, ih, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
      card_insert_of_notMem ha, pow_succ, sum_insert ha]; ring

private lemma spacing {N : ℕ} (f : Fin N ↪o ℕ) (i d : ℕ) (h : i + d < N) :
    f ⟨i,by omega⟩ + d ≤ f ⟨i+d,h⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₀ : i + d < N := by omega
    have h₁ := ih h₀
    have h₂ := f.strictMono (show (⟨i + d, h₀⟩ : Fin N) < ⟨i + (d + 1), h⟩ by
      change i + d < i + (d + 1); omega)
    omega

private lemma separated_moment (s : Finset ℕ) (a : ℝ) (d : ℕ) (hc : s.card = d + d) :
    (d + d : ℕ) * (d : ℝ) ^ 2 ≤ ∑ x ∈ s, (2 * (x : ℝ) - a) ^ 2 := by
  classical
  let f := s.orderEmbOfFin hc
  have bound (i : Fin d) : 2 * (d : ℝ) ^ 2 ≤
      (2 * (f (Fin.castAdd d i) : ℝ) - a) ^ 2 + (2 * (f (Fin.natAdd d i) : ℝ) - a) ^ 2 := by
    have hg := spacing f i.val d (by omega)
    have hh : f (Fin.castAdd d i) + d ≤ f (Fin.natAdd d i) := by
      convert hg using 1 <;> congr 1; apply Fin.ext; dsimp; omega
    have hr : (f (Fin.castAdd d i) : ℝ) + d ≤ f (Fin.natAdd d i) := by exact_mod_cast hh
    let x : ℝ := f (Fin.castAdd d i); let y : ℝ := f (Fin.natAdd d i)
    have H : (d:ℝ)^2 ≤ (y-x)^2 := by
      apply pow_le_pow_left₀ (by positivity); dsimp [x,y]; linarith
    change _ ≤ (2*x-a)^2 + (2*y-a)^2
    nlinarith [sq_nonneg (x+y-a)]
  have HS := Finset.sum_le_sum (fun (i : Fin d) (_ : i ∈ univ) ↦ bound i)
  have he : ∑ i : Fin (d+d), (2*(f i : ℝ)-a)^2 = ∑ x ∈ s, (2*(x : ℝ)-a)^2 := by
    conv_rhs => rw [← s.image_orderEmbOfFin_univ hc, sum_image f.injective.injOn]
  rw [← he, Fin.sum_univ_add, ← sum_add_distrib]
  simpa [Nat.cast_add, two_mul, add_mul, mul_add, mul_assoc] using HS

/-- **The Erdős–Moser distinct-subset-sum bound.** Suppose $s$ consists of $k>0$ positive
integers at most $n$, and all its subset sums are distinct. Then $2^k<4n\sqrt{k}$.

Source: L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 7, pp. 64–65, inequality (3) and the centered subset-sum argument. The separation estimate used here pairs the two halves of the sorted list
of subset sums; this sharpening of the counting step is derived here. -/
public theorem erdos_moser_distinct_subset_sum_bound (s : Finset ℕ) {n : ℕ} (hs : s.Nonempty)
    (hn : ∀ a ∈ s, 0 < a ∧ a ≤ n)
    (hinj : Set.InjOn (fun t : Finset ℕ ↦ ∑ a ∈ t, a) (s.powerset : Set (Finset ℕ))) :
    (2 : ℝ)^s.card < 4*n*Real.sqrt s.card := by
  classical
  let d := 2^(s.card-1)
  have hk := hs.card_pos
  have hp : (2 : ℕ)^s.card = d+d := by
    conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ]
    dsimp [d]; omega
  let vals := s.powerset.image weight
  have hc : vals.card = d + d :=
    (card_image_of_injOn hinj).trans ((card_powerset s).trans hp)
  have H := separated_moment vals (weight s) d hc
  change _ ≤ ∑ x ∈ s.powerset.image weight, _ at H
  rw [sum_image hinj, second_moment] at H
  have hsum : ∑ a ∈ s, (a:ℝ)^2 ≤ s.card * (n:ℝ)^2 := by
    calc _ ≤ ∑ _a ∈ s, (n:ℝ)^2 := by
          apply sum_le_sum; intro a ha
          apply pow_le_pow_left₀ (by positivity); exact_mod_cast (hn a ha).2
         _ = _ := by simp
  have heq : (2:ℝ)^s.card = d+d := by exact_mod_cast hp
  have hpower : 0 < (2:ℝ)^s.card := by positivity
  have hsq : (d:ℝ)^2 ≤ s.card*(n:ℝ)^2 := by
    apply (le_of_mul_le_mul_left _ hpower)
    calc (2:ℝ)^s.card * (d:ℝ)^2 ≤ (2:ℝ)^s.card * ∑ a ∈ s, (a:ℝ)^2 := by
          simpa only [heq, Nat.cast_add] using H
         _ ≤ _ := mul_le_mul_of_nonneg_left hsum hpower.le
  have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ s.card by positivity)
  have hprod : (d:ℝ)^2 ≤ ((n:ℝ)*Real.sqrt s.card)^2 := by rw [mul_pow,hsqrt]; nlinarith
  have hd : (d:ℝ) ≤ n*Real.sqrt s.card := (sq_le_sq₀ (by positivity) (by positivity)).mp hprod
  linarith

end Finset
