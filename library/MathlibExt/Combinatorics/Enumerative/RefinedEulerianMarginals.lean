/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- Descent at 1-based adjacent position `i.val + 1` for a permutation of `Fin n`. -/
private def des (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : Prop :=
  (σ ⟨i.val, by have := i.isLt; omega⟩).val >
    (σ ⟨i.val + 1, by have := i.isLt; omega⟩).val

private instance desDec (n : ℕ) (σ : Equiv.Perm (Fin n)) : DecidablePred (des n σ) :=
  fun _ => Nat.decLt _ _

private lemma key (n : ℕ) (p : ℝ) : ∀ (S : Finset (Fin (n - 1))),
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) →
    ∑ σ : Equiv.Perm (Fin n), ∏ i ∈ S, (if des n σ i then p else 1)
      = (Nat.factorial n : ℝ) / 2 ^ S.card * (1 + p) ^ S.card := by
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp [Fintype.card_perm]
  · intro a s hnotmem ih hS
    specialize ih fun i hi j hj =>
      hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    let u : Fin n := ⟨a.val, by omega⟩
    let v : Fin n := ⟨a.val + 1, by omega⟩
    let e := Equiv.mulRight (Equiv.swap u v)
    let weight (t : Finset (Fin (n - 1))) (σ : Equiv.Perm (Fin n)) :=
      ∏ i ∈ t, if des n σ i then p else 1
    -- The swap toggles the new descent and leaves every factor indexed by s unchanged.
    have hpair (σ : Equiv.Perm (Fin n)) :
        weight (insert a s) σ + weight (insert a s) (e σ) = (1 + p) * weight s σ := by
      have htoggle : des n (e σ) a ↔ ¬ des n σ a := by
        have hne : (σ u).val ≠ (σ v).val :=
          Fin.val_injective.ne (σ.injective.ne (by simp [u, v]))
        simp only [des, e, Equiv.coe_mulRight, Equiv.Perm.mul_apply, u, v,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) hne⟩
      have hpres : weight s (e σ) = weight s σ := by
        apply Finset.prod_congr rfl
        intro j hj
        have haj := (ne_of_mem_of_not_mem hj hnotmem).symm
        obtain ⟨h₁, h₂⟩ := hS a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) haj
        simp (disch := simp only [ne_eq, Fin.mk.injEq]; omega) only
          [des, e, Equiv.coe_mulRight, Equiv.Perm.mul_apply, u, v, Equiv.swap_apply_of_ne_of_ne]
      unfold weight at hpres ⊢
      simp only [Finset.prod_insert hnotmem, hpres, htoggle, ← add_mul]
      by_cases h : des n σ a <;> simp [h, add_comm]
    have hsum := Fintype.sum_congr _ _ hpair
    rw [Finset.sum_add_distrib, Equiv.sum_comp e, ← Finset.mul_sum] at hsum
    change (∑ σ, weight s σ) = _ at ih
    change (∑ σ, weight (insert a s) σ) = _
    rw [← add_self_div_two (∑ σ, weight (insert a s) σ), hsum, ih,
      Finset.card_insert_of_notMem hnotmem, pow_succ, pow_succ]
    ring

private lemma card_even_range (m : ℕ) : ((Finset.range m).filter Even).card = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one]
    by_cases hm : Even m
    · have hfil : (insert m (Finset.range m)).filter Even
          = insert m ((Finset.range m).filter Even) := by
        simp [Finset.filter_insert, hm]
      rw [hfil, Finset.card_insert_of_notMem (by simp), ih]
      obtain ⟨k, rfl⟩ := hm
      omega
    · have hfil : (insert m (Finset.range m)).filter Even
          = (Finset.range m).filter Even := by
        simp [Finset.filter_insert, hm]
      rw [hfil, ih]
      have ho : Odd m := Nat.not_even_iff_odd.mp hm
      obtain ⟨k, rfl⟩ := ho
      omega

private lemma card_odd_range (m : ℕ) : ((Finset.range m).filter Odd).card = m / 2 := by
  have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.range m) Even
  rw [Finset.filter_congr (q := Odd) (fun k _ => Nat.not_even_iff_odd), Finset.card_range,
    card_even_range] at hcompl
  omega

/-- For a decidable predicate `P` on `ℕ`, counting the elements `i : Fin n` whose value satisfies
`P` is the same as counting the numbers `k < n` that satisfy `P`. -/
private lemma card_filter_fin_val (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P i.val)).card = ((Finset.range n).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun k => if P k then 1 else 0)]

private lemma card_odd_positions (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (n - 1) => Odd (i.val + 1))).card
      = n / 2 := by
  rw [card_filter_fin_val (n - 1) (fun k => Odd (k + 1))]
  have hiff : ∀ k ∈ Finset.range (n - 1), Odd (k + 1) ↔ Even k := by
    intro k _
    constructor
    · intro h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by omega⟩
    · intro h
      obtain ⟨t, ht⟩ := h
      exact ⟨t, by omega⟩
  rw [Finset.filter_congr hiff, card_even_range]
  omega

private lemma card_even_positions (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (n - 1) => Even (i.val + 1))).card
      = (n - 1) / 2 := by
  rw [card_filter_fin_val (n - 1) (fun k => Even (k + 1))]
  have hiff : ∀ k ∈ Finset.range (n - 1), Even (k + 1) ↔ Odd k := by
    intro k _
    constructor
    · intro h
      obtain ⟨t, ht⟩ := h
      exact ⟨t - 1, by omega⟩
    · intro h
      obtain ⟨t, ht⟩ := h
      exact ⟨t + 1, by omega⟩
  rw [Finset.filter_congr hiff, card_odd_range]

private lemma pow_card_eq_prod (n : ℕ) (p : ℝ) (O : Finset (Fin (n - 1)))
    (σ : Equiv.Perm (Fin n)) :
    p ^ (O.filter (des n σ)).card
      = ∏ i ∈ O, (if des n σ i then p else (1:ℝ)) := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_const p).symm

/-- Let `P` be a decidable predicate on `ℕ` that never holds at two consecutive numbers, and let
`m` be the number of all positions `i + 1 ∈ {1, …, n - 1}` with `P (i + 1)`, whether or not they
are descents. Summing, over all permutations `σ` of `Fin n`, `p` raised to the number of
descents of `σ` at those positions gives `n! / 2 ^ m * (1 + p) ^ m`. -/
private lemma sum_pow_card_filter_des (n : ℕ) (p : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P k → ¬ P (k + 1)) :
    ∑ σ : Equiv.Perm (Fin n),
        p ^ (Finset.univ.filter (fun i : Fin (n - 1) => P (i.val + 1) ∧ des n σ i)).card
      = (Nat.factorial n : ℝ) /
          2 ^ (Finset.univ.filter (fun i : Fin (n - 1) => P (i.val + 1))).card *
        (1 + p) ^ (Finset.univ.filter (fun i : Fin (n - 1) => P (i.val + 1))).card := by
  have hsep : ∀ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => P (i.val + 1)),
      ∀ j ∈ Finset.univ.filter (fun i : Fin (n - 1) => P (i.val + 1)),
      i ≠ j → i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val := by
    intro i hi j hj _
    have hPi : P (i.val + 1) := (Finset.mem_filter.mp hi).2
    have hPj : P (j.val + 1) := (Finset.mem_filter.mp hj).2
    constructor
    · intro hcon
      rw [← hcon] at hPj
      exact hP _ hPi hPj
    · intro hcon
      rw [← hcon] at hPi
      exact hP _ hPj hPi
  rw [← key n p _ hsep]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← pow_card_eq_prod n p _ σ, Finset.filter_filter]

/-! # Refined Eulerian odd/even descent marginals -/

set_option backward.proofsInPublic true in
/--
**Marginals of the refined Eulerian polynomial.** Let $n \ge 1$. For a permutation $\sigma$
of $\{1, \dots, n\}$, let $\mathrm{odes}(\sigma)$ (resp. $\mathrm{edes}(\sigma)$) be the number
of odd (resp. even) positions $i \in \{1, \dots, n-1\}$ with $\sigma(i) > \sigma(i+1)$, and let
$A_n(p, q) = \sum_{\sigma} p^{\mathrm{odes}(\sigma)} q^{\mathrm{edes}(\sigma)}$, the sum over all
permutations $\sigma$ of $\{1, \dots, n\}$. Then for all real numbers $p$ and $q$,
$$A_n(p, 1) = \frac{n!}{2^{\lfloor n/2 \rfloor}} (1+p)^{\lfloor n/2 \rfloor}$$
and
$$A_n(1, q) = \frac{n!}{2^{\lfloor (n-1)/2 \rfloor}} (1+q)^{\lfloor (n-1)/2 \rfloor}.$$

Proves `Wanted` entry `sun_refined_eulerian_marginals`.

Source: Hua Sun, "A New Class of Refined Eulerian Polynomials", Journal of Integer
Sequences 21 (2018), Article 18.5.5, Proposition lines 248-254,
<https://cs.uwaterloo.ca/journals/JIS/VOL21/Sun/sun2.tex>.
-/
theorem sun_refined_eulerian_marginals (n : ℕ) (hn : 0 < n) (p q : ℝ) :
    let odes : Equiv.Perm (Fin n) → ℕ := fun σ =>
      (Finset.univ.filter (fun i : Fin (n - 1) =>
        Odd (i.val + 1) ∧
        (σ ⟨i.val, by have := i.isLt; omega⟩).val >
          (σ ⟨i.val + 1, by have := i.isLt; omega⟩).val)).card;
    let edes : Equiv.Perm (Fin n) → ℕ := fun σ =>
      (Finset.univ.filter (fun i : Fin (n - 1) =>
        Even (i.val + 1) ∧
        (σ ⟨i.val, by have := i.isLt; omega⟩).val >
          (σ ⟨i.val + 1, by have := i.isLt; omega⟩).val)).card;
    let genA : ℝ → ℝ → ℝ := fun p q =>
      ∑ σ : Equiv.Perm (Fin n), p ^ odes σ * q ^ edes σ;
    genA p 1 = (Nat.factorial n : ℝ) / 2 ^ (n / 2) * (1 + p) ^ (n / 2) ∧
      genA 1 q = (Nat.factorial n : ℝ) / 2 ^ ((n - 1) / 2) * (1 + q) ^ ((n - 1) / 2) := by
  refine ⟨?_, ?_⟩
  · simp only [one_pow, mul_one]
    rw [← card_odd_positions n]
    exact sum_pow_card_filter_des n p Odd (fun _ hk hk1 => Nat.odd_add_one.mp hk1 hk)
  · simp only [one_pow, one_mul]
    rw [← card_even_positions n]
    exact sum_pow_card_filter_des n q Even (fun _ hk hk1 => Nat.even_add_one.mp hk1 hk)

end MetaMathlibExt
