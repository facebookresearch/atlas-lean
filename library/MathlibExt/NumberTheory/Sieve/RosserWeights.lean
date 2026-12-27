/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith

/-!
# Finite Rosser sieve weights

A recursive enumeration of the signed terms of Rosser's upper and lower weights.
It proves the combinatorial inequalities and support bound, not the analytic
approximation of the two weighted sums by the linear sieve functions.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Sieve

/-- **The subsets selected by Rosser's sieve weights.** Take natural parameters $D,\beta$.
Scan the list in order, starting with product $d$ (normally $1$). Each entry can be omitted.
Including $p$ changes the product to $dp$ and reverses the parity flag. When the flag is true,
inclusion is permitted only if $dp^{\beta+1}<D$. Thus initial flag true tests odd prefixes of
selected entries, and initial flag false tests even prefixes. The empty selection is always
enumerated. For distinct sifting primes listed largest first, this is Rosser's selection rule
with integral parameters; the source also allows real $\beta$.

Source: [Y. Suzuki, *The Rosser–Iwaniec sieve* (§6, (6.1))][suzuki2023rossersieve]. -/
def rosserSelections (D β : ℕ) (upper : Bool) (d : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | p :: ps => rosserSelections D β upper d ps ++
      if upper = true ∧ D ≤ d * p * p ^ β then []
      else (rosserSelections D β (!upper) (d * p) ps).map (p :: ·)

/-- **Rosser's signed sum.** For each selected list $q_1,\ldots,q_r$ at initial product $1$,
sum $(-1)^r\prod_{i=1}^r g(q_i)$. The flag selects odd-prefix tests (true) or even-prefix tests
(false), with cutoff $D$ and exponent $\beta$. -/
noncomputable def rosserSum (D β : ℕ) (upper : Bool) (ps : List ℕ) (g : ℕ → ℝ) : ℝ :=
  ((rosserSelections D β upper 1 ps).map fun qs ↦ (qs.map fun q ↦ -g q).prod).sum

private noncomputable def partialSum (D β : ℕ) (upper : Bool) (d : ℕ) (ps : List ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ((rosserSelections D β upper d ps).map fun qs ↦ (qs.map fun q ↦ -g q).prod).sum

private theorem partialSum_cons (D β d p : ℕ) (upper : Bool) (ps : List ℕ) (g : ℕ → ℝ) :
    partialSum D β upper d (p :: ps) g = partialSum D β upper d ps g -
      if upper = true ∧ D ≤ d * p * p ^ β then 0
      else g p * partialSum D β (!upper) (d * p) ps g := by
  by_cases h : upper = true ∧ D ≤ d * p * p ^ β
  · simp [partialSum, rosserSelections, h]
  · simp only [partialSum, rosserSelections, h, ite_false, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
    rw [List.sum_map_mul_left, neg_mul, sub_eq_add_neg]

private theorem partialSum_bounds (D β : ℕ) (g : ℕ → ℝ) (ps : List ℕ)
    (hg : ∀ p ∈ ps, g p ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) :
    partialSum D β false d ps g ≤ (ps.map fun p ↦ 1 - g p).prod ∧
      (ps.map fun p ↦ 1 - g p).prod ≤ partialSum D β true d ps g := by
  induction ps generalizing d with
  | nil => simp [partialSum, rosserSelections]
  | cons p ps ih =>
    have hg₀ := (hg p (List.mem_cons_self ..)).1
    have htail : ∀ q ∈ ps, g q ∈ Set.Icc (0 : ℝ) 1 :=
      fun q hq ↦ hg q (List.mem_cons_of_mem _ hq)
    have hprod : 0 ≤ (ps.map fun q ↦ 1 - g q).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact sub_nonneg.mpr (htail q hq).2
    have hs := ih htail d
    have ht := ih htail (d * p)
    simp only [partialSum_cons, Bool.false_eq_true, false_and, ite_false, Bool.not_false,
      List.map_cons, List.prod_cons, true_and, Bool.not_true]
    constructor
    · have hp := mul_le_mul_of_nonneg_left ht.2 hg₀
      linarith only [mul_sub_right_distrib (1 : ℝ) (g p) ((ps.map fun q ↦ 1 - g q).prod),
        hs.1, hp]
    · split
      · have hp := mul_nonneg hg₀ hprod
        linarith only [mul_sub_right_distrib (1 : ℝ) (g p) ((ps.map fun q ↦ 1 - g q).prod),
          hs.2, hp]
      · have hp := mul_le_mul_of_nonneg_left ht.1 hg₀
        linarith only [mul_sub_right_distrib (1 : ℝ) (g p) ((ps.map fun q ↦ 1 - g q).prod),
          hs.2, hp]

/-- **Rosser's lower and upper sieve inequalities.** If every entry $p$ of the finite list has
$0\le g(p)\le1$, then the sum with even-prefix tests is at most $\prod_p(1-g(p))$, and this
product is at most the sum with odd-prefix tests. The result does not require distinct entries
or primality. With distinct sifting primes in decreasing order and $g(p)=\mathbf{1}_{p\mid n}$,
the product is $1$ exactly when none of the primes divides $n$. -/
theorem rosserSum_bounds (D β : ℕ) (ps : List ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ ps, g p ∈ Set.Icc (0 : ℝ) 1) :
    rosserSum D β false ps g ≤ (ps.map fun p ↦ 1 - g p).prod ∧
      (ps.map fun p ↦ 1 - g p).prod ≤ rosserSum D β true ps g :=
  partialSum_bounds D β g ps hg 1

/-- **Rosser's weights bound the sifting indicator.** Set $g(p)=1$ if $p\mid n$, and $g(p)=0$
otherwise. The sum with even-prefix tests is at most the indicator that no entry of the list
divides $n$, and this indicator is at most the sum with odd-prefix tests. -/
theorem rosserSum_bounds_indicator (D β : ℕ) (ps : List ℕ) (n : ℕ) :
    let g : ℕ → ℝ := fun p ↦ if p ∣ n then 1 else 0
    let indicator : ℝ := if ps.any (fun p ↦ decide (p ∣ n)) then 0 else 1
    rosserSum D β false ps g ≤ indicator ∧ indicator ≤ rosserSum D β true ps g := by
  dsimp only
  have hprod (qs : List ℕ) :
      (qs.map (fun p ↦ 1 - (if p ∣ n then 1 else 0 : ℝ))).prod =
        (if qs.any (fun p ↦ decide (p ∣ n)) then 0 else 1) := by
    induction qs with
    | nil => simp
    | cons p ps ih => by_cases hp : p ∣ n <;> simp [hp, ih]
  rw [← hprod ps]
  refine rosserSum_bounds D β ps _ (fun p _ ↦ ?_)
  by_cases hp : p ∣ n <;> simp [hp]

/-- **Rosser's finite sieve bounds.** Given a finite family $(a_i)_{i\in A}$ of natural numbers
and a list of sifting primes, the number of indices for which no listed prime divides $a_i$
is bounded below by the sum of the even-prefix weights and above by the sum of the odd-prefix
weights. Each entry $a_i$ uses the weight with $g(p)=\mathbf{1}_{p\mid a_i}$. -/
theorem rosserSum_bounds_sifted (D β : ℕ) (ps : List ℕ) {ι : Type*} (A : Finset ι)
    (a : ι → ℕ) :
    let g (i : ι) (p : ℕ) : ℝ := if p ∣ a i then 1 else 0
    let S : ℝ := ∑ i ∈ A, if ps.any (fun p ↦ decide (p ∣ a i)) then 0 else 1
    (∑ i ∈ A, rosserSum D β false ps (g i)) ≤ S ∧
      S ≤ ∑ i ∈ A, rosserSum D β true ps (g i) := by
  constructor
  · exact Finset.sum_le_sum fun i _ ↦ (rosserSum_bounds_indicator D β ps (a i)).1
  · exact Finset.sum_le_sum fun i _ ↦ (rosserSum_bounds_indicator D β ps (a i)).2

private theorem prod_lt_of_mem_rosserSelections (D β : ℕ) (hβ : 1 ≤ β) (ps : List ℕ)
    (hs : ps.Pairwise (· ≥ ·)) (hpos : ∀ p ∈ ps, 1 ≤ p) (upper : Bool) (d : ℕ)
    (hd : d < D) (hnext : upper = false → ∀ p ∈ ps, d * p < D) {qs : List ℕ}
    (hqs : qs ∈ rosserSelections D β upper d ps) : d * qs.prod < D := by
  induction ps generalizing d upper qs with
  | nil =>
    simp [rosserSelections] at hqs
    subst qs
    simpa using hd
  | cons p ps ih =>
    have htail := (List.pairwise_cons.mp hs).2
    have htailpos : ∀ q ∈ ps, 1 ≤ q := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    have hpβ : p ≤ p ^ β := by
      have hp := hpos p (List.mem_cons_self ..)
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ β := Nat.pow_le_pow_right hp hβ
    simp only [rosserSelections, List.mem_append] at hqs
    rcases hqs with hqs | hqs
    · exact ih htail htailpos upper d hd
        (fun h q hq ↦ hnext h q (List.mem_cons_of_mem _ hq)) hqs
    · split at hqs
      · simp at hqs
      · rename_i hnot
        obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp hqs
        simp only [List.prod_cons, ← Nat.mul_assoc]
        cases upper with
        | false =>
          exact ih htail htailpos true (d * p)
            (hnext rfl p (List.mem_cons_self ..)) (by simp) hrs
        | true =>
          have hcut : d * p * p ^ β < D := by simpa using hnot
          have hp_pos : 0 < p := hpos p (List.mem_cons_self ..)
          have hbase : d * p < D :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hp_pos β)) hcut
          have hfuture : ∀ q ∈ ps, d * p * q < D := by
            intro q hq
            have hqp := (List.pairwise_cons.mp hs).1 q hq
            exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hqp.trans hpβ)) hcut
          exact ih htail htailpos false (d * p) hbase (fun _ ↦ hfuture) hrs

/-- **Level support for Rosser's weights.** Take natural parameters $D>1$ and $\beta\ge1$.
If the sifting list is nonincreasing and all entries lie in $[1,D)$, then for either prefix
parity every selected list at initial product $1$ has product strictly less than $D$.
The classical case is a strictly decreasing list of primes. -/
theorem rosserSelections_prod_lt (D β : ℕ) (hD : 1 < D) (hβ : 1 ≤ β) (ps : List ℕ)
    (hs : ps.Pairwise (· ≥ ·)) (hp : ∀ p ∈ ps, 1 ≤ p ∧ p < D) (upper : Bool) {qs : List ℕ}
    (hqs : qs ∈ rosserSelections D β upper 1 ps) : qs.prod < D := by
  simpa using prod_lt_of_mem_rosserSelections D β hβ ps hs (fun p h ↦ (hp p h).1) upper 1 hD
    (fun _ p h ↦ by simpa using (hp p h).2) hqs

end MathlibExt.NumberTheory.Sieve
