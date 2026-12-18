/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.SumPrimeReciprocals
import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral

/-!
# Abundant numbers whose divisors carry no covering system (Erdős Problem 277)

The proposition `abundantNonCoveringNumbers` holds. A finite set of sufficiently large primes
has a large reciprocal sum. The asymmetric Lovász local lemma avoids all the congruences
on nonempty subsets of these primes, and the Chinese remainder theorem lifts the resulting
coordinates to an integer. Multiplicativity of `sigma` gives the abundance of their product.

## References

* T. F. Bloom, Erdős Problems, Problem #277, https://www.erdosproblems.com/277.
* J. A. Haight, Covering systems of congruences, a negative result,
  Mathematika 26 (1979), 53–61.
* M. Filaseta, K. Ford, S. Konyagin, C. Pomerance and G. Yu,
  Sieving by large integers and covering systems of congruences,
  J. Amer. Math. Soc. 20 (2007), 495–517, §2 (Haight's theorem) and Theorem 1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #277, https://www.erdosproblems.com/277.
UnsolvedMath record UM-30006802 (`EP-277`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A covering system with distinct moduli among the divisors `d > 1` of `n` exists exactly when some
choice of one class `a d (mod d)` for every such `d` covers `ℤ` (extra congruences only help), so
the negation is stated for all choices `a`. `σ = ArithmeticFunction.sigma 1`. Compared with the
formal-conjectures statement `ErdosProblems/277.lean` (equivalent, via strict covering systems; no
code imported).
-/

/-- **Erdős Problem 277 (abundant numbers whose divisors carry no covering system).** The statement
that for every real $c$ there is a natural number $n$ with $\sigma(n) > c\,n$ such that no choice of
one residue class $a_d \bmod d$ for each divisor $d > 1$ of $n$ covers all of $\mathbb{Z}$: some
integer $x$ satisfies $x \not\equiv a_d \pmod d$ for every divisor $d > 1$ of $n$. Here $\sigma(n)$
is the sum of the divisors of $n$; equivalently, no covering system has distinct moduli all of which
are divisors $d > 1$ of $n$.

This page records the statement as a proposition. Its resolution: [Abundant numbers whose divisors
carry no covering system](abundant-non-covering-numbers-holds.md).

Source: T. F. Bloom, Erdős Problems, Problem #277, https://www.erdosproblems.com/277. -/
def abundantNonCoveringNumbers : Prop :=
  ∀ c : ℝ, ∃ n : ℕ, c * n < (ArithmeticFunction.sigma 1 n : ℝ) ∧
    ∀ a : ℕ → ℤ, ∃ x : ℤ, ∀ d ∈ n.divisors, 1 < d → ¬ x ≡ a d [ZMOD d]

open Finset
open scoped BigOperators

local notation:max "mass" P:max =>
  Finset.univ.expect (fun x => @ite ℝ (P x) (Classical.propDecidable (P x)) 1 0)

open scoped Classical in
private lemma mass_split {J : Type*} [Fintype J] [DecidableEq J] (F : J → Type*)
    [∀ j, Fintype (F j)]
    (s : Finset J) (P : (∀ j : s, F j) → Prop)
    (Q : (∀ j : {j // j ∉ s}, F j) → Prop) :
    mass (fun ω : ∀ j, F j => P (fun j => ω j) ∧ Q (fun j => ω j)) =
      mass P * mass Q := by
  classical
  let split := Equiv.piEquivPiSubtypeProd (· ∈ s) F
  rw [Fintype.expect_mul_expect]
  refine (Fintype.expect_equiv split _ (fun p =>
    (if P p.1 then 1 else 0) * (if Q p.2 then 1 else 0)) ?_).trans ?_
  · intro ω
    by_cases hp : P (fun j => ω j) <;> by_cases hq : Q (fun j => ω j) <;>
      simp [split, hp, hq]
  · exact Finset.expect_product _ _ _

open scoped Classical in
private lemma mass_restrict {J : Type*} [Fintype J] [DecidableEq J] (F : J → Type*)
    [∀ j, Fintype (F j)] [∀ j, Nonempty (F j)] (s : Finset J)
    (P : (∀ j : s, F j) → Prop) :
    mass (fun ω : ∀ j, F j => P (fun j => ω j)) = mass P := by
  have h := mass_split F s P (fun _ => True)
  simpa [Fintype.expect_const] using h

open scoped Classical in
private lemma mass_restrict_compl {J : Type*} [Fintype J] [DecidableEq J] (F : J → Type*)
    [∀ j, Fintype (F j)] [∀ j, Nonempty (F j)] (s : Finset J)
    (Q : (∀ j : {j // j ∉ s}, F j) → Prop) :
    mass (fun ω : ∀ j, F j => Q (fun j => ω j)) = mass Q := by
  have h := mass_split F s (fun _ => True) Q
  simpa [Fintype.expect_const] using h

open scoped Classical in
private lemma mass_cylinder {J : Type*} [Fintype J] [DecidableEq J] (F : J → Type*)
    [∀ j, Fintype (F j)] [∀ j, Nonempty (F j)] (s : Finset J) (a : ∀ j : s, F j) :
    mass (fun ω : ∀ j, F j => ∀ j : s, ω j = a j) =
      ∏ j ∈ s, (Fintype.card (F j) : ℝ)⁻¹ := by
  classical
  have h := mass_restrict F s (fun y => y = a)
  calc
    _ = mass (fun ω : ∀ j, F j => (fun j : s => ω j) = a) := by
      apply Finset.expect_congr rfl
      intro ω _
      by_cases heq : (fun j : s => ω j) = a
      · simp only [ite_eq_left heq, ite_eq_left (congrFun heq)]
      · have hnot : ¬ ∀ j : s, ω j = a j := fun h => heq (funext h)
        simp only [ite_eq_right heq, ite_eq_right hnot]
    _ = mass (fun y => y = a) := h
    _ = _ := by
      let : DecidableEq (∀ j : s, F j) := Classical.decEq _
      have hpoint : mass (fun y => y = a) = (Fintype.card (∀ j : s, F j) : ℝ)⁻¹ := by
        simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_ite_eq', one_div]
      rw [hpoint, Fintype.card_pi, Nat.cast_prod]
      have hp : (∏ j : s, (Fintype.card (F j) : ℝ)) =
          ∏ j ∈ s, (Fintype.card (F j) : ℝ) :=
        Finset.prod_coe_sort s (fun j => (Fintype.card (F j) : ℝ))
      exact (congrArg (fun t : ℝ => t⁻¹) hp).trans
        (Finset.prod_inv_distrib (fun j => (Fintype.card (F j) : ℝ))).symm

private lemma complements_bound {I : Type*} (s : Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hi0 := (hx i (mem_insert_self i s)).1
    have hi1 := (hx i (mem_insert_self i s)).2
    have hs : ∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1 := fun j hj => hx j (mem_insert_of_mem hj)
    have hb := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hi1)
    have hsum := sum_nonneg (fun j hj => (hs j hj).1)
    nlinarith

private lemma clusters_bound {I J : Type*} [DecidableEq I] (s : Finset J)
    (R : J → Finset I) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : ∀ j ∈ s, ∑ i ∈ R j, x i ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ s.card ≤ ∏ i ∈ s.biUnion R, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj, pow_succ, biUnion_insert]
    have hb : (1 / 2 : ℝ) ≤ ∏ i ∈ R j, (1 - x i) := by
      have hsum := hs j (mem_insert_self j s)
      have hc := complements_bound (R j) x (fun i _ => hx i)
      linarith
    have hrest := ih (fun k hk => hs k (mem_insert_of_mem hk))
    have hu : 0 ≤ ∏ i ∈ R j ∪ s.biUnion R, (1 - x i) :=
      prod_nonneg (fun i _ => sub_nonneg.mpr (hx i).2)
    have hint : (∏ i ∈ R j ∩ s.biUnion R, (1 - x i)) ≤ 1 :=
      prod_le_one₀ (fun i _ => sub_nonneg.mpr (hx i).2)
        (fun i _ => sub_le_self 1 (hx i).1)
    calc
      _ ≤ (∏ i ∈ R j, (1 - x i)) * ∏ i ∈ s.biUnion R, (1 - x i) :=
        mul_le_mul hrest hb (by positivity)
          (prod_nonneg (fun i _ => sub_nonneg.mpr (hx i).2)) |>.trans_eq (mul_comm ..)
      _ = (∏ i ∈ R j ∪ s.biUnion R, (1 - x i)) *
          ∏ i ∈ R j ∩ s.biUnion R, (1 - x i) := (prod_union_inter ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hint hu).trans_eq (mul_one _)

private lemma sum_subsets_containing {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → ℝ) (j : J) :
    ∑ s ∈ (univ : Finset (Finset J)).filter (j ∈ ·), ∏ k ∈ s, w k =
      w j * ∏ k ∈ (univ : Finset J).erase j, (1 + w k) := by
  classical
  have heq : (univ : Finset (Finset J)).filter (j ∈ ·) =
      ((univ : Finset J).erase j).powerset.image (insert j) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hj
      exact ⟨s.erase j, fun k hk => mem_erase.mpr ⟨(mem_erase.mp hk).1, mem_univ k⟩,
        insert_erase hj⟩
    · rintro ⟨t, _, rfl⟩
      exact mem_insert_self j t
  rw [heq, sum_image]
  · calc
      _ = ∑ s ∈ (univ.erase j).powerset, w j * ∏ k ∈ s, w k := by
        apply sum_congr rfl
        intro s hs
        exact prod_insert (fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl)
      _ = _ := by rw [← mul_sum, ← prod_one_add]
  · intro s hs t ht heq
    have hs' : j ∉ s := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
    have ht' : j ∉ t := fun h => (mem_erase.mp (mem_powerset.mp ht h)).1 rfl
    simpa [hs', ht'] using congrArg (fun u => u.erase j) heq

private lemma bounded_subsum {J : Type*} (s : Finset J) (w : J → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ j ∈ s, w j ≤ 1) (h : B < ∑ j ∈ s, w j) :
    ∃ t ⊆ s, B < ∑ j ∈ t, w j ∧ ∑ j ∈ t, w j ≤ B + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h; linarith
  | @insert j s hj ih =>
    by_cases hs : B < ∑ k ∈ s, w k
    · obtain ⟨t, ht, hb, hu⟩ := ih (fun k hk => hw k (mem_insert_of_mem hk)) hs
      exact ⟨t, ht.trans (subset_insert _ _), hb, hu⟩
    · refine ⟨insert j s, subset_rfl, h, ?_⟩
      rw [sum_insert hj]
      linarith [hw j (mem_insert_self j s)]

private lemma primes_large_sum (K : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ K ≤ p) ∧
      B < ∑ p ∈ s, (1 : ℝ) / p ∧ ∑ p ∈ s, (1 : ℝ) / p ≤ B + 1 := by
  classical
  let f (p : ℕ) : ℝ := if p.Prime ∧ K ≤ p then 1 / p else 0
  have hnot : ¬ Summable f := by
    intro hf
    let g (p : ℕ) : ℝ := if p.Prime ∧ p < K then 1 / p else 0
    have hg : Summable g := summable_of_ne_finset_zero (s := range K) (by
      intro p hp
      simp only [mem_range, not_lt] at hp
      simp [g, not_lt.mpr hp])
    apply not_summable_one_div_on_primes
    convert hf.add hg using 1
    funext p
    by_cases hp : p.Prime
    · by_cases hK : K ≤ p
      · simp [f, g, Set.indicator, hp, hK, not_lt.mpr hK]
      · simp [f, g, Set.indicator, hp, hK, lt_of_not_ge hK]
    · simp [f, g, Set.indicator, hp]
  have hex : ∃ t : Finset ℕ, B < ∑ p ∈ t, f p := by
    by_contra! h
    exact hnot (summable_of_sum_le (fun p => by simp only [f]; split_ifs <;> positivity) h)
  obtain ⟨t, ht⟩ := hex
  let u := t.filter fun p => p.Prime ∧ K ≤ p
  have hu : B < ∑ p ∈ u, (1 : ℝ) / p := by simpa [u, f, sum_filter] using ht
  obtain ⟨s, hs, hb, hsum⟩ := bounded_subsum u (fun p => (1 : ℝ) / p) B hB (by
    intro p hp
    have hp' := (mem_filter.mp hp).2.1.one_lt
    exact (div_le_one (by positivity : (0 : ℝ) < p)).mpr (by exact_mod_cast hp'.le)) hu
  exact ⟨s, fun p hp => (mem_filter.mp (hs hp)).2, hb, hsum⟩

private def intersectionGraph {J : Type*} : SimpleGraph (Finset J) where
  Adj s t := s ≠ t ∧ ¬ Disjoint s t
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open scoped Classical in
private lemma cylinders_independent {J : Type*} [Fintype J] [DecidableEq J]
    (F : J → Type*) [∀ j, Fintype (F j)] [∀ j, Nonempty (F j)]
    (a : ∀ s : Finset J, ∀ j : s, F j) (s : Finset J) (S : Finset (Finset J))
    (hS : ∀ t ∈ S, t ∉ insert s (intersectionGraph.neighborSet s)) :
    mass (fun ω : ∀ j, F j =>
      (s.Nonempty ∧ ∀ j : s, ω j = a s j) ∧
        ∀ t ∈ S, t.Nonempty ∧ ∀ j : t, ω j = a t j) =
      mass (fun ω : ∀ j, F j => s.Nonempty ∧ ∀ j : s, ω j = a s j) *
        mass (fun ω : ∀ j, F j => ∀ t ∈ S, t.Nonempty ∧ ∀ j : t, ω j = a t j) := by
  classical
  have hd (t : Finset J) (ht : t ∈ S) : Disjoint s t := by
    by_contra hn
    exact hS t ht (Set.mem_insert_of_mem _ (show intersectionGraph.Adj s t from
      ⟨fun he => hS t ht (Set.mem_insert_iff.mpr (Or.inl he.symm)), hn⟩))
  let P (y : ∀ j : s, F j) := s.Nonempty ∧ ∀ j, y j = a s j
  let Q (y : ∀ j : {j // j ∉ s}, F j) :=
    ∀ (t : Finset J) (ht : t ∈ S), t.Nonempty ∧ ∀ j : t,
      y ⟨j, fun hj => disjoint_left.mp (hd t ht) hj j.2⟩ = a t j
  change mass (fun ω : ∀ j, F j => P (fun j => ω j) ∧ Q (fun j => ω j)) =
    mass (fun ω : ∀ j, F j => P (fun j => ω j)) * mass (fun ω : ∀ j, F j => Q (fun j => ω j))
  have h := mass_split F s P Q
  have hP := mass_restrict F s P
  have hQ := mass_restrict_compl F s Q
  exact h.trans (congrArg₂ (· * ·) hP.symm hQ.symm)

open scoped Classical in
open MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneralWanted in
private lemma cylinders_avoid {J : Type*} [Fintype J]
    (F : J → Type*) [∀ j, Fintype (F j)] [∀ j, Nonempty (F j)]
    (hcard : ∀ j, 4 ≤ Fintype.card (F j))
    (hsmall : ∀ j, 4 * (Fintype.card (F j) : ℝ)⁻¹ *
      ∏ k : J, (1 + 2 * (Fintype.card (F k) : ℝ)⁻¹) ≤ 1)
    (a : ∀ s : Finset J, ∀ j : s, F j) :
    ∃ ω : ∀ j, F j, ∀ s : Finset J, s.Nonempty → ¬ ∀ j : s, ω j = a s j := by
  classical
  let w (j : J) : ℝ := 2 * (Fintype.card (F j) : ℝ)⁻¹
  let x (s : Finset J) : ℝ := if s = ∅ then 0 else ∏ j ∈ s, w j
  let A (s : Finset J) : Set (∀ j, F j) := {ω | s.Nonempty ∧ ∀ j : s, ω j = a s j}
  let R (j : J) := (univ : Finset (Finset J)).filter (j ∈ ·)
  have hw0 (j) : 0 ≤ w j := by positivity
  have hw1 (j) : w j ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ Fintype.card (F j) := by exact_mod_cast hcard j
    dsimp [w]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (F j))]
    linarith
  have hx0 (s) : 0 ≤ x s := by
    dsimp [x]
    split_ifs
    · exact le_rfl
    · exact prod_nonneg (fun j _ => hw0 j)
  have hx1 (s) : x s < 1 := by
    by_cases hs : s = ∅
    · simp [x, hs]
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hp : (∏ k ∈ s, w k) ≤ w j := by
        simpa only [prod_singleton] using prod_le_prod_of_subset_of_le_one₀
          (singleton_subset_iff.mpr hj) (fun k _ => hw0 k)
          (fun k _ _ => (hw1 k).trans (by norm_num))
      have hxp : x s ≤ w j := by simpa [x, hs] using hp
      exact hxp.trans_lt ((hw1 j).trans_lt (by norm_num))
  have hx (s) : 0 ≤ x s ∧ x s ≤ 1 := ⟨hx0 s, (hx1 s).le⟩
  have hR (j) : ∑ s ∈ R j, x s ≤ 1 / 2 := by
    have heq : ∑ s ∈ R j, x s = w j * ∏ k ∈ (univ : Finset J).erase j, (1 + w k) := by
      calc
        _ = ∑ s ∈ R j, ∏ k ∈ s, w k := by
          apply sum_congr rfl
          intro s hs
          have hne : s ≠ ∅ := ne_empty_of_mem (mem_filter.mp hs).2
          simp [x, hne]
        _ = _ := sum_subsets_containing w j
    rw [heq]
    have hp : (∏ k ∈ (univ : Finset J).erase j, (1 + w k)) ≤ ∏ k : J, (1 + w k) :=
      prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _)
        (fun k _ => by positivity) (fun k _ _ => le_add_of_nonneg_right (hw0 k))
    have hb := mul_le_mul_of_nonneg_left hp (hw0 j)
    have hc := hsmall j
    dsimp [w] at hb
    linarith
  have hA (s) : mass (fun ω => ω ∈ A s) ≤
      x s * ∏ t ∈ intersectionGraph.neighborFinset s, (1 - x t) := by
    by_cases hs : s = ∅
    · subst s
      simp [A, x]
    · have hne := nonempty_iff_ne_empty.mpr hs
      have hmass : mass (fun ω => ω ∈ A s) =
          ∏ j ∈ s, (Fintype.card (F j) : ℝ)⁻¹ := by
        calc
          _ = mass (fun ω : ∀ j, F j => ∀ j : s, ω j = a s j) := by
            apply Finset.expect_congr rfl
            intro ω _
            by_cases hh : ∀ j : s, ω j = a s j
            · have hm : ω ∈ A s := ⟨hne, hh⟩
              simp only [ite_eq_left hh, ite_eq_left hm]
            · have hm : ω ∉ A s := fun h => hh h.2
              simp only [ite_eq_right hh, ite_eq_right hm]
          _ = _ := mass_cylinder F s (a s)
      have hsubset : intersectionGraph.neighborFinset s ⊆ s.biUnion R := by
        intro t ht
        have ht' := (SimpleGraph.mem_neighborFinset _ _ _).mp ht
        obtain ⟨j, hj, hjt⟩ := not_disjoint_iff.mp ht'.2
        exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ t, hjt⟩⟩
      have hp : (1 / 2 : ℝ) ^ s.card ≤
          ∏ t ∈ intersectionGraph.neighborFinset s, (1 - x t) :=
        (clusters_bound s R x hx (fun j _ => hR j)).trans
          (prod_le_prod_of_subset_of_le_one₀ hsubset
            (fun t _ => sub_nonneg.mpr (hx t).2)
            (fun t _ _ => sub_le_self 1 (hx0 t)))
      rw [hmass]
      have heq : x s * (1 / 2 : ℝ) ^ s.card =
          ∏ j ∈ s, (Fintype.card (F j) : ℝ)⁻¹ := by
        simp only [x, ite_eq_right hs]
        rw [← prod_const, ← prod_mul_distrib]
        apply prod_congr rfl
        intro j _
        dsimp [w]
        ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hp (hx0 s)
  let pmf (_ : ∀ j, F j) : ℝ := (Fintype.card (∀ j, F j) : ℝ)⁻¹
  have hsum : ∑ ω : ∀ j, F j, pmf ω = 1 := by
    change (∑ _ : ∀ j, F j, (Fintype.card (∀ j, F j) : ℝ)⁻¹) = 1
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hlll := lovasz_local_lemma_general_finite pmf (fun _ => by positivity) hsum A
    intersectionGraph
      (by
        intro s S hS
        simpa only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul,
          ite_mul, one_mul, zero_mul, A, pmf, Set.mem_ofPred_eq] using
          cylinders_independent F a s S hS)
      x hx0 hx1 (by
        intro s
        simpa only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, sum_mul,
          ite_mul, one_mul, zero_mul, pmf] using hA s)
  have hpos : (0 : ℝ) < ∏ s : Finset J, (1 - x s) :=
    prod_pos (fun s _ => sub_pos.mpr (hx1 s))
  have hex : ∃ ω : ∀ j, F j, ∀ s, ω ∉ A s := by
    by_contra! h
    have hno (ω : ∀ j, F j) : ¬ ∀ s, ω ∉ A s := by
      obtain ⟨s, hs⟩ := h ω
      exact fun hh => hh s hs
    simp only [ite_eq_right (hno _), sum_const_zero] at hlll
    exact (hpos.trans_le hlll).false
  obtain ⟨ω, hω⟩ := hex
  exact ⟨ω, fun s hs heq => hω s ⟨hs, heq⟩⟩

private lemma divisor_prod_primes {J : Type*} (s : Finset J) (p : J → ℕ)
    (hp : ∀ j ∈ s, (p j).Prime) (d : ℕ) (hd : d ∣ ∏ j ∈ s, p j) :
    ∃ t ⊆ s, d = ∏ j ∈ t, p j := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have heq : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact ⟨∅, subset_rfl, by simpa using heq⟩
  | @insert j s hj ih =>
    rw [prod_insert hj] at hd
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
    obtain ⟨t, ht, hvt⟩ := ih (fun k hk => hp k (mem_insert_of_mem hk)) v hv
    rcases (Nat.dvd_prime (hp j (mem_insert_self j s))).mp hu with rfl | rfl
    · exact ⟨t, ht.trans (subset_insert _ _), by simpa [hvt] using huv.symm⟩
    · refine ⟨insert j t, insert_subset_insert j ht, ?_⟩
      rw [prod_insert (notMem_mono ht hj), ← hvt]
      exact huv.symm

private lemma sigma_prod_primes (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (ArithmeticFunction.sigma 1 (∏ p ∈ s, p) : ℝ) =
      (∏ p ∈ s, (p : ℝ)) * ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime s hp, Nat.cast_prod,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp'
  have heq : ArithmeticFunction.sigma 1 p = 1 + p := by
    simpa [add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (hp p hp'))
  rw [heq, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    mul_inv_cancel₀ (by exact_mod_cast (hp p hp').ne_zero)]
  exact add_comm 1 (p : ℝ)

private lemma one_add_sum_le_prod {J : Type*} (s : Finset J) (w : J → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) : 1 + ∑ j ∈ s, w j ≤ ∏ j ∈ s, (1 + w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have hj0 := hw j (mem_insert_self j s)
    have hs := ih (fun k hk => hw k (mem_insert_of_mem hk))
    have hsum := sum_nonneg (fun k hk => hw k (mem_insert_of_mem hk))
    have hmul := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 + w j)
    nlinarith

private lemma noncovering_prime_product (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (h4 : ∀ p ∈ s, 4 ≤ p)
    (hsmall : ∀ p ∈ s, 4 * (p : ℝ)⁻¹ * ∏ q ∈ s, (1 + 2 * (q : ℝ)⁻¹) ≤ 1)
    (a : ℕ → ℤ) :
    ∃ x : ℤ, ∀ d ∈ (∏ p ∈ s, p).divisors, 1 < d → ¬ x ≡ a d [ZMOD d] := by
  classical
  let F (p : s) := Fin p.val
  have (p : s) : NeZero p.val := ⟨(hp p p.2).ne_zero⟩
  let residues (t : Finset s) (p : t) : F p :=
    ⟨(a (∏ q ∈ t, q.val)).natMod p.val.val,
      Int.natMod_lt (by exact_mod_cast (hp p.val p.val.2).ne_zero)⟩
  obtain ⟨ω, hω⟩ := cylinders_avoid F (by intro p; simpa [F] using h4 p p.2) (by
    intro p
    simp only [F, Fintype.card_fin]
    change 4 * (p.val : ℝ)⁻¹ * ∏ q : s, (1 + 2 * (q.val : ℝ)⁻¹) ≤ 1
    rw [Finset.prod_coe_sort s (fun q => (1 + 2 * (q : ℝ)⁻¹))]
    exact hsmall p p.2) residues
  have hco : Set.Pairwise (univ : Finset s) (fun p q : s => p.val.Coprime q.val) := by
    intro p _ q _ hpq
    exact (Nat.coprime_primes (hp p p.2) (hp q q.2)).mpr
      (fun heq => hpq (Subtype.ext heq))
  let z := Nat.chineseRemainderOfFinset (fun p : s => (ω p).val) (fun p : s => p.val)
    univ (fun p _ => (hp p p.2).ne_zero) hco
  refine ⟨(z : ℕ), ?_⟩
  intro d hd hd1 hmod
  have hprod : (∏ p : s, p.val) = ∏ p ∈ s, p := Finset.prod_coe_sort s id
  obtain ⟨t, _, hdt⟩ := divisor_prod_primes (univ : Finset s) Subtype.val
    (fun p _ => hp p p.2) d (hprod ▸ (Nat.mem_divisors.mp hd).1)
  have ht : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro heq
    simp [heq] at hdt
    omega
  apply hω t ht
  intro p
  apply Fin.ext
  have hz : (z : ℕ) ≡ (ω p.val).val [MOD p.val.val] := z.2 p.val (mem_univ _)
  have hdvd : p.val.val ∣ d := hdt ▸ dvd_prod_of_mem Subtype.val p.2
  have hm := (Int.natCast_modEq_iff.mpr hz).symm.trans
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr hdvd))
  have hnat := congrArg Int.toNat hm
  simpa only [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (ω p.val).isLt,
    Int.natMod, residues, hdt] using hnat

private lemma abundant_noncovering (c : ℝ) :
    ∃ n : ℕ, c * n < (ArithmeticFunction.sigma 1 n : ℝ) ∧
      ∀ a : ℕ → ℤ, ∃ x : ℤ, ∀ d ∈ n.divisors, 1 < d → ¬ x ≡ a d [ZMOD d] := by
  classical
  let B := max c 0
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * Real.exp (2 * (B + 1)))
  obtain ⟨s, hs, hb, hsum⟩ := primes_large_sum K B (le_max_right _ _)
  have hp (p) (hps : p ∈ s) : p.Prime := (hs p hps).1
  have hlarge (p) (hps : p ∈ s) : 4 * Real.exp (2 * (B + 1)) < (p : ℝ) :=
    hK.trans_le (by exact_mod_cast (hs p hps).2)
  have hexp : 1 ≤ Real.exp (2 * (B + 1)) := Real.one_le_exp (by
    dsimp [B]
    linarith [le_max_right c 0])
  have h4 (p) (hps : p ∈ s) : 4 ≤ p := by
    have hl := hlarge p hps
    have hr : (4 : ℝ) ≤ p := by linarith
    exact_mod_cast hr
  have hsmall (p) (hps : p ∈ s) :
      4 * (p : ℝ)⁻¹ * ∏ q ∈ s, (1 + 2 * (q : ℝ)⁻¹) ≤ 1 := by
    have hprod : (∏ q ∈ s, (1 + 2 * (q : ℝ)⁻¹)) ≤ Real.exp (2 * (B + 1)) :=
      (Real.prod_one_add_le_exp_sum s (fun q => by positivity)).trans
        (Real.exp_le_exp.mpr (by simpa only [← mul_sum, ← one_div] using
          mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)))
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hp p hps).pos
    calc
      _ ≤ 4 * (p : ℝ)⁻¹ * Real.exp (2 * (B + 1)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 1 := by
        rw [mul_comm 4, mul_assoc, ← div_eq_inv_mul, div_le_one hpos]
        exact (hlarge p hps).le
  refine ⟨∏ p ∈ s, p, ?_, noncovering_prime_product s hp h4 hsmall⟩
  have hn : (0 : ℝ) < ∏ p ∈ s, (p : ℝ) := prod_pos (fun p hps => by
    exact_mod_cast (hp p hps).pos)
  have hbound : c < ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
    have h := one_add_sum_le_prod s (fun p => (p : ℝ)⁻¹) (fun p _ => by positivity)
    have hb' : B < ∑ p ∈ s, (p : ℝ)⁻¹ := by simpa only [one_div] using hb
    linarith [le_max_left c 0]
  rw [sigma_prod_primes s hp, Nat.cast_prod]
  exact (mul_lt_mul_of_pos_right hbound hn).trans_eq (mul_comm ..)

/-- **Abundant numbers whose divisors carry no covering system.** For every real $c$ there is a
natural number $n$ with $\sigma(n) > c\,n$ such that no choice of one residue class $a_d \bmod d$
for each divisor $d > 1$ of $n$ covers all of $\mathbb{Z}$: some integer $x$ satisfies
$x \not\equiv a_d \pmod d$ for every divisor $d > 1$ of $n$. Here $\sigma(n)$ is the sum of the
divisors of $n$; equivalently, no covering system has distinct moduli all of which are divisors
$d > 1$ of $n$.

This resolves [Erdős Problem 277 (abundant numbers whose divisors carry no covering
system)](abundant-non-covering-numbers.md), the statement recorded as a proposition, in the
affirmative; the resolution is due to Haight (1979), cited under Sources.

Source: T. F. Bloom, Erdős Problems, Problem #277, https://www.erdosproblems.com/277.

Source: J. A. Haight, Covering systems of congruences, a negative result, Mathematika 26 (1979),
53–61.

Source: M. Filaseta, K. Ford, S. Konyagin, C. Pomerance and G. Yu, Sieving by large integers and
covering systems of congruences, J. Amer. Math. Soc. 20 (2007), 495–517, §2 (Haight's theorem) and
Theorem 1. -/
public theorem abundantNonCoveringNumbers_holds : abundantNonCoveringNumbers := by
  intro c
  exact abundant_noncovering c

end MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277Wanted
