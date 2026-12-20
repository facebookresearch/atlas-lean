/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneous recovery by plurality

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Algorithm 13.1.1 and Theorem 13.1.6, pp. 275–277.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.GlobalLocalDecoderAmplification

open Finset

variable {A R I : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- **Plurality decision.** From $t$ votes in a finite nonempty alphabet, select a symbol with
largest frequency. Ties, including the empty vote, are resolved by a fixed choice of maximizer.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Algorithm 13.1.1, p. 275 (symbol selection). -/
noncomputable def plurality {t : ℕ} (v : Fin t → A) : A :=
  (exists_max_image univ (fun a ↦ #{j | v j = a}) univ_nonempty).choose

/-- **Plurality frequency.** For a tuple of $t$ votes from a finite nonempty alphabet, no symbol
occurs more times than the selected plurality symbol. This includes ties and $t=0$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Algorithm 13.1.1, p. 275 (plurality selection criterion).
-/
theorem votes_le {t : ℕ} (v : Fin t → A) (a : A) :
    #{j | v j = a} ≤ #{j | v j = plurality v} :=
  (exists_max_image univ (fun a ↦ #{j | v j = a}) univ_nonempty).choose_spec.2 a (mem_univ a)

private lemma half_wrong {t : ℕ} {v : Fin t → A} {a : A} (ha : plurality v ≠ a) :
    t ≤ 2 * #{j | v j ≠ a} := by
  have hw : #{j | v j = plurality v} ≤ #{j | v j ≠ a} := by
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2 ▸ ha⟩
  have hg := (votes_le v a).trans hw
  have hs := univ.card_filter_add_card_filter_not (fun j ↦ v j = a)
  have arith {g b : ℕ} (h₁ : g ≤ b) (h₂ : g + b = t) : t ≤ 2 * b := by omega
  exact arith hg (by simpa only [card_univ, Fintype.card_fin] using hs)

variable [Fintype R]

private lemma one_coordinate (b : ℕ) (f : R → A) (a : A)
    (h : 2 * Fintype.card R ≤ 3 * #{u | f u = a}) :
    #{U : Fin (12 * b) → R | plurality (f ∘ U) ≠ a} * 2 ^ b ≤ Fintype.card R ^ (12 * b) := by
  let t := 12 * b
  let B := univ.filter fun U : Fin t → R ↦ plurality (f ∘ U) ≠ a
  let w (u : R) : ℕ := if f u = a then 3 else 6
  have ht := univ.card_filter_add_card_filter_not (fun u ↦ f u = a)
  rw [card_univ] at ht
  have hw : ∑ u, w u ≤ 4 * Fintype.card R := by
    simp only [w, sum_ite, sum_const, nsmul_eq_mul, Nat.cast_id]
    have arith {g e n : ℕ} (a : 2 * n ≤ 3 * g) (b : g + e = n) : g * 3 + e * 6 ≤ 4 * n := by omega
    exact arith h ht
  have point (U : Fin t → R) (hU : U ∈ B) : 3 ^ t * 2 ^ (6 * b) ≤ ∏ j, w (U j) := by
    have hh := half_wrong (mem_filter.mp hU).2
    change 12 * b ≤ 2 * #{j | f (U j) ≠ a} at hh
    have hs : 6 * b ≤ #{j | f (U j) ≠ a} := by omega
    have he (j) : w (U j) = 3 * (if f (U j) ≠ a then 2 else 1) := by
      by_cases hj : f (U j) = a <;> simp [w, hj]
    simp_rw [he, prod_mul_distrib]
    simpa [prod_ite] using Nat.mul_le_mul_left (3 ^ t) (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  have hm : B.card * (3 ^ t * 2 ^ (6 * b)) ≤ (4 * Fintype.card R) ^ t := calc
    _ = ∑ _U ∈ B, (3 ^ t * 2 ^ (6 * b)) := by simp
    _ ≤ ∑ U ∈ B, ∏ j, w (U j) := sum_le_sum point
    _ ≤ ∑ U : Fin t → R, ∏ j, w (U j) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ ↦ Nat.zero_le _
    _ = (∑ u, w u) ^ t := by rw [← Fintype.prod_sum (fun (_ : Fin t) u ↦ w u)]; simp
    _ ≤ _ := Nat.pow_le_pow_left hw t
  have hnum : 2 ^ b * 4 ^ t ≤ 3 ^ t * 2 ^ (6 * b) := by
    simpa only [t, pow_mul, mul_pow] using
      Nat.pow_le_pow_left (by decide : 2 * 4 ^ 12 ≤ 3 ^ 12 * 2 ^ 6) b
  change B.card * 2 ^ b ≤ Fintype.card R ^ t
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 ^ t from Nat.pow_pos (by decide))
  calc
    _ = B.card * (2 ^ b * 4 ^ t) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ hnum
    _ ≤ _ := hm
    _ = _ := by rw [mul_pow, mul_comm]

/-- **Whole-table amplification.** Let $I$ be a finite nonempty coordinate set, $A$ a finite
nonempty alphabet with decidable equality, and $R$ a finite set of seeds. For each coordinate
$i$, suppose a local procedure agrees with the prescribed table $c$ on at least two thirds of
$R$ by count. Form tuples of length $t=12\lceil\log_2(3|I|)\rceil$ and use the same tuple
at each coordinate. On at least two thirds of all tuples, the most frequent symbol at every
coordinate equals its entry in $c$. For nonempty $R$ this is the success probability under
independent uniform draws. The count inequality also holds for an empty seed space.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Algorithm 13.1.1 and proof of Theorem 13.1.6, pp. 275–277.
The Reed–Muller algorithm uses O(m log q) repetitions and a union bound. Here 12⌈log₂(3|I|)⌉
repetitions of a shared seed tuple suffice for arbitrary finite coordinates and alphabet. -/
theorem whole_table_success [Fintype I] [Nonempty I] (c : I → A) (D : I → R → A)
    (h : ∀ i, 2 * Fintype.card R ≤ 3 * #{u | D i u = c i}) :
    let t := 12 * Nat.clog 2 (3 * Fintype.card I)
    2 * Fintype.card (Fin t → R) ≤
      3 * #{U : Fin t → R | (fun i ↦ plurality (D i ∘ U)) = c} := by
  classical
  let b := Nat.clog 2 (3 * Fintype.card I)
  let t := 12 * b
  let B (i : I) := univ.filter fun U : Fin t → R ↦ plurality (D i ∘ U) ≠ c i
  let good := univ.filter fun U : Fin t → R ↦ (fun i ↦ plurality (D i ∘ U)) = c
  let N := Fintype.card (Fin t → R)
  have cov : goodᶜ ⊆ univ.biUnion B := by
    intro U hU
    have hne : (fun i ↦ plurality (D i ∘ U)) ≠ c := fun h ↦
      (mem_compl.mp hU) (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hb (i : I) : (B i).card * 2 ^ b ≤ N := by
    simpa only [N, Fintype.card_fun, Fintype.card_fin] using one_coordinate b (D i) (c i) (h i)
  have hbad : goodᶜ.card * 2 ^ b ≤ Fintype.card I * N := calc
    _ ≤ (∑ i, (B i).card) * 2 ^ b :=
      Nat.mul_le_mul_right _ ((card_le_card cov).trans card_biUnion_le)
    _ ≤ ∑ _i : I, N := by rw [sum_mul]; exact sum_le_sum fun i _ ↦ hb i
    _ = _ := by simp
  have hc := Nat.le_pow_clog (by decide : 1 < 2) (3 * Fintype.card I)
  have h3 : 3 * goodᶜ.card ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I))
    calc
      _ = goodᶜ.card * (3 * Fintype.card I) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hc
      _ ≤ _ := hbad
      _ = _ := Nat.mul_comm ..
  have hsum : goodᶜ.card + good.card = N := card_compl_add_card _
  change 2 * N ≤ 3 * good.card
  omega

omit [Fintype R] in
/-- **Query budget for a complete run.** Fix a finite set of coordinates $I$, $t$ trials,
a seed tuple $U$, and a query cost for each coordinate and seed. If every call uses at most
$q$ queries, their total is at most $|I|tq$, counting calls at different coordinates separately.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, proof of Theorem 13.1.6, p. 277. The source estimates the
runtime of repeated local interpolation and final interpolation. Here the separate finite query
charges sum to at most |I|tq; no interpolation time is counted.
-/
theorem total_queries_le [Fintype I] {t q : ℕ} (U : Fin t → R) (cost : I → R → ℕ)
    (h : ∀ i u, cost i u ≤ q) : ∑ i, ∑ j, cost i (U j) ≤ Fintype.card I * t * q := by
  calc
    _ ≤ ∑ _ : I, ∑ _ : Fin t, q := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i (U j)
    _ = _ := by simp [Nat.mul_assoc]

end MathlibExt.Combinatorics.Coding.GlobalLocalDecoderAmplification
