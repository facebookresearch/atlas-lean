/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Robust insertion positions under pairwise agreement scoring -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InsertionMarginRepair

open Finset

private def score (w : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, w i

private theorem interval (w : ℕ → ℝ) {j k : ℕ} (le : j ≤ k) :
    score w k - score w j = ∑ i ∈ Ico j k, w i := (sum_Ico_eq_sub w le).symm

private theorem radius_aux (w : ℕ → ℝ) (n t : ℕ) (ht : t ≤ n) :
    let dist := fun k : ℕ => (max k t - min k t : ℕ)
    let ratio := fun k : Fin (n + 1) => (score w k - score w t) / (dist k : ℝ)
    let R := max 0 (univ.sup' univ_nonempty ratio)
    let ok := fun (e : ℝ) (v : ℕ → ℝ) => (∀ i<n, |v i - w i| ≤ e) ∧ ∀ k ≤ n, score v k ≤ score v t
    IsLeast {e : ℝ | 0 ≤ e ∧ ∃ v, ok e v} R ∧
      ok R (fun i => if i<t then w i + R else w i - R) := by
  intro dist ratio R ok
  have nr : 0 ≤ R := le_max_left ..
  have req (k) (kn : k ≤ n) : score w k - score w t ≤ (dist k : ℝ) * R := by
    by_cases eq : k=t
    · subst k; simp [dist]
    have pos : 0 < dist k := by dsimp [dist]; omega
    have h := (le_sup' ratio (mem_univ (⟨k, by omega⟩ : Fin (n + 1)))).trans (le_max_right 0 _)
    exact (div_le_iff₀ (by exact_mod_cast pos)).mp h |> fun a => by simpa [mul_comm] using a
  let v := fun i => if i<t then w i + R else w i - R
  have win : ok R v := by
    constructor
    · intro i _; dsimp [v]; split_ifs <;> simp [abs_of_nonneg nr]
    · intro k kn; have h := req k kn; rcases le_total k t with le|le
      · have sum : (∑ i ∈ Ico k t, v i)=(∑ i ∈ Ico k t, w i) + (t - k : ℕ) * R := by
          calc _ = ∑ i ∈ Ico k t, (w i + R) :=
            sum_congr rfl fun i hi => ite_eq_left (mem_Ico.mp hi).2
               _ = _ := by rw [sum_add_distrib]; simp [nsmul_eq_mul]
        rw [← interval v le,← interval w le] at sum; rw [Nat.cast_sub le] at sum
        simp [dist, le] at h; linarith
      · have sum : (∑ i ∈ Ico t k, v i)=(∑ i ∈ Ico t k, w i) - (k - t : ℕ) * R := by
          calc _ = ∑ i ∈ Ico t k, (w i - R) :=
            sum_congr rfl fun i hi => ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)
               _ = _ := by rw [sum_sub_distrib]; simp [nsmul_eq_mul]
        rw [← interval v le,← interval w le] at sum; rw [Nat.cast_sub le] at sum
        simp [dist, le] at h; linarith
  refine ⟨⟨⟨nr, v, win⟩, ?_⟩, win⟩
  rintro e ⟨ne, u, bound, opt⟩; apply max_le ne; apply sup'_le; intro k _
  by_cases eq : k.val=t
  · simp [ratio, eq, ne]
  have pos : 0 < dist k := by dsimp [dist]; omega
  apply (div_le_iff₀ (by exact_mod_cast pos)).mpr
  have kn : k.val ≤ n := by omega
  have intervalBound (i j : ℕ) (le : i ≤ j) (jn : j ≤ n) :
      |(score w j - score w i) - (score u j - score u i)| ≤ (j - i : ℕ) * e := by
    rw [interval w le, interval u le,← sum_sub_distrib]
    calc _ ≤ ∑ a ∈ Ico i j,|w a - u a| := abs_sum_le_sum_abs ..
         _ ≤ ∑ _a ∈ Ico i j, e := sum_le_sum fun a ha => by
           rw [abs_sub_comm]; exact bound a (lt_of_lt_of_le (mem_Ico.mp ha).2 jn)
         _ = _ := by simp [nsmul_eq_mul]
  have win' := opt k.val kn
  rcases le_total k.val t with a|a
  · have h := (abs_le.mp (intervalBound _ _ a ht)).1; simp [dist, a] at *; linarith
  · have h := (abs_le.mp (intervalBound _ _ a kn)).2; simp [dist, a] at *; linarith

/-- **Least uniform margin change forcing a prescribed insertion.** Keep an ordered list of $n$
incumbents fixed and insert a newcomer after the first $k$, where $0≤k≤n$. At position $j$ let
$w_j$ be the weight favoring the incumbent ahead of the newcomer minus the weight in the opposite
direction. Moving past that incumbent adds $w_j$ to pairwise agreement, so the score of cut $k$,
relative to placing the newcomer first, is the prefix sum $w_0+\cdots+w_{k-1}$. Margins are real;
their perturbations need not be realizable as edits of whole individual ballots.

For target $t$, look at every other cut $k$. Divide its original score advantage
over $t$ by the number of intervening incumbents. The least common bound on independent
absolute margin changes that makes $t$ optimal is the maximum of these ratios and zero.
Ties suffice. The bound is attained by raising all margins before $t$ by that amount and
lowering all margins from $t$ onward by the same amount. An empty list has repair cost zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, introduces ranking
rules. The fixed-order insertion objective and its exact repair radius are defined and proved
here. -/
theorem radius (w : ℕ → ℝ) (n t : ℕ) (ht : t ≤ n) :
    let dist := fun k : ℕ => (max k t - min k t : ℕ)
    let ratio := fun k : Fin (n + 1) => ((∑ i ∈ range k, w i) - ∑ i ∈ range t, w i) / (dist k : ℝ)
    let R := max 0 (univ.sup' univ_nonempty ratio)
    let ok := fun (e : ℝ) (v : ℕ → ℝ) => (∀ i<n, |v i - w i| ≤ e) ∧
      ∀ k ≤ n, (∑ i ∈ range k, v i) ≤ ∑ i ∈ range t, v i
    IsLeast {e : ℝ | 0 ≤ e ∧ ∃ v, ok e v} R ∧
      ok R (fun i => if i<t then w i + R else w i - R) := by
  exact radius_aux w n t ht

end MathlibExt.GameTheory.InsertionMarginRepair
