/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.List.MinMax
import Mathlib.Tactic

/-! # Maximum expected machine load under anonymous recommendations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExchangeableJobPeak
open Finset

/-- **Obedience advantage for an anonymized occupancy profile.** There are $n≥2$ unit
jobs and $n$ machines. A load list sums to $n$; conditional on each profile, permute job
and machine labels independently and uniformly. A job choosing a different named machine
encounters its old load plus one.
For a recommended load $x$, add the costs of that move over the other $n-1$ machines,
subtract $(n-1)x$, and count its $x$ possible recommended jobs. The resulting advantage
is unnormalized; its expected sign tests every change to a different machine by symmetry.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.14, p. 169, specifies unit jobs
choosing machines. The exchangeable recommendation test is defined here. -/
def advantage (n : ℕ) (L : List ℕ) : ℝ :=
  (L.map fun (x : ℕ) => (x : ℝ) * ((n - x : ℝ) + (n - 1) - (n - 1) * x)).sum

/-- **Sharp expected peak for exchangeable obedient machine loads.** Choose an integer
$1≤k<n$ with $k(k-1)≤n-1≤k(k+1)$. Put $z=(n-1-k(k-1))/(2k)$. Every finite lottery of
valid load lists with nonnegative mean obedience advantage has mean maximum load at most
$k+z$. The bound is attained: mix the profile with one load $k$ and remaining jobs alone
with its $k+1$ counterpart, giving the latter probability $z$. Both profiles have $n$
entries after including empty machines. The mixed recommendation is exactly indifferent
to deviating. This bound concerns correlated recommendations, not independently drawn
machine choices; when $n-1=k(k-1)$ or $n-1=k(k+1)$, one profile suffices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.14, p. 169, asks about the peak
under independent choices. The sharp correlated recommendation frontier is derived here. -/
theorem frontier (n k : ℕ) (many : 2 ≤ n) (one : 1 ≤ k) (lt : k < n)
    (lo : (k : ℝ) * (k - 1) ≤ n - 1) (hi : (n : ℝ) - 1 ≤ (k : ℝ) * (k + 1)) :
    let peak := fun L : List ℕ => L.foldr max 0
    let row := fun (j : ℕ) => j :: (List.replicate (n - j) 1 ++ List.replicate (j - 1) 0)
    let z := ((n : ℝ) - 1 - k * (k - 1)) / (2 * k)
    (∀ (S : Finset (List ℕ)) (p : List ℕ → ℝ), (∀ L ∈ S, 0 ≤ p L ∧ L.length=n ∧ L.sum=n) →
      (∑ L ∈ S, p L)=1 → 0 ≤ ∑ L ∈ S, p L * advantage n L → (∑ L ∈ S, p L * peak L) ≤ k + z) ∧
      z ∈ Set.Icc 0 1 ∧ (∀ j, j ∈ Set.Icc 1 n → (row j).length=n ∧ (row j).sum=n ∧ peak (row j)=j) ∧
      (1 - z) * advantage n (row k) + z * advantage n (row (k + 1))=0 ∧
      (1 - z) * peak (row k) + z * peak (row (k + 1))=k + z := by
  intro peak row z
  let c := fun L : List ℕ => (L.map fun (x : ℕ) => (x : ℝ) * (x - 1)).sum
  have kp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have clear : z * (2 * k)=(n : ℝ) - 1 - k * (k - 1) := div_mul_cancel₀ _ (by positivity)
  have adv L : advantage n L=(2 * n - 1 : ℝ) * L.sum - (n : ℝ) * (c L + L.sum) := by
    induction L with
    | nil => simp [advantage, c]
    | cons a L ih => simp only [advantage, c, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
                     linear_combination ih
  have posC L : 0 ≤ c L := by
    apply List.sum_nonneg; intro v hv; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    cases i with | zero => norm_num | succ i => push_cast; ring_nf; positivity
  have split L : (peak L : ℝ) * (peak L - 1) ≤ c L := by
    induction L with
    | nil => simp [peak, c]
    | cons x l ih =>
        change ((max x (peak l) : ℕ) : ℝ) * (((max x (peak l) : ℕ) : ℝ) - 1) ≤
          (x : ℝ) * (x - 1) + c l
        rcases le_total x (peak l) with a|a
        · rw [max_eq_right a]; have e := posC [x]; simp [c] at e; linarith
        · rw [max_eq_left a]; linarith only [posC l]
  have line L : 2 * (k : ℝ) * (peak L - k) + k * (k - 1) ≤ c L := by
    apply le_trans _ (split L); rcases le_or_gt (peak L) k with h | h
    · have e : (peak L : ℝ) ≤ k := by exact_mod_cast h
      nlinarith only [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ (k : ℝ) + 1 - peak L by linarith)]
    · have e : (k : ℝ) + 1 ≤ peak L := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ (peak L : ℝ) - k by linarith)
        (by linarith : 0 ≤ (peak L : ℝ) - k - 1)]
  have total j (hj : j ∈ Set.Icc 1 n) : (row j).length=n ∧ (row j).sum=n ∧ peak (row j)=j := by
    have fold v t (e : v ≤ j) : max j ((List.replicate t v).foldr max 0)=j := by
      induction t with
      | zero => simp
      | succ t ih => simp [List.replicate_succ] at *; omega
    obtain ⟨hj1, hjn⟩ := hj
    dsimp [row, peak]; simp only [List.length_append, List.length_replicate,
      List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    refine ⟨by omega, by simpa using Nat.add_sub_of_le hjn, ?_⟩
    simp only [List.foldr_append]; have zero : (List.replicate (j - 1) 0).foldr max 0=0 := by
      generalize j - 1=t; induction t with
      | zero => rfl
      | succ t ih => simp [List.replicate_succ, ih]
    rw [zero]; exact fold 1 _ hj1
  have crow j : c (row j)=(j : ℝ) * (j - 1) := by simp [c, row, List.map_replicate]
  refine ⟨?_,⟨div_nonneg (by linarith only [lo]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith only [hi])⟩, total, ?_, ?_⟩
  · intro S p laws norm good
    have point L (h : L ∈ S) : (n : ℝ) * (2 * k) * (peak L - (k + z)) ≤ -advantage n L := by
      rw [adv, (laws L h).2.2]; nlinarith only [mul_le_mul_of_nonneg_left (line L) np.le,
        show (n : ℝ) * (z * (2 * k) - ((n : ℝ) - 1 - k * (k - 1)))=0 by rw [clear]; ring]
    have q := sum_le_sum (fun L h => mul_le_mul_of_nonneg_left (point L h) (laws L h).1)
    simp_rw [mul_neg] at q; rw [sum_neg_distrib] at q
    have calcSum : (∑ L ∈ S, p L * ((n : ℝ) * (2 * k) * (peak L - (k + z))))=
        (n : ℝ) * (2 * k) * ((∑ L ∈ S, p L * peak L) - (k + z)) := by
      conv_rhs => rw [← one_mul (k + z),← norm, Finset.sum_mul,← sum_sub_distrib, mul_sum]
      apply sum_congr rfl; intro L _; ring
    rw [calcSum] at q; nlinarith only [q, good, mul_pos np (show 0 < 2 * (k : ℝ) by positivity)]
  · have e j (hj : j ∈ Set.Icc 1 n) :
        advantage n (row j)=(n : ℝ) * (n - 1 - (j : ℝ) * (j - 1)) := by
      rw [adv, (total j hj).2.1, crow]; ring
    rw [e k ⟨one, lt.le⟩, e (k + 1) ⟨by omega, by omega⟩]; push_cast
    linear_combination -(n : ℝ) * clear
  · rw [(total k ⟨one, lt.le⟩).2.2, (total (k + 1) ⟨by omega, by omega⟩).2.2]; push_cast; ring

end MathlibExt.GameTheory.ExchangeableJobPeak
