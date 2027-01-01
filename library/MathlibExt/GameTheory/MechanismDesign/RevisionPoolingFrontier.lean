/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When no forecast revision is worthwhile -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RevisionPoolingFrontier
open Finset

/-- **Multi-date excess loss with directional charges for adjusting a report.** At
known target $v_i$ the single-date excess loss of report $x_i$ is its squared error.
Raising a report costs $u$ per unit; lowering it costs $d$ per unit. The list has
$n+1$ reports and $n$ charged changes. Real reports are allowed; no private signals
or statistical inference enter the optimization. The single-date formula is an input.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns quadratic
scoring. The multi-date adjustment charges and joint optimization are defined here. -/
def loss (n : ℕ) (v x : ℕ → ℝ) (u d : ℝ) :=
  (∑ i ∈ range (n + 1), (x i - v i) ^ 2)+
    ∑ i ∈ range n, (u * max 0 (x (i + 1) - x i) + d * max 0 (x i - x (i + 1)))

/-- **Sharp raising and lowering fees can freeze all reports at their common mean.**
At each interior cut sum twice the differences between the overall mean and the targets
strictly before the cut. A constant mean report is optimal exactly when every such sum
lies between the negative lowering fee and the raising fee. Then every optimal report
is the mean on every date, even on the fee boundary. Failure of a cut inequality can
be tested by moving all reports on its suffix by the same small amount. The result
compares the cost with that of arbitrary joint revisions on the entire horizon.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives a quadratic
scoring foundation. The directional pooling frontier over a full horizon is proved here. -/
theorem freeze (n : ℕ) (v : ℕ → ℝ) (m u d : ℝ)
    (center : (∑ i ∈ range (n + 1), v i) = (n + 1) * m) :
    let S := fun k => ∑ i ∈ range k, 2 * (m - v i)
    let C := loss n v (fun _ => m) u d
    let box := ∀ k<n,-d≤S (k + 1) ∧ S (k + 1)≤u
    ((∀ x, C≤loss n v x u d) ↔ box) ∧ (box → ∀ x, loss n v x u d=C ↔ ∀ i≤n, x i=m) := by
  intro S C box
  let fee := fun t : ℝ => u * max 0 t + d * max 0 (-t)
  have step i : S (i + 1)=S i + 2 * (m - v i) := sum_range_succ _ _
  have finish : S (n + 1)=0 := by
    dsimp [S]; rw [← mul_sum, sum_sub_distrib, center]; simp
  have form (x : ℕ → ℝ) : loss n v x u d - C=(∑ i ∈ range (n + 1), (x i - m) ^ 2)+
      ∑ i ∈ range n, (fee (x (i + 1) - x i) - S (i + 1) * (x (i + 1) - x i)) := by
    have ibp k : (∑ i ∈ range k, 2 * (m - v i) * (x i - m))+
        (∑ i ∈ range k, S (i + 1) * (x (i + 1) - x i))=S k * (x k - m) := by
      induction k with
      | zero => simp [S]
      | succ k ih => rw [sum_range_succ, sum_range_succ, step k] at ⊢; linear_combination ih
    have cancel := ibp n; have endpt := step n; rw [finish] at endpt
    have lin : (∑ i ∈ range (n + 1), 2 * (m - v i) * (x i - m))=
        -(∑ i ∈ range n, S (i + 1) * (x (i + 1) - x i)) := by
      rw [sum_range_succ]; linear_combination cancel + (x n - m) * endpt.symm
    have sq i : (x i - v i) ^ 2=(m - v i) ^ 2 + (x i - m) ^ 2 + 2 * (m - v i) * (x i - m) := by ring
    have f i : u * max 0 (x (i + 1) - x i) + d * max 0 (x i - x (i + 1))=fee (x (i + 1) - x i) := by
      simp only [fee, neg_sub]
    dsimp [C, loss]; simp only [sub_self, max_self, mul_zero, add_zero, sum_const_zero, sq,
      sum_add_distrib, lin, f, sum_sub_distrib]; ring
  have guard (ok : box) k (kn : k<n) t : 0≤fee t - S (k + 1) * t := by
    rcases le_or_gt 0 t with p|p
    · simp only [fee, max_eq_right p, max_eq_left (neg_nonpos.mpr p), mul_zero, add_zero]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (ok k kn).2) p]
    · simp only [fee, max_eq_left p.le, max_eq_right (neg_nonneg.mpr p.le), mul_zero, zero_add]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ok k kn).1) p.le]
  have non (ok : box) (x : ℕ → ℝ) := sum_nonneg (s := range n)
      (fun k hk => guard ok k (mem_range.mp hk) (x (k + 1) - x k))
  have sqnn (x : ℕ → ℝ) := sum_nonneg (s := range (n + 1)) (fun i _ => sq_nonneg (x i - m))
  refine ⟨⟨?_, fun ok x => by linarith only [form x, non ok x, sqnn x]⟩, ?_⟩
  · intro best k kn
    have test (t : ℝ) : 0≤((n : ℝ) + 1) * t ^ 2 + fee t - S (k + 1) * t := by
      let x := fun i : ℕ => if k < i then m + t else m
      have changes i : x (i + 1) - x i=if i=k then t else 0 := by
        dsimp [x]; split_ifs <;> first | omega | ring
      have cost i : fee (x (i + 1) - x i) - S (i + 1) * (x (i + 1) - x i)=
          if i=k then fee t - S (k + 1) * t else 0 := by
        rw [changes]; split_ifs with e
        · subst i; rfl
        · simp [fee]
      have e := form x; simp only [cost, sum_ite_eq', mem_range.mpr kn, ite_true] at e
      have bound := sum_le_sum (s := range (n + 1)) (f := fun i => (x i - m) ^ 2)
          (g := fun _ => t ^ 2) (fun i _ => by
            dsimp [x]; split_ifs <;> nlinarith only [sq_nonneg t])
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at bound
      linarith only [e, best x, bound]
    let N := (n : ℝ) + 1; have np : 0<N := by dsimp [N]; positivity
    constructor
    · by_contra! lt; let t := (-d - S (k + 1)) / (2 * N)
      have pp : 0<t := div_pos (by linarith) (by positivity)
      have id : t * (2 * N)= -d - S (k + 1) := div_mul_cancel₀ _ (by positivity)
      have z := test (-t); simp only [fee, max_eq_left (neg_nonpos.mpr pp.le), neg_neg,
        max_eq_right pp.le, mul_zero, zero_add] at z
      change 0≤N * (-t) ^ 2 + d * t - S (k + 1) * (-t) at z
      nlinarith only [z, congrArg (·*t) id, mul_pos np (sq_pos_of_pos pp)]
    · by_contra! lt; let t := (S (k + 1) - u) / (2 * N)
      have pp : 0<t := div_pos (sub_pos.mpr lt) (by positivity)
      have id : t * (2 * N)=S (k + 1) - u := div_mul_cancel₀ _ (by positivity)
      have z := test t; simp only [fee, max_eq_right pp.le, max_eq_left (neg_nonpos.mpr pp.le),
        mul_zero, add_zero] at z
      change 0≤N * t ^ 2 + u * t - S (k + 1) * t at z
      nlinarith only [z, congrArg (·*t) id, mul_pos np (sq_pos_of_pos pp)]
  · intro ok x; constructor
    · intro eq i hi; have h := single_le_sum (f := fun j => (x j - m) ^ 2)
          (fun j _ => sq_nonneg _) (mem_range.mpr (show i<n + 1 by omega))
      by_contra ne; nlinarith only [form x, eq, non ok x, h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · intro eq; have e := form x
      have a := sum_eq_zero (s := range (n + 1)) (f := fun i => (x i - m) ^ 2)
          (fun i hi => by rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi)), sub_self]; norm_num)
      have b := sum_eq_zero (s := range n)
          (f := fun i => fee (x (i + 1) - x i) - S (i + 1) * (x (i + 1) - x i))
          (fun i hi => by
            have l := mem_range.mp hi; rw [eq i (by omega), eq (i + 1) (by omega)]; simp [fee])
      linarith only [e, a, b]

end MathlibExt.GameTheory.RevisionPoolingFrontier
