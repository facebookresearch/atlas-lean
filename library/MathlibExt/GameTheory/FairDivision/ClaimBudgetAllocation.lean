/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Allocation of a divisible claim budget across proportional estates -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ClaimBudgetAllocation

open Finset

/-- **Proportional award against a fixed rival total.** An estate has assets $A$ and aggregate rival
claims $r>0$. Assigning a claim $x≥0$ yields $Ax/(r+x)$. The bankruptcy interpretation requires
assets strictly below total claims, $A<r+x$; $A<r$ guarantees this for all choices. The algebraic
formula also makes sense at equality and without this restriction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1 and the following text, p. 198,
give the single-estate proportional rule. The budget model is defined here. -/
def award (A r x : ℝ) := A * x / (r + x)

private theorem gap (A r x y : ℝ) (rpos : 0 < r) (nx : 0 ≤ x) (ny : 0 ≤ y) :
    award A r x - award A r y =
      (A * r / (r + x) ^ 2) * (x - y) + A * r * (x - y) ^ 2 / ((r + x) ^ 2 * (r + y)) := by
  have p := add_pos_of_pos_of_nonneg rpos nx; have q := add_pos_of_pos_of_nonneg rpos ny
  dsimp [award]; field_simp; ring

/-- **Optimal allocation and exact shortfall.** Across finite estates with positive assets
and rival totals, consider a nonnegative claim vector $x$ and its marginal rates
$g_i=A_i r_i/(r_i+x_i)^2$. Suppose each rate is at most $t$ and every funded estate has
rate $t$. Among all nonnegative claim vectors $y$ with the same total, $x$ is uniquely
optimal. Its advantage over $y$ is the sum of $(t-g_i)y_i$ and the quadratic terms
$A_i r_i(x_i-y_i)^2/[(r_i+x_i)^2(r_i+y_i)]$. The first terms matter only on unfunded
estates. This is a comparison of total awards to one claimant, not total social welfare.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 198, describes proportional division.
The multi-estate marginal certificate and loss identity are proved here. -/
theorem allocation {I : Type*} [Fintype I] (A r x : I → ℝ) (ap : ∀ i, 0 < A i)
    (rp : ∀ i, 0 < r i) (nx : ∀ i, 0 ≤ x i) (t : ℝ) : let g := fun i => A i * r i / (r i + x i) ^ 2
    (∀ i, g i ≤ t) → (∀ i, 0 < x i → g i=t) → ∀ y : I → ℝ, (∀ i, 0 ≤ y i) →
      (∑ i, y i) = ∑ i, x i →
      let D := (∑ i, award (A i) (r i) (x i)) - (∑ i, award (A i) (r i) (y i))
      D = (∑ i, ((t - g i) * y i + A i * r i * (x i - y i) ^ 2 / ((r i + x i) ^ 2 * (r i + y i)))) ∧
        0 ≤ D ∧ (D=0 ↔ y=x) := by
  intro g cap active y ny mass D
  let R := fun i => A i * r i * (x i - y i) ^ 2 / ((r i + x i) ^ 2 * (r i + y i))
  let term := fun i => (t - g i) * y i + R i
  have eq (i) : award (A i) (r i) (x i) - award (A i) (r i) (y i) = t * (x i - y i) + term i := by
    rw [gap _ _ _ _ (rp i) (nx i) (ny i)]; dsimp [term, R, g]; rcases (nx i).eq_or_lt with z|p
    · rw [← z]; ring
    · have h := active i p; dsimp [g] at h; rw [h]; ring
  have total : D = ∑ i, term i := by
    dsimp only [D]; rw [← sum_sub_distrib]
    simp_rw [eq, sum_add_distrib,← mul_sum, sum_sub_distrib, mass]
    ring
  have rem (i) : 0 ≤ R i := by dsimp [R]; positivity [ap i, rp i, nx i, ny i]
  have nn (i) : 0 ≤ term i := add_nonneg (mul_nonneg (sub_nonneg.mpr (cap i)) (ny i)) (rem i)
  refine ⟨total, total ▸ sum_nonneg (fun i _ => nn i), ?_⟩; constructor
  · intro z; rw [total, sum_eq_zero_iff_of_nonneg (fun i _ => nn i)] at z
    funext i; have h := z i (mem_univ _); dsimp only [term] at h
    have zero : R i=0 := by linarith [rem i, mul_nonneg (sub_nonneg.mpr (cap i)) (ny i)]
    by_contra neq
    have sq : 0 < (x i - y i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm neq))
    have gt : 0 < R i := by dsimp [R]; positivity [ap i, rp i, nx i, ny i]
    linarith
  · rintro rfl; dsimp [D]; ring

/-- **Interior split between two estates.** Suppose the positive numbers $s,t$ satisfy $s^2=Ar$ and
$t^2=Bq$, for assets $A,B$ and rival totals $r,q>0$. For a claim budget $K$, put
$x=[s(q+K)-tr]/(s+t)$. If $0≤x≤K$, then allocating $x$ to the first estate and $K-x$ to the second
maximizes total receipts. That no other split does as well follows from the loss identity in
`allocation`, whose marginal rates agree at this split. The formula includes an endpoint optimum
when its untruncated value equals zero or $K$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, p. 198, gives the proportional award.
The interior two-estate split is proved here. -/
theorem split_two (A B r q K s t : ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    (S : A * r = s ^ 2) (T : B * q = t ^ 2) : let x := (s * (q + K) - t * r) / (s + t)
    x ∈ Set.Icc 0 K → ∀ y ∈ Set.Icc (0 : ℝ) K,
      award A r y + award B q (K - y) ≤ award A r x + award B q (K - x) := by
  intro x valid y hy
  have id : x * (s + t) = s * (q + K) - t * r := div_mul_cancel₀ _ (add_pos hs ht).ne'
  have px := add_pos_of_pos_of_nonneg hr valid.1
  have qx := add_pos_of_pos_of_nonneg hq (sub_nonneg.mpr valid.2)
  have ratio : s / (r + x)=t / (q + (K - x)) := (div_eq_div_iff px.ne' qx.ne').2 (by linarith)
  have der : A * r / (r + x) ^ 2 = B * q / (q + (K - x)) ^ 2 := by
    rw [S, T,← div_pow,← div_pow, ratio]
  have g := gap A r x y hr valid.1 hy.1
  have h := gap B q (K - x) (K - y) hq (sub_nonneg.mpr valid.2) (sub_nonneg.mpr hy.2)
  rw [← der] at h
  have u : 0 ≤ A * r * (x - y) ^ 2 / ((r + x) ^ 2 * (r + y)) := by rw [S]; positivity [hy.1]
  have v : 0 ≤ B * q * ((K - x) - (K - y)) ^ 2 / ((q + (K - x)) ^ 2 * (q + (K - y))) := by
    rw [T]; positivity [hy.2]
  linarith

end MathlibExt.GameTheory.ClaimBudgetAllocation
