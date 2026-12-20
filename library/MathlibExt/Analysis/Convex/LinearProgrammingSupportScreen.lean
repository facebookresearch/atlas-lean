/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingSlackness
import Mathlib.Tactic

/-! # Quantitative support screening for a feasible primal-dual pair -/

@[expose] public noncomputable section
namespace MathlibExt.Analysis.Convex.ResidualSupport

open Finset
open scoped Matrix

private theorem screen {I : Type*} [Fintype I] (x r : I → ℝ) (S : Finset I) (d : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, 0 ≤ r i) (h : ∀ i ∈ S, d ≤ r i) :
    d * (∑ i ∈ S, x i) ≤ ∑ i, x i * r i := by
  rw [mul_sum]; apply le_trans (sum_le_sum (fun i hi => ?_))
  · exact sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hx i) (hr i)
  · exact (mul_comm d (x i)).trans_le (mul_le_mul_of_nonneg_left (h i hi) (hx i))

/-- **Joint screening budget from the duality gap.** In a finite real LP, take feasible
nonnegative activities $x$ and nonnegative dual prices $y$ for $Ax≤b$, $A^Ty≥c$. Let $s,t$ be
arbitrary real thresholds, $S$ any set of rows whose slack $b_i-(Ax)_i$ is at least $s$, and $T$
any set of columns whose reduced cost $(A^Ty)_j-c_j$ is at least $t$. Then $s$ times the sum of
$y$ over $S$ plus $t$ times the sum of $x$ over $T$ is at most the objective gap
$b\cdot y-c\cdot x$. One must not spend the entire gap on each group separately
when inferring which pairs of large activities and prices can coexist.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary A.2.4 and (A.8), p. 336, give exact
complementary slackness. The joint quantitative bound for arbitrary index sets is proved here. -/
theorem joint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b y : Fin m → ℝ) (c x : Fin n → ℝ)
    (hx : 0 ≤ x) (hp : A *ᵥ x ≤ b) (hy : 0 ≤ y) (hd : c ≤ Aᵀ *ᵥ y)
    (S : Finset (Fin m)) (T : Finset (Fin n)) (s t : ℝ)
    (hs : ∀ i ∈ S, s ≤ b i - (A *ᵥ x) i) (ht : ∀ j ∈ T, t ≤ (Aᵀ *ᵥ y) j - c j) :
    s * (∑ i ∈ S, y i) + t * (∑ j ∈ T, x j) ≤ b ⬝ᵥ y - c ⬝ᵥ x := by
  rw [LPDuality.dualityGap_eq_slackProducts A b y c x]
  apply add_le_add
  · exact screen y _ S s hy (fun i => sub_nonneg.mpr (hp i)) hs
  · exact screen x _ T t hx (fun j => sub_nonneg.mpr (hd j)) ht

/-- **A strict gap screens out unit-sized positive weights.** For a feasible pair in an
inequality-form real LP, suppose that every positive activity and dual price is at least one.
If the objective gap is strictly below $δ>0$, a price on a row with slack at least $δ$ must
vanish, as must an activity on a column with reduced cost at least $δ$. Nonnegative integer
weights are one special case; integrality of the coefficient matrix is not required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary A.2.4, p. 336, treats zero gap. The
strict positive-tolerance exclusion for weights separated from zero is proved here. -/
theorem exclude {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b y : Fin m → ℝ) (c x : Fin n → ℝ)
    (hx : 0 ≤ x) (hp : A *ᵥ x ≤ b) (hy : 0 ≤ y) (hd : c ≤ Aᵀ *ᵥ y)
    (xy : ∀ j, x j ≠ 0 → 1 ≤ x j) (yy : ∀ i, y i ≠ 0 → 1 ≤ y i)
    (δ : ℝ) (pos : 0 < δ) (gap : b ⬝ᵥ y - c ⬝ᵥ x < δ) :
    (∀ i, δ ≤ b i - (A *ᵥ x) i → y i=0) ∧ (∀ j, δ ≤ (Aᵀ *ᵥ y) j - c j → x j=0) := by
  constructor
  · intro i h; by_contra bad
    have k := joint A b y c x hx hp hy hd {i} ∅ δ 0 (by simpa using h) (by simp)
    simp only [sum_singleton, sum_empty, mul_zero, add_zero] at k
    nlinarith [mul_le_mul_of_nonneg_left (yy i bad) pos.le]
  · intro j h; by_contra bad
    have k := joint A b y c x hx hp hy hd ∅ {j} 0 δ (by simp) (by simpa using h)
    simp only [sum_singleton, sum_empty, mul_zero, zero_add] at k
    nlinarith [mul_le_mul_of_nonneg_left (xy j bad) pos.le]

/-- **The screening threshold cannot include equality.** For every $δ>0$ one nonnegative
variable with upper bound one and zero objective coefficient has a feasible dual price $δ$.
At activity one and dual price $δ$ its reduced cost is $δ$, and its objective gap is also
$δ$. The positive unit activity is therefore not excluded at this boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary A.2.4, p. 336, gives an optimality
criterion. The example establishing sharpness of strict screening is constructed here. -/
theorem boundary (δ : ℝ) (hδ : 0 < δ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    let x : Fin 1 → ℝ := fun _ => 1
    let y : Fin 1 → ℝ := fun _ => δ
    (A *ᵥ x ≤ x) ∧ (0 ≤ Aᵀ *ᵥ y) ∧ (Aᵀ *ᵥ y) 0 = δ ∧ x ⬝ᵥ y - (0 : Fin 1 → ℝ) ⬝ᵥ x = δ := by
  intro A x y
  rw [show Aᵀ = A from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; norm_num [A, x, Matrix.mulVec, dotProduct]
  · intro i; fin_cases i; simpa [A, y, Matrix.mulVec, dotProduct] using hδ.le
  · simp [A, y, Matrix.mulVec, dotProduct]
  · simp [x, y, dotProduct]

end MathlibExt.Analysis.Convex.ResidualSupport
