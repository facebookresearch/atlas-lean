/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **Two independent noisy binary reads have the variation information of the better read.**
Draw a fair bit $X$ and pass it through two binary symmetric channels with crossover
probabilities $a,b\in[0,1]$, conditionally independent given $X$, to get reads $A$ and $B$; the
two-read kernel $P_{(A,B)\mid X}$ is a probability kernel. For an output $Y$, measure dependence
by the total variation distance (half the $\ell^1$ distance) between the joint law $P_{X,Y}$ and
the product $P_X P_Y$ of its marginals. For $Y=A$ this is $|1/2-a|$, for $Y=B$ it is $|1/2-b|$,
and for the ordered pair $Y=(A,B)$ it is $\max(|1/2-a|,|1/2-b|)$: the value of the read with the
larger $|1/2-d|$, which need not be the read with the smaller crossover $d$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.35, p. 181, asks for the fair-bit equality when the two
crossovers are the same. The maximum formula for different crossovers, including perfect
inversion and pure noise, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_view_variation_information (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    let K := fun (d : ℝ) (x y : Bool) => if x = y then 1 - d else d
    let W := fun (x : Bool) (u : Bool × Bool) => K a x u.1 * K b x u.2
    let I := fun {Y : Type} [Fintype Y] (T : Bool → Y → ℝ) =>
      (∑ x : Bool, ∑ y, |T x y / 2 - (1 / 2) * ((T false y + T true y) / 2)|) / 2
    (∀ x, (∀ u, 0 ≤ W x u) ∧ (∑ u, W x u) = 1) ∧
      I (K a) = |1 / 2 - a| ∧ I (K b) = |1 / 2 - b| ∧ I W = max |1 / 2 - a| |1 / 2 - b| := by
  intro K W I
  have nn (d : ℝ) (hd : d ∈ Set.Icc 0 1) x y : 0 ≤ K d x y := by
    dsimp [K]; split <;> linarith [hd.1, hd.2]
  have norm d x : (∑ y, K d x y) = 1 := by cases x <;> simp [K]
  have red {Y : Type} [Fintype Y] (T : Bool → Y → ℝ) : I T = (∑ y, |T false y - T true y|) / 4 := by
    dsimp only [I]; rw [Fintype.sum_bool]; have row (v w : ℝ) :
        |v / 2 - (1 / 2) * ((v + w) / 2)| = |v - w| / 4 := by
          rw [show v / 2 - (1 / 2) * ((v + w) / 2) = (v - w) / 4 by ring, abs_div]; norm_num
    simp_rw [row, add_comm (T false _) (T true _), row,
      abs_sub_comm (T true _) (T false _), ← sum_div]
    ring
  have one d : I (K d) = |1 / 2 - d| := by
    rw [red, Fintype.sum_bool]
    simp only [K, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
    rw [show d - (1 - d) = -(2 * (1 / 2 - d)) by ring,
      show 1 - d - d = 2 * (1 / 2 - d) by ring, abs_neg, abs_mul]
    norm_num
    ring
  have two : I W = (|1 - a - b| + |a - b|) / 2 := by
    rw [red, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, W, K, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
    rw [show (1 - a) * (1 - b)-a * b = 1 - a - b by ring,
      show a * b - (1 - a) * (1 - b) = -(1 - a - b) by ring,
      show (1 - a) * b - a * (1 - b) = -(a - b) by ring,
      show a * (1 - b)-(1 - a) * b = a - b by ring, abs_neg, abs_neg]
    ring
  refine ⟨fun x => ⟨fun u => mul_nonneg (nn a ha _ _) (nn b hb _ _), ?_⟩, one a, one b, ?_⟩
  · dsimp [W]; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, norm, mul_one, norm]
  · rw [two]; simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith

end InformationTheory
