/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Calibration of an interval-flip channel from repeated exposure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and corruption models, pp. 132–134. Vadhan measures the fraction of
coordinates where words disagree. The independent burst experiment and finite reconstruction from
sign means are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DoubleExposureBurstMarginals
open Finset

/-- **Accumulated interval mass at a pair of burst boundaries.** Number the sites
from one to $n$. A burst with indices $(l,r)$ starts at $l+1$ and ends at $n-r$. The
first $i$ left indices and the first $j$ reversed right indices form a rectangle. At
$i+j\le n+1$ its mass is the chance that the burst covers both sites $i$ and $n+1-j$.
The remaining probability may be assigned to an empty burst.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and corruption models, pp. 132–134. Vadhan discusses corruption of finite
words. This endpoint-mass convention for one interval flip is defined here. -/
def box (w : ℕ → ℕ → ℝ) (i j : ℕ) := ∑ l ∈ range i,∑ r ∈ range j,w l r

/-- **One-site means at two exposure counts and one-exposure pair products recover the channel.**
The unknown word is coded by signs. If every site's coverage under the reference burst
law differs from one half, matching the indicated means forces all source signs and all
nonempty interval weights to agree. For each site one burst multiplies the expected
sign by one minus twice its coverage probability. Exposures are independent draws
from the same law. The corresponding two-exposure mean squares only that multiplier.
For ordered site pairs the one-exposure sign product
also uses their joint coverage. Only valid endpoint indices are identified; the algebra
works even for signed tables, without using probabilistic positivity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and corruption models, pp. 132–134. Vadhan measures the fraction of
coordinates where words disagree. This burst law reconstruction from a doubly exposed word and a
singly exposed word is proved here. -/
theorem identify (n : ℕ) (x y : ℕ → ℝ) (w v : ℕ → ℕ → ℝ)
    (sx : ∀ i, 0 < i → i ≤ n → x i = 1 ∨ x i = -1) :
    let rate := fun W i ↦ 1-2*box W i (n+1-i)
    let pair := fun (X : ℕ → ℝ) W i j ↦ X i*X j*(rate W i+rate W j-1+4*box W i (n+1-j))
    (∀ i, 0 < i → i ≤ n → rate w i ≠ 0) →
    (∀ i, 0 < i → i ≤ n → x i*rate w i=y i*rate v i ∧ x i*(rate w i)^2=y i*(rate v i)^2) →
    (∀ i j, 0 < i → i ≤ j → j ≤ n → pair x w i j=pair y v i j) →
    (∀ i, 0 < i → i ≤ n → x i=y i) ∧ ∀ l r, l + r < n → w l r=v l r := by
  intro rate pair nz one two
  have site i (pi : 0 < i) (hi : i ≤ n) : x i=y i ∧ rate w i=rate v i := by
    obtain ⟨p,q⟩ := one i pi hi
    have xx : x i≠0 := by rcases sx i pi hi with h|h <;> rw [h] <;> norm_num
    have rr : rate w i=rate v i := by
      apply mul_left_cancel₀ (mul_ne_zero xx (nz i pi hi)); linear_combination q-rate v i*p
    exact ⟨mul_right_cancel₀ (nz i pi hi) (by simpa [← rr] using p),rr⟩
  have area i j (h : i+j ≤ n+1) : box w i j=box v i j := by
    rcases i with _|i; · simp [box]
    rcases j with _|j; · simp [box]
    let k := n+1-(j+1); have ki : i+1 ≤ k := by dsimp [k]; omega
    have kn : k ≤ n := by dsimp [k]; omega
    have h₁ := site (i+1) (by omega) (by omega); have h₂ := site k (by omega) kn
    have eq := two (i+1) k (by omega) ki kn; dsimp only [pair] at eq
    rw [← h₁.1,← h₂.1,← h₁.2,← h₂.2,show n+1-k=j+1 by dsimp [k]; omega] at eq
    have xz (a : ℕ) (p : 0 < a) (hn : a ≤ n) : x a≠0 := by
      rcases sx a p hn with e|e <;> rw [e] <;> norm_num
    apply mul_left_cancel₀ (mul_ne_zero (xz (i+1) (by omega) (by omega)) (xz k (by omega) kn))
    linear_combination eq/4
  refine ⟨fun i p h ↦ (site i p h).1,?_⟩; intro l r lt
  have row (j : ℕ) (le : l+j<n+1) : (∑ k ∈ range j,w l k)=∑ k ∈ range j,v l k := by
    have a := area (l+1) j (by omega); have b := area l j (by omega)
    dsimp only [box] at a b; rw [sum_range_succ,sum_range_succ] at a; linarith only [a,b]
  have p := row (r+1) (by omega); have q := row r (by omega)
  rw [sum_range_succ,sum_range_succ] at p; linarith only [p,q]

end MathlibExt.InformationTheory.DoubleExposureBurstMarginals
