/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace InformationTheory

open Finset

-- Weight of one bit: `p` for a one and `1 - p` for a zero.
private def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

-- Number of adjacent positions where a word of `j + 1` bits changes value.
private def changes {j : ℕ} (w : Fin (j + 1) → Bool) : ℝ :=
  ∑ i : Fin j, if w i.castSucc ≠ w i.succ then 1 else 0

-- Weighted second moment of `x` plus the changes of `j` further bits after a fixed bit `b`.
private def tail (p : ℝ) (j : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  ∑ w : Fin j → Bool,
    (∏ i, bitWeight p (w i)) * (x + changes (Fin.cons b w : Fin (j + 1) → Bool)) ^ 2

private theorem changes_cons {j : ℕ} (b : Bool) (w : Fin (j + 1) → Bool) :
    changes (Fin.cons b w : Fin (j + 2) → Bool) = (if b ≠ w 0 then 1 else 0) + changes w := by
  unfold changes
  rw [Fin.sum_univ_succ]
  congr 1

private theorem prod_cons {j : ℕ} (p : ℝ) (c : Bool) (w : Fin j → Bool) :
    ∏ i, bitWeight p ((Fin.cons c w : Fin (j + 1) → Bool) i) =
      bitWeight p c * ∏ i, bitWeight p (w i) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem sum_cons {j : ℕ} (f : (Fin (j + 1) → Bool) → ℝ) :
    ∑ w, f w = ∑ c : Bool, ∑ w : Fin j → Bool, f (Fin.cons c w) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem tail_zero (p : ℝ) (b : Bool) (x : ℝ) : tail p 0 b x = x ^ 2 := by
  simp [tail, changes]

private theorem tail_succ (p : ℝ) (j : ℕ) (b : Bool) (x : ℝ) :
    tail p (j + 1) b x =
      ∑ c : Bool, bitWeight p c * tail p j c (x + if b ≠ c then 1 else 0) := by
  unfold tail
  rw [sum_cons]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [prod_cons, changes_cons, Fin.cons_zero]
  ring

/-- **Mean and variance of the transition count in a biased binary word.**
Take words $w$ of $n+1$ bits, with $n=k+2$ adjacent pairs, and let $T(w)$ count the positions
$i<n$ with $w_i\ne w_{i+1}$. Give $w$ the product weight $P(w)$ of $p$ for each one and $1-p$
for each zero, for a real $p$, and write $m=2p(1-p)$. Then the weights sum to $1$,
$\sum_w P(w)\,T(w)=nm$, and $\sum_w P(w)\,(T(w)-nm)^2=(2n-1)m-(3n-2)m^2$.
Read probabilistically, for $0\le p\le1$ the weights are the law of a word of independent
Bernoulli($p$) bits, and the two sums are the mean and the variance of its transition count;
the theorem proves the identities for every real $p$, not this model.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.6, p. 266, studies iid Bernoulli runs in a lossless compressor.
The finite variance for unsplit runs is derived here, not the expected length of its capped format.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_transition_count_variance (p : ℝ) (k : ℕ) :
    let T := fun w : Fin (k + 3) → Bool =>
      ((univ.filter fun i : Fin (k + 2) => w i.castSucc ≠ w i.succ).card : ℝ)
    let P := fun w : Fin (k + 3) → Bool => ∏ i, if w i then p else 1 - p
    let m := 2 * p * (1 - p)
    let n := (k : ℝ) + 2
    (∑ w, P w) = 1 ∧ (∑ w, P w * T w) = n * m ∧
      (∑ w, P w * (T w - n * m) ^ 2) = (2 * n - 1) * m - (3 * n - 2) * m ^ 2 := by
  intro T P m n
  let moment := fun (j : ℕ) (u x : ℝ) => x^2 + 2*x*(u+((j:ℝ)+1)*m) +
    u+2*((j:ℝ)+1)*m+2*(j:ℝ)*u*m+(j:ℝ)*((j:ℝ)-1)*m^2
  have cond (j : ℕ) (x : ℝ) :
      tail p (j + 2) false x = moment j p x ∧ tail p (j + 2) true x = moment j (1 - p) x := by
    induction j generalizing x with
    | zero =>
      simp only [tail_succ, tail_zero, Fintype.sum_bool, bitWeight]
      norm_num [moment, m]
      constructor <;> ring
    | succ j ih =>
      change tail p (j + 2 + 1) false x = _ ∧ tail p (j + 2 + 1) true x = _
      rw [tail_succ p (j + 2) false x, tail_succ p (j + 2) true x]
      simp only [Fintype.sum_bool, bitWeight]
      norm_num
      rw [(ih x).1, (ih x).2, (ih (x + 1)).1, (ih (x + 1)).2]
      dsimp only [moment, m]
      push_cast
      constructor <;> ring
  have word (x : ℝ) : ∑ w, P w * (x + T w) ^ 2 = (1 - p) * tail p (k + 2) false x +
      p * tail p (k + 2) true x := by
    have hT (w : Fin (k + 3) → Bool) : T w = changes w := by
      simp only [T, changes, card_filter]
      push_cast
      rfl
    simp only [hT]
    rw [sum_cons, Fintype.sum_bool]
    have hP (c : Bool) (w : Fin (k + 2) → Bool) :
        P (Fin.cons c w) = bitWeight p c * ∏ i, bitWeight p (w i) := by
      rw [← prod_cons]
      rfl
    simp only [hP, tail, mul_sum, bitWeight]
    norm_num
    rw [add_comm]
    congr 1 <;> apply sum_congr rfl <;> intro w _ <;> ring
  have formula (x : ℝ) :
      ∑ w, P w * (x + T w) ^ 2 = (x + n * m) ^ 2 + (2 * n - 1) * m - (3 * n - 2) * m ^ 2 := by
    rw [word, (cond k x).1, (cond k x).2]
    dsimp only [moment, n, m]
    ring
  have expand (x : ℝ) : ∑ w, P w * (x + T w) ^ 2 =
      x ^ 2 * (∑ w, P w) + 2 * x * (∑ w, P w * T w) + ∑ w, P w * T w ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    ring
  have h0 := formula 0
  have h1 := formula 1
  have h2 := formula (-1)
  rw [expand] at h0 h1 h2
  have total : (∑ w, P w) = 1 := by linear_combination (h1 + h2 - 2 * h0) / 2
  have mean : (∑ w, P w * T w) = n * m := by linear_combination (h1 - h2) / 4
  refine ⟨total, mean, ?_⟩
  have centre : (∑ w, P w * (T w - n * m) ^ 2) = ∑ w, P w * (-(n * m) + T w) ^ 2 :=
    sum_congr rfl fun w _ => by ring
  rw [centre, formula]
  ring

end InformationTheory
