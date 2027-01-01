/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic

namespace InformationTheory
namespace PairCycle

/-- **Requested rate on a crossing pair.** For $n, i \in \mathbb{N}$ and $d \in \mathbb{R}$,
this is $1/2 + d$ when $i + 1 = n$ and $1/2$ otherwise. -/
@[expose] public noncomputable def goal (n i : ℕ) (d : ℝ) : ℝ := if i+1=n then 1/2+d else 1/2

/-- **Admissible response probabilities.** For $n \in \mathbb{N}$ and
$x, y : \mathbb{N} \to \mathbb{R}$, this holds when $x_n = x_0$ and $0 \le x_i \le 1$ and
$0 \le y_i \le 1$ for every $i < n$. -/
@[expose] public def fits (n : ℕ) (x y : ℕ → ℝ) : Prop := x n=x 0 ∧
  ∀ i < n, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1

/-- **Error on a row.** For $n, i \in \mathbb{N}$, $d \in \mathbb{R}$,
$x, y : \mathbb{N} \to \mathbb{R}$ and a Boolean $b$: the absolute gap between the success rate
of row $(i, b)$, which picks each of its two outputs with probability $1/2$, and its requested
rate. For $b$ true this is
$|(y_i + x_{i+1})/2 - \mathrm{goal}(n, i, d)|$, and for $b$ false $|(x_i + y_i)/2 - 1/2|$. -/
@[expose] public noncomputable def err (n : ℕ) (d : ℝ) (x y : ℕ → ℝ) (i : ℕ) (b : Bool) : ℝ :=
  if b then |(y i+x (i+1))/2-goal n i d| else |(x i+y i)/2-1/2|

private theorem exactExcept {n k : ℕ} (hk : k < n) (skip : Bool) {d : ℝ}
    (hd : 0 ≤ d) (hs : d ≤ 1 / 4) : ∃ x y, fits n x y ∧
      ∀ i < n, ∀ b, (i,b) ≠ (k,skip) → err n d x y i b = 0 := by
  by_cases last : k+1=n ∧ skip=true
  · refine ⟨fun _ => 1/2, fun _ => 1/2, ⟨rfl, fun i _ => by norm_num⟩, ?_⟩
    intro i hi b hne
    cases b
    · norm_num [err]
    · have hn : i+1 ≠ n := by rintro h; exact hne (Prod.ext (by omega) last.2.symm)
      norm_num [err, goal, hn]
  let x := fun i : ℕ => if i=n ∨ i ≤ k then (1:ℝ)/2+2*d else 1/2
  let y := fun i : ℕ => if i < k ∨ (i=k ∧ skip=true) then (1:ℝ)/2-2*d else 1/2
  refine ⟨x,y,⟨by simp [x], ?_⟩, ?_⟩
  · intro i _
    dsimp [x,y]
    split_ifs <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  intro i hi b hn
  cases b <;> cases skip
  · simp only [Bool.false_eq_true, and_false, not_false_eq_true, ne_eq, Prod.mk.injEq, and_true,
      err, ↓reduceIte, one_div, or_false, abs_eq_zero, x, y] at last hn ⊢
    split_ifs <;> (first | omega | ring)
  · simp only [and_true, ne_eq, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true,
      err, ↓reduceIte, one_div, abs_eq_zero, x, y] at last hn ⊢
    split_ifs <;> (first | omega | ring)
  · simp only [Bool.false_eq_true, and_false, not_false_eq_true, ne_eq, Prod.mk.injEq,
      Bool.true_eq_false, err, ↓reduceIte, or_false, one_div, Order.add_one_le_iff, goal,
      abs_eq_zero, y, x] at last hn ⊢
    split_ifs <;> (first | omega | ring)
  · simp only [and_true, ne_eq, Prod.mk.injEq, err, ↓reduceIte, one_div, Order.add_one_le_iff,
      goal, abs_eq_zero, y, x] at last hn ⊢
    split_ifs <;> (first | omega | ring)


private theorem bound {n : ℕ} (hn : 0 < n) {d r : ℝ} {x y : ℕ → ℝ}
    (h : fits n x y) (he : ∀ i < n, ∀ b, err n d x y i b ≤ r) : d ≤ 2*(n:ℝ)*r := by
  have step (i : ℕ) (hi : i < n) : 2*(goal n i d-1/2) ≤ x (i+1)-x i+4*r := by
    have a := (abs_le.mp (show |(y i+x (i+1))/2-goal n i d| ≤ r from he i hi true)).1
    have b := (abs_le.mp (show |(x i+y i)/2-1/2| ≤ r from he i hi false)).2
    linarith
  have chain (i : ℕ) (hi : i < n) : x 0-x i ≤ 4*(i:ℝ)*r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have q := step i (by omega); simp [goal, show i+1 ≠ n by omega] at q
      push_cast; linarith [ih (by omega)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have q := step m (by omega); have hclose := h.1
  simp [goal,hclose] at q
  push_cast; linarith [chain m (by omega)]

private theorem attain {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) (hs : d ≤ 1 / 4) :
    ∃ x y, fits n x y ∧ ∀ i < n, ∀ b, err n d x y i b ≤ d/(2*n) := by
  let r := d/(2*n)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have id : 2*(n:ℝ)*r=d := by dsimp [r]; field_simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 2*r ≤ d := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hr]
  let x := fun i : ℕ => if i=n then 1/2+d else 1/2+d-4*(i:ℝ)*r
  let y := fun i : ℕ => 1/2-d+2*r+4*(i:ℝ)*r
  refine ⟨x,y,⟨by simp [x, (Nat.ne_of_gt hn).symm], ?_⟩, ?_⟩
  · intro i hi
    have le : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have ir : 0 ≤ (i:ℝ)*r := by positivity
    have ir' := mul_nonneg (sub_nonneg.mpr le) hr
    dsimp [x,y]
    simp only [ite_eq_right (Nat.ne_of_lt hi)]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  intro i hi b
  dsimp [err, x, y, goal]; cases b <;> simp only [↓reduceIte, ite_eq_right (Nat.ne_of_lt hi)]
  · apply abs_le.mpr; constructor <;> dsimp [r] at * <;> linarith
  · by_cases hh : i+1=n
    · simp only [ite_eq_left hh]; have hi' : (i:ℝ)+1=n := by exact_mod_cast hh
      apply abs_le.mpr; change -r ≤ _ ∧ _ ≤ r; constructor <;> nlinarith [congrArg (· * r) hi']
    · simp only [ite_eq_right hh, Nat.cast_add, Nat.cast_one]; apply abs_le.mpr
      change -r ≤ _ ∧ _ ≤ r; constructor <;> linarith

end PairCycle

open PairCycle in
/-- **Every row but one can be simulated exactly, yet the full cycle has a positive error.**
There are $2n$ equally weighted output pairs around a cycle, with $n$ at least two. The target
binary success rate is one half on all rows except the closing row, where it is higher by $d$
with $0 < d\le 1/4$. A postprocessor selects one binary response probability at each output.
After removal of any one row some postprocessor is exact on every remaining row. For the complete
experiment the least achievable uniform absolute error in the success rates is $d/(2n)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §2.5, p. 35, for applying one channel to distinct input laws. Proved here:
the row-deletion property and the sharp uniform error on the cycle of overlapping pairs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. -/
public theorem paired_output_cycle_garbling {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    (hd : 0 < d) (hs : d ≤ 1 / 4) :
    (∀ k < n, ∀ skip : Bool, ∃ x y, fits n x y ∧
      ∀ i < n, ∀ b, (i, b) ≠ (k, skip) → err n d x y i b = 0) ∧
    IsLeast {r : ℝ | ∃ x y, fits n x y ∧ ∀ i < n, ∀ b, err n d x y i b ≤ r}
      (d / (2*n)) := by
  have hpos : 0 < n := by omega
  refine ⟨fun _ hk skip => exactExcept hk skip hd.le hs, attain hpos hd.le hs, ?_⟩
  rintro r ⟨x, y, hxy, he⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*n)).2
  linarith [bound hpos hxy he]

end InformationTheory
