/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring

/-!
# Zudilin’s cancellation floor minimum

For fixed $x$, the integer floor sum takes finitely many values as $y$ ranges over $[0,1)$.
Its minimum is attained even though the interval excludes its right endpoint.
-/

@[expose] public section

namespace Zudilin

open Set

/-- The parameters of the cancellation floor sum are an odd integer $q \ge 7$ and positive
integers $\eta_0,\ldots,\eta_q$ with $\eta_1 \le \cdots \le \eta_q < \eta_0/2$.

Source: W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de
Théorie des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2,
§8, definitions of the floor sum and its minimum between
Lemma 20 and Proposition 5 (not read; unverified). -/
structure Parameters where
  /-- Last index of the parameter sequence. -/
  q : ℕ
  /-- The integer parameters, of which only indices $0$ through $q$ are used. -/
  η : ℕ → ℤ
  /-- The sequence extends through at least index seven. -/
  hq : 7 ≤ q
  /-- The last index is odd. -/
  odd : Odd q
  /-- All the parameters in use are positive. -/
  positive : ∀ j ≤ q, 0 < η j
  /-- The parameters from index one through $q$ are nondecreasing. -/
  mono : MonotoneOn η (Icc 1 q)
  /-- The final parameter is strictly less than half the zeroth one. -/
  lt_half : 2 * η q < η 0

/-- Zudilin’s integer floor sum $\phi_0(x,y)$ for real $x,y$. With $a_j=\eta_j x$, subtract
$\lfloor y-a_j\rfloor+\lfloor a_0-a_j-y\rfloor$ at each index from $1$ to $q$. The terms
to which these subtractions apply are $\lfloor y\rfloor+\lfloor a_0-y\rfloor-2\lfloor a_j\rfloor$
for $1\le j\le 3$ and $\lfloor a_0-2a_j\rfloor$ for $4\le j\le q$.

Source: W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de
Théorie des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2,
§8, definitions of the floor sum and its minimum between
Lemma 20 and Proposition 5 (not read; unverified). -/
noncomputable def floorSum (p : Parameters) (x y : ℝ) : ℤ :=
  (∑ j ∈ Finset.Icc 1 3,
    (⌊y⌋ + ⌊(p.η 0 : ℝ) * x - y⌋ - ⌊y - p.η j * x⌋ -
      ⌊((p.η 0 : ℝ) - p.η j) * x - y⌋ - 2 * ⌊p.η j * x⌋)) +
  ∑ j ∈ Finset.Icc 4 p.q,
    (⌊((p.η 0 : ℝ) - 2 * p.η j) * x⌋ - ⌊y - p.η j * x⌋ -
      ⌊((p.η 0 : ℝ) - p.η j) * x - y⌋)

/-- The floor sum is a sum of carries $c(s,t)=\lfloor\{s\}+\{t\}\rfloor$, with braces
denoting fractional parts. Write $a_j=\eta_j x$, $b_j=y-a_j$ and $d_j=a_0-a_j-y$.
The first three terms are $c(b_j,a_j)+c(d_j,a_j)$ and the remaining terms are $c(b_j,d_j)$. -/
theorem floorSum_eq_sum_fract (p : Parameters) (x y : ℝ) :
    let a (j : ℕ) := (p.η j : ℝ) * x
    let b (j : ℕ) := y - a j
    let d (j : ℕ) := ((p.η 0 : ℝ) - p.η j) * x - y
    let c (s t : ℝ) := ⌊Int.fract s + Int.fract t⌋
    floorSum p x y =
      (∑ j ∈ Finset.Icc 1 3, (c (b j) (a j) + c (d j) (a j))) +
      ∑ j ∈ Finset.Icc 4 p.q, c (b j) (d j) := by
  intro a b d c
  unfold floorSum
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h := Int.floor_add_eq (b j) (a j)
    have k := Int.floor_add_eq (d j) (a j)
    rw [show b j + a j = y from sub_add_cancel _ _] at h
    rw [show d j + a j = (p.η 0 : ℝ) * x - y by dsimp [a, d]; ring] at k
    dsimp [a, b, c, d] at h k ⊢
    omega
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h := Int.floor_add_eq (b j) (d j)
    rw [show b j + d j = ((p.η 0 : ℝ) - 2 * p.η j) * x by dsimp [a, b, d]; ring] at h
    dsimp [a, b, c, d] at h ⊢
    omega

/-- For all real $x,y$, the cancellation floor sum lies between $0$ and $q+3$ inclusive. -/
theorem floorSum_mem_Icc (p : Parameters) (x y : ℝ) :
    floorSum p x y ∈ Icc 0 ((p.q : ℤ) + 3) := by
  have hc (s t : ℝ) : 0 ≤ ⌊Int.fract s + Int.fract t⌋ ∧ ⌊Int.fract s + Int.fract t⌋ ≤ 1 := by
    have h := Int.floor_add_eq_or s t
    rw [Int.floor_add_eq] at h
    omega
  rw [floorSum_eq_sum_fract]
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (hc _ _).1 (hc _ _).1)
      (Finset.sum_nonneg fun _ _ => (hc _ _).1)
  · refine (add_le_add (Finset.sum_le_card_nsmul _ _ (1 + 1 : ℤ) fun _ _ =>
        add_le_add (hc _ _).2 (hc _ _).2)
      (Finset.sum_le_card_nsmul _ _ (1 : ℤ) fun _ _ => (hc _ _).2)).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
    have := p.hq
    omega

/-- At each real $x$ the floor sum has finite image as $y$ varies over $[0,1)$. -/
theorem finite_image_floorSum (p : Parameters) (x : ℝ) :
    (floorSum p x '' Ico 0 1).Finite := by
  refine (finite_Icc 0 ((p.q : ℤ) + 3)).subset ?_
  rintro _ ⟨y, _, rfl⟩
  exact floorSum_mem_Icc p x y

/-- The cancellation floor minimum $\phi(x)=\min_{0\le y<1}\phi_0(x,y)$ at a real $x$,
where $\phi_0$ is Zudilin’s integer floor sum for the parameters $q,\eta_0,\ldots,\eta_q$.

Source: W. Zudilin, "Arithmetic of linear forms involving odd zeta values", Journal de
Théorie des Nombres de Bordeaux 16 (2004), 251–291, doi:10.5802/jtnb.447, arXiv:math/0206176v2,
§8, definitions of the floor sum and its minimum between
Lemma 20 and Proposition 5 (not read; unverified). -/
noncomputable def floorMinimum (p : Parameters) (x : ℝ) : ℤ :=
  sInf (floorSum p x '' Ico 0 1)

/-- The integer infimum defining $\phi(x)$ equals the minimum of the finite set of values of
$\phi_0(x,y)$ for $0\le y<1$. -/
theorem floorMinimum_eq_min' (p : Parameters) (x : ℝ) :
    let h := finite_image_floorSum p x
    floorMinimum p x = h.toFinset.min'
      (h.toFinset_nonempty.mpr ((nonempty_Ico.mpr zero_lt_one).image _)) := by
  intro h
  have hn := h.toFinset_nonempty.mpr ((nonempty_Ico.mpr zero_lt_one).image _)
  simpa only [floorMinimum, h.coe_toFinset] using (h.toFinset.isLeast_min' hn).csInf_eq

/-- For each real $x$, some $y\in[0,1)$ attains $\phi(x)$, and every $z\in[0,1)$ satisfies
$\phi(x)\le\phi_0(x,z)$. -/
theorem isLeast_floorMinimum (p : Parameters) (x : ℝ) :
    IsLeast (floorSum p x '' Ico 0 1) (floorMinimum p x) := by
  rw [floorMinimum_eq_min']
  have h := finite_image_floorSum p x
  have hn := h.toFinset_nonempty.mpr ((nonempty_Ico.mpr zero_lt_one).image _)
  simpa only [h.coe_toFinset] using h.toFinset.isLeast_min' hn

end Zudilin
