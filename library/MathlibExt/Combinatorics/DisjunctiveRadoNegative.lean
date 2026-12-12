/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.DisjunctiveRado
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjunctive Rado numbers for very negative right-hand sides

For natural numbers $a \ge 3$ and $m \ge 3$ of the same parity, $a' = a + m - 3$, and an integer
$c$ with $m = 3$ and $c \le -a(a-3)/2$, or $m \ge 4$ and $c < -(a'+3)(a-2)$, the two-colour Rado
number of $x_1 + \dots + x_{m-2} + a x_{m-1} - x_m = c$ is $(a'+3)(a'-c) + 1$
(`isLeast_disjRadoSet_single`, stated with main's `disjRadoSet`).

## Implementation notes

Write $d = a' - c$. The lower bound colours $[1, (a+m)d]$ by giving $[d+1, (a+m-1)d]$ one colour
and the rest the other; this needs only $a \ge 2$, $m \ge 3$ and $c \le 0$. For the upper bound,
shifting every variable down by one turns the equation into $u_1 + \dots + u_{m-2} + a v + d = w$
on $[0, (a+m)d]$. A colouring with no monochromatic solution there has forced colours at $0$,
$d$, $2d$, $(a+m-2)d$, $(a+m-1)d$ and $(a+m)d$, as in Dwivedi and Tripathi's Table 2, for every
$m \ge 3$. Then:

* for $m = 3$, the argument of Dwivedi and Tripathi (2020), Theorem 3: a downward induction along
  the multiples of $d$ shows that $2, \dots, a - 1$ have the colour of $0$, which needs
  $a(a-1) \le 2d$; the residue step $t \mapsto t + a$ then reaches $d$ when $1$ also has that
  colour, and an upward induction contradicts the table when it does not;
* for $4 \le m \le a$, the argument of Dwivedi and Tripathi (2022), Theorem 6, with an upward
  induction for $2, \dots, a - 1$ that needs $a'(a-1) < d$, the same residue step, and their final
  solution with two even multiples of $d$;
* for $m \ge a + 2$, which neither paper covers, the forced colours already give a monochromatic
  solution: $(a+m-2)/2$ of the variables $u_i$ at $2d$, the others and $v$ at $0$, and
  $w = (a+m-1)d$.

The solutions used put the variables $u_i$ in at most three groups of equal values. Helpers are
private and undocumented.

Dwivedi and Tripathi (2025) attribute the case $4 \le m \le a$ to "[5, Theorem 5]"; in the
published version of [5], INTEGERS 22 (2022) A90, the exact value is Theorem 6 and Theorem 5 is
its lower bound.

## References

* S. Dwivedi and A. Tripathi, "On the Two-Color Disjunctive Rado Number for the Equations
  $\sum_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j$, $j = 1, 2$", INTEGERS 25 (2025), Article A108,
  p. 3, Theorem 3.
* S. Dwivedi and A. Tripathi, "On the Two-Color Rado Number for $x_1 + a x_2 - x_3 = c$",
  INTEGERS 20 (2020), Article A36, p. 5, Theorems 2 and 3.
* S. Dwivedi and A. Tripathi, "On the Two-Color Rado Number for
  $\sum_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c$", INTEGERS 22 (2022), Article A90, p. 3 (the
  standing assumption $4 \le m \le a$) and pp. 8–11, Theorems 5 and 6.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.DisjunctiveRadoWanted

open Finset

-- `χ` has no monochromatic solution of `∑ u i + a v + d = w` with all values in `[0, M]`: the
-- equation translated by one, as in Dwivedi and Tripathi. Public for the two-equation module.
def RadoNoMono (n a d M : ℕ) (χ : ℕ → Bool) : Prop :=
  ∀ (u : Fin n → ℕ) (v w : ℕ), (∀ i, u i ≤ M) → v ≤ M → w ≤ M →
    w = ∑ i, u i + a * v + d → (∀ i, χ (u i) = χ w) → χ v = χ w → False

-- The sum of `s₁` copies of `p₁`, `s₂` copies of `p₂` and `r` copies of `q`.
private theorem sum_three (s₁ s₂ r p₁ p₂ q : ℕ) :
    ∑ i : Fin (s₁ + s₂ + r), (if i.val < s₁ then p₁ else if i.val < s₁ + s₂ then p₂ else q) =
      s₁ * p₁ + s₂ * p₂ + r * q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < s₁ then p₁ else if i < s₁ + s₂ then p₂ else q),
    sum_range_add, sum_range_add]
  have h₁ : ∀ i ∈ range s₁, (if i < s₁ then p₁ else if i < s₁ + s₂ then p₂ else q) = p₁ :=
    fun i hi => by simp [mem_range.1 hi]
  have h₂ : ∀ i ∈ range s₂,
      (if s₁ + i < s₁ then p₁ else if s₁ + i < s₁ + s₂ then p₂ else q) = p₂ :=
    fun i hi => by have := mem_range.1 hi; split_ifs <;> omega
  have h₃ : ∀ i ∈ range r,
      (if s₁ + s₂ + i < s₁ then p₁ else if s₁ + s₂ + i < s₁ + s₂ then p₂ else q) = q :=
    fun i _ => by split_ifs <;> omega
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_congr rfl h₃]
  simp

-- A template solution: `s₁` ordinary variables at `p₁`, `s₂` at `p₂`, `r` at `q`, and `v`, `w`.
-- If all its values have one colour `e`, the colouring has a monochromatic solution.
theorem RadoNoMono.false_of_template {n a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono n a d M χ)
    {s₁ s₂ r p₁ p₂ q v w : ℕ} (hn : s₁ + s₂ + r = n)
    (hw : w = s₁ * p₁ + s₂ * p₂ + r * q + a * v + d)
    (b₁ : p₁ ≤ M) (b₂ : p₂ ≤ M) (bq : q ≤ M) (bv : v ≤ M) (bw : w ≤ M) {e : Bool}
    (c₁ : χ p₁ = e) (c₂ : χ p₂ = e) (cq : χ q = e) (cv : χ v = e) (cw : χ w = e) : False := by
  subst hn
  refine hV (fun i => if i.val < s₁ then p₁ else if i.val < s₁ + s₂ then p₂ else q) v w
    (fun i => by split_ifs <;> assumption) bv bw ?_ ?_ (cv.trans cw.symm)
  · rw [sum_three, hw]
  · intro i
    rw [cw]
    split_ifs <;> assumption

-- Two-valuedness: a colour that is not `e` is `!e`.
private theorem force {x e : Bool} (h : x = e → False) : x = !e := by
  cases x <;> cases e <;> simp_all

-- A colouring of `[1, M + 1]` with no monochromatic solution of the equation translates to a
-- colouring of `[0, M]` with no monochromatic solution of the translated equation.
theorem RadoNoMono.of_not_solution {m a d M : ℕ} {c : ℤ} (hm : 2 ≤ m)
    (hc : c = (a : ℤ) + m - 3 - d) {col : ℕ → Bool}
    (hcol : ∀ (x : Fin (m - 2) → ℕ) (y z : ℕ), (∀ i, x i ∈ Icc 1 (M + 1)) →
      y ∈ Icc 1 (M + 1) → z ∈ Icc 1 (M + 1) → (∀ i, col (x i) = col y) → col z = col y →
      ∑ i, (x i : ℤ) + a * y - z = c → False) :
    RadoNoMono (m - 2) a d M (fun t => col (t + 1)) := by
  intro u v w hu hv hw hweq hcu hcv
  refine hcol (fun i => u i + 1) (v + 1) (w + 1)
    (fun i => mem_Icc.2 ⟨Nat.le_add_left 1 (u i), Nat.add_le_add_right (hu i) 1⟩)
    (mem_Icc.2 ⟨by omega, by omega⟩) (mem_Icc.2 ⟨by omega, by omega⟩)
    (fun i => (hcu i).trans hcv.symm) hcv.symm ?_
  have hsum : ∑ i : Fin (m - 2), ((u i + 1 : ℕ) : ℤ) = ∑ i, (u i : ℤ) + ((m : ℤ) - 2) := by
    push_cast
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub hm]
    norm_num
  have hw' : (w : ℤ) = ∑ i, (u i : ℤ) + a * v + d := by exact_mod_cast hweq
  rw [hsum, hc]
  push_cast
  linarith

-- If no colouring of `[0, M]` avoids monochromatic translated solutions, every colouring of
-- `[1, M + 1]` has a monochromatic solution of the original equation.
private theorem radoGood_of_noMono {m a d M : ℕ} {c : ℤ} (hm : 2 ≤ m)
    (hc : c = (a : ℤ) + m - 3 - d) (h : ∀ χ : ℕ → Bool, ¬ RadoNoMono (m - 2) a d M χ) :
    radoGood m a {c} (M + 1) := by
  intro col
  by_contra hcon
  exact h _ (RadoNoMono.of_not_solution hm hc fun x y z hx hy hz hxc hzc he =>
    hcon ⟨c, mem_singleton_self c, x, y, z, hx, hy, hz, hxc, hzc, he⟩)

-- Sum bounds for `x : Fin n → ℕ`, as integers.
private theorem sum_ge_of_ge {n : ℕ} (x : Fin n → ℕ) (lo : ℤ) (h : ∀ i, lo ≤ (x i : ℤ)) :
    (n : ℤ) * lo ≤ ∑ i, (x i : ℤ) := by
  have := card_nsmul_le_sum univ (fun i => (x i : ℤ)) lo (fun i _ => h i)
  simpa [nsmul_eq_mul] using this

private theorem sum_le_of_le {n : ℕ} (x : Fin n → ℕ) (hi : ℤ) (h : ∀ i, (x i : ℤ) ≤ hi) :
    ∑ i, (x i : ℤ) ≤ (n : ℤ) * hi := by
  have := sum_le_card_nsmul univ (fun i => (x i : ℤ)) hi (fun i _ => h i)
  simpa [nsmul_eq_mul] using this

theorem sum_ge_single {n : ℕ} (x : Fin n → ℕ) (h : ∀ i, 1 ≤ x i) (j : Fin n) :
    (x j : ℤ) + ((n : ℤ) - 1) ≤ ∑ i, (x i : ℤ) := by
  rw [← add_sum_erase univ (fun i => (x i : ℤ)) (mem_univ j)]
  have := card_nsmul_le_sum (univ.erase j) (fun i => (x i : ℤ)) 1
    (fun i _ => by exact_mod_cast h i)
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => (h0 ▸ j).elim0
  push_cast [hn] at this
  linarith

-- The lower bound: the colouring of `[1, (a + m) d]` that gives `[d + 1, (a + m - 1) d]` one colour
-- and the rest the other has no monochromatic solution.
private theorem not_radoGood_lower {m a d : ℕ} {c : ℤ} (hm : 3 ≤ m) (ha : 2 ≤ a) (hc0 : c ≤ 0)
    (hd : (d : ℤ) = a + m - 3 - c) : ¬ radoGood m a {c} ((a + m) * d) := by
  intro hgood
  obtain ⟨c', hc', x, y, z, hx, hy, hz, hxc, hzc, he⟩ :=
    hgood (fun t => decide (d < t ∧ t ≤ (a + m - 1) * d))
  rw [mem_singleton.1 hc'] at he
  simp only [mem_Icc] at hx hy hz
  have hd1 : (1 : ℤ) ≤ d := by
    have : (3 : ℤ) ≤ m := by exact_mod_cast hm
    have : (2 : ℤ) ≤ a := by exact_mod_cast ha
    linarith
  have hLz : (((a + m - 1) * d : ℕ) : ℤ) = ((a : ℤ) + m - 1) * d := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ a + m)]
    ring
  have hMz : (((a + m) * d : ℕ) : ℤ) = ((a : ℤ) + m) * d := by push_cast; ring
  have hm2 : (((m - 2 : ℕ)) : ℤ) = (m : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hz' : (z : ℤ) = ∑ i, (x i : ℤ) + a * y - c := by linarith
  have hya : (a : ℤ) * 1 ≤ a * y :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hy.1) (Int.natCast_nonneg _)
  have hsum1 : ((m : ℤ) - 2) * 1 ≤ ∑ i, (x i : ℤ) := by
    rw [← hm2]; exact sum_ge_of_ge x 1 fun i => by exact_mod_cast (hx i).1
  have hzd : (d : ℤ) + 1 ≤ z := by linarith
  have hLge : ((a : ℤ) + m - 1) * 1 ≤ ((a : ℤ) + m - 1) * d :=
    mul_le_mul_of_nonneg_left hd1 (by have : (3 : ℤ) ≤ m := (by exact_mod_cast hm); linarith)
  cases hcol : decide (d < y ∧ y ≤ (a + m - 1) * d) with
  | true =>
    have hyB := of_decide_eq_true hcol
    have hxB : ∀ i, d < x i := fun i => (of_decide_eq_true ((hxc i).trans hcol)).1
    have hzB := of_decide_eq_true (hzc.trans hcol)
    have hs : ((m : ℤ) - 2) * (d + 1) ≤ ∑ i, (x i : ℤ) := by
      rw [← hm2]; exact sum_ge_of_ge x (d + 1) fun i => by exact_mod_cast hxB i
    have hay : (a : ℤ) * (d + 1) ≤ a * y :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hyB.1) (Int.natCast_nonneg _)
    have : (z : ℤ) ≤ ((a : ℤ) + m - 1) * d := by rw [← hLz]; exact_mod_cast hzB.2
    nlinarith
  | false =>
    have hyA := of_decide_eq_false hcol
    have hxA : ∀ i, ¬ (d < x i ∧ x i ≤ (a + m - 1) * d) :=
      fun i => of_decide_eq_false ((hxc i).trans hcol)
    have hzA := of_decide_eq_false (hzc.trans hcol)
    have hzC : ((a : ℤ) + m - 1) * d < z := by
      rw [← hLz]
      have : d < z := by exact_mod_cast (show (d : ℤ) < z by linarith)
      exact_mod_cast (show (a + m - 1) * d < z by omega)
    have hzM : (z : ℤ) ≤ ((a : ℤ) + m) * d := by rw [← hMz]; exact_mod_cast hz.2
    by_cases hyC : (a + m - 1) * d < y
    · have hyC' : ((a : ℤ) + m - 1) * d + 1 ≤ y := by rw [← hLz]; exact_mod_cast hyC
      have : (2 : ℤ) * y ≤ a * y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Int.natCast_nonneg _)
      nlinarith
    · have hyd : y ≤ d := by omega
      by_cases hxC : ∃ j, (a + m - 1) * d < x j
      · obtain ⟨j, hj⟩ := hxC
        have hj' : ((a : ℤ) + m - 1) * d + 1 ≤ x j := by rw [← hLz]; exact_mod_cast hj
        have := sum_ge_single x (fun i => (hx i).1) j
        rw [hm2] at this
        nlinarith
      · simp only [not_exists, not_lt] at hxC
        have hxd : ∀ i, (x i : ℤ) ≤ d := fun i => by
          have := hxA i; have := hxC i; exact_mod_cast (show x i ≤ d by omega)
        have hs := sum_le_of_le x d hxd
        rw [hm2] at hs
        have hay : (a : ℤ) * y ≤ a * d :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hyd) (Int.natCast_nonneg _)
        nlinarith

/-! ### Forced colours

Throughout, `χ` colours `[0, M]` with `M = (a + k + 3) d` and has no monochromatic solution of the
translated equation with `k + 1` ordinary variables, and `b = χ 0`. -/


-- Shifting by `d`: `x, 0, …, 0, 0` and `w = x + d` force `χ (x + d) ≠ χ x` when `χ x = b`.
private theorem shift {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    {x : ℕ} (hx : χ x = χ 0) (hxd : x + d ≤ (a + k + 3) * d) :
    χ (x + d) = !χ 0 :=
  force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := x) (p₂ := 0) (q := 0)
      (v := 0)
    (by omega) (by ring) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hxd
    hx rfl rfl rfl h

-- The initial forced colours (Dwivedi and Tripathi's Table 2).
private theorem table {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ) :
    χ d = !χ 0 ∧ χ ((a + k + 2) * d) = χ 0 ∧ χ ((a + k + 1) * d) = !χ 0 ∧
      χ ((a + k + 3) * d) = !χ 0 ∧ χ (2 * d) = χ 0 := by
  have hM : ∀ j, j ≤ a + k + 3 → j * d ≤ (a + k + 3) * d := fun j hj => Nat.mul_le_mul_right d hj
  have hd' : d ≤ (a + k + 3) * d := by simpa using hM 1 (by omega)
  have T1 : χ d = !χ 0 := by simpa using shift hV (x := 0) rfl (by simpa using hd')
  have T2 : χ ((a + k + 2) * d) = χ 0 := by
    have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := d) (p₂ := d)
        (q := d)
      (v := d) (w := (a + k + 2) * d) (by omega) (by ring) hd' hd' hd' hd' (hM _ (by omega))
      (e := !χ 0) T1 T1 T1 T1 h
    simpa using this
  have T3 : χ ((a + k + 1) * d) = !χ 0 := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0)
      (r := k)
    (p₁ := (a + k + 1) * d) (p₂ := 0) (q := 0) (v := 0) (w := (a + k + 2) * d) (by omega)
    (by ring) (hM _ (by omega)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (hM _ (by omega))
    h rfl rfl rfl T2
  have T4 : χ ((a + k + 3) * d) = !χ 0 := by
    have := shift hV T2 (by rw [show (a + k + 2) * d + d = (a + k + 3) * d by ring])
    rwa [show (a + k + 2) * d + d = (a + k + 3) * d by ring] at this
  have T5 : χ (2 * d) = χ 0 := by
    have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := 2 * d)
        (p₂ := d) (q := d)
      (v := d) (w := (a + k + 3) * d) (by omega) (by ring) (hM _ (by omega)) hd' hd' hd' le_rfl
      (e := !χ 0) h T1 T1 T1 T4
    simpa using this
  exact ⟨T1, T2, T3, T4, T5⟩

-- The residue step: if `χ 1 = χ t = b` and `t + a ≤ d`, then `χ (t + a) = b`.
private theorem residue {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hd : 1 ≤ d) (h1 : χ 1 = χ 0) {t : ℕ} (ht : χ t = χ 0)
    (htd : t + a ≤ d) : χ (t + a) = χ 0 := by
  obtain ⟨T1, -, -, -, -⟩ := table hV
  have e3 : (a + k + 3) * d = (a + k + 2) * d + d := by ring
  have e2 : (a + k + 2) * d = (a + k + 1) * d + d := by ring
  have e1 : (a + k + 1) * d = a * d + k * d + d := by ring
  have hd' : d ≤ (a + k + 3) * d := by nlinarith
  have s1 : χ (1 + d) = !χ 0 := shift hV h1 (by nlinarith)
  have s2 : χ (t + d) = !χ 0 := shift hV ht (by nlinarith)
  have s3 : χ (t + a + (a + k + 2) * d) = χ 0 := by
    have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := t + d)
        (p₂ := d) (q := d)
      (v := 1 + d) (w := t + a + (a + k + 2) * d) (by omega) (by ring) (by nlinarith) hd' hd'
      (by nlinarith) (by nlinarith) (e := !χ 0) s2 T1 T1 s1 h
    simpa using this
  have s4 : χ (t + a + (a + k + 1) * d) = !χ 0 := force fun h => hV.false_of_template (s₁ := 1)
      (s₂ := 0)
    (r := k) (p₁ := t + a + (a + k + 1) * d) (p₂ := 0) (q := 0) (v := 0)
    (w := t + a + (a + k + 2) * d) (by omega) (by ring) (by nlinarith) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (by nlinarith) h rfl rfl rfl s3
  have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := t + a) (p₂ := d)
      (q := d)
    (v := d) (w := t + a + (a + k + 1) * d) (by omega) (by ring) (by nlinarith) hd' hd' hd'
    (by nlinarith) (e := !χ 0) h T1 T1 T1 s4
  simpa using this

-- The upward step with a helper value `s` of colour `!b` and `a s ≤ d`… in the form used when
-- `χ 1 = !b` (`s = 1`): from `χ (J d) = !b` with `J ≤ a` follows `χ ((J + 1) d) = b`.
private theorem upStep {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hd : 1 ≤ d) (had : a ≤ d) (h1 : χ 1 = !χ 0) {J : ℕ} (hJa : J ≤ a)
    (hJ : χ (J * d) = !χ 0) : χ ((J + 1) * d) = χ 0 := by
  obtain ⟨T1, -, -, -, -⟩ := table hV
  have hd' : d ≤ (a + k + 3) * d := by nlinarith
  have hb : a + (J + k + 2) * d ≤ (a + k + 3) * d := by
    have : (J + k + 2) * d + d ≤ (a + k + 3) * d := by nlinarith
    nlinarith
  have hb1 : 1 ≤ (a + k + 3) * d := by nlinarith
  have s1 : χ (a + (J + k + 1) * d) = χ 0 := by
    have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := J * d)
        (p₂ := d) (q := d)
      (v := 1) (w := a + (J + k + 1) * d) (by omega) (by ring) (by nlinarith) hd' hd' hb1
      (by nlinarith) (e := !χ 0) hJ T1 T1 h1 h
    simpa using this
  have s2 : χ (a + (J + k + 2) * d) = !χ 0 := by
    have := shift hV s1 (by nlinarith)
    rwa [show a + (J + k + 1) * d + d = a + (J + k + 2) * d by ring] at this
  have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := (J + 1) * d)
      (p₂ := d)
    (q := d) (v := 1) (w := a + (J + k + 2) * d) (by omega) (by ring) (by nlinarith) hd' hd' hb1
    hb (e := !χ 0) h T1 T1 h1 s2
  simpa using this

-- The upward step with a helper value `t` of colour `!b` and `(a + k) t ≤ d`: from
-- `χ (J d) = !b` with `J ≤ a + k` follows `χ ((J + 1) d) = b`.
private theorem upStepT {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hd : 1 ≤ d) {t : ℕ} (ht : χ t = !χ 0) (ht1 : t ≤ d) (htd : (a + k) * t ≤ d) {J : ℕ}
    (hJ' : J ≤ a + k) (hJ : χ (J * d) = !χ 0) : χ ((J + 1) * d) = χ 0 := by
  have htM : t ≤ (a + k + 3) * d := le_trans ht1 (by nlinarith)
  have hb : (J + 2) * d + (a + k) * t ≤ (a + k + 3) * d := by nlinarith
  have s1 : χ ((J + 1) * d + (a + k) * t) = χ 0 := by
    have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := J * d)
        (p₂ := t) (q := t)
      (v := t) (w := (J + 1) * d + (a + k) * t) (by omega) (by ring) (by nlinarith) htM htM htM
      (by nlinarith) (e := !χ 0) hJ ht ht ht h
    simpa using this
  have s2 : χ ((J + 2) * d + (a + k) * t) = !χ 0 := by
    have := shift hV s1 (by nlinarith)
    rwa [show (J + 1) * d + (a + k) * t + d = (J + 2) * d + (a + k) * t by ring] at this
  have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := (J + 1) * d)
      (p₂ := t)
    (q := t) (v := t) (w := (J + 2) * d + (a + k) * t) (by omega) (by ring) (by nlinarith) htM
    htM htM hb (e := !χ 0) h ht ht ht s2
  simpa using this


-- The downward step for `m = 3` (`k = 0`), with a helper value `t` of colour `!b`: from
-- `χ ((2 j + 1) d) = !b`, `1 ≤ j` and `a t ≤ 2 j d` follows `χ ((2 j + 2) d) = b`.
private theorem downStep {a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (0 + 1) a d ((a + 0 + 3) * d) χ)
    {t : ℕ} (ht : χ t = !χ 0) (ht1 : t ≤ d) {j : ℕ} (hja : 2 * j + 1 ≤ a)
    (hat : a * t ≤ 2 * j * d) (hJ : χ ((2 * j + 1) * d) = !χ 0) :
    χ ((2 * j + 2) * d) = χ 0 := by
  obtain ⟨P, hP⟩ : ∃ P, P + a * t = 2 * j * d := ⟨2 * j * d - a * t, Nat.sub_add_cancel hat⟩
  have hb : (2 * j + 2) * d ≤ (a + 0 + 3) * d := Nat.mul_le_mul_right d (by omega)
  have hb1 : (2 * j + 1) * d ≤ (a + 0 + 3) * d := Nat.mul_le_mul_right d (by omega)
  have htM : t ≤ (a + 0 + 3) * d := le_trans ht1 (by nlinarith)
  have hPM : P ≤ (a + 0 + 3) * d := by nlinarith
  have s1 : χ P = χ 0 := by
    have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := 0) (p₁ := P) (p₂ := t)
        (q := t)
      (v := t) (w := (2 * j + 1) * d) (by omega) (by nlinarith) hPM htM htM htM hb1
      (e := !χ 0) h ht ht ht hJ
    simpa using this
  have s2 : χ (P + d) = !χ 0 := shift hV s1 (by nlinarith)
  have := force fun h => hV.false_of_template (s₁ := 1) (s₂ := 0) (r := 0) (p₁ := P + d) (p₂ := t)
      (q := t)
    (v := t) (w := (2 * j + 2) * d) (by omega) (by nlinarith) (by nlinarith) htM htM htM hb
    (e := !χ 0) s2 ht ht ht h
  simpa using this

-- When `χ 1 = !b`, the multiples of `d` alternate in colour up to `(a + 1) d`.
private theorem upInd {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hd : 1 ≤ d) (had : a ≤ d) (h1 : χ 1 = !χ 0) :
    ∀ j, 2 * j + 1 ≤ a → χ ((2 * j + 1) * d) = !χ 0 ∧ χ ((2 * j + 2) * d) = χ 0 := by
  obtain ⟨T1, -, -, -, -⟩ := table hV
  intro j
  induction j with
  | zero =>
    intro hja
    have h0 : χ ((2 * 0 + 1) * d) = !χ 0 := by simpa using T1
    exact ⟨h0, upStep hV hd had h1 (by omega) h0⟩
  | succ j ih =>
    intro hja
    obtain ⟨-, he⟩ := ih (by omega)
    have ho : χ ((2 * (j + 1) + 1) * d) = !χ 0 := by
      have := shift hV he (by nlinarith)
      rwa [show (2 * j + 2) * d + d = (2 * (j + 1) + 1) * d by ring] at this
    refine ⟨ho, ?_⟩
    have := upStep hV hd had h1 (by omega) ho
    rwa [show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by ring] at this

-- When `χ 1 = b` and every `t ∈ [2, a - 1]` has colour `b`, the residue step reaches `d`, whose
-- colour is `!b`: a contradiction.
private theorem chainClose {k a d : ℕ} {χ : ℕ → Bool}
    (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hd : 1 ≤ d) (ha : 1 ≤ a) (h1 : χ 1 = χ 0) (hsmall : ∀ t, 2 ≤ t → t + 1 ≤ a → χ t = χ 0) :
    False := by
  obtain ⟨T1, -, -, -, -⟩ := table hV
  have hr : χ (d % a) = χ 0 := by
    have := Nat.mod_lt d (by omega : 0 < a)
    rcases Nat.lt_or_ge (d % a) 2 with h | h
    · rcases (by omega : d % a = 0 ∨ d % a = 1) with h0 | h0
      · rw [h0]
      · rw [h0]; exact h1
    · exact hsmall _ h (by omega)
  have key : ∀ i, i * a + d % a ≤ d → χ (i * a + d % a) = χ 0 := by
    intro i
    induction i with
    | zero => intro _; simpa using hr
    | succ i ih =>
      intro hi
      have := residue hV hd h1 (ih (by nlinarith)) (by nlinarith)
      rwa [show i * a + d % a + a = (i + 1) * a + d % a by ring] at this
  have hdiv : d / a * a + d % a = d := by rw [mul_comm]; exact Nat.div_add_mod d a
  have := key (d / a) hdiv.le
  rw [hdiv] at this
  rw [T1] at this
  cases h : χ 0 <;> simp_all

-- `m ≥ a + 2`: copies of `2 d`, zeros and `w = (a + m - 1) d` give a monochromatic solution.
private theorem closeA {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hpar : (a + k + 1) % 2 = 0) (hak : a ≤ k + 1) : False := by
  obtain ⟨-, T2, -, -, T5⟩ := table hV
  obtain ⟨h, h2⟩ : ∃ h, 2 * h = a + k + 1 := ⟨(a + k + 1) / 2, by omega⟩
  exact hV.false_of_template (s₁ := h) (s₂ := 0) (r := k + 1 - h) (p₁ := 2 * d) (p₂ := 0) (q := 0)
      (v := 0)
    (w := (a + k + 2) * d) (by omega) (by rw [show h * (2 * d) = 2 * h * d by ring, h2]; ring)
    (Nat.mul_le_mul_right d (by omega)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.mul_le_mul_right d (by omega)) T5 rfl rfl rfl T2

-- `m = 3`: Dwivedi and Tripathi (2020), Theorem 3.
private theorem closeB {a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (0 + 1) a d ((a + 0 + 3) * d) χ)
    (hd : 1 ≤ d) (hodd : a % 2 = 1) (ha : 3 ≤ a) (hd2 : a * (a - 1) ≤ 2 * d) : False := by
  obtain ⟨T1, -, T3, -, T5⟩ := table hV
  have had : a ≤ d := by
    have : 2 * a ≤ a * (a - 1) := by
      have : 2 ≤ a - 1 := by omega
      nlinarith
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, a = 2 * j₀ + 1 := ⟨a / 2, by omega⟩
  -- every `t ∈ [2, a - 1]` has colour `b`
  have hsmall : ∀ t, 2 ≤ t → t + 1 ≤ a → χ t = χ 0 := by
    intro t ht2 hta
    by_contra hne
    have ht : χ t = !χ 0 := force hne
    have hat : a * t ≤ 2 * d := le_trans (Nat.mul_le_mul_left a (by omega)) hd2
    have ind : ∀ j, 2 * j + 1 ≤ a → χ ((2 * j + 1) * d) = !χ 0 := by
      intro j
      induction j with
      | zero => intro _; simpa using T1
      | succ j ih =>
        intro hja
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have := shift hV T5 (by nlinarith)
          rwa [show 2 * d + d = (2 * (0 + 1) + 1) * d by ring] at this
        · have he := downStep hV ht (by omega) (j := j) (by omega)
            (le_trans hat (by nlinarith)) (ih (by omega))
          have := shift hV he (by nlinarith)
          rwa [show (2 * j + 2) * d + d = (2 * (j + 1) + 1) * d by ring] at this
    have := downStep hV ht (by omega) (j := j₀) (by omega)
      (le_trans hat (by nlinarith)) (ind j₀ (by omega))
    rw [show 2 * j₀ + 2 = a + 0 + 1 by omega, T3] at this
    cases h : χ 0 <;> simp_all
  rcases Bool.eq_false_or_eq_true (χ 1 == χ 0) with h | h
  · exact chainClose hV hd (by omega) (by simpa using h) hsmall
  · have h1 : χ 1 = !χ 0 := force fun h' => by simp [h'] at h
    have := (upInd hV hd had h1 j₀ (by omega)).2
    rw [show 2 * j₀ + 2 = a + 0 + 1 by omega, T3] at this
    cases h : χ 0 <;> simp_all

-- `4 ≤ m ≤ a`: Dwivedi and Tripathi (2022), Theorem 6.
private theorem closeC {k a d : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ)
    (hd : 1 ≤ d) (hpar : (a + k + 1) % 2 = 0) (hk : 1 ≤ k) (hka : k + 3 ≤ a)
    (hdk : (a + k) * (a - 1) < d) : False := by
  obtain ⟨T1, T2, T3, -, -⟩ := table hV
  have had : a ≤ d := by
    have : a ≤ (a + k) * (a - 1) := by
      have : 1 ≤ a - 1 := by omega
      nlinarith
    omega
  -- every `t ∈ [2, a - 1]` has colour `b`
  have hsmall : ∀ t, 2 ≤ t → t + 1 ≤ a → χ t = χ 0 := by
    intro t ht2 hta
    by_contra hne
    have ht : χ t = !χ 0 := force hne
    have hat : (a + k) * t ≤ d := le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hdk)
    have ind : ∀ j, 2 * j + 1 ≤ a + k → χ ((2 * j + 1) * d) = !χ 0 := by
      intro j
      induction j with
      | zero => intro _; simpa using T1
      | succ j ih =>
        intro hja
        have he := upStepT hV hd ht (by omega) hat (J := 2 * j + 1) (by omega) (ih (by omega))
        have := shift hV he (by nlinarith)
        rwa [show (2 * j + 1 + 1) * d + d = (2 * (j + 1) + 1) * d by ring] at this
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, a + k = 2 * j₀ + 1 := ⟨(a + k) / 2, by omega⟩
    have := upStepT hV hd ht (by omega) hat (J := 2 * j₀ + 1) (by omega) (ind j₀ (by omega))
    rw [show 2 * j₀ + 1 + 1 = a + k + 1 by omega, T3] at this
    cases h : χ 0 <;> simp_all
  rcases Bool.eq_false_or_eq_true (χ 1 == χ 0) with h | h
  · exact chainClose hV hd (by omega) (by simpa using h) hsmall
  · have h1 : χ 1 = !χ 0 := force fun h' => by simp [h'] at h
    have heven : ∀ i, 2 * i ≤ a → χ (2 * i * d) = χ 0 := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · have := (upInd hV hd had h1 (i - 1) (by omega)).2
        rwa [show 2 * (i - 1) + 2 = 2 * i by omega] at this
    have c₁ := heven (a / 2) (by omega)
    have c₂ := heven ((a + k + 1 - 2 * (a / 2)) / 2) (by omega)
    rw [show 2 * ((a + k + 1 - 2 * (a / 2)) / 2) = a + k + 1 - 2 * (a / 2) by omega] at c₂
    exact hV.false_of_template (s₁ := 1) (s₂ := 1) (r := k - 1) (p₁ := 2 * (a / 2) * d)
      (p₂ := (a + k + 1 - 2 * (a / 2)) * d) (q := 0) (v := 0) (w := (a + k + 2) * d) (by omega)
      (by
        have : 2 * (a / 2) + (a + k + 1 - 2 * (a / 2)) = a + k + 1 := by omega
        nlinarith)
      (Nat.mul_le_mul_right d (by omega)) (Nat.mul_le_mul_right d (by omega)) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.mul_le_mul_right d (by omega)) c₁ c₂ rfl rfl T2

/-- **Rado numbers for very negative right-hand sides.** Let $a \ge 3$ and $m \ge 3$ be natural
numbers of the same parity, let $a' = a + m - 3$, and let $c$ be an integer such that either
$m = 3$ and $c \le -a(a-3)/2$, or $m \ge 4$ and $c < -(a'+3)(a-2)$. Then the two-colour Rado
number of $x_1 + \dots + x_{m-2} + a x_{m-1} - x_m = c$, the least $R \ge 1$ such that every
two-colouring of $\{1, \dots, R\}$ has a monochromatic solution with all variables in
$\{1, \dots, R\}$, is $(a'+3)(a'-c) + 1$.

Source: S. Dwivedi and A. Tripathi, "On the Two-Color Disjunctive Rado Number for the Equations
$\sum_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j$, $j = 1, 2$", INTEGERS 25 (2025), Article A108,
p. 3, Theorem 3, which states the result as written and quotes it from the two papers below.

Source: S. Dwivedi and A. Tripathi, "On the Two-Color Rado Number for $x_1 + a x_2 - x_3 = c$",
INTEGERS 20 (2020), Article A36, p. 5, Theorems 2 and 3: the case $m = 3$, proved there for odd
$a$ and $c \le -a(a-3)/2$.

Source: S. Dwivedi and A. Tripathi, "On the Two-Color Rado Number for
$\sum_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c$", INTEGERS 22 (2022), Article A90, pp. 8–11,
Theorems 5 and 6: the case $4 \le m \le a$, proved there for $c < -(a-2)(a+m-3)$ under the
paper's standing assumption $4 \le m \le a$; derived here: the case $m \ge a + 2$, from the colours
that the argument of Theorem 6 forces at the start of its proof. -/
theorem isLeast_disjRadoSet_single (a m : ℕ) (c : ℤ) (ha : 3 ≤ a) (hm : 3 ≤ m)
    (hpar : a % 2 = m % 2)
    (hc : (m = 3 ∧ c ≤ -((a : ℤ) * (a - 3) / 2)) ∨
      (4 ≤ m ∧ c < -(((a : ℤ) + m - 3 + 3) * (a - 2)))) :
    IsLeast (disjRadoSet m a {c}) ((((a : ℤ) + m - 3 + 3) * ((a : ℤ) + m - 3 - c) + 1).toNat) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have haz : (3 : ℤ) ≤ a := by exact_mod_cast ha
  -- the bounds on `c`
  have hbound : c ≤ 0 ∧ ((k = 0 ∧ a % 2 = 1 ∧ (a : ℤ) * (a - 1) ≤ 2 * (a + k - c)) ∨
      (1 ≤ k ∧ ((a : ℤ) + k) * (a - 1) < a + k - c)) := by
    rcases hc with ⟨hk3, hc⟩ | ⟨hk4, hc⟩
    · have hk : k = 0 := by omega
      subst hk
      have hodd : a % 2 = 1 := by omega
      obtain ⟨t, ht⟩ : ∃ t, a = 2 * t + 1 := ⟨a / 2, by omega⟩
      have hdiv : (a : ℤ) * (a - 3) / 2 = (2 * t + 1) * (t - 1) := by
        rw [ht]
        push_cast
        rw [show ((2 : ℤ) * t + 1) * (2 * t + 1 - 3) = 2 * ((2 * t + 1) * (t - 1)) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      rw [hdiv] at hc
      have ht1 : (1 : ℤ) ≤ t := by
        have : 1 ≤ t := by omega
        exact_mod_cast this
      refine ⟨by nlinarith, Or.inl ⟨rfl, hodd, ?_⟩⟩
      rw [ht]
      push_cast
      nlinarith
    · have hk : 1 ≤ k := by omega
      push_cast at hc
      refine ⟨by nlinarith, Or.inr ⟨hk, by nlinarith⟩⟩
  obtain ⟨hc0, hcase⟩ := hbound
  have hdpos : (0 : ℤ) ≤ a + k - c := by linarith
  set d : ℕ := ((a : ℤ) + k - c).toNat with hd_def
  have hdz : (d : ℤ) = a + k - c := Int.toNat_of_nonneg hdpos
  have hd1 : 1 ≤ d := by
    have : (1 : ℤ) ≤ d := by rw [hdz]; linarith
    exact_mod_cast this
  have hN : (((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 + 3) * ((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 - c) +
      1).toNat = (a + (k + 3)) * d + 1 := by
    have : ((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 + 3) * ((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 - c) + 1 =
        (((a + (k + 3)) * d + 1 : ℕ) : ℤ) := by
      push_cast
      rw [hdz]
      ring
    rw [this, Int.toNat_natCast]
  rw [hN]
  refine ⟨⟨by omega, ?_⟩, fun R hR => ?_⟩
  · refine radoGood_of_noMono (by omega) (by rw [hdz]; push_cast; ring) fun χ hV => ?_
    have hV' : RadoNoMono (k + 1) a d ((a + k + 3) * d) χ := by
      rw [show k + 3 - 2 = k + 1 by omega, show (a + (k + 3)) * d = (a + k + 3) * d by ring] at hV
      exact hV
    rcases hcase with ⟨rfl, hodd, hd2⟩ | ⟨hk, hdk⟩
    · have hd2' : a * (a - 1) ≤ 2 * d := by
        have : ((a * (a - 1) : ℕ) : ℤ) ≤ ((2 * d : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ a)]
          rw [hdz]
          push_cast at hd2
          linarith
        exact_mod_cast this
      exact closeB hV' hd1 hodd ha hd2'
    · have hpar' : (a + k + 1) % 2 = 0 := by omega
      have hdk' : (a + k) * (a - 1) < d := by
        have : (((a + k) * (a - 1) : ℕ) : ℤ) < (d : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ a)]
          rw [hdz]
          exact hdk
        exact_mod_cast this
      rcases Nat.lt_or_ge a (k + 3) with hlt | hge
      · exact closeA hV' hpar' (by omega)
      · exact closeC hV' hd1 hpar' hk hge hdk'
  · by_contra hlt
    exact not_radoGood_lower (m := k + 3) (by omega) (by omega) hc0 (by rw [hdz]; push_cast; ring)
      (radoGood_mono (by omega) hR.2)

end MathlibExt.Combinatorics.DisjunctiveRadoWanted
