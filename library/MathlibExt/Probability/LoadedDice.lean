/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# No loading of two dice makes their sum uniform

Two dice with $n \ge 2$ faces numbered $1, \dots, n$ are thrown independently, each with its own law
on the faces, possibly loaded. Can the loadings be chosen so that the sum is uniform on
$\{2, \dots, 2n\}$? No: whatever the two laws, the sum is not uniform. The residue of the sum modulo
$n$ behaves differently: if one of the dice is fair, it is uniform on $\{0, \dots, n - 1\}$,
whatever the law of the other die.

* `sumProb`, `sumModProb`: for the laws of two independent dice, the probability that the sum is
  $s$, and the probability that the residue of the sum modulo $n$ is $r$.
* `not_forall_sumProb_eq`: for $n \ge 2$ and any two laws on the faces $1, \dots, n$, the sum of the
  two independent dice is not uniform on $\{2, \dots, 2n\}$; only nonnegative weights are used.
* `sumModProb_eq_of_fair`, `sumModProb_eq_of_fair_left`: if the second die, or the first, is fair,
  the residue of the sum modulo $n$ is uniform on $\{0, \dots, n - 1\}$, whatever the law of the
  other die.

**Reading.** Two fair dice with $6$ faces give the sum $7$ with probability $1/6$ and the sum $2$
with probability $1/36$, and no loading of two dice makes the $11$ sums equally likely. A die that
shows only $1$ or $2$, each with probability $1/2$, thrown with a fair die gives the residue $0$
modulo $6$ with probability $1/6$ (tests).

## References

* C. M. Grinstead and J. L. Snell, *Introduction to Probability*, second revised edition, American
  Mathematical Society, 1997.
-/

@[expose] public section

namespace MathlibExt.Probability.LoadedDice

open Finset

/-- **The probability that the sum of two independent dice is $s$.** Let two dice have the faces
$1, \dots, n$, the first showing the face $i + 1$ with probability $p_i$ and the second the face
$j + 1$ with probability $q_j$, for $i, j \in \{0, \dots, n - 1\}$, independently. For laws $p$ and
$q$, the sum is $s$ with probability $\sum p_i q_j$ over the pairs with
$(i + 1) + (j + 1) = s$; for other real weights the definition is the same sum.

Source: introduced here, as notation. -/
noncomputable def sumProb {n : ℕ} (p q : Fin n → ℝ) (s : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) + 1 + ((j : ℕ) + 1) = s then p i * q j else 0

-- A sum of nonnegative terms over pairs is at least the sum of two of them.
private lemma add_le_double_sum {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    {a b : Fin n} (hab : a ≠ b) : f a b + f b a ≤ ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have h1 : f a b ≤ ∑ j, f a j := single_le_sum (fun j _ => hf a j) (mem_univ b)
  have h2 : f b a ≤ ∑ j, f b j := single_le_sum (fun j _ => hf b j) (mem_univ a)
  have h3 : ∑ i ∈ ({a, b} : Finset (Fin n)), ∑ j, f i j ≤ ∑ i, ∑ j, f i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sum_nonneg fun j _ => hf i j)
  rw [sum_pair hab] at h3
  linarith

/-- **For $n \ge 2$ and any two laws on the faces $1, \dots, n$, the sum of the two independent dice
is not uniform on $\{2, \dots, 2n\}$.** Let $n \ge 2$ and let the first die show the face $i + 1$
with probability $p_i \ge 0$ and the second the face $j + 1$ with probability $q_j \ge 0$,
independently; the two laws may differ. Then the sums $s = 2, \dots, 2n$ do not all have the
probability $1/(2n - 1)$. Only $p_i \ge 0$ and $q_j \ge 0$ are used: the sums $2$, $n + 1$ and $2n$
cannot all have the probability $1/(2n - 1)$.

Source: in substance, a folklore exercise, found for instance in C. M. Grinstead and J. L. Snell,
*Introduction to Probability*, second revised edition, American Mathematical Society, 1997. Derived
here: the statement in this form. -/
theorem not_forall_sumProb_eq {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) :
    ¬ ∀ s ∈ Icc 2 (2 * n), sumProb p q s = 1 / (2 * n - 1) := by
  intro h
  set c : ℝ := 1 / (2 * n - 1) with hc
  have hc0 : 0 < c := by
    rw [hc]
    apply div_pos one_pos
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set a : Fin n := ⟨0, by omega⟩
  set b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by
    intro h'
    have := congrArg Fin.val h'
    simp [a, b] at this
    omega
  -- the sum 2 needs the face 1 on both dice
  have h2 : sumProb p q 2 = p a * q a := by
    unfold sumProb
    rw [sum_eq_single a, sum_eq_single a]
    · simp [a]
    · intro j _ hj
      rw [ite_eq_right_iff.2]
      intro h'
      exfalso
      apply hj
      ext
      simp [a]
      omega
    · simp
    · intro i _ hi
      apply sum_eq_zero
      intro j _
      rw [ite_eq_right_iff.2]
      intro h'
      exfalso
      apply hi
      ext
      simp [a]
      omega
    · simp
  -- the sum 2n needs the face n on both dice
  have h2n : sumProb p q (2 * n) = p b * q b := by
    unfold sumProb
    rw [sum_eq_single b, sum_eq_single b]
    · simp only [b, ite_eq_left_iff]
      intro h'
      omega
    · intro j _ hj
      rw [ite_eq_right_iff.2]
      intro h'
      exfalso
      apply hj
      ext
      simp only [b]
      omega
    · simp
    · intro i _ hi
      apply sum_eq_zero
      intro j _
      rw [ite_eq_right_iff.2]
      intro h'
      exfalso
      apply hi
      ext
      simp only [b]
      omega
    · simp
  -- the sum n + 1 comes from the faces 1 and n in either order, among others
  have hmid : p a * q b + p b * q a ≤ sumProb p q (n + 1) := by
    unfold sumProb
    have := add_le_double_sum (fun i j => if (i : ℕ) + 1 + ((j : ℕ) + 1) = n + 1
      then p i * q j else 0) (fun i j => by
        split_ifs
        · exact mul_nonneg (hp i) (hq j)
        · exact le_rfl) hab
    simp only [a, b] at this
    rw [ite_eq_left (show 0 + 1 + (n - 1 + 1) = n + 1 by omega),
      ite_eq_left (show n - 1 + 1 + (0 + 1) = n + 1 by omega)] at this
    exact this
  have e2 := h 2 (by simp; omega)
  have e2n := h (2 * n) (by simp; omega)
  have emid := h (n + 1) (by simp; omega)
  rw [h2] at e2
  rw [h2n] at e2n
  rw [emid] at hmid
  have hX : 0 ≤ p a * q b := mul_nonneg (hp a) (hq b)
  have hY : 0 ≤ p b * q a := mul_nonneg (hp b) (hq a)
  have hXY : (p a * q b) * (p b * q a) = c * c := by
    calc (p a * q b) * (p b * q a) = (p a * q a) * (p b * q b) := by ring
      _ = c * c := by rw [e2, e2n]
  nlinarith [sq_nonneg (p a * q b - p b * q a)]

/-- **The probability that the residue of the sum of two independent dice modulo $n$ is $r$.** With
the faces and the weights $p_i$, $q_j$ of the two dice as for the sum, for laws $p$ and $q$ the
residue of the sum modulo $n$ is $r$ with probability $\sum p_i q_j$ over the pairs with
$(i + 1) + (j + 1) \equiv r$ modulo $n$; for other real weights the definition is the same sum.

Source: introduced here, as notation. -/
noncomputable def sumModProb {n : ℕ} (p q : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if ((i : ℕ) + 1 + ((j : ℕ) + 1)) % n = r then p i * q j else 0

/-- **If the second die is fair, the residue of the sum modulo $n$ is uniform on
$\{0, \dots, n - 1\}$, whatever the law of the first die.** Let the first die show the face $i + 1$
with probability $p_i$, with $\sum_i p_i = 1$, and let the second die be fair, showing each face
$1, \dots, n$ with probability $1/n$, independently. Then for every $r < n$ the residue of the sum
modulo $n$ is $r$ with probability $1/n$. The weights $p_i$ are not required to be nonnegative. By
the symmetry of the sum, the same holds when the first die is fair.

Source: derived here. -/
theorem sumModProb_eq_of_fair {n : ℕ} {p q : Fin n → ℝ} (hp1 : ∑ i, p i = 1)
    (hq : ∀ j, q j = 1 / n) {r : ℕ} (hr : r < n) :
    sumModProb p q r = 1 / n := by
  have hn : 0 < n := by omega
  have hinner : ∀ i : Fin n, (∑ j : Fin n,
      if ((i : ℕ) + 1 + ((j : ℕ) + 1)) % n = r then p i * q j else 0) = p i * (1 / n) := by
    intro i
    -- the residue of the sum is a bijection of the faces of the second die
    let e : Fin n → Fin n := fun j => ⟨((i : ℕ) + 1 + ((j : ℕ) + 1)) % n, Nat.mod_lt _ hn⟩
    have he : Function.Injective e := by
      intro j j' h'
      have h'' : ((i : ℕ) + 1 + ((j : ℕ) + 1)) % n = ((i : ℕ) + 1 + ((j' : ℕ) + 1)) % n :=
        congrArg Fin.val h'
      have hmod : (j : ℕ) % n = (j' : ℕ) % n := by
        have := Nat.ModEq.add_left_cancel' ((i : ℕ) + 1 + 1)
          (show ((i : ℕ) + 1 + 1 + j) ≡ ((i : ℕ) + 1 + 1 + j') [MOD n] by
            unfold Nat.ModEq
            rw [show (i : ℕ) + 1 + 1 + j = (i : ℕ) + 1 + ((j : ℕ) + 1) by ring,
              show (i : ℕ) + 1 + 1 + j' = (i : ℕ) + 1 + ((j' : ℕ) + 1) by ring]
            exact h'')
        exact this
      rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at hmod
      exact Fin.ext hmod
    have hb : Function.Bijective e := Finite.injective_iff_bijective.1 he
    rw [Fintype.sum_bijective e hb _ (fun k : Fin n => if (k : ℕ) = r then p i * (1 / n) else 0)
      (fun j => by simp [e, hq])]
    rw [show (fun k : Fin n => if (k : ℕ) = r then p i * (1 / n) else 0) =
        fun k => if k = ⟨r, hr⟩ then p i * (1 / n) else 0 by
      ext k
      simp [Fin.ext_iff]]
    simp
  unfold sumModProb
  simp_rw [hinner]
  rw [← sum_mul, hp1, one_mul]

/-- **If the first die is fair, the residue of the sum modulo $n$ is uniform on
$\{0, \dots, n - 1\}$, whatever the law of the second die.** Let the first die be fair, showing each
face $1, \dots, n$ with probability $1/n$, and let the second die show the face $j + 1$ with
probability $q_j$, with $\sum_j q_j = 1$, independently. Then for every $r < n$ the residue of the
sum modulo $n$ is $r$ with probability $1/n$.

Source: derived here, from the case of a fair second die by the symmetry of the sum. -/
theorem sumModProb_eq_of_fair_left {n : ℕ} {p q : Fin n → ℝ} (hp : ∀ i, p i = 1 / n)
    (hq1 : ∑ j, q j = 1) {r : ℕ} (hr : r < n) :
    sumModProb p q r = 1 / n := by
  rw [← sumModProb_eq_of_fair hq1 hp hr]
  unfold sumModProb
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [add_comm ((i : ℕ) + 1), mul_comm]

end MathlibExt.Probability.LoadedDice
