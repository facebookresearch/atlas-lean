/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RankDistances
public import MathlibExt.Combinatorics.Enumerative.LeftInversionVector
import Mathlib.Tactic

/-!
# The Mallows model of rankings: independent inversion counts and the order of adjacent items

A ranking of $n$ items is a permutation $\sigma$ of $\{0, \dots, n - 1\}$, where $\sigma(a)$ is the
rank of item $a$ and rank $0$ is the top, as in `RankDistances`. The Mallows model (C. L. Mallows,
Biometrika 44 (1957)) with parameter $\varphi > 0$ and centre the identity gives each ranking the
weight $\varphi^{d(\sigma)}$, where $d(\sigma)$ is the Kendall distance to the identity, the number
of pairs of items $a < b$ with $\sigma(b) < \sigma(a)$ (in Lean `kendallTau σ 1`), and draws a
ranking with probability $\varphi^{d(\sigma)}/Z$, where $Z$ is the sum of all the weights. A model
with another centre $\tau$ and the weights $\varphi^{d(\sigma, \tau)}$ follows by relabelling the
items (`kendallTau_relabel`).

The left inversion vector of $\sigma$ (`leftInversionEquiv`) lists, for each item $i$, the number of
items $j < i$ with $\sigma(i) < \sigma(j)$; its entries add up to $d(\sigma)$. Under the model these
entries are independent, entry $i$ taking the value $j$ with probability
$\varphi^j/(1 + \varphi + \dots + \varphi^i)$; the mean distance follows. Two items adjacent in the
centre keep their order with probability $1/(1 + \varphi)$, for every number $n$ of items, and for
$0 < \varphi < 1$ the mean rank increases along the centre, so ordering the items by their mean
ranks recovers the centre.

* `weight_leftInversionEquiv_symm`: for every real $\varphi$, the weight $\varphi^{d(\sigma)}/Z$ is
  a product over the entries of the left inversion vector; for $\varphi > 0$ the entries are
  independent.
* `mean_kendallTau`: for $\varphi > 0$, the mean distance is the sum of the means of the entries.
* `prob_lt_of_adjacent`: for $\varphi > 0$, items adjacent in the centre keep their order with
  probability $1/(1 + \varphi)$.
* `mean_rank_lt`: for $0 < \varphi < 1$, the mean rank of $a$ is less than that of $b$ when $a < b$.

**Reading.** With three items and $\varphi = 1/2$, item $0$ is above item $1$ and item $1$ above
item $2$ with probability $2/3$ each, but item $0$ is above item $2$ with probability $16/21$, not
the $4/5$ that the Bradley–Terry model would give with the first two probabilities.
-/

@[expose] public section

namespace Cslib.MachineLearning.MallowsRanking

open Finset MetaMathlibExt MetaMathlibExt.LeftInversionVector

variable {n : ℕ} {φ : ℝ}

/-! ### The left inversion vector -/

-- The Kendall distance to the centre is the sum of the entries of the left inversion vector.
private theorem kendallTau_eq_sum (σ : Equiv.Perm (Fin n)) :
    kendallTau σ 1 = ∑ i, (leftInversionEquiv σ i : ℕ) := by
  have h : ∀ i, (leftInversionEquiv σ i : ℕ) = #{j | j < i ∧ σ i < σ j} := fun i => by
    have h1 := leftInversionVector_val σ i
    rw [leftInversion_eq_card_add_one] at h1
    rw [leftInversionEquiv_apply]
    omega
  simp only [h, kendallTau_one_eq, permInversionCount, permInversions, card_filter]
  rw [Fintype.sum_prod_type_right]

-- The normalizer, from the generating function of inversions `sum_X_pow_permInversionCount`.
private theorem sum_weight (φ : ℝ) :
    ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 = ∏ i : Fin n, ∑ j ∈ range (i + 1), φ ^ j := by
  have h := congrArg (Polynomial.eval₂RingHom (Nat.castRingHom ℝ) φ)
    (sum_X_pow_permInversionCount n)
  simp only [map_sum, map_prod, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
  simp only [kendallTau_one_eq, h]
  exact (Fin.prod_univ_eq_prod_range (fun k => ∑ j ∈ range (k + 1), φ ^ j) n).symm

-- The weight of a ranking is the product of the weights of the entries of its vector.
private theorem weight_symm (φ : ℝ) (w : ∀ i : Fin n, Fin (i + 1)) :
    φ ^ kendallTau (leftInversionEquiv.symm w) 1 = ∏ i, φ ^ (w i : ℕ) := by
  rw [kendallTau_eq_sum, Equiv.apply_symm_apply, prod_pow_eq_pow_sum]

/-- **For $\varphi > 0$ the entries of the left inversion vector of a ranking drawn with weights
$\varphi^d$ are independent, entry $i$ with the law $j \mapsto \varphi^j/(1 + \dots + \varphi^i)$.**
Rankings $\sigma$ of $n$ items carry the weights $\varphi^{d(\sigma)}$, with $d$ the Kendall
distance to the identity, and $Z$ is the sum of all the weights. For every vector $w$ with
$w_i \in \{0, \dots, i\}$, the ranking whose left inversion vector is $w$ has weight divided by $Z$
equal to $\prod_i \varphi^{w_i}/(1 + \varphi + \dots + \varphi^i)$. The identity holds for every
real $\varphi$; for $\varphi > 0$ both sides are probabilities, and the product form of the joint
law is the independence of the entries.

Source: in substance, M. A. Fligner and J. S. Verducci, JRSS B 48 (1986). -/
theorem weight_leftInversionEquiv_symm (φ : ℝ) (w : ∀ i : Fin n, Fin (i + 1)) :
    φ ^ kendallTau (leftInversionEquiv.symm w) 1 / ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 =
      ∏ i, φ ^ (w i : ℕ) / ∑ j ∈ range (i + 1), φ ^ j := by
  rw [weight_symm, sum_weight, prod_div_distrib]

-- One entry of the vector against the product of the weights of all entries.
private theorem sum_entry_mul_prod (φ : ℝ) (i : Fin n) :
    ∑ w : (∀ l : Fin n, Fin (l + 1)), (w i : ℝ) * ∏ l, φ ^ (w l : ℕ) =
      (∑ j ∈ range (i + 1), j * φ ^ j) * ∏ l ∈ univ.erase i, ∑ j ∈ range (l + 1), φ ^ j := by
  let F : ∀ l : Fin n, Fin (l + 1) → ℝ :=
    fun l j => if l = i then (j : ℝ) * φ ^ (j : ℕ) else φ ^ (j : ℕ)
  have h1 : ∀ w : ∀ l : Fin n, Fin (l + 1), (w i : ℝ) * ∏ l, φ ^ (w l : ℕ) = ∏ l, F l (w l) := by
    intro w
    rw [← mul_prod_erase univ (fun l => F l (w l)) (mem_univ i),
      ← mul_prod_erase univ (fun l => φ ^ (w l : ℕ)) (mem_univ i),
      prod_congr rfl fun l hl =>
        show F l (w l) = φ ^ (w l : ℕ) by simp only [F, ne_of_mem_erase hl, ↓reduceIte]]
    simp only [F, ↓reduceIte]
    ring
  simp only [h1]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp only [F, ↓reduceIte]
    exact Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * φ ^ j) _
  · refine prod_congr rfl fun l hl => ?_
    simp only [F, ne_of_mem_erase hl, ↓reduceIte]
    exact Fin.sum_univ_eq_sum_range (fun j => φ ^ j) _

/-- **For $\varphi > 0$, the mean Kendall distance to the centre of a ranking drawn with weights
$\varphi^d$ is $\sum_{k<n} (\sum_{j \le k} j \varphi^j)/(\sum_{j \le k} \varphi^j)$.** Rankings
$\sigma$ of $n$ items carry the weights $\varphi^{d(\sigma)}$, with $d$ the Kendall distance to the
identity, and $Z$ is the sum of all the weights. The sum of $\varphi^{d(\sigma)} d(\sigma)$ over all
rankings, divided by $Z$, is the sum over $k < n$ of the means of the laws
$j \mapsto \varphi^j/(1 + \dots + \varphi^k)$ on $\{0, \dots, k\}$.

Source: in substance, M. A. Fligner and J. S. Verducci, JRSS B 48 (1986). -/
theorem mean_kendallTau (hφ : 0 < φ) :
    (∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * kendallTau σ 1) /
        ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 =
      ∑ k ∈ range n, (∑ j ∈ range (k + 1), j * φ ^ j) / ∑ j ∈ range (k + 1), φ ^ j := by
  have hS : ∀ k : ℕ, 0 < ∑ j ∈ range (k + 1), φ ^ j := fun k =>
    lt_of_lt_of_le (pow_pos hφ 0) (single_le_sum (fun j _ => (pow_pos hφ j).le)
      (mem_range.2 k.succ_pos))
  rw [sum_weight, ← (leftInversionEquiv (n := n)).symm.sum_comp]
  simp only [weight_symm]
  simp only [kendallTau_eq_sum, Equiv.apply_symm_apply, Nat.cast_sum, mul_sum]
  rw [sum_comm, sum_div, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [show ∑ w : (∀ l : Fin n, Fin (l + 1)), (∏ l, φ ^ (w l : ℕ)) * (w i : ℝ) =
      ∑ w : (∀ l : Fin n, Fin (l + 1)), (w i : ℝ) * ∏ l, φ ^ (w l : ℕ) from
    sum_congr rfl fun _ _ => mul_comm _ _, sum_entry_mul_prod,
    ← mul_prod_erase univ (fun l : Fin n => ∑ j ∈ range (l + 1), φ ^ j) (mem_univ i)]
  have hP : 0 < ∏ l ∈ univ.erase i, ∑ j ∈ range ((l : ℕ) + 1), φ ^ j := by
    apply prod_pos
    intro l _
    exact hS _
  exact mul_div_mul_right _ _ hP.ne'

/-! ### Exchanging two adjacent items -/

-- Exchanging `a` and `a + 1` keeps the order of every other pair of item indices.
private theorem swap_lt_swap {a b i j : Fin n} (hab : (b : ℕ) = a + 1) (hij : i < j)
    (hne : (i, j) ≠ (a, b)) : Equiv.swap a b i < Equiv.swap a b j := by
  simp only [ne_eq, Prod.mk.injEq] at hne
  rw [Fin.lt_def] at hij ⊢
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

-- When `a` is above `b = a + 1`, exchanging their ranks adds exactly one inversion.
private theorem kendallTau_mul_swap {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : (b : ℕ) = a + 1) (h : σ a < σ b) :
    kendallTau (σ * Equiv.swap a b) 1 = kendallTau σ 1 + 1 := by
  simp only [kendallTau_one_eq, permInversionCount]
  have hab' : a < b := by rw [Fin.lt_def]; omega
  have hmem : (a, b) ∈ permInversions (σ * Equiv.swap a b) := by
    rw [permInversions, mem_filter]
    simp only [mem_univ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact ⟨trivial, hab', h⟩
  rw [← card_erase_add_one hmem]
  congr 1
  refine card_bij' (fun p _ => (Equiv.swap a b p.1, Equiv.swap a b p.2))
    (fun p _ => (Equiv.swap a b p.1, Equiv.swap a b p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_erase, permInversions, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨swap_lt_swap hab hp.2.1 hp.1, by simpa using hp.2.2⟩
  · intro p hp
    simp only [mem_erase, permInversions, mem_filter, mem_univ, true_and] at hp ⊢
    have hne : p ≠ (a, b) := by rintro rfl; exact absurd h (not_lt.2 hp.2.le)
    refine ⟨fun heq => ?_, swap_lt_swap hab hp.1 hne, by simpa using hp.2⟩
    simp only [Prod.mk.injEq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at heq
    rw [heq.1, heq.2] at hp
    exact absurd hp.1 (not_lt.2 hab'.le)
  · intro p _; simp
  · intro p _; simp

-- Exchanging the ranks of `a` and `b = a + 1` maps the rankings with `a` above `b` one to one onto the
-- others, so any function can be summed over either set.
private theorem sum_not_lt {a b : Fin n} (hab : (b : ℕ) = a + 1) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n) with ¬ σ a < σ b, f σ =
      ∑ σ : Equiv.Perm (Fin n) with σ a < σ b, f (σ * Equiv.swap a b) := by
  have hab' : a ≠ b := by rw [ne_eq, Fin.ext_iff]; omega
  refine (sum_nbij' (fun σ => σ * Equiv.swap a b) (fun σ => σ * Equiv.swap a b) ?_ ?_ ?_ ?_
    fun _ _ => rfl).symm
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hσ ⊢
    exact not_lt.2 hσ.le
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hσ ⊢
    exact lt_of_le_of_ne (not_lt.1 hσ) fun h => hab' (σ.injective h).symm
  · intro σ _; simp [mul_assoc]
  · intro σ _; simp [mul_assoc]

/-- **For $\varphi > 0$ and every number $n$ of items, two items adjacent in the centre keep their
order with probability $1/(1 + \varphi)$ under the weights $\varphi^d$.** Rankings $\sigma$ of $n$
items carry the weights $\varphi^{d(\sigma)}$, with $d$ the Kendall distance to the identity, and
$Z$ is the sum of all the weights. For items $a$ and $b = a + 1$, the rankings with
$\sigma(a) < \sigma(b)$ carry the fraction $1/(1 + \varphi)$ of $Z$.

Source: derived here. -/
theorem prob_lt_of_adjacent (hφ : 0 < φ) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    (∑ σ : Equiv.Perm (Fin n) with σ a < σ b, φ ^ kendallTau σ 1) /
        ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 = 1 / (1 + φ) := by
  have hab' : a < b := by rw [Fin.lt_def]; omega
  have hA : 0 < ∑ σ : Equiv.Perm (Fin n) with σ a < σ b, φ ^ kendallTau σ 1 :=
    sum_pos (fun σ _ => pow_pos hφ _) ⟨1, by simp [hab']⟩
  have hB : ∑ σ : Equiv.Perm (Fin n) with σ a < σ b, φ ^ kendallTau (σ * Equiv.swap a b) 1 =
      ∑ σ : Equiv.Perm (Fin n) with σ a < σ b, φ ^ kendallTau σ 1 * φ :=
    sum_congr rfl fun σ hσ => by rw [kendallTau_mul_swap hab (mem_filter.1 hσ).2, pow_succ]
  rw [← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm (Fin n) => σ a < σ b),
    sum_not_lt hab, hB, ← sum_mul, ← mul_one_add, ← div_div, div_self hA.ne']

-- For `0 < φ < 1`, the sum of the weighted ranks of `a` is less than that of `b = a + 1`.
private theorem sum_rank_lt (hφ0 : 0 < φ) (hφ1 : φ < 1) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * (σ a : ℝ) <
      ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * (σ b : ℝ) := by
  have hab' : a < b := by rw [Fin.lt_def]; omega
  rw [← sub_pos, ← sum_sub_distrib,
    ← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm (Fin n) => σ a < σ b),
    sum_not_lt hab, ← sum_add_distrib]
  refine sum_pos (fun σ hσ => ?_) ⟨1, by simp [hab']⟩
  have h := (mem_filter.1 hσ).2
  rw [kendallTau_mul_swap hab h]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, pow_succ]
  have hlt : (σ a : ℝ) < σ b := by exact_mod_cast h
  have hp := pow_pos hφ0 (kendallTau σ 1)
  nlinarith [mul_pos (mul_pos hp (sub_pos.2 hφ1)) (sub_pos.2 hlt)]

/-- **For $0 < \varphi < 1$ and items $a < b$, the mean rank of $a$ is less than that of $b$ under
the weights $\varphi^d$.** Rankings $\sigma$ of $n$ items carry the weights $\varphi^{d(\sigma)}$,
with $d$ the Kendall distance to the identity, and $Z$ is the sum of all the weights. The sum of
$\varphi^{d(\sigma)} \sigma(a)$ over all rankings, divided by $Z$, is less than the same sum for
$b$. So ordering the items by their mean ranks, as the Borda count does, recovers the centre.

Source: derived here. -/
theorem mean_rank_lt (hφ0 : 0 < φ) (hφ1 : φ < 1) {a b : Fin n} (hab : a < b) :
    (∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * (σ a : ℝ)) /
        ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 <
      (∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * (σ b : ℝ)) /
        ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 := by
  have hZ : 0 < ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 :=
    sum_pos (fun σ _ => pow_pos hφ0 _) univ_nonempty
  suffices h : ∀ k : ℕ, ∀ a b : Fin n, (b : ℕ) = a + k + 1 →
      ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * (σ a : ℝ) <
        ∑ σ : Equiv.Perm (Fin n), φ ^ kendallTau σ 1 * (σ b : ℝ) by
    rw [Fin.lt_def] at hab
    exact div_lt_div_of_pos_right (h (b - a - 1) a b (by omega)) hZ
  intro k
  induction k with
  | zero => intro a b hab; exact sum_rank_lt hφ0 hφ1 hab
  | succ k ih =>
    intro a b hab
    exact (ih a ⟨a + k + 1, by omega⟩ rfl).trans (sum_rank_lt hφ0 hφ1 (by simp; omega))

end Cslib.MachineLearning.MallowsRanking
