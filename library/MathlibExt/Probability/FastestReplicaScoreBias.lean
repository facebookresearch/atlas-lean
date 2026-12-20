/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Selection bias among independent timed replicas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §2.3.1, Algorithm 2.24, p. 24.
Vadhan uses independent runs for amplification or averaging. Selecting a result solely by
completion time can change its distribution; the resulting score identity is derived here.

The declarations are algebraic. The weights `s i ^ r - s (i + 1) ^ r` in `mean` are the
probabilities that the fastest of `r` runs finishes in bin `i` when `r` is positive, `s` is the
common survival sequence of the replicas (nonincreasing, from `1` at bin `0` to `0` after the last
bin), the replicas are independent, and ties are broken independently of the scores given the
durations; `z i` is then the conditional mean score given the bin. Under the uniform-draw reading
of `bins`, the ticket type must be nonempty.
-/

@[expose] public section
namespace MathlibExt.Probability.FastestReplicaScoreBias
open Finset

/-- **Count replicas finishing first in a time bin.** Let $A$ be a finite type (possibly empty)
and $t : A \to \mathbb{N}$ a duration. For all $r, k \in \mathbb{N}$, the number of maps
$u : \{0,\dots,r-1\} \to A$ such that $t(u_i) \ge k$ for every $i$ but not $t(u_i) \ge k+1$ for
every $i$ equals $N_k^r - N_{k+1}^r$, where $N_j$ is the number of $x \in A$ with $t(x) \ge j$.
For $r = 0$ both sides are zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §2.3.1, Algorithm 2.24, p. 24.
The source repeats runs independently. The fastest-bin distribution for a timed race is
calculated here. -/
theorem bins {A : Type*} [Fintype A] (t : A → ℕ) (r k : ℕ) :
    #{u : Fin r → A | (∀ i, k ≤ t (u i)) ∧ ¬∀ i,k+1 ≤ t (u i)} =
      (#{x | k ≤ t x})^r - (#{x | k+1 ≤ t x})^r := by
  classical
  let U := fun j ↦ univ.filter (fun u : Fin r → A ↦ ∀ i,j ≤ t (u i))
  have count j : (U j).card=(#{x | j ≤ t x})^r := by
    have eq : U j = Fintype.piFinset (fun _ : Fin r ↦ univ.filter (fun x ↦ j ≤ t x)) := by
      ext u; simp [U,Fintype.mem_piFinset]
    rw [eq,Fintype.card_piFinset]; simp
  have sub : U (k+1) ⊆ U k := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,fun i ↦ Nat.le_trans (by omega) ((mem_filter.mp hu).2 i)⟩
  have eq : univ.filter (fun u : Fin r → A ↦ (∀ i,k ≤ t (u i)) ∧ ¬∀ i,k+1 ≤ t (u i)) =
        U k \ U (k+1) := by ext u; simp [U]
  rw [eq,card_sdiff_of_subset sub,count,count]

/-- **Mean score of the first finisher.** For $n, r \in \mathbb{N}$ and real sequences $s, z$,
`mean n r s z` is the sum over the bins $i = 0, \dots, n$ of $z_i (s_i^r - s_{i+1}^r)$. The
sequences are arbitrary; for $r = 0$ every term, hence the sum, is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §2.3.1, Algorithm 2.24, p. 24.
The book averages independent observations. Choosing by duration instead is modeled here. -/
noncomputable def mean (n r : ℕ) (s z : ℕ → ℝ) := ∑ i ∈ range (n+1),z i*(s i^r-s (i+1)^r)

/-- **Bias from adding one replica.** Let $n, r \in \mathbb{N}$ and let $s, z$ be real
sequences with $s_0 = 1$, $s_{n+1} = 0$, $0 \le s_{i+1} \le 1$ for every $i < n$, and
$z_0 \le z_1 \le \dots \le z_n$ (no monotonicity of $s$ is assumed). Then
`mean n (r+1) s z - mean n (r+2) s z` equals
$\sum_{i<n} (z_{i+1} - z_i)\, s_{i+1}^{r+1} (1 - s_{i+1})$; hence
`mean n (r+2) s z ≤ mean n (r+1) s z`, with equality if and only if $z_i = z_{i+1}$ for every
$i < n$ with $0 < s_{i+1} < 1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and error reduction, pp. 22–23; §2.3.1, Algorithm 2.24, p. 24.
The source uses repetitions for error reduction or sample means. This identity and equality case
concern fastest-result selection only. -/
theorem increment (n r : ℕ) (s z : ℕ → ℝ) (start : s 0 = 1) (stop : s (n + 1) = 0)
    (prob : ∀ i ∈ range n, 0 ≤ s (i + 1) ∧ s (i + 1) ≤ 1) (inc : ∀ i ∈ range n, z i ≤ z (i + 1)) :
    let gap := fun i ↦ (z (i+1)-z i)*s (i+1)^(r+1)*(1-s (i+1))
    mean n (r+1) s z-mean n (r+2) s z = ∑ i ∈ range n,gap i ∧
      mean n (r+2) s z ≤ mean n (r+1) s z ∧ (mean n (r+2) s z = mean n (r+1) s z ↔
        ∀ i ∈ range n, 0 < s (i+1) → s (i+1) < 1 → z i=z (i+1)) := by
  intro gap
  have parts (k m : ℕ) : mean k m s z = z 0*s 0^m +
      (∑ i ∈ range k,(z (i+1)-z i)*s (i+1)^m)-z k*s (k+1)^m := by
    induction k with
    | zero => simp [mean]; ring
    | succ k ih => unfold mean at ih ⊢; rw [sum_range_succ,ih,sum_range_succ]; ring
  have form (m : ℕ) : mean n (m+1) s z = z 0 + ∑ i ∈ range n,(z (i+1)-z i)*s (i+1)^(m+1) := by
    rw [parts,start,stop]; simp
  have eq : mean n (r+1) s z-mean n (r+2) s z = ∑ i ∈ range n,gap i := by
    rw [form r,form (r+1),add_sub_add_left_eq_sub,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; dsimp [gap]; rw [pow_succ _ (r+1)]; ring
  have nn i (hi : i ∈ range n) : 0 ≤ gap i := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (inc i hi)) (pow_nonneg (prob i hi).1 _))
    (sub_nonneg.mpr (prob i hi).2)
  refine ⟨eq,sub_nonneg.mp (eq ▸ sum_nonneg nn),?_⟩; constructor
  · intro e i hi l h
    have all := (sum_eq_zero_iff_of_nonneg nn).mp (show ∑ i ∈ range n,gap i=0 by linarith)
    have u := (mul_eq_zero.mp (all i hi)).resolve_right (sub_pos.mpr h).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (pow_pos l _).ne')).symm
  · intro h; have zero : ∑ i ∈ range n,gap i=0 := by
      apply sum_eq_zero; intro i hi; rcases (prob i hi).1.eq_or_lt with a|a
      · simp [gap,← a]
      · rcases (prob i hi).2.lt_or_eq with b|b
        · simp [gap,h i hi a b]
        · simp [gap,b]
    linarith

end MathlibExt.Probability.FastestReplicaScoreBias
