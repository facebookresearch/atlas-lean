/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Failure probability under anonymous volunteer recommendations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.VolunteerFailureCap
open Finset

/-- **Obedience in an anonymous volunteer lottery.** A mass $p_k$ selects $k$ out of $n$ players
uniformly to volunteer. A successful project benefits everyone by $B$ and a volunteer pays $c$. The
project succeeds if and only if at least one player volunteers; in each unilateral deviation all
other players obey. The two expressions are the unconditioned gains from disobeying a volunteer or
abstain recommendation, multiplied by $n$. An empty recommendation cell imposes no constraint.
Counts beyond the population are not used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks about independent play;
Definition 7.2.3, p. 143, tests obedience. The anonymous correlated count model is defined here. -/
def Obeys (n : ℕ) (B c : ℝ) (p : ℕ → ℝ) :=
  (∑ k ∈ range (n + 1), p k * k * (if k=1 then c - B else c)) ≤ 0 ∧
    (∑ k ∈ range (n + 1), p k * ((n : ℝ) - k) * (if k=0 then B - c else -c)) ≤ 0

/-- **Count-moment obedience tests.** Write $M$ for the expected volunteer count. With
positive population and total probability one, the two obedience conditions are exactly
$cM≤Bp_1$ and $nBp_0≤c(n-M)$. Only the mean and the probabilities of zero and one
volunteers matter for these tests. No independence of recommendations is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, p. 143, uses unconditioned
weighted deviation gains. The volunteer moment characterization is proved here. -/
theorem moments (n : ℕ) (B c : ℝ) (p : ℕ → ℝ) (pos : 0 < n)
    (mass : (∑ k ∈ range (n + 1), p k) = 1) :
    let M := ∑ k ∈ range (n + 1), p k * k
    Obeys n B c p ↔ c * M ≤ B * p 1 ∧ (n : ℝ) * B * p 0 ≤ c * (n - M) := by
  intro M
  have one (k : ℕ) : p k * k * (if k=1 then c - B else c) =
      c * (p k * k) - (if k=1 then B * p 1 else 0) := by
    split_ifs with h; · subst k; push_cast; ring
    ring
  have zero (k : ℕ) : p k * ((n : ℝ) - k) * (if k=0 then B - c else -c) =
      (if k=0 then (n : ℝ) * B * p 0 else 0) - c * (n * p k - p k * k) := by
    split_ifs with h; · subst k; simp; ring
    ring
  dsimp [Obeys]; simp_rw [one, zero, sum_sub_distrib,← mul_sum, sum_sub_distrib,← mul_sum, mass]
  simp only [sum_ite_eq', mem_range, show 1 < n + 1 by omega,
    show 0 < n + 1 by omega, ite_true, mul_one]
  constructor <;> rintro ⟨h, j⟩ <;> constructor <;> linarith

/-- **Sharp maximum probability that nobody volunteers.** For $n≥2$, $0<c<B$, and a
probability law on the counts $0,\ldots,n$, the largest obedient failure probability is
$c(n-1)/(nB-c)$. It is attained by mixing failure with a single uniformly chosen volunteer.
At equality every count at least two has probability zero; the two remaining count masses
are determined. This optimizes over correlated recommendations, not independent mixing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, describes volunteer payoffs.
The sharp correlated failure bound and equality support are proved here. -/
theorem maximum (n : ℕ) (two : 2 ≤ n) (B c : ℝ) (cp : 0 < c) (lt : c < B) :
    let N := (n : ℝ); let z := c * (N - 1) / (N * B - c)
    let law := fun p : ℕ → ℝ => (∀ k ≤ n, 0 ≤ p k) ∧ (∑ k ∈ range (n + 1), p k)=1 ∧ Obeys n B c p
    IsGreatest {v : ℝ | ∃ p, law p ∧ p 0=v} z ∧
      ∀ p, law p → p 0=z → ∀ k ≤ n, 2 ≤ k → p k=0 := by
  intro N z law; have big : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast two
  have bp := cp.trans lt
  have den : 0 < N * B - c := by nlinarith [mul_nonneg (by linarith : 0 ≤ N - 1) bp.le]
  have zid : z * (N * B - c)=c * (N - 1) := div_mul_cancel₀ _ den.ne'
  have nz : 0 ≤ z := div_nonneg (mul_nonneg cp.le (by linarith)) den.le
  have zz : z ≤ 1 := (div_le_one den).2 (by
    nlinarith [mul_nonneg (by linarith : 0 ≤ N) (sub_nonneg.mpr lt.le)])
  let q := fun k : ℕ => if k=0 then z else if k=1 then 1 - z else 0
  have sum (f : ℕ → ℝ) : (∑ k ∈ range (n + 1), q k * f k) = z * f 0 + (1 - z) * f 1 := by
    have ev (k) : q k * f k = (if k=0 then z * f 0 else 0)+
        (if k=1 then (1 - z) * f 1 else 0) := by
      dsimp [q]; split_ifs <;> grind
    simp_rw [ev, sum_add_distrib]; simp [show 1 < n + 1 by omega]
  have mass : (∑ k ∈ range (n + 1), q k)=1 := by simpa using sum (fun _ => 1)
  have bounds (p) (h : law p) : let M := ∑ k ∈ range (n + 1), p k * k
      1 - p 0 ≤ M ∧ N * B * p 0 ≤ c * (N - M) := by
    intro M; refine ⟨?_, ((moments n B c p (by omega) h.2.1).1 h.2.2).2⟩
    have per (k) (hk : k ∈ range (n + 1)) : p k - (if k=0 then p 0 else 0) ≤ p k * k := by
      split_ifs with eq; · subst k; simp
      have tk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_nonneg (h.1 k (by simpa using hk)) (sub_nonneg.mpr tk)]
    have t := sum_le_sum per; rw [sum_sub_distrib, h.2.1] at t; simpa using t
  constructor
  · refine ⟨⟨q,⟨?_, mass, (moments n B c q (by omega) mass).2 ?_⟩, by simp [q]⟩, ?_⟩
    · intro k _; dsimp [q]; split_ifs <;> linarith
    · rw [sum]; simp [q];
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr zz)]
    · rintro v ⟨p, h, rfl⟩; obtain ⟨m, b⟩ := bounds p h; apply (le_div_iff₀ den).2
      nlinarith [mul_le_mul_of_nonneg_left m cp.le]
  · intro p h eq k kn kk; obtain ⟨m, b⟩ := bounds p h
    let d := fun i : ℕ => p i * (i : ℝ) - p i + (if i=0 then p 0 else 0)
    have nn (i) (hi : i ∈ range (n + 1)) : 0 ≤ d i := by
      dsimp [d]; split_ifs with z; · subst i; simp
      have vi : 1 ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      nlinarith [mul_nonneg (h.1 i (by simpa using hi)) (sub_nonneg.mpr vi)]
    have s := single_le_sum nn (mem_range.mpr (show k<n + 1 by omega))
    have cpM := mul_le_mul_of_nonneg_left s cp.le
    dsimp [d] at cpM; rw [sum_add_distrib, sum_sub_distrib, h.2.1] at cpM
    simp only [ite_eq_right (show k ≠ 0 by omega), add_zero, sum_ite_eq', mem_range,
      Nat.zero_lt_succ, ite_true] at cpM; rw [eq] at b cpM
    have K : 2 ≤ (k : ℝ) := by exact_mod_cast kk
    by_contra no; have pk := lt_of_le_of_ne (h.1 k kn) (Ne.symm no)
    nlinarith [mul_pos (mul_pos cp pk) (by linarith : 0 < (k : ℝ) - 1)]

end MathlibExt.GameTheory.VolunteerFailureCap
