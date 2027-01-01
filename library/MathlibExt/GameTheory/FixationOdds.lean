/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Fixation from opposite ends of a finite two-strategy population -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FixationOdds
open Finset Real

/-- **Harmonic fixation profile.** A count moves by one up or down, or stays put. With
$N=n+2$ individuals, states zero and $N$ are absorbing. At state $i+1$, the upward to
downward rate ratio is $\exp(g_i)$ and both rates are positive. The fixation probability
at each interior state is its one-step mean. In terms of successive differences this
relates the right increment to the left one; holding probabilities do not enter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, compares resident
and mutant payoffs. The finite revision profile is defined here. -/
def Harmonic (n : ℕ) (g f : ℕ → ℝ) := f 0=0 ∧ f (n + 2)=1 ∧
  ∀ i ≤ n, f (i + 2) - f (i + 1)=exp (-g i) * (f (i + 1) - f i)

/-- **Fixation odds with no self-play.** At count $i+1$, compare a player of type X and a
player of type Y against uniform opponents other than themselves. In row order X, Y their
payoff table is $(a,b;c,d)$. The log upward/downward rate ratio is $s$ times the X-minus-Y
payoff difference, where $s$ is selection intensity. There is exactly one normalized
harmonic profile on the reachable counts. Its value at one divided by one minus its value
at $N-1$ is
$\exp(s[(N-2)(a-d)+N(b-c)]/2)$. These are fixation probabilities for a single X in a Y
population and a single Y in an X population, respectively. No convergence speed or
infinite-population stability assertion is made.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, uses two-strategy
payoff comparisons. The normalized finite-population fixation ratio is proved here. -/
theorem odds (n : ℕ) (a b c d s : ℝ) :
    let g := fun i : ℕ =>
      s * ((i : ℝ) * a + (n + 1 - (i : ℝ)) * b - ((i : ℝ) + 1) * c - (n - (i : ℝ)) * d) / (n + 1)
    let w := fun k => exp (-(∑ i ∈ range k, g i)); let S := fun t => ∑ k ∈ range t, w k
    let F := fun t => S t / S (n + 2)
    Harmonic n g F ∧ ∀ f, Harmonic n g f → (∀ t ≤ n + 2, f t=F t) ∧
      f 1 / (1 - f (n + 1))=exp (s * ((n : ℝ) * (a - d) + (n + 2) * (b - c)) / 2) := by
  intro g w S F
  have mass : 0 < S (n + 2) := sum_pos (fun _ _ => exp_pos _) (nonempty_range_iff.mpr (by omega))
  have diff k : S (k + 1) - S k=w k := by simp [S, sum_range_succ]
  have step k : w (k + 1)=exp (-g k) * w k := by
    dsimp only [w]; rw [sum_range_succ, neg_add, exp_add, mul_comm]
  have inc k : F (k + 1) - F k=w k / S (n + 2) := by dsimp [F]; rw [← sub_div, diff]
  have harmonic : Harmonic n g F := by
    refine ⟨by simp [F, S], div_self mass.ne', ?_⟩; intro i _; rw [inc, inc, step]; ring
  refine ⟨harmonic, ?_⟩; rintro f ⟨zero, last, law⟩
  have slope k (hk : k ≤ n + 1) : f (k + 1) - f k=w k * f 1 := by
    induction k with
    | zero => simp [w, zero]
    | succ k ih => rw [law k (by omega), ih (by omega), step]; ring
  have profile t (ht : t ≤ n + 2) : f t=S t * f 1 := by
    induction t with
    | zero => simp [S, zero]
    | succ t ih => have eq := slope t (by omega); have prev := ih (by omega)
                   have h := diff t; linear_combination eq + prev - h * f 1
  have endval := profile (n + 2) le_rfl; rw [last] at endval
  have all t (ht : t ≤ n + 2) : f t=F t := by
    dsimp [F]; apply (eq_div_iff mass.ne').2; rw [profile t ht]; linear_combination -S t * endval
  refine ⟨all, ?_⟩
  have pos : 0 < f 1 := by rw [all 1 (by omega)]; simpa [F, S, w] using inv_pos.mpr mass
  have tail := slope (n + 1) le_rfl; rw [last] at tail
  have indices : (∑ i ∈ range (n + 1), (i : ℝ)) * 2=(n : ℝ) * (n + 1) := by
    have z := congrArg (fun q : ℕ => (q : ℝ)) (sum_range_id_mul_two (n + 1))
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sum] at z
    linarith only [z]
  have total : (∑ i ∈ range (n + 1), g i)=s * ((n : ℝ) * (a - d) + (n + 2) * (b - c)) / 2 := by
    let x := a - b - c + d; let y := ((n : ℝ) + 1) * b - c - n * d
    have row i : g i=(s / (n + 1)) * ((i : ℝ) * x + y) := by dsimp [g, x, y]; ring
    simp_rw [row,← mul_sum, sum_add_distrib,← sum_mul, sum_const, card_range, nsmul_eq_mul]
    have ar : (∑ i ∈ range (n + 1), (i : ℝ))=(n : ℝ) * (n + 1) / 2 := by linarith only [indices]
    rw [ar]; push_cast; dsimp [x, y]; field_simp; ring
  rw [tail]; dsimp [w]; rw [total, exp_neg]; field_simp [pos.ne']

end MathlibExt.GameTheory.FixationOdds
