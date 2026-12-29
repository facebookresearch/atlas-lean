/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The nearest obedient coupling for two coordination recommendations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarginalCoordinationDistance

/-- **Obedience at fixed binary marginals.** Let $p,q$ be the probabilities of a first-action
recommendation to row and column, and $z$ the probability both are first. The joint masses,
in first-first, first-second, second-first and second-second order, are $z,p-z,q-z,1-p-q+z$.
Row receives $1-a$ and $a$ at the two agreements; column receives $1-b$ and $b$. Mismatches
pay zero. The four deviation inequalities below are unconditional, so an unused signal
requires no division by its probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 7.2.1, p. 142, and Remark 7.2.4,
pp. 143–144, provide the coordination model and linear tests. This parameterization is local. -/
def Obedient (p q a b z : ℝ) :=
  0 ≤ z ∧ 0 ≤ p - z ∧ 0 ≤ q - z ∧ 0 ≤ 1 - p - q + z ∧
    a * (p - z) ≤ (1 - a) * z ∧ (1 - a) * (q - z) ≤ a * (1 - p - q + z) ∧
    b * (q - z) ≤ (1 - b) * z ∧ (1 - b) * (p - z) ≤ b * (1 - p - q + z)

/-- **All obedient couplings with the given marginals.** With first-action probabilities
$p,q$ and normalized diagonal rewards, the permitted overlaps form a single interval. Its
upper end is $\min(p,q)$. Its lower end is the greatest of the six numbers $0,p+q-1,ap$,
$q-a(1-p),bq,p-b(1-q)$. The first two ensure the joint law is nonnegative; the last four
ensure compliance with each signal. Reversed endpoints mean the prescribed marginals cannot
be implemented by an obedient joint distribution.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, pp. 143–144,
test the four possible switches. This fixed-marginal interval is derived here. -/
theorem interval (p q a b z : ℝ) : Obedient p q a b z ↔
    z ∈ Set.Icc (max (max 0 (p + q - 1)) (max (max (a * p) (q - a * (1 - p)))
      (max (b * q) (p - b * (1 - q))))) (min p q) := by
  simp only [Obedient, Set.mem_Icc, max_le_iff, le_min_iff]; constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨h1, by linarith⟩,⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      by linarith, by linarith⟩
  · rintro ⟨⟨⟨h1, h2⟩,⟨h3, h4⟩, h5, h6⟩, h7, h8⟩
    exact ⟨h1, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩

/-- **Least total variation needed for obedience.** For marginals in $[0,1]$ and binary
coordination rewards, assume the feasible interval $[L,U]$ is nonempty. Starting from the
independent recommendations with overlap $pq$, every change of overlap by $d$ changes total
variation by $2|d|$. The unique closest obedient distribution has overlap $\max(L,pq)$,
and costs $2\max(0,L-pq)$. If the independent law is already obedient no change is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 7.2.1, p. 142, contrasts coordinated and
independent play. The sharp distance at prescribed marginals and uniqueness are proved here. -/
theorem nearest (p q a b : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let L := max (max 0 (p + q - 1))
      (max (max (a * p) (q - a * (1 - p))) (max (b * q) (p - b * (1 - q))))
    let U := min p q; let z₀ := max L (p * q)
    let tv := fun z : ℝ => (|z - p * q|+|(p - z) - p * (1 - q)|+|(q - z) - (1 - p) * q|+
      |(1 - p - q + z) - (1 - p) * (1 - q)|) / 2
    L ≤ U → Obedient p q a b z₀ ∧ tv z₀ = 2 * max 0 (L - p * q) ∧
      ∀ z, Obedient p q a b z → tv z₀ ≤ tv z ∧ (tv z=tv z₀ ↔ z=z₀) := by
  intro L U z₀ tv ok
  have cap : p * q ≤ U := le_min (by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2)])
    (by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hp.2)])
  have eq (z : ℝ) : tv z = 2*|z - p * q| := by
    dsimp [tv]; rw [show p - z - p * (1 - q) = -(z - p * q) by ring,
      show q - z - (1 - p) * q = -(z - p * q) by ring,
      show 1 - p - q + z - (1 - p) * (1 - q)=z - p * q by ring, abs_neg]; ring
  refine ⟨(interval ..).2 ⟨le_max_left .., max_le ok cap⟩, ?_, ?_⟩
  · rw [eq]; dsimp only [z₀]; rcases le_total L (p * q) with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self, abs_zero]
    · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
  · intro z hz; have zl : L ≤ z := ((interval ..).1 hz).1
    rw [eq, eq]; dsimp only [z₀]; rcases le_total L (p * q) with h | h
    · rw [max_eq_right h, sub_self, abs_zero]; constructor
      · linarith [abs_nonneg (z - p * q)]
      · constructor
        · intro tie; have val : |z - p * q| = 0 := by linarith
          exact sub_eq_zero.mp (abs_eq_zero.mp val)
        · rintro rfl; simp
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (h.trans zl))]
      constructor
      · linarith
      · constructor <;> intro eq <;> linarith

end MathlibExt.GameTheory.MarginalCoordinationDistance
