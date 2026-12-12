/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A resident strategy against mixtures of two alternative actions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MixedChallengerMargin

/-- **Payoff against a population with a two-action challenger.** A symmetric game has
one payoff table $A$ for the action of a player against its opponent; the table need not
be a symmetric matrix. Action zero is the resident. A share $e$ of opponents instead mix
actions one and two with probabilities $x,1-x$. The focal player's payoff from action $i$
is its expected table entry against that population. Fractions have their probability
meaning for $e,x∈[0,1]$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, compares a resident
with pure mutant actions. The two-alternative share model is defined here. -/
def pay (A : Fin 3 → Fin 3 → ℝ) (e x : ℝ) (i : Fin 3) :=
  (1 - e) * A i 0 + e * (x * A i 1 + (1 - x) * A i 2)

private theorem criterion (d f c : ℝ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < d * x ^ 2 + c * x * (1 - x) + f * (1 - x) ^ 2) ↔
      0 < d ∧ 0 < f ∧ 0 < c + 2 * Real.sqrt d * Real.sqrt f := by
  constructor
  · intro all; have pd : 0 < d := by simpa using all 1 (by simp)
    have pf : 0 < f := by simpa using all 0 (by simp)
    let s := Real.sqrt d; let t := Real.sqrt f; have ps : 0 < s := Real.sqrt_pos.mpr pd
    have pt : 0 < t := Real.sqrt_pos.mpr pf; have pos := add_pos ps pt
    have ds : s ^ 2=d := Real.sq_sqrt pd.le; have ft : t ^ 2=f := Real.sq_sqrt pf.le
    have z := all (t / (s + t)) ⟨div_nonneg pt.le pos.le, (div_le_one pos).2 (by linarith)⟩
    have h : 1 - t / (s + t)=s / (s + t) := by field_simp; ring
    rw [h,← ds,← ft] at z; change 0 < _ at z
    have eq : s ^ 2 * (t / (s + t)) ^ 2+
        c * (t / (s + t)) * (s / (s + t)) + t ^ 2 * (s / (s + t)) ^ 2 =
        s * t * (c + 2 * s * t) / (s + t) ^ 2 := by field_simp [pos.ne']; ring
    rw [eq] at z
    exact ⟨pd, pf, pos_of_mul_pos_right ((div_pos_iff_of_pos_right (sq_pos_of_pos pos)).1 z)
      (mul_pos ps pt).le⟩
  · rintro ⟨pd, pf, margin⟩ x box
    rcases box.1.eq_or_lt with z|z
    · rw [← z]; simpa using pf
    rcases box.2.eq_or_lt with u|u
    · rw [u]; simpa using pd
    have id : d * x ^ 2 + c * x * (1 - x) + f * (1 - x) ^ 2 =
        (Real.sqrt d * x - Real.sqrt f * (1 - x)) ^ 2+
        (c + 2 * Real.sqrt d * Real.sqrt f) * x * (1 - x) := by
      nlinarith only [congrArg (· * x ^ 2) (Real.sq_sqrt pd.le),
        congrArg (· * (1 - x) ^ 2) (Real.sq_sqrt pf.le)]
    rw [id]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos margin z) (sub_pos.mpr u))

/-- **Exact resistance to all two-action mixtures.** Fix an entry share $e$. Let $K_{ij}$
be the resident's gain over alternative $i$ against a population consisting of residents
with share $1-e$ and pure alternative $j$ with share $e$. Put $d=K_{11}$, $f=K_{22}$ and
$c=K_{12}+K_{21}$. The resident strictly outperforms every two-alternative lottery exactly
when $d,f>0$ and $c+2\sqrt{df}>0$. Positive margins against the two pure alternatives
alone do not suffice. This criterion is at the specified entry share; no conclusion about
unrestricted dynamics is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, states a pure-mutant
test. The exact finite-share mixed comparison is proved here. -/
theorem all_mixtures (A : Fin 3 → Fin 3 → ℝ) (e : ℝ) : let K := fun i j : Fin 3 =>
      (1 - e) * (A 0 0 - A i 0) + e * (A 0 j - A i j)
    let D := fun x => pay A e x 0 - (x * pay A e x 1 + (1 - x) * pay A e x 2)
    (∀ x, D x=K 1 1 * x ^ 2 + (K 1 2 + K 2 1) * x * (1 - x) + K 2 2 * (1 - x) ^ 2) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < D x) ↔ 0 < K 1 1 ∧ 0 < K 2 2 ∧
        0 < K 1 2 + K 2 1 + 2 * Real.sqrt (K 1 1) * Real.sqrt (K 2 2)) := by
  intro K D
  have id (x) : D x = K 1 1 * x ^ 2 + (K 1 2 + K 2 1) * x * (1 - x) + K 2 2 * (1 - x) ^ 2 := by
    dsimp [D, K, pay]; ring
  refine ⟨id, ?_⟩; simp_rw [id]; exact criterion ..

/-- **Explicit interior witness at and below the threshold.** If pure margins are strictly
positive, take weight $\sqrt f/(\sqrt d+\sqrt f)$ on alternative one. The resident payoff
gap there is $\sqrt d\sqrt f(c+2\sqrt d\sqrt f)/(\sqrt d+\sqrt f)^2$. It vanishes at the
threshold and is strictly negative below it, even though neither pure alternative does as
well as the resident. The witness is not asserted to minimize the gap at every parameter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, describes strategy
comparisons. The boundary witness is proved here. -/
theorem witness (d f c : ℝ) (pd : 0 < d) (pf : 0 < f) : let s := Real.sqrt d; let t := Real.sqrt f
    let x := t / (s + t); x ∈ Set.Ioo (0 : ℝ) 1 ∧
      d * x ^ 2 + c * x * (1 - x) + f * (1 - x) ^ 2=s * t * (c + 2 * s * t) / (s + t) ^ 2 := by
  intro s t x; have ps : 0 < s := Real.sqrt_pos.mpr pd; have pt : 0 < t := Real.sqrt_pos.mpr pf
  have pos := add_pos ps pt
  refine ⟨⟨div_pos pt pos, (div_lt_one pos).2 (by linarith)⟩, ?_⟩
  have h : 1 - x=s / (s + t) := by dsimp [x]; field_simp; ring
  rw [h]
  have ds : s ^ 2=d := Real.sq_sqrt pd.le; have ft : t ^ 2=f := Real.sq_sqrt pf.le
  rw [← ds,← ft]; dsimp only [x]; field_simp [pos.ne']; ring

end MathlibExt.GameTheory.MixedChallengerMargin
