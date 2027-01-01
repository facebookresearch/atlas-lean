/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicJury
import Mathlib.Tactic

/-! # Tests for strategic jurors under unanimity

The examples take $n = 3$ jurors with signals of accuracy $p = 4/5$, prior $1/2$, each wanting a
right verdict, under unanimity, where $k = (p / (1 - p))^{1/2} = 2$. Against two sincere jurors, a
juror who sees the signal innocent gains $6/125$ by voting guilty, so sincere voting is not a
symmetric equilibrium. In the responsive symmetric equilibrium that juror votes guilty with
probability $2/7$; an innocent is convicted with probability $27/343$ against $1/125$ under
sincere voting, and a guilty defendant with probability $216/343$ against $64/125$. Every
hypothesis is proved. -/

open MathlibExt.GameTheory.StrategicJury

namespace MathlibExtTest.GameTheory.StrategicJury

-- The root for p = 4/5 and three jurors is 2.
private lemma ratioRoot_eq_two : ratioRoot (4 / 5) 3 = 2 := by
  unfold ratioRoot
  rw [show (4 / 5 : ℝ) / (1 - 4 / 5) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    show (3 - 1 : ℕ) = 2 from rfl]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

-- The mixing probability for p = 4/5 and three jurors is 2/7.
private lemma mixProb_eq_two_sevenths : mixProb (4 / 5) 3 = 2 / 7 := by
  unfold mixProb
  rw [ratioRoot_eq_two]
  norm_num

/-- With $p = 4/5$, against two sincere jurors a juror who sees the signal innocent gains $6/125$
by voting guilty, and sincere voting is not a symmetric equilibrium of three jurors. -/
example : gain (4 / 5) sincere 2 false = 6 / 125 ∧ ¬ IsSymmetricEquilibrium (4 / 5) 3 sincere := by
  refine ⟨?_, fun h => ?_⟩
  · rw [(gain_eq _ _ _).2]
    simp [voteProb, sincere, MathlibExt.Probability.bitWeight]
    norm_num
  · have := (isSymmetricEquilibrium_sincere_iff (by norm_num) (by norm_num) (by norm_num)).1 h
    omega

/-- With $p = 4/5$ and three jurors, the responsive profile, in which a juror who sees the signal
innocent votes guilty with probability $2/7$, is a symmetric equilibrium. -/
example : mixProb (4 / 5) 3 = 2 / 7 ∧ IsSymmetricEquilibrium (4 / 5) 3 (responsive (4 / 5) 3) :=
  ⟨mixProb_eq_two_sevenths,
    (isSymmetricEquilibrium_iff (by norm_num) (by norm_num) (by norm_num) _).2 (Or.inr rfl)⟩

/-- With $p = 4/5$ and three jurors, an innocent is convicted with probability $27/343$ in the
responsive symmetric equilibrium and $1/125$ under sincere voting. -/
example : convictionProb (4 / 5) (responsive (4 / 5) 3) 3 false = 27 / 343 ∧
    convictionProb (4 / 5) sincere 3 false = 1 / 125 := by
  constructor
  · rw [(convictionProb_responsive_false (by norm_num) (by norm_num) (by norm_num)).2.2,
      ratioRoot_eq_two]
    norm_num
  · rw [convictionProb_eq]
    simp [voteProb, sincere, MathlibExt.Probability.bitWeight]
    norm_num

/-- With $p = 4/5$ and three jurors, a guilty defendant is convicted with probability $216/343$ in
the responsive symmetric equilibrium and $64/125$ under sincere voting. -/
example : convictionProb (4 / 5) (responsive (4 / 5) 3) 3 true = 216 / 343 ∧
    convictionProb (4 / 5) sincere 3 true = 64 / 125 := by
  constructor
  · rw [convictionProb_eq]
    simp [voteProb, responsive, MathlibExt.Probability.bitWeight, mixProb_eq_two_sevenths]
    norm_num
  · rw [convictionProb_eq]
    simp [voteProb, sincere, MathlibExt.Probability.bitWeight]
    norm_num

end MathlibExtTest.GameTheory.StrategicJury
