/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FaceMajorityCoefficient
import Mathlib.Tactic

open MvPolynomial Finset Cslib.CodingTheory.ReedMuller

namespace CSLibExtTest.Coding.FaceMajorityCoefficient

private abbrev B := ZMod 2
private def S : Finset (Fin 4) := {0, 2}
private noncomputable def P : MvPolynomial (Fin 4) B := X 0 * X 2 + X 1 * X 2 + X 0 + 1
private def word (x : Fin 4 → B) : B := x 0 * x 2 + x 1 * x 2 + x 0 + 1
private def noisy (x : Fin 4 → B) : B := if x = 0 then word x + 1 else word x

-- A nonsuccessive pair of free coordinates, with another quadratic and lower-degree terms.
-- One error spoils exactly one of four votes. The three good votes still recover one.
example : P.coeff (Finsupp.indicator S fun _ _ ↦ 1) = 1 ∧
    hammingDist noisy word = 1 ∧ hammingDist (faceParity S noisy) (faceParity S word) = 1 ∧
      faceMajority S noisy = 1 := by
  have hP : P.totalDegree ≤ S.card := by
    have h (i j : Fin 4) : ((X i : MvPolynomial (Fin 4) B) * X j).totalDegree ≤ 2 :=
      (totalDegree_mul ..).trans (by rw [totalDegree_X, totalDegree_X])
    have hc : S.card = 2 := by decide
    rw [hc]
    apply (totalDegree_add ..).trans (max_le _ (by simp))
    apply (totalDegree_add ..).trans (max_le _ (by simp))
    exact (totalDegree_add ..).trans (max_le (h 0 2) (h 1 2))
  have hw : (fun x ↦ eval x P) = word := by funext x; simp [word, P]
  have hdist : hammingDist noisy word = 1 := by decide +kernel
  have hdec := faceMajority_correct P S hP noisy (by rw [hw, hdist]; decide +kernel)
  have hone : faceMajority S noisy = 1 := by decide +kernel
  exact ⟨hdec.symm.trans hone, hdist, by decide +kernel, hone⟩

/-- **An exact tie between two linear codewords.** In dimension three, decode the middle
coordinate coefficient. The received table $x↦x_0x_1$ is at distance two from both zero and
$x↦x_1$, whose coefficients are respectively zero and one. Exactly two of the four face
votes are one; the decoder's tie rule returns zero and so fails if $x_1$ was transmitted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.4, Exercise 13.9, p. 287. It asks for recovery strictly below
half the number of faces. The dimension-three received table at equality, its two tied
coefficients and the decoder’s tie outcome are an example proved here. -/
public theorem tie_at_half :
    let U : Finset (Fin 3) := {1}
    let y := fun x : Fin 3 → ZMod 2 ↦ x 0 * x 1
    hammingDist y (fun _ ↦ 0) = 2 ∧ hammingDist y (fun x ↦ x 1) = 2 ∧
      (univ.filter fun b ↦ faceParity U y b = 1).card = 2 ∧
      faceMajority U y = 0 ∧ faceMajority U (fun x ↦ x 1) = 1 := by decide +kernel

end CSLibExtTest.Coding.FaceMajorityCoefficient
