/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR

/-!
# The edge tester for monotonicity of Boolean functions

A Boolean function on the cube `BoolCube n` is monotone for the coordinatewise order, with
`false < true`. An edge of the cube is a pair `(x, i)` with `x i = false`; it joins `x` to
`flipCoord x i`, and it is violated by `f` when `f x = true` and `f (flipCoord x i) = false`.
The edge tester picks a uniform edge and rejects when it is violated, so its rejection
probability is the fraction of violated edges. Distances are relative Hamming distances
`boolDist` between the `±1` encodings `cubeVal ∘ f` and `cubeVal ∘ g`, that is, the fraction of
points where `f` and `g` differ.

## References

* O. Goldreich, S. Goldwasser, E. Lehman, D. Ron and A. Samorodnitsky, *Testing Monotonicity*,
  Combinatorica 20(3) (2000), 301–337 (not read; unverified).
* Y. Dodis, O. Goldreich, E. Lehman, S. Raskhodnikova, D. Ron and A. Samorodnitsky,
  *Improved Testing Algorithms for Monotonicity*, RANDOM-APPROX 1999, Lecture Notes in Computer
  Science 1671, Springer (1999), 97–108 (not read; unverified).
* Y. Dodis, O. Goldreich, E. Lehman, S. Raskhodnikova, D. Ron and A. Samorodnitsky,
  *Improved Testing Algorithms for Monotonicity*, Electronic Colloquium on Computational
  Complexity, Report No. 17 (1999), Revision 1, August 31, 1999: Section 2 (the algorithmic
  schema and the remark that `Θ(1/δ)` repetitions give a tester) and Section 3.2 (the binary
  case after Lemma 6, a lower bound `ε_M(f)/n` on the detection probability of the edge test).
  This report is the full version of the RANDOM-APPROX 1999 paper above.
-/

namespace BooleanCube

/-- **The edge tester for monotonicity of Boolean functions.** For `f : BoolCube n → Bool`, let
the rejection rate be the number of violated edges `(x, i)` (those with `x i = false`,
`f x = true` and `f (flipCoord x i) = false`) divided by the number of edges `(x, i)` with
`x i = false`. Then:

1. a monotone `f` has rejection rate `0`;
2. if every monotone `g : BoolCube n → Bool` is at relative distance at least `ε` from `f`,
   then the rejection rate of `f` is at least `ε / n`;
3. there is a constant `C` such that, for every `ε > 0` and every `f` at relative distance at
   least `ε` from every monotone function, `k` independent repetitions of the edge test with
   `k ≥ C n / ε` reject with probability `1 - (1 - rate)^k` at least `2/3`.

The relative distance between `f` and `g` is `boolDist (cubeVal ∘ f) (cubeVal ∘ g)`, the fraction
of points where they differ. With `n = 0` there are no edges and the rate is `0`.

Source: O. Goldreich, S. Goldwasser, E. Lehman, D. Ron and A. Samorodnitsky, *Testing
Monotonicity*, Combinatorica 20(3) (2000), 301–337 (not read; unverified); Y. Dodis,
O. Goldreich, E. Lehman, S. Raskhodnikova, D. Ron and A. Samorodnitsky, *Improved Testing
Algorithms for Monotonicity*, RANDOM-APPROX 1999, LNCS 1671 (1999), 97–108 (not read;
unverified). Its full version, ECCC Report No. 17 (1999), Revision 1, derives the bound
`ε_M(f)/n` and the resulting `O(n/ε)` tester in Section 3.2, the binary case following
Lemma 6, with the repetition count of Section 2. -/
public theorem_wanted edge_tester_monotonicity :
    let rate : (n : ℕ) → (BoolCube n → Bool) → ℝ := fun n f =>
      ((Finset.univ.filter fun p : BoolCube n × Fin n =>
          p.1 p.2 = false ∧ f p.1 = true ∧ f (flipCoord p.1 p.2) = false).card : ℝ) /
        ((Finset.univ.filter fun p : BoolCube n × Fin n => p.1 p.2 = false).card : ℝ)
    let far : (n : ℕ) → (BoolCube n → Bool) → ℝ → Prop := fun n f ε =>
      ∀ g : BoolCube n → Bool, Monotone g →
        ε ≤ boolDist (fun x => cubeVal (f x)) (fun x => cubeVal (g x))
    (∀ (n : ℕ) (f : BoolCube n → Bool), Monotone f → rate n f = 0) ∧
      (∀ (n : ℕ) (f : BoolCube n → Bool) (ε : ℝ), far n f ε → ε / n ≤ rate n f) ∧
      ∃ C : ℝ, ∀ (n : ℕ) (f : BoolCube n → Bool) (ε : ℝ), 0 < ε → far n f ε →
        ∀ k : ℕ, C * n / ε ≤ k → (2 : ℝ) / 3 ≤ 1 - (1 - rate n f) ^ k

end BooleanCube
