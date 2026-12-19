/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence

/-!
# Average sensitivity of multilinear polynomial thresholds

The cube encodes its signed coordinates using `cubeVal`. For a function with values in
`{−1, 1}`, `boolInfluence_eq_expect_ite_ne` identifies each coordinate influence with the
uniform probability that flipping that coordinate changes the value. Thus `boolTotalInfluence`
is the sum of those probabilities, with no division by the number of coordinates.

The bound stated here is the asymptotic Gotsman–Linial conjecture, in its uniform form with
constant 8.

## References

* OpenAI, *Average sensitivity of polynomial threshold functions*, September 25, 2026,
  Theorem 1 (p. 1) and equation (1): a claimed proof that has not been peer reviewed.
-/

namespace BooleanCube

/-- **Asymptotic Gotsman–Linial conjecture (uniform form, constant 8).** For $1 \le d \le n$ and
$n \ge 1$, a multilinear real polynomial of total degree at most $d$ defines a sign-valued
function on the uniform $n$-cube with average sensitivity at most $8d\sqrt n$.
The sign is $1$ at zero, so the polynomial need not be nonzero at any vertex. A proof is claimed
in OpenAI, *Average sensitivity of polynomial threshold functions* (25 September 2026,
Theorem 1); that manuscript has not been peer reviewed. -/
public theorem_wanted polynomialThreshold_totalInfluence_le {n d : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n) (p : MvPolynomial (Fin n) ℝ)
    (hmultilinear : ∀ a ∈ p.support, ∀ i : Fin n, a i ≤ 1) (hdegree : p.totalDegree ≤ d) :
    let f : BoolCube n → ℝ := fun x =>
      if 0 ≤ MvPolynomial.eval (fun i => cubeVal (x i)) p then 1 else -1
    boolTotalInfluence f ≤ 8 * (d : ℝ) * Real.sqrt (n : ℝ)

end BooleanCube
