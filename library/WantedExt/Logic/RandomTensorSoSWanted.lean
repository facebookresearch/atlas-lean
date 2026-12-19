/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Logic.FiniteSolutionSetRichness
public import MathlibExt.Logic.RandomTensorSoS

/-!
# Sum-of-squares approximation of random tensor maxima

All probabilities count sign assignments to ordered tuples, not assignments to distinct
monomials. A ratio is tested only on the event of a positive sphere maximum: a single positive
diagonal entry suffices, and the probability of all negative diagonal entries is `2⁻ⁿ`.
-/

public section

namespace RandomTensorSoS

open Filter MvPolynomial MathlibExt.Logic.FiniteSolutionSetRichnessWanted

/-- For a real tensor of order `d ≥ 2` in positive dimension and even `q ≥ d`, the maximum
of the degree-`q` relaxation exists, bounds the sphere maximum from above, and equals the
optimum of the moment SDP. Its variables are the moments up to degree `q`; the matrix indexed
by monomials up to degree `q / 2` must be positive semidefinite, the constant moment must be
one and the sphere equation must have moment zero. Both the variable count and matrix
dimension are at most `n^(Kq)` for an absolute `K` when `n ≥ 2`.

Source: [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of
Random Tensors on the Sphere* (arXiv:1605.00903v2,
§2.2)][bhattiprolu2017tensors] (not read; unverified). -/
public theorem_wanted sphere_relaxation_sdp :
    ∃ K : ℕ, ∀ (n d q : ℕ), 0 < n → 2 ≤ d → Even q → ∀ (hdq : d ≤ q)
      (A : (Fin d → Fin n) → ℝ),
      let rows := degreeMonomials n (q / 2)
      let cols := degreeMonomials n q
      let moment (y : cols → ℝ) (p : MvPolynomial (Fin n) ℝ) := ∑ i : cols, p.coeff i.val * y i
      let M (y : cols → ℝ) : Matrix rows rows ℝ := fun i j =>
        moment y (monomial (i.val + j.val) 1)
      (2 ≤ n → cols.card ≤ n ^ (K * q) ∧ rows.card ≤ n ^ (K * q)) ∧
      ∃ B : ℝ, sphereMax A ≤ B ∧ IsGreatest (sosValues A hdq) B ∧
        IsGreatest {v | ∃ y : cols → ℝ, moment y 1 = 1 ∧ moment y (sphereEquation n q) = 0 ∧
          (M y).PosSemidef ∧ moment y (form A) = v} B

/-- For each order `d ≥ 2`, the probability that the sphere maximum of an independent sign
array is at most `C √(n d log d)` tends to one with dimension, for an absolute constant `C`.

Source: [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of
Random Tensors on the Sphere* (arXiv:1605.00903v2, abstract and §1.1, citing Tomioka and
Suzuki as TS14)][bhattiprolu2017tensors] (not read; unverified). -/
public theorem_wanted sphereMax_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
      Tendsto (fun n : ℕ => signProbability n d fun A =>
        sphereMax A ≤ C * Real.sqrt (n * (d : ℝ) * Real.log d)) atTop (nhds 1)

/-- For every even order `2 ≤ q ≤ n`, except with probability at most `n^(-c)` for large `n`,
the degree-`q` relaxation maximum divided by the positive sphere maximum lies between
`(a n / q)^(q/4 - 1/2)` and `(b n / q)^(q/4 - 1/2)`, and within factors `2^(±Cq)` of
`(n / q)^(q/4 - 1/2)`. The constants are positive and independent of `n` and `q`.

Source: [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of
Random Tensors on the Sphere* (arXiv:1605.00903v2, Theorems 1.1, 5.7 and
5.8)][bhattiprolu2017tensors] (not read; unverified). -/
public theorem_wanted equal_degree_gap :
    ∃ a b C c : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, Even q → 2 ≤ q → q ≤ n →
        1 - (n : ℝ) ^ (-c) ≤ signProbability n q fun A =>
          let e := (q : ℝ) / 4 - 1 / 2
          let m := sphereMax A
          0 < m ∧ ∃ B : ℝ, IsGreatest (sosValues A le_rfl) B ∧
            (a * n / q) ^ e ≤ B / m ∧ B / m ≤ (b * n / q) ^ e ∧
            (2 : ℝ) ^ (-(C * q)) * ((n : ℝ) / q) ^ e ≤ B / m ∧
            B / m ≤ (2 : ℝ) ^ (C * q) * ((n : ℝ) / q) ^ e

/-- For fixed `d ≥ 2` and each even `d ≤ q ≤ n`, with probability tending to one uniformly
in `q`, there is a degree-`q` sum-of-squares certificate of an upper bound `B` whose ratio
to the positive sphere maximum is at most `(C n (log n)^k / q)^(d/4 - 1/2)`. In particular
the exponent is `1/4` for `d = 3`. For even `d`, `B` is the relaxation maximum itself and
the failure probability is at most `n^(-c)` for large `n`, for some `c > 0`.

Source: [V. Bhattiprolu, V. Guruswami and E. Lee, *Sum-of-Squares Certificates for Maxima of
Random Tensors on the Sphere* (arXiv:1605.00903v2, Theorems 1.2, 4.4 and
A.5)][bhattiprolu2017tensors] (not read; unverified). -/
public theorem_wanted higher_degree_certificate (d : ℕ) (hd : 2 ≤ d) :
    ∃ (C : ℝ) (k : ℕ) (ε : ℕ → ℝ), 0 < C ∧ Tendsto ε atTop (nhds 0) ∧
      (Even d → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ε n ≤ (n : ℝ) ^ (-c)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, Even q → ∀ hdq : d ≤ q, q ≤ n →
        1 - ε n ≤ signProbability n d fun A =>
          let m := sphereMax A
          0 < m ∧ ∃ B : ℝ, m ≤ B ∧ HasCertificate A q B ∧
            (Even d → IsGreatest (sosValues A hdq) B) ∧
            B / m ≤ (C * n * Real.log n ^ k / q) ^ ((d : ℝ) / 4 - 1 / 2)

end RandomTensorSoS
