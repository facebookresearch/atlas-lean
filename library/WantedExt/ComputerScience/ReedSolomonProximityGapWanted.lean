/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ReedSolomon
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

namespace Cslib.CodingTheory.ReedSolomon

open scoped BigOperators

/-- **Proximity gaps and correlated agreement for Reed–Solomon codes.** Over a finite field,
let `α` enumerate distinct evaluation points, with positive length `n`, dimension `1 ≤ k ≤ n`,
and rate `ρ = k / n`. For `l ≥ 1` words and a nonnegative relative radius `δ`, let `p` be the
uniform probability that `∑ r, z ^ r * u r` is within relative Hamming distance `δ` of `code α k`.
If either `δ ≤ (1 - ρ) / 2` and `p > (l - 1) * n / |F|`, or there is `η > 0` such that
`δ ≤ 1 - √ρ - η` and `p > (l - 1) * k² / ((2 * min η (√ρ / 20))⁷ * |F|)`, then there is
one common set of at least `(1 - δ) * n` coordinates on which every word agrees with its
respective codeword.

Source: Eli Ben-Sasson, Dan Carmon, Yuval Ishai, Swastik Kopparty, and Shubhangi Saraf,
*Proximity Gaps for Reed–Solomon Codes*, Journal of the ACM 70(5), 2023, Theorem 1.5 with
the error parameters of Theorem 1.2, DOI 10.1145/3614423. The source's degree-bound parameter
`k + 1` is the dimension `k` here: `code α k` uses polynomials of degree strictly less than `k`.
The probability is the cardinality of the proximity event divided by the field cardinality. -/
public theorem_wanted correlatedAgreement_of_proximity
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k l : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 1 ≤ l)
    (u : Fin l → Fin n → F) (δ : ℝ) (hδ : 0 ≤ δ)
    (hregime :
      let ρ : ℝ := (k : ℝ) / (n : ℝ)
      let p : ℝ :=
        (({z : F | ∃ v : Fin n → F, v ∈ code α k ∧
          (hammingDist (fun i ↦ ∑ r : Fin l, z ^ (r : ℕ) * u r i) v : ℝ) /
            (n : ℝ) ≤ δ} : Set F).ncard : ℝ) / (Fintype.card F : ℝ)
      (δ ≤ (1 - ρ) / 2 ∧ ((l : ℝ) - 1) * (n : ℝ) / (Fintype.card F : ℝ) < p) ∨
        (∃ η : ℝ, 0 < η ∧ δ ≤ 1 - Real.sqrt ρ - η ∧
          ((l : ℝ) - 1) * (k : ℝ) ^ 2 /
            ((2 * min η (Real.sqrt ρ / 20)) ^ 7 * (Fintype.card F : ℝ)) < p)) :
    ∃ S : Finset (Fin n), (1 - δ) * (n : ℝ) ≤ (S.card : ℝ) ∧
      ∃ c : Fin l → Fin n → F, (∀ r, c r ∈ code α k) ∧
        ∀ r, ∀ i ∈ S, u r i = c r i

end Cslib.CodingTheory.ReedSolomon
