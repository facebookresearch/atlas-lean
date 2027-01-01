/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import CSLibExt.Algorithms.Lean.Numerical.DotProductError
public import MathlibExt.Analysis.Numerical.OrderedDotProductError
public import MathlibExt.LinearAlgebra.Matrix.HouseholderQR
public import MathlibExt.LinearAlgebra.Matrix.HouseholderFactorization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Backward stability of Householder QR factorization
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Numerical
open Matrix WithLp Cslib.Algorithms.Lean.FloatingPoint
  Cslib.Algorithms.Lean.FloatingPoint.DotProductError

open scoped Matrix.Norms.Frobenius

namespace Cslib.Algorithms.Lean.FloatingPoint.HouseholderQR

def subcolSeq {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℕ → ℝ :=
  fun t => if h : k + t < m then x ⟨k + t, h⟩ else 0

noncomputable def householderNormFl (p : ℕ) {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  fl p (Real.sqrt (dotFl p (subcolSeq x k) (subcolSeq x k) (m - k)))

noncomputable def householderTargetFl (p : ℕ) {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  if hk : k < m then
    (if x ⟨k, hk⟩ < 0 then 1 else -1) * householderNormFl p x k
  else 0

noncomputable def householderDiffFl (p : ℕ) {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  if hk : k < m then
    fun i => if i.val < k then 0
      else if i.val = k then fl p (x ⟨k, hk⟩ - householderTargetFl p x k)
      else x i
  else fun _ => 0

noncomputable def householderNormalFl (p : ℕ) {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  let y := householderDiffFl p x k
  let t := fl p (Real.sqrt (dotFl p (OrderedDotProductError.extend m y)
    (OrderedDotProductError.extend m y) m))
  fun i => if t = 0 then 0 else fl p (y i / t)

noncomputable def householderUpdateFl (p : ℕ) {m n : ℕ} (u : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if i.val < k ∨ j.val < k then B i j
    else fl p (B i j - fl p (fl p (2 * dotFl p (OrderedDotProductError.extend m u)
      (OrderedDotProductError.extend m (B.col j)) m) * u i))

noncomputable def householderRunFl (p : ℕ) {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ → List (Fin n) → Matrix (Fin m) (Fin n) ℝ × List (Fin m → ℝ)
  | B, [] => (B, [])
  | B, j :: js =>
    let u := householderNormalFl p (B.col j) j.val
    let (B', us) := householderRunFl p (householderUpdateFl p u B j.val) js
    (B', u :: us)

def zeroSubdiagonal {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if j.val < i.val then 0 else B i j

noncomputable def householderAccumFl (p : ℕ) {m : ℕ} :
    List (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ
  | [], Q => Q
  | u :: us, Q => householderUpdateFl p u (householderAccumFl p us Q) 0

/-- **Backward stability of Householder QR factorization.** Let `A ∈ ℝ^{m×n}` with `m ≥ n`
and run Householder QR factorization in `p`-bit binary floating-point arithmetic with unbounded
exponents and unit roundoff `u = 2^{-p}`: each Householder normal is formed from the current
subcolumn with a rounded norm, a sign-chosen rounded target and a rounded normalization, each
trailing update rounds every inner product and every entry operation, and the subdiagonal of the
final factor is explicitly zeroed. There is a universal constant `c ≥ 1`, independent of `p`, `m`,
`n` and `A`, such that when `c m n u < 1` the computed upper trapezoidal factor `Rhat` is the
exact `R`-factor of a columnwise `O(m n u)` perturbation of `A` as `u → 0` for fixed `m,n`:
there exist an exact orthogonal matrix `Qtil` and `dA` with `A + dA = Qtil * Rhat`,
`‖Δa_j‖₂ ≤ γ̃_{mn} ‖a_j‖₂` for every column `j` and `‖dA‖_F ≤ γ̃_{mn} ‖A‖_F`, where
`γ̃_{mn} = γ_{cmn}` is `gamma p (c * m * n)`. Moreover, if `Qhat` is explicitly accumulated
by applying the computed Householder reflectors to the identity in floating point, then
`‖Qhat - Qtil‖_F ≤ √m γ̃_{mn}` and `‖Qhatᵀ Qhat - I‖_F ≤ 2√m γ̃_{mn} + m γ̃_{mn}²`, which is
`O(m^{3/2} n u)` as `u → 0` for fixed `m,n`, independently of the condition number of `A`.

The precision satisfies `1 ≤ p`, as for every bound in the binary model. The computed run is
`householderRunFl`, the accumulation is `householderAccumFl` and the subdiagonal zeroing is
`zeroSubdiagonal`; their structure mirrors the exact run `IsHouseholderRun`.

Source: N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
Chapter 19, Theorem 19.4 and Lemma 19.3, pp. 358–361,
https://doi.org/10.1137/1.9780898718027. -/
theorem_wanted householderQR_backward_stability :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ (p m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (Bf : Matrix (Fin m) (Fin n) ℝ)
        (us : List (Fin m → ℝ)) (Rhat : Matrix (Fin m) (Fin n) ℝ),
        1 ≤ p →
        n ≤ m →
        householderRunFl p A (List.finRange n) = (Bf, us) →
        Rhat = zeroSubdiagonal Bf →
        ((c * m * n : ℕ) : ℝ) * (2 : ℝ) ^ (-(p : ℤ)) < 1 →
        ∃ (Qtil : Matrix (Fin m) (Fin m) ℝ) (dA : Matrix (Fin m) (Fin n) ℝ),
          Qtilᵀ * Qtil = 1 ∧
          Qtil * Qtilᵀ = 1 ∧
          A + dA = Qtil * Rhat ∧
          (∀ i j, j.val < i.val → Rhat i j = 0) ∧
          (∀ j, ‖toLp 2 (dA.col j)‖ ≤ gamma p (c * m * n) * ‖toLp 2 (A.col j)‖) ∧
          ‖dA‖ ≤ gamma p (c * m * n) * ‖A‖ ∧
          ∀ Qhat : Matrix (Fin m) (Fin m) ℝ,
            Qhat = householderAccumFl p us 1 →
            ‖Qhat - Qtil‖ ≤ Real.sqrt (m : ℝ) * gamma p (c * m * n) ∧
              ‖Qhatᵀ * Qhat - 1‖ ≤
                2 * Real.sqrt (m : ℝ) * gamma p (c * m * n) +
                  (m : ℝ) * (gamma p (c * m * n)) ^ 2

end Cslib.Algorithms.Lean.FloatingPoint.HouseholderQR

end
