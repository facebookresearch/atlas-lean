/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import MathlibExt.ControlTheory.StateSpace.Discrete

/-!
# Discrete-time state growth bound

If the powers of the state map obey `‖(A^k) x‖ ≤ M * ρ^k * ‖x‖` and the
inputs obey `‖u k‖ ≤ K * r^k`, then for every rate `q` strictly above
`ρ` and `r` the trajectory obeys
`‖x k‖ ≤ M * (‖x0‖ + ‖B‖ * K / q) * (1 + k) * q^k`. The factor `1 + k`
covers the case where the two rates coincide.
-/

@[expose] public section

namespace ControlTheory

namespace StateSpaceCoeffs

/-- Growth bound for the discrete trajectory. If every power of `A`
satisfies `‖(A^k) x‖ ≤ M * ρ^k * ‖x‖`, the inputs satisfy
`‖u k‖ ≤ K * r^k`, and `q` strictly exceeds both rates, then
`‖x k‖ ≤ M * (‖x0‖ + ‖B‖ * K / q) * (1 + k) * q^k`. The factor `1 + k`
covers the case where the two rates coincide. -/
theorem dtTraj_growth {𝕜 X U Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (S : StateSpaceCoeffs 𝕜 X U Y) (u : ℕ → U) (x0 : X)
    {M K ρ r q : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hpow : ∀ (k : ℕ) (x : X), ‖(S.A ^ k) x‖ ≤ M * ρ ^ k * ‖x‖)
    (hu : ∀ k : ℕ, ‖u k‖ ≤ K * r ^ k)
    (hqρ : ρ < q) (hqr : r < q) (k : ℕ) :
    ‖S.dtTraj u x0 k‖ ≤ M * (‖x0‖ + ‖S.B‖ * K / q) * (1 + k) * q ^ k := by
  have hq : 0 < q := hρ.trans_lt hqρ
  have hD : 0 ≤ ‖S.B‖ * K / q := by positivity
  have hfirst : ‖(S.A ^ k) x0‖ ≤ M * (‖x0‖ + ‖S.B‖ * K / q) * q ^ k :=
    calc ‖(S.A ^ k) x0‖ ≤ M * ρ ^ k * ‖x0‖ := hpow k x0
      _ ≤ M * q ^ k * (‖x0‖ + ‖S.B‖ * K / q) := by
          gcongr
          exact le_add_of_nonneg_right hD
      _ = M * (‖x0‖ + ‖S.B‖ * K / q) * q ^ k := by ring
  have hterm : ∀ j ∈ Finset.range k, ‖(S.A ^ (k - 1 - j)) (S.B (u j))‖
      ≤ M * (‖x0‖ + ‖S.B‖ * K / q) * q ^ k := by
    intro j hj
    have hexp : k = k - 1 - j + j + 1 := by
      have hjk := Finset.mem_range.mp hj
      omega
    calc ‖(S.A ^ (k - 1 - j)) (S.B (u j))‖
        ≤ M * ρ ^ (k - 1 - j) * ‖S.B (u j)‖ := hpow _ _
      _ ≤ M * q ^ (k - 1 - j) * (‖S.B‖ * (K * q ^ j)) := by
          gcongr
          exact S.B.le_opNorm_of_le ((hu j).trans (by gcongr))
      _ = M * (‖S.B‖ * K / q) * q ^ (k - 1 - j + j + 1) := by
          rw [pow_succ, pow_add]
          field_simp
      _ ≤ M * (‖x0‖ + ‖S.B‖ * K / q) * q ^ k := by
          rw [← hexp]
          gcongr
          exact le_add_of_nonneg_left (norm_nonneg _)
  rw [dtTraj_closedForm]
  refine (norm_add_le_of_le hfirst (norm_sum_le_of_le _ hterm)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end StateSpaceCoeffs

end ControlTheory
