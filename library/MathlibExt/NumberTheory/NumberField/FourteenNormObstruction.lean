/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# A sharp obstruction to division by the norm at fourteen

## References

* Keith Conrad, [*Remarks about Euclidean domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), §5, Theorem 5.8 and its proof, p. 9.
-/

namespace Zsqrtd

/-- **A division that cannot decrease the absolute norm.** In $\mathbb Z[\sqrt{14}]$, the
least absolute norm among all remainders on dividing $1+\sqrt{14}$ by $2$ is $5$, attained
at the quotient $-1$. Since $|N(2)|=4$, this ring is not norm-Euclidean.

Source: K. Conrad, [*Remarks about Euclidean
domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), §5, Theorem 5.8, p. 9,
for the obstruction modulo $8$ and $7$. Sharpness, attained at quotient $-1$ (remainder
$3+\sqrt{14}$), is derived here. -/
public theorem fourteen_least_remainder_norm :
    let x := (⟨1,1⟩ : ℤ√(14 : ℤ))
    (∀ q, 5 ≤ |(x - 2*q).norm|) ∧ |(x - 2*(-1)).norm| = 5 ∧ |(2 : ℤ√(14 : ℤ)).norm| = 4 := by
  refine ⟨fun q ↦ ?_, by decide, by decide⟩
  let a := 1 - 2*q.re
  let b := 1 - 2*q.im
  let n := a^2 - 14*b^2
  have he : ((⟨1,1⟩ : ℤ√(14 : ℤ)) - 2*q).norm = n := by
    rw [two_mul, norm_def]; change _ = (1 - 2*q.re)^2 - 14*(1 - 2*q.im)^2
    simp only [re_sub, re_add, im_sub, im_add]; ring
  rw [he]
  have h₈ : n ≡ 3 [ZMOD 8] := by
    apply (ZMod.intCast_eq_intCast_iff n 3 8).mp
    dsimp [n,a,b]; push_cast
    exact (by decide : ∀ u v : ZMod 8, (1-2*u)^2 - 14*(1-2*v)^2 = 3) _ _
  have h₇ : n ≠ 3 := by
    intro h
    have hc := congrArg (fun z : ℤ ↦ (z : ZMod 7)) h
    dsimp [n] at hc; push_cast at hc
    have h14 : (14 : ZMod 7) = 0 := by decide
    rw [h14, zero_mul, sub_zero] at hc
    exact (by decide : ∀ u : ZMod 7, u^2 ≠ 3) _ hc
  change n % 8 = 3 at h₈
  by_contra! H; obtain ⟨Hl, Hu⟩ := abs_lt.mp H; omega

end Zsqrtd
