/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.CurrentFluctuationSymmetry
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Ring

/-!
# Legendre-transform symmetry for chord currents

Reflecting the tilt about half the affinity vector pairs the terms of two suprema.
The shift between paired terms is finite even when the suprema are infinite.
-/

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [Nonempty Ω]

/-- **Legendre-transform symmetry for chord currents.** In a valid Schnakenberg network on a
finite nonempty state space, fix any initial state `ω₀`. Write `A l` for the affinity of the
fundamental cycle of chord `l`. For every real chord-current vector `α`, the extended-real
supremum `H(α) = sup_λ [Q(λ) − λ · α]` satisfies `H(−α) = H(α) + A · α`. Wherever finite,
this gives `H(−α) − H(α) = A · α`. No maximizer or probability decay estimate is required.

Source: [D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg
network theory* (arXiv:cond-mat/0512254v3, §III, p. 7, (39), p. 11, (72) and
(73))][andrieux2006currentsv3]. Equation (39) gives the chord symmetry. Equations (72)
and (73) give the transform convention and the corresponding relation for grouped currents. -/
public theorem SchnakenbergNetwork.H_neg (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (ω₀ : Ω) (α : ι → ℝ) :
    M.H ω₀ (-α) = M.H ω₀ α + ((∑ l, M.affinity hM.isTree l * α l : ℝ) : EReal) := by
  have bound (β : ι → ℝ) :
      M.H ω₀ (-β) ≤ M.H ω₀ β + ((∑ l, M.affinity hM.isTree l * β l : ℝ) : EReal) := by
    rw [M.H_eq_iSup, M.H_eq_iSup]
    refine iSup_le fun lam => ?_
    let μ : ι → ℝ := fun l => M.affinity hM.isTree l - lam l
    have hμ := le_iSup (fun v : ι → ℝ => ((M.Q ω₀ v - ∑ l, v l * β l : ℝ) : EReal)) μ
    refine le_trans ?_ (add_le_add hμ le_rfl)
    rw [← EReal.coe_add]
    apply le_of_eq
    congr 1
    rw [(Q_symm M hM lam).2 ω₀]
    simp only [μ, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib]
    ring
  refine le_antisymm (bound α) ?_
  refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp ?_
  simpa only [neg_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, EReal.coe_neg,
    sub_eq_add_neg] using bound (-α)

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
