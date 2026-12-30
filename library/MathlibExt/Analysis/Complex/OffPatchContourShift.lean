/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Shifting a coefficient contour on an off-patch set -/

open Metric

namespace OffPatch

/-- **Contour shift on the off-patch set.** Let $d \ge 2$ and let $p=(p',p_d)$ have $d$
nonzero complex coordinates. Suppose $K$ is any subset of the torus given by
$|z_i|=|p_i|$ in the first $d-1$ coordinates. Let $0 < r < |p_d| < R$ and let $F$ be
holomorphic on an open set containing the product of $K$ with the closed annulus
$r \le |w| \le R$. For every $z\in K$ and integer $j\ge 0$, the integrals of
$F(z,w)w^{-j-1}$ along the circles centered at zero with radii $r$ and $R$ are equal,
both taken once counterclockwise. The dimension and torus hypotheses specify the
application but are not needed for the fixed-slice argument.

Source: [Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables* (expanded second edition, Cambridge University Press, 2024,
proof of Lemma 10.57, printed pp. 345–346)][pemantle2024acsv] (not read; unverified). -/
public lemma shift {d : ℕ} (_hd : 2 ≤ d) (p : (Fin (d - 1) → ℂ) × ℂ)
    (_hp : ∀ i, p.1 i ≠ 0) (K : Set (Fin (d - 1) → ℂ))
    (_ht : ∀ z ∈ K, ∀ i, ‖z i‖ = ‖p.1 i‖)
    (r R : ℝ) (hr : 0 < r) (hi : r < ‖p.2‖) (ho : ‖p.2‖ < R)
    (F : (Fin (d - 1) → ℂ) × ℂ → ℂ) (U : Set ((Fin (d - 1) → ℂ) × ℂ)) (hu : IsOpen U)
    (hs : K ×ˢ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} ⊆ U) (hf : DifferentiableOn ℂ F U)
    (z : Fin (d - 1) → ℂ) (hz : z ∈ K) (j : ℕ) :
    (∮ w in C(0, r), F (z, w) * w ^ (-(j : ℤ) - 1)) =
      ∮ w in C(0, R), F (z, w) * w ^ (-(j : ℤ) - 1) := by
  have hdiff (w : ℂ) (hw : w ∈ closedBall 0 R \ ball 0 r) :
      DifferentiableAt ℂ (fun v : ℂ => F (z, v) * v ^ (-(j : ℤ) - 1)) w := by
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hw
    have hmem : (z, w) ∈ U := hs ⟨hz, hw.2, hw.1⟩
    have hslice : DifferentiableAt ℂ (fun v : ℂ => (z, v)) w :=
      (differentiableAt_const z).prodMk differentiableAt_id
    have hne : w ≠ 0 := norm_pos_iff.mp (hr.trans_le hw.2)
    exact ((hf.differentiableAt (hu.mem_nhds hmem)).comp w hslice).mul
      (differentiableAt_id.zpow (Or.inl hne))
  symm
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr (hi.trans ho).le
    Set.countable_empty (fun w hw => (hdiff w hw).continuousAt.continuousWithinAt) ?_
  exact fun w hw => hdiff w ⟨ball_subset_closedBall hw.1.1,
    fun h => hw.1.2 (ball_subset_closedBall h)⟩

end OffPatch
