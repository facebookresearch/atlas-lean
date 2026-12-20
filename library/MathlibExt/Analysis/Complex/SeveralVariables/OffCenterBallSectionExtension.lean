/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Holomorphic extension from an off-center ball section

The map $(z,w) \mapsto 3z/(3+w)$ takes the ball of radius $2$ about $(0,1)$ into the disc
of radius $\sqrt{3}$ and fixes the first coordinate on the section $w=0$. Composing with this
map extends any holomorphic function on the disc, regardless of its boundary behavior.

## References

* [Jiří Lebl, *Tasty Bits of Several Complex Variables* (§4.5, Example 4.5.2 and Exercise
  4.5.1, pp. 146–147)][lebl2026scv]
-/

namespace WantedExt.Analysis.OffCenterBallSectionExtensionWanted

-- Express membership using the sum of the squared coordinate distances.
private lemma mem_ball_iff {x : EuclideanSpace ℂ (Fin 2)} :
    x ∈ Metric.ball !₂[0, 1] 2 ↔ ‖x 0‖ ^ 2 + ‖x 1 - 1‖ ^ 2 < 4 := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist (x 0) 0 ^ 2 + dist (x 1) 1 ^ 2 < 2 ^ 2 ↔ _
  norm_num [dist_eq_norm]

-- The squared denominator exceeds the bound from ball membership by a remainder `4 * ‖w‖ ^ 2`.
private lemma denominator_bound {x : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ Metric.ball !₂[0, 1] 2) : 3 * ‖x 0‖ ^ 2 < ‖3 + x 1‖ ^ 2 := by
  have hid (w : ℂ) : ‖3 + w‖ ^ 2 + 3 * ‖w - 1‖ ^ 2 = 12 + 4 * ‖w‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  linarith [mem_ball_iff.mp hx, hid (x 1), sq_nonneg ‖x 1‖]

-- Precomposition with the retraction works for every holomorphic function on the disc.
private lemma exists_extension (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (Real.sqrt 3))) :
    ∃ F : EuclideanSpace ℂ (Fin 2) → ℂ, DifferentiableOn ℂ F (Metric.ball !₂[0, 1] 2) ∧
      ∀ z ∈ Metric.ball 0 (Real.sqrt 3), F !₂[z, 0] = f z := by
  let r (x : EuclideanSpace ℂ (Fin 2)) := 3 * x 0 / (3 + x 1)
  have hn {x : EuclideanSpace ℂ (Fin 2)} (hx : x ∈ Metric.ball !₂[0, 1] 2) : 3 + x 1 ≠ 0 := by
    intro h
    have hb := denominator_bound hx
    rw [h, norm_zero, zero_pow (by decide)] at hb
    linarith [sq_nonneg ‖x 0‖]
  have hcoord (i : Fin 2) : Differentiable ℂ (fun x : EuclideanSpace ℂ (Fin 2) => x i) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable
  have hr : DifferentiableOn ℂ r (Metric.ball !₂[0, 1] 2) := by
    simp only [r, div_eq_mul_inv]
    exact ((hcoord 0).const_mul 3).differentiableOn.mul
      (((hcoord 1).const_add 3).differentiableOn.inv fun _ hx => hn hx)
  refine ⟨f ∘ r, hf.comp hr ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
    simp only [r, norm_div, norm_mul, Complex.norm_ofNat, div_pow, mul_pow]
    rw [div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hn hx)))]
    linarith [denominator_bound hx]
  · intro z _
    change f (3 * z / (3 + 0)) = f z
    rw [add_zero, mul_div_cancel_left₀ _ (by norm_num : (3 : ℂ) ≠ 0)]

public section

/-- **Holomorphic extension from an off-center ball section.** Let
$U = \{(z, w) \in \mathbb{C}^2 : |z|^2 + |w - 1|^2 < 4\}$ be the ball of radius $2$ about
$(0, 1)$ in $\mathbb{C}^2$, let $L = \{w = 0\}$ be the first coordinate axis, and let
$D = \{|z| < \sqrt{3}\}$ be the disc of radius $\sqrt{3}$ in $\mathbb{C}$. The section
$U \cap L$ is $D$ on the first coordinate. If $f$ is holomorphic on $D$ and admits no
holomorphic continuation through any point of the boundary circle $\partial D$ — for every
boundary point and every ball about it, no holomorphic function on that ball agrees with $f$
where they overlap — then there is a holomorphic function $F$ on all of $U$ with
$F(z, 0) = f(z)$ for every $z \in D$.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §4.5,
Example 4.5.2 and Figure 4.6, printed p. 146, which states the slice radius, the failure of
extension by first-coordinate projection, and the existence of an extension
(https://www.jirka.org/scv/scv.pdf#page=146). An explicit construction is posed as an
exercise in Exercise 4.5.1, p. 147; the general sufficient condition for extension is
Theorem 4.5.3, pp. 147–148. -/
theorem off_center_ball_section_extension :
    let U : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball !₂[0, 1] 2
    let L : Set (EuclideanSpace ℂ (Fin 2)) := {x | x 1 = 0}
    let D : Set ℂ := Metric.ball 0 (Real.sqrt 3)
    (U ∩ L = {x | x 1 = 0 ∧ x 0 ∈ D}) ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D →
        (∀ ζ ∈ frontier D, ∀ r : ℝ, 0 < r →
          ¬∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball ζ r) ∧
            Set.EqOn g f (D ∩ Metric.ball ζ r)) →
        ∃ F : EuclideanSpace ℂ (Fin 2) → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z ∈ D, F !₂[z, 0] = f z := by
  refine ⟨?_, fun f hf _ => exists_extension f hf⟩
  ext x
  change (_ ∧ x 1 = 0) ↔ (x 1 = 0 ∧ _)
  rw [and_comm]
  apply and_congr_right
  intro hw
  rw [mem_ball_iff, hw, Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
  norm_num
  constructor <;> intro h <;> linarith

end

end WantedExt.Analysis.OffCenterBallSectionExtensionWanted
