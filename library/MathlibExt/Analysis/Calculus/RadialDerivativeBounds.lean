/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Radial derivative bounds and continuity at a single point

Bounds along all lines through the origin control increments based at the origin. They give
no such uniform control along lines based elsewhere.
-/

@[expose] public section

open Set Filter Function
open scoped Topology

namespace RadialDerivative

/-- **Continuity at the origin from a uniform upper bound on radial derivatives.**
Let $f:E\to\mathbb R$ on a real normed space. If, for every unit vector $u$, the function
$t\mapsto f(tu)$ is differentiable on the real line with derivative at most $M$, then
$|f(x)-f(0)|\le M\|x\|$ for all $x$, and $f$ is continuous at zero. Both orientations of each
line are included in the hypothesis.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.6(a), p. 50. The bound for each increment and the extension from the Euclidean
plane to a real normed space are derived here. -/
theorem continuousAt_zero_of_radial_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {M : ℝ} (hd : ∀ u : E, ‖u‖ = 1 → Differentiable ℝ (fun t : ℝ => f (t • u)))
    (hM : ∀ u : E, ‖u‖ = 1 → ∀ t : ℝ, deriv (fun s : ℝ => f (s • u)) t ≤ M) :
    (∀ x, |f x - f 0| ≤ M * ‖x‖) ∧ ContinuousAt f 0 := by
  have H (x : E) : |f x - f 0| ≤ M * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
    let g := fun t : ℝ => f (t • u)
    have hB (t : ℝ) : ‖deriv g t‖ ≤ M := by
      have Hneg := hM (-u) (by simpa using hu) (-t)
      have H := ((hd u hu (- -t)).hasDerivAt.comp (-t) (hasDerivAt_neg (-t)))
      have hneg : HasDerivAt (fun s : ℝ => f (s • -u)) (-deriv g t) (-t) := by
        convert H using 1
        · funext z; simp
        · simp [g]
      rw [hneg.deriv] at Hneg
      exact abs_le.mpr ⟨by linarith, hM u hu t⟩
    have hh := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd u hu z) (fun t _ => hB t) (mem_univ (0 : ℝ)) (mem_univ ‖x‖)
    simpa [g, u, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx), Real.norm_eq_abs] using hh
  refine ⟨H, ?_⟩
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun x => abs_nonneg _) H
  have h : Continuous (fun x : E => M * ‖x‖) := by fun_prop
  simpa only [norm_zero, mul_zero] using h.continuousAt.tendsto (x := (0 : E))

private abbrev active (p : ℝ × ℝ) := p.1 ≠ 0 ∧ ¬Irrational (p.2 / p.1)

/-- **A dominant-coordinate function selected by rational slope.**
For $(x,y)$ with $x\ne0$ and rational $y/x$, set $F(x,y)$ equal to $x$ when $|y|\le|x|$, and to
$y$ otherwise. Set $F=0$ at all remaining points. In particular its value at the origin is zero.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.6(b), p. 50. This explicit construction is given here for the requested example.
-/
noncomputable def rationalSlopeDominantCoord (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p.1 ≠ 0 ∧ ¬Irrational (p.2 / p.1) then (if |p.2| ≤ |p.1| then p.1 else p.2) else 0

open Classical in
private lemma example_eq (p : ℝ × ℝ) : rationalSlopeDominantCoord p =
    if active p then (if |p.2| ≤ |p.1| then p.1 else p.2) else 0 := rfl

open Classical in
private theorem abs_example (p : ℝ × ℝ) :
    |rationalSlopeDominantCoord p| = if active p then ‖p‖ else 0 := by
  classical
  by_cases h : active p
  · simp only [example_eq, ite_eq_left h, Prod.norm_def, Real.norm_eq_abs]
    split_ifs with hy
    · rw [max_eq_left hy]
    · rw [max_eq_right (le_of_not_ge hy)]
  · simp [example_eq, h]

private theorem homogeneous (t : ℝ) (p : ℝ × ℝ) :
    rationalSlopeDominantCoord (t • p) = t * rationalSlopeDominantCoord p := by
  classical
  by_cases ht : t = 0
  · simp [ht, rationalSlopeDominantCoord]
  have ha : active (t • p) ↔ active p := by
    change (t * p.1 ≠ 0 ∧ ¬Irrational (t * p.2 / (t * p.1))) ↔ _
    rw [mul_div_mul_left _ _ ht]
    simp [active, ht]
  have hb : |(t • p).2| ≤ |(t • p).1| ↔ |p.2| ≤ |p.1| := by
    change |t * p.2| ≤ |t * p.1| ↔ _
    simp only [abs_mul, mul_le_mul_iff_right₀ (abs_pos.mpr ht)]
  simp only [example_eq, ha, hb]
  split_ifs <;> simp

/-- **Bounded velocities along all lines through the origin.**
For the rational-slope function $F$ defined by taking the larger-magnitude coordinate on
nonvertical rational slopes and zero elsewhere, the derivative of $t\mapsto F(tu)$ exists at
every real $t$ and equals $F(u)$. If $u=(x,y)$ obeys $x^2+y^2\le1$, this derivative has
absolute value at most one. Ties between coordinates are resolved by choosing $x$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.6(b), p. 50. The linear restrictions and uniform bound are verified here for the
explicit example. The exercise's unit vectors, with $x^2+y^2=1$, are a special case of the bound
on the closed unit disc proved here. -/
theorem example_radial_deriv (u : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rationalSlopeDominantCoord (s • u)) (rationalSlopeDominantCoord u) t ∧
      (u.1 ^ 2 + u.2 ^ 2 ≤ 1 → |rationalSlopeDominantCoord u| ≤ 1) := by
  constructor
  · simp only [homogeneous]; simpa using (hasDerivAt_id t).mul_const (rationalSlopeDominantCoord u)
  · intro h
    rw [abs_example]; split_ifs
    · rw [Prod.norm_def, max_le_iff]; simp only [Real.norm_eq_abs, abs_le]
      constructor <;> constructor <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    · norm_num

private def slopeMap (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.1 * q.2)
private lemma slope_dense : DenseRange slopeMap := by
  apply (dense_compl_singleton (0 : ℝ) |>.prod (dense_univ : Dense (univ : Set ℝ))).mono
  intro p h
  refine ⟨(p.1, p.2/p.1), Prod.ext rfl ?_⟩
  change p.1 * (p.2 / p.1) = p.2
  have hx : p.1 ≠ 0 := h.1
  field_simp

private lemma dense_slopes (S : Set ℝ) (hS : Dense S) :
    Dense {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2/p.1 ∈ S} := by
  apply (slope_dense.dense_image (show Continuous slopeMap by unfold slopeMap; fun_prop)
    ((dense_compl_singleton (0 : ℝ)).prod hS)).mono
  rintro _ ⟨⟨x,m⟩, ⟨hx,hm⟩, rfl⟩
  have hx' : x ≠ 0 := hx
  change x ≠ 0 ∧ x*m/x ∈ S
  simpa [hx', mul_div_cancel_left₀] using hm

private theorem agree_at (s : Set (ℝ × ℝ)) {p : ℝ × ℝ} (hs : p ∈ closure s)
    {f g : (ℝ × ℝ) → ℝ} (hf : ContinuousWithinAt f s p) (hg : ContinuousWithinAt g s p)
    (he : EqOn f g s) : f p = g p := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hs
  apply tendsto_nhds_unique (f := f) (l := 𝓝[s] p) hf
  exact hg.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y hy using (he hy).symm)

/-- **The origin is the unique continuity point of the radial example.**
For the rational-slope function $F$ equal to the larger-magnitude signed coordinate (the first
in a tie) on nonvertical rational slopes and zero elsewhere, $F$ is continuous at $p$ if and
only if $p=(0,0)$. Thus no other point of the plane is a continuity point.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.6, p. 50. The continuity classification is proved here for the explicit example
solving part (b). -/
theorem example_continuousAt_iff (p : ℝ × ℝ) :
    ContinuousAt rationalSlopeDominantCoord p ↔ p = 0 := by
  classical
  constructor
  · intro hc
    have hf := hc.abs
    have hA : Dense {z | active z} := by
      simpa [active, Irrational] using dense_slopes (range ((↑) : ℚ → ℝ)) Rat.denseRange_cast
    have hB := dense_slopes _ dense_irrational
    have h₁ := agree_at _ (hA p) hf.continuousWithinAt
      continuous_norm.continuousAt.continuousWithinAt (fun z hz => by
      change |rationalSlopeDominantCoord z| = ‖z‖
      rw [abs_example, ite_eq_left (show active z from hz)])
    have h₂ := agree_at _ (hB p) hf.continuousWithinAt
      (continuousAt_const (y := (0 : ℝ))).continuousWithinAt (fun z hz => by
      change |rationalSlopeDominantCoord z| = 0
      rw [abs_example, ite_eq_right (fun ha => ha.2 hz.2)])
    exact norm_eq_zero.mp (h₁.symm.trans h₂)
  · rintro rfl
    have h₀ : rationalSlopeDominantCoord (0 : ℝ × ℝ) = 0 := by simp [rationalSlopeDominantCoord]
    rw [ContinuousAt, h₀, tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (g := fun z : ℝ × ℝ => ‖z‖)
    · intro z; rw [abs_example]; split_ifs <;> simp
    · simpa using (continuous_norm.continuousAt (x := (0 : ℝ × ℝ))).tendsto

/-- **Bounded radial derivatives with discontinuity at every nonzero point.**
There exist a function $f:\mathbb R^2\to\mathbb R$ and a real constant $M$ such that for every
$(x,y)$ with $x^2+y^2=1$ the function $t\mapsto f(xt,yt)$ is differentiable on $\mathbb R$ and
its derivative has absolute value at most $M$ everywhere, yet $f$ is discontinuous at every
point of the plane other than the origin.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.4, Exercise 8.4.6(b), p. 50. -/
theorem exists_bounded_radial_derivatives_discontinuous_off_zero :
    ∃ (f : ℝ × ℝ → ℝ) (M : ℝ), (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      Differentiable ℝ (fun t : ℝ => f (x * t, y * t)) ∧
        ∀ t : ℝ, |deriv (fun s : ℝ => f (x * s, y * s)) t| ≤ M) ∧
      ∀ p ≠ (0 : ℝ × ℝ), ¬ContinuousAt f p := by
  refine ⟨rationalSlopeDominantCoord, 1, ?_, fun p hp hc => hp ((example_continuousAt_iff p).mp hc)⟩
  intro x y hu
  have he (t : ℝ) : (x * t, y * t) = t • (x, y) := Prod.ext (mul_comm ..) (mul_comm ..)
  simp only [he]
  exact ⟨fun t => (example_radial_deriv (x, y) t).1.differentiableAt, fun t => by
    rw [(example_radial_deriv (x, y) t).1.deriv]
    exact (example_radial_deriv (x, y) t).2 hu.le⟩

end RadialDerivative
