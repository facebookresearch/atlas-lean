/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A smooth bijection with a singular derivative

Cubing every coordinate gives a bijection of real coordinate space. Its inverse fails to be
differentiable not only at the origin, but at every point with a zero coordinate. In dimension
zero there is no such coordinate, and the unique inverse is differentiable.
-/

public section

open Function Set Filter
open scoped Topology ContDiff

namespace SingularCubeBijection

variable {n : ℕ}
local notation "E" => (Fin n → ℝ)

private theorem scalar_cube_bijective : Bijective (fun t : ℝ => t ^ 3) := by
  have ho : Odd 3 := ⟨1, rfl⟩
  refine ⟨ho.strictMono_pow.injective, fun y => ?_⟩
  have root (t : ℝ) (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = t := by
    rw [← Real.rpow_mul_natCast ht]; norm_num
  by_cases h : 0 ≤ y
  · exact ⟨y ^ (1 / 3 : ℝ), root y h⟩
  · refine ⟨-((-y) ^ (1 / 3 : ℝ)), ?_⟩
    change (-((-y) ^ (1 / 3 : ℝ))) ^ 3 = y
    rw [ho.neg_pow, root (-y) (by linarith), neg_neg]

/-- **Bijectivity and differential of coordinatewise cubing.**
On $\mathbb R^n$, the map $F(x)_i=x_i^3$ is a smooth bijection, and the $i$th component of
$DF(x)v$ is $3x_i^2v_i$ for all $x,v$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise
8.5.4, p. 58, asks for a continuously differentiable bijection with zero derivative at zero
and suggests generalizing the scalar cube. The coordinatewise choice, its smoothness to every
order and the formula for its differential throughout the space are derived here. -/
theorem cube_properties (n : ℕ) : Bijective (fun x : Fin n → ℝ => x ^ 3) ∧
    ContDiff ℝ ∞ (fun x : Fin n → ℝ => x ^ 3) ∧ ∀ (x v : Fin n → ℝ) (i : Fin n),
      fderiv ℝ (fun w : Fin n → ℝ => w ^ 3) x v i = 3 * x i ^ 2 * v i := by
  refine ⟨Function.Bijective.piMap (fun _ : Fin n => scalar_cube_bijective), by fun_prop,
    fun x v i => ?_⟩
  have H := (hasFDerivAt_id (𝕜 := ℝ) x).pow 3
  rw [show fderiv ℝ (fun w : Fin n → ℝ => w ^ 3) x = _ from H.fderiv]
  simp [nsmul_eq_mul, smul_eq_mul]

/-- **Differentiability locus of the inverse of coordinatewise cubing.**
Let $F(y)_i=y_i^3$ on $\mathbb R^n$, let $x\in\mathbb R^n$, and suppose
$G:\mathbb R^n\to\mathbb R^n$ satisfies $G(F(y))=y$ for all $y$ in some neighbourhood of $x$.
Then $G$ is differentiable at $F(x)$ if and only if every coordinate of $x$ is nonzero. No
continuity assumption on $G$ is needed. A global left inverse, with $G(F(y))=y$ for all $y$, is
a special case.

Source: The singular bijection problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise 8.5.4, p. 58. The
inverse differentiability criterion, including its failure at any zero coordinate, and its
version for a left inverse near $x$ only, are derived here. -/
theorem inverse_differentiableAt_iff {G : E → E} (x : E) (hG : ∀ᶠ y in 𝓝 x, G (y ^ 3) = y) :
    DifferentiableAt ℝ G (x ^ 3) ↔ ∀ i, x i ≠ 0 := by
  obtain ⟨-, hs, hform⟩ := cube_properties n
  -- The coordinatewise cube root `ginv`, built from the cube's order isomorphism, is continuous.
  obtain ⟨e, he⟩ : ∃ e : ℝ ≃o ℝ, ∀ t, e t = t ^ 3 :=
    ⟨StrictMono.orderIsoOfSurjective (fun t : ℝ => t ^ 3) (Odd.strictMono_pow ⟨1, rfl⟩)
      scalar_cube_bijective.2, fun _ => rfl⟩
  have hl : LeftInverse e.symm (fun t : ℝ => t ^ 3) := fun t => by
    change e.symm (t ^ 3) = t
    rw [← he]; exact e.symm_apply_apply t
  obtain ⟨ginv, hginv⟩ : ∃ g : E → E, ∀ y i, g y i = e.symm (y i) :=
    ⟨fun y i => e.symm (y i), fun _ _ => rfl⟩
  have hginv_cube (y : E) : ginv (y ^ 3) = y := funext fun i => by
    rw [hginv, Pi.pow_apply]; exact hl (y i)
  have hcube_ginv (z : E) : (ginv z) ^ 3 = z := funext fun i => by
    rw [Pi.pow_apply, hginv, ← he]; exact e.apply_symm_apply _
  have hcont : Continuous ginv := by
    have : ginv = fun y i => e.symm (y i) := funext fun y => funext fun i => hginv y i
    rw [this]; exact continuous_pi fun i => e.symm.continuous.comp (continuous_apply i)
  constructor
  · intro hd i hi
    let v : E := Pi.single i 1
    have he' : fderiv ℝ (fun w : E => w ^ 3) x v = 0 := by
      ext j; rw [hform]; by_cases hj : j = i
      · subst j; simp [hi]
      · simp [v, hj]
    have hc := hd.hasFDerivAt.comp x ((hs.differentiable (by simp)) x).hasFDerivAt
    have hc' : HasFDerivAt id _ x := hc.congr_of_eventuallyEq (hG.mono fun y hy => hy.symm)
    have heq := congrArg (fun L : E →L[ℝ] E => (L v) i) (hc'.unique (hasFDerivAt_id x))
    simp [ContinuousLinearMap.comp_apply, he', v] at heq
  · intro hx
    -- Near `x ^ 3`, `G` agrees with the coordinatewise cube root.
    have heqv : G =ᶠ[𝓝 (x ^ 3)] ginv := by
      have ht : Tendsto ginv (𝓝 (x ^ 3)) (𝓝 x) := by
        have := hcont.tendsto (x ^ 3); rwa [hginv_cube] at this
      filter_upwards [ht.eventually hG] with z hz
      rwa [hcube_ginv] at hz
    rw [heqv.differentiableAt_iff, differentiableAt_pi]; intro i
    have h := (hasStrictDerivAt_pow 3 (x i)).to_local_left_inverse (by simp [hx i]) (.of_forall hl)
    have hd' : DifferentiableAt ℝ e.symm ((x ^ 3) i) := by
      rw [Pi.pow_apply]; exact h.hasDerivAt.differentiableAt
    have hfun : (fun y : E => ginv y i) = e.symm ∘ fun y : E => y i :=
      funext fun y => hginv y i
    rw [hfun]
    exact DifferentiableAt.comp (g := ⇑e.symm) (x ^ 3) hd'
      (differentiableAt_apply (𝕜 := ℝ) i (x ^ 3))

/-- **A continuously differentiable bijection with zero derivative at the origin.**
For every $n$ there is a continuously differentiable bijection from $\mathbb R^n$ onto itself
whose Fréchet derivative at zero is the zero linear map.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.5, Exercise 8.5.4, p. 58. The coordinatewise cube supplies the witness here. -/
theorem exists_bijective_zero_fderiv (n : ℕ) : ∃ F : (Fin n → ℝ) → Fin n → ℝ,
    Bijective F ∧ ContDiff ℝ 1 F ∧ HasFDerivAt (𝕜 := ℝ) F 0 0 := by
  obtain ⟨hb, hs, hd⟩ := cube_properties n
  refine ⟨_, hb, hs.of_le (by norm_num), ?_⟩
  have hz : fderiv ℝ (fun w : Fin n → ℝ => w ^ 3) 0 = 0 := by
    ext v i; rw [hd]; simp
  exact hz ▸ ((hs.differentiable (by simp)) 0).hasFDerivAt

end SingularCubeBijection
