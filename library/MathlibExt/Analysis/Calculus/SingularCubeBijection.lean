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
Suppose $G:\mathbb R^n\to\mathbb R^n$ satisfies $G(F(x))=x$ for all $x$, where
$F(x)_i=x_i^3$. Then $G$ is differentiable at $F(x)$ if and only if every coordinate of $x$
is nonzero. No continuity assumption on $G$ is needed.

Source: The singular bijection problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Exercise 8.5.4, p. 58. The
inverse differentiability criterion, including its failure at any zero coordinate, is derived
here. -/
theorem inverse_differentiableAt_iff {G : E → E} (hG : LeftInverse G (fun x : E => x ^ 3))
    (x : E) : DifferentiableAt ℝ G (x ^ 3) ↔ ∀ i, x i ≠ 0 := by
  obtain ⟨hb, hs, hform⟩ := cube_properties n
  constructor
  · intro hd i hi
    let e : E := Pi.single i 1
    have he : fderiv ℝ (fun w : E => w ^ 3) x e = 0 := by
      ext j; rw [hform]; by_cases hj : j = i
      · subst j; simp [hi]
      · simp [e, hj]
    have hc := hd.hasFDerivAt.comp x ((hs.differentiable (by simp)) x).hasFDerivAt
    have hcomp : G ∘ (fun w : E => w ^ 3) = id := funext hG
    rw [hcomp] at hc
    have heq := congrArg (fun L : E →L[ℝ] E => (L e) i) (hc.unique (hasFDerivAt_id x))
    simp [ContinuousLinearMap.comp_apply, he, e] at heq
  · intro hx
    let g := invFun (fun t : ℝ => t ^ 3)
    have hl : LeftInverse g (fun t : ℝ => t ^ 3) := leftInverse_invFun scalar_cube_bijective.1
    have eq : G = fun y i => g (y i) := by
      funext y i; obtain ⟨t, rfl⟩ := hb.surjective y
      rw [hG]; exact (hl (t i)).symm
    rw [eq, differentiableAt_pi]; intro i
    have h := (hasStrictDerivAt_pow 3 (x i)).to_local_left_inverse (by simp [hx i]) (.of_forall hl)
    exact h.hasDerivAt.differentiableAt.comp (f := fun y : E => y i) (x ^ 3)
      (differentiableAt_apply i (x ^ 3))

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
