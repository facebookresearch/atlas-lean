/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Tangent spaces of regular level sets

This file identifies tangent vectors to regular real-valued level sets with the kernel of the
derivative, using curves in the level set as the definition of tangent vectors.
-/

@[expose] public section

namespace MetaMathlibExt

open Filter
open scoped Topology

/-- **Velocities of curves in a level set lie in the kernel of the derivative.** Let $E$ be a
real normed space, $c \in \mathbb{R}$, $f : E \to \mathbb{R}$ and $x \in E$. If a curve
$\gamma : \mathbb{R} \to E$ satisfies $\gamma(0) = x$, has derivative $v$ at $0$, and satisfies
$f(\gamma(t)) = c$ for all $t$ in a neighbourhood of $0$, then $Df(x)v = 0$. No differentiability
of $f$ is assumed: if $f$ is not differentiable at $x$, then $Df(x) = 0$ by convention. The usual
statement, for $f$ differentiable at $x$ and a curve lying in the level set for all
$t \in \mathbb{R}$, is a special case.

Proof: If $f$ is not differentiable at $x$, the derivative is zero. Otherwise apply the chain rule
to `f ∘ γ`, then compare its derivative with that of the constant function, which agrees with it
near $0$ by the level-set equation.

Proves `Wanted` entry `levelSet_tangent_vel_of_curve`.

Sources: `Mathlib/docs/undergrad.yaml`, section `Multivariable calculus` /
`Submanifolds of R^n`, entry `tangent space` (unmapped);
J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Theorem 5.12;
stable ref https://en.wikipedia.org/wiki/Tangent_space.
-/
theorem levelSet_tangent_vel_of_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℝ} {x v : E}
    {γ : ℝ → E} (hγ0 : γ 0 = x) (hγ : HasDerivAt γ v 0)
    (hmem : ∀ᶠ t in 𝓝 0, f (γ t) = c) :
    fderiv ℝ f x v = 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl
  have hcomp : HasDerivAt (fun t => f (γ t)) (fderiv ℝ f x v) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by
      rw [hγ0]
      exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hγ
  have hconst : HasDerivAt (fun t => f (γ t)) 0 0 :=
    (hasDerivAt_const 0 c).congr_of_eventuallyEq hmem
  exact hcomp.unique hconst

/-- **Kernel vectors are velocities of local curves in a level set.** Let $E$ be a real normed
space, not necessarily complete, and let $f : E \to \mathbb{R}$ have a strict derivative $f'$ at
$x \in E$ that is surjective. Then for every $v \in E$ with $f'(v) = 0$ there is a curve
$\varphi : \mathbb{R} \to E$ with $\varphi(0) = x$ and $\varphi'(0) = v$ such that
$f(\varphi(t)) = f(x)$ for all $t$ in some neighbourhood of $0$. The Banach-space case is a
special case.

Proof: Choose $u$ with $f'(u) = 1$ and restrict $f(x + \cdot)$ to the plane spanned by $u$ and
$v$. This plane is finite-dimensional, hence complete, so the implicit function theorem gives a
local curve there tangent to $v$; translate it back by $x$. -/
theorem _root_.HasStrictFDerivAt.exists_levelSet_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x v : E}
    (hf : HasStrictFDerivAt f f' x) (hsurj : Function.Surjective f')
    (hmem : f' v = 0) :
    ∃ φ : ℝ → E, φ 0 = x ∧ HasDerivAt φ v 0 ∧ ∀ᶠ t in 𝓝 0, f (φ t) = f x := by
  obtain ⟨u, hu⟩ := hsurj 1
  let P : Submodule ℝ E := Submodule.span ℝ {u, v}
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  let ι : P →L[ℝ] E := P.subtypeL
  let g : P → ℝ := fun p => f (x + ι p)
  let g' : P →L[ℝ] ℝ := f'.comp ι
  have hg : HasStrictFDerivAt g g' 0 := by
    have hf0 : HasStrictFDerivAt f f' (x + ι 0) := by simpa using hf
    exact hf0.comp (0 : P) (ι.hasStrictFDerivAt.const_add x)
  have huP : u ∈ P := Submodule.subset_span (by simp)
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have hgsurj : Function.Surjective g' := by
    intro r
    refine ⟨r • ⟨u, huP⟩, ?_⟩
    simp [g', ι, hu]
  let w : g'.ker := ⟨⟨v, hvP⟩, by simpa [g', ι] using hmem⟩
  have hrange : g'.range = ⊤ := LinearMap.range_eq_top.2 hgsurj
  let ψ : ℝ → P := fun t => hg.implicitFunction g g' hrange (g 0) (t • w)
  have hψ0 : ψ 0 = 0 := by
    simp [ψ]
  have hψ : HasDerivAt ψ ⟨v, hvP⟩ 0 := by
    have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hcomp :=
      (hg.to_implicitFunction hrange).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    simpa [ψ, Function.comp_def, w] using hcomp
  have hψmem : ∀ᶠ t in 𝓝 0, g (ψ t) = g 0 := by
    have hline : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt, id_eq, zero_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const w).continuousAt
    have hpair : Tendsto (fun t : ℝ => (g 0, t • w)) (𝓝 0) (𝓝 (g 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds hline
    simpa [ψ] using hpair.eventually (hg.map_implicitFunction_eq hrange)
  refine ⟨fun t => x + ι (ψ t), ?_, ?_, ?_⟩
  · simp [hψ0]
  · have h1 : HasDerivAt (fun t => ι (ψ t)) (ι ⟨v, hvP⟩) 0 :=
      ι.hasFDerivAt.comp_hasDerivAt 0 hψ
    simpa [ι] using h1.const_add x
  · filter_upwards [hψmem] with t ht
    simpa [g] using ht

private theorem levelSet_exists_reparametrization (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ HasDerivAt ψ 1 0 ∧ ∀ t, dist (ψ t) 0 < ε := by
  let ψ : ℝ → ℝ := fun t => ε / 2 * Real.arctan (2 * t / ε)
  have hψ0 : ψ 0 = 0 := by
    simp [ψ]
  have hψderiv : HasDerivAt ψ 1 0 := by
    have hinner : HasDerivAt (fun t : ℝ => 2 * t / ε) (2 / ε) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const ε
    have harctan := (Real.hasDerivAt_arctan (2 * 0 / ε)).comp 0 hinner
    have hscaled := harctan.const_mul (ε / 2)
    convert hscaled using 1 <;> simp [ψ, hε.ne']
  refine ⟨ψ, hψ0, hψderiv, ?_⟩
  intro t
  have harctan : |Real.arctan (2 * t / ε)| < 2 := by
    rw [abs_lt]
    constructor
    · calc
        -2 < -(Real.pi / 2) := by linarith [Real.pi_lt_four]
        _ < Real.arctan (2 * t / ε) := Real.neg_pi_div_two_lt_arctan _
    · calc
        Real.arctan (2 * t / ε) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
        _ < 2 := by linarith [Real.pi_lt_four]
  simp only [ψ, Real.dist_eq, sub_zero, abs_mul]
  rw [abs_of_pos (by positivity : 0 < ε / 2)]
  calc
    ε / 2 * |Real.arctan (2 * t / ε)| < ε / 2 * 2 :=
      mul_lt_mul_of_pos_left harctan (by positivity)
    _ = ε := by ring

private theorem levelSet_global_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℝ} {x v : E} {φ : ℝ → E}
    (hφ0 : φ 0 = x) (hφ : HasDerivAt φ v 0)
    (hmem : ∀ᶠ t in 𝓝 0, f (φ t) = c) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ t, f (γ t) = c := by
  rcases Metric.eventually_nhds_iff.mp hmem with ⟨ε, hε, hlocal⟩
  rcases levelSet_exists_reparametrization ε hε with ⟨ψ, hψ0, hψ, hψmem⟩
  refine ⟨φ ∘ ψ, ?_, ?_, ?_⟩
  · change φ (ψ 0) = x
    rw [hψ0]
    exact hφ0
  · have hφ_at : HasDerivAt φ v (ψ 0) := by
      rw [hψ0]
      exact hφ
    simpa using hφ_at.scomp 0 hψ
  · intro t
    exact hlocal (hψmem t)

/-- **Kernel vectors are velocities of curves in a regular level set.** Let $E$ be a real
normed space, not necessarily complete, $f : E \to \mathbb{R}$ a function that is $C^1$ at a point
$x \in E$, $c \in \mathbb{R}$ with $f(x) = c$, and suppose the derivative
$Df(x) : E \to \mathbb{R}$ is surjective. Then for every $v \in E$ with $Df(x)v = 0$ there is a
curve $\gamma : \mathbb{R} \to E$ with $\gamma(0) = x$, $\gamma'(0) = v$ and $f(\gamma(t)) = c$
for all $t \in \mathbb{R}$. The usual statement, for a $C^1$ function on a Banach space, is a
special case.

Proof: Use the implicit function theorem on the finite-dimensional plane spanned by $v$ and a
preimage of $1$ to construct a local curve tangent to the kernel vector, then compose it with a
bounded arctangent reparametrization to obtain a curve on all of `ℝ`
(implicit function theorem, Banach space version:
https://en.wikipedia.org/wiki/Implicit_function_theorem).

Proves `Wanted` entry `levelSet_curve_of_tangent_vel`.

Sources: `Mathlib/docs/undergrad.yaml`, section `Multivariable calculus` /
`Submanifolds of R^n`, entry `tangent space` (unmapped);
J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Theorem 5.12.
-/
theorem levelSet_curve_of_tangent_vel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {c : ℝ} {x v : E}
    (hf : ContDiffAt ℝ 1 f x) (hx : f x = c)
    (hsurj : Function.Surjective (fderiv ℝ f x))
    (hmem : fderiv ℝ f x v = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ t, f (γ t) = c := by
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x) x :=
    hf.hasStrictFDerivAt_fderiv (by norm_num)
  rcases HasStrictFDerivAt.exists_levelSet_curve hstrict hsurj hmem with
    ⟨φ, hφ0, hφ, hφmem⟩
  have hφmemc : ∀ᶠ t in 𝓝 0, f (φ t) = c :=
    hφmem.mono fun _ ht => ht.trans hx
  exact levelSet_global_curve hφ0 hφ hφmemc

end MetaMathlibExt
