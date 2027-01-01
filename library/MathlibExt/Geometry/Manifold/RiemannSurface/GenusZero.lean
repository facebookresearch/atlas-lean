/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/JacobianChallenge.lean` (leanprover/lean-eval,
https://github.com/leanprover/lean-eval), problem `jacobian_challenge_diffgeo`, at commit
38361be884302c7edce1908c4aef8296eb2cb27e (manifest
`manifests/problems/jacobian_challenge_diffgeo.toml`, rev 1, submitter Kevin Buzzard, status
archived): the statement of `genus_eq_zero_iff_homeo`, with the docstring it had in the wanted
module `WantedExt/Geometry/JacobianChallengeWanted.lean`.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these portions
except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). Changes made: converted each
`@[eval_problem]` theorem into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules, and placed the declarations in the
`MathlibExt.Geometry.JacobianChallengeWanted` namespace. Later change (ATLAS, 2026): the
`theorem_wanted` `genus_eq_zero_iff_homeo` was proved and moved to this module with its name,
statement and docstring unchanged. Source:
https://leanprover.zulipchat.com/#narrow/stream/583336-Autoformalization/topic/Jacobian%20challenge

The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of
`genus_eq_zero_iff_homeo`, the other declarations and the module documentation.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Manifold.RiemannSurfaceGenus

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Compactification.OnePoint.Sphere
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FiniteGeneration
import MathlibExt.AlgebraicTopology.SingularHomology.FirstBettiNumber
import MathlibExt.Geometry.Manifold.RiemannSurface.HarmonicPole
import MathlibExt.Geometry.Manifold.RiemannSurface.Multiplicity
import MathlibExt.Geometry.Manifold.RiemannSurface.SimplePole
import MathlibExt.Topology.Covering.PeriodHomomorphism
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# Compact Riemann surfaces of genus zero

The genus `RiemannSurface.genus X` of a compact connected Riemann surface `X` is half the dimension
of its first homology with rational coefficients. This file shows that `X` has genus zero if and
only if it is homeomorphic to the unit sphere in `ℝ³`
(`MathlibExt.Geometry.JacobianChallengeWanted.JacobianChallenge.genus_eq_zero_iff_homeo`). Two steps
of the proof are of interest too: the genus is half the rank of the abelianization of the
fundamental group, and `X` has genus zero if and only if it is biholomorphic to the Riemann sphere
`OnePoint ℂ`.

## Proof

Suppose that `X` has genus zero, so that the abelianization of its fundamental group has rank at
most one. Fix a point `p`, and let `u₁` and `u₂` be functions on `X`, harmonic away from `p`, with
the singular parts `Re (1 / z)` and `Re (i / z)` at `p`. Locally they are real parts of holomorphic
functions, whose imaginary parts are determined up to constants. The periods of these imaginary
parts form a homomorphism from the fundamental group of `X` to `ℝ²`. Its image spans at most a line,
so for some real `a` and `b`, not both zero, the periods of `a u₁ + b u₂` vanish. This combination
is then the real part of one function on `X`, holomorphic except for the simple pole
`(a + i b) / z` at `p`, and such a function defines a biholomorphism from `X` to the Riemann sphere.
Conversely, a surface homeomorphic to the sphere is simply connected, so its genus is zero.
-/

public section

open Set Filter Topology Metric InnerProductSpace
open scoped Manifold ContDiff

universe u

/-- Let `P` be a homomorphism from a finitely generated group `G` to a real vector space `V` of
finite dimension greater than the rank of the abelianization of `G`. Then some nonzero linear form
on `V` vanishes on the image of `P`. -/
private lemma exists_linearForm_of_finrank_lt {G V : Type*} [Group G] [Group.FG G] [AddCommGroup V]
    [Module ℝ V] [Module.Finite ℝ V] (P : G →* Multiplicative V)
    (h : Module.finrank ℤ (Additive (Group.Abelianization G)) < Module.finrank ℝ V) :
    ∃ L : V →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ g, L (P g).toAdd = 0 := by
  have hfin : Module.Finite ℤ (Additive (Group.Abelianization G)) := by
    have := Group.fg_of_surjective (Group.Abelianization.surjective_of (G := G))
    exact Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr this)
  let Q : Additive (Group.Abelianization G) →+ V :=
    MonoidHom.toAdditiveLeft (Group.Abelianization.lift P)
  -- the span of the image of `P` has a basis of elements `Q (y b)`, with `y b` independent
  obtain ⟨b, hbQ, hspan, hli⟩ := exists_linearIndependent ℝ (range Q)
  have hS : Submodule.span ℝ (range Q) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ h.not_ge ?_
    choose y hy using fun v : b ↦ hbQ v.2
    have hyli : LinearIndependent ℤ y := by
      refine LinearIndependent.of_comp Q.toIntLinearMap ?_
      have : Q.toIntLinearMap ∘ y = ((↑) : b → V) := funext hy
      rw [this]
      exact hli.restrict_scalars (R := ℤ) fun m n hmn ↦ by simpa using hmn
    have := hli.finite
    have := Fintype.ofFinite b
    rw [Module.finrank_eq_card_basis
      (Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, htop]))]
    exact hyli.fintype_card_le_finrank
  obtain ⟨L, hL, hLS⟩ := Submodule.exists_le_ker_of_lt_top _ hS
  exact ⟨L, hL, fun g ↦ hLS (Submodule.subset_span
    ⟨Additive.ofMul (Group.Abelianization.of g), rfl⟩)⟩

/-- A second countable `T₀` space has the cardinality of a type in the lowest universe. -/
private lemma small_of_secondCountableTopology (X : Type u) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  have h := TopologicalSpace.countable_countableBasis X
  have : Small.{0} (TopologicalSpace.countableBasis X) := Countable.toSmall _
  refine small_of_injective (β := Set (TopologicalSpace.countableBasis X))
    (f := fun x ↦ {s | x ∈ (s : Set X)}) fun x y hxy ↦ ?_
  refine ((TopologicalSpace.isBasis_countableBasis X).inseparable_iff.mpr fun s hs ↦ ?_).eq
  exact Set.ext_iff.mp hxy ⟨s, hs⟩

namespace RiemannSurface

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

section Local

variable [IsManifold 𝓘(ℂ) 1 X]

/-- A holomorphic function with vanishing real part near a point is locally constant there. -/
private lemma eventually_eq_of_re_eq_zero {F : X → ℂ} {q : X}
    (h : ∀ᶠ y in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y ∧ (F y).re = 0) :
    ∀ᶠ y in 𝓝 q, F y = F q := by
  set φ := chartAt ℂ q
  have hq : q ∈ φ.source := mem_chart_source ℂ q
  have hself : φ.symm (φ q) = q := φ.left_inv hq
  have ha : AnalyticAt ℂ (F ∘ φ.symm) (φ q) :=
    analyticAt_comp_comp_symm (e' := chartAt ℂ (F q))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) q)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (F q)) hq (mem_chart_source ℂ _)
      (h.mono fun _ hy ↦ hy.1)
  have hsymm : Tendsto φ.symm (𝓝 (φ q)) (𝓝 q) := by
    simpa [ContinuousAt, hself] using φ.continuousAt_symm (φ.map_source hq)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (ha.eventually_analyticAt.and (hsymm.eventually (h.mono fun _ hy ↦ hy.2)))
  obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_const_of_re_eq_const (f := F ∘ φ.symm) (c₀ := 0)
    (fun z hz ↦ (hball z hz).1) (fun z hz ↦ (hball z hz).2) isOpen_ball
    ((convex_ball _ _).isConnected ⟨_, mem_ball_self hr⟩)
  have hcq : F q = c := by simpa [hself] using hc (φ q) (mem_ball_self hr)
  filter_upwards [φ.open_source.mem_nhds hq,
    (φ.continuousAt hq).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hy'
  simpa [φ.left_inv hy, hcq] using hc (φ y) hy'

/-- A harmonic function on `X` with a simple pole at `p` is locally, near every point `x`, the real
part of a holomorphic function with a simple pole at `p`. -/
private lemma exists_local_holomorphic [T1Space X] {u : X → ℝ} {p : X} {c : ℂ} {h : ℂ → ℝ}
    (hu : ∀ x, x ≠ p → HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hh : HarmonicAt h (chartAt ℂ p p)) (hup : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      u ((chartAt ℂ p).symm z) = (c / (z - chartAt ℂ p p)).re + h z) (x : X) :
    ∃ (W : Set X) (f : X → ℂ), W ∈ 𝓝 x ∧ IsOpen W ∧ (p ∈ W → x = p) ∧
      (∀ y ∈ W, y ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y ∧ (f y).re = u y) ∧
      (x = p → ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ p p) ∧ ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        f ((chartAt ℂ p).symm z) = c / (z - chartAt ℂ p p) + H z) := by
  set φ := chartAt ℂ x with hφ
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have hxt : φ x ∈ φ.target := mem_chart_target ℂ x
  -- a function of the coordinate at `x` is holomorphic on `X` where it is analytic
  have hcomp : ∀ (F : ℂ → ℂ) (y : X), y ∈ φ.source → AnalyticAt ℂ F (φ y) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F ∘ φ) y := fun F y hy hF ↦
    hF.differentiableAt.mdifferentiableAt.comp y
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hy)
  have hdisc : ∀ r > 0, φ.source ∩ φ ⁻¹' ball (φ x) r ∈ 𝓝 x := fun r hr ↦
    (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self hr⟩
  by_cases hxp : x = p
  · subst hxp
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hh.eventually.and ((eventually_nhdsWithin_iff.mp hup).and (φ.open_target.mem_nhds hxt)))
    obtain ⟨H, hH, hHh⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (f := h) (z := φ x) (R := r) fun z hz ↦ (hball z hz).1
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, (fun z ↦ c / (z - φ x) + H z) ∘ φ, hdisc r hr,
      φ.isOpen_inter_preimage isOpen_ball, fun _ ↦ rfl, fun y hy hyx ↦ ?_, fun _ ↦ ?_⟩
    · have hne : φ y ≠ φ x := fun h' ↦ hyx (φ.injOn hy.1 hx h')
      refine ⟨hcomp _ y hy.1 ((analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr hne)).add (hH _ hy.2)), ?_⟩
      have h1 := (hball _ hy.2).2.1 hne
      rw [φ.left_inv hy.1] at h1
      rw [h1, Function.comp_apply, Complex.add_re]
      exact congrArg _ (hHh hy.2)
    · refine ⟨H, hH _ (mem_ball_self hr), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds hxt)] with z hz
      change c / (φ (φ.symm z) - φ x) + H (φ (φ.symm z)) = _
      rw [φ.right_inv hz]
  · have hsymm : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa [ContinuousAt, φ.left_inv hx] using φ.continuousAt_symm hxt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hu x hxp).eventually.and (hsymm.eventually (isOpen_ne.mem_nhds hxp)))
    obtain ⟨F, hF, hFu⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (f := u ∘ φ.symm) (z := φ x) (R := r) fun z hz ↦ (hball z hz).1
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, F ∘ φ, hdisc r hr,
      φ.isOpen_inter_preimage isOpen_ball, fun hp ↦ ?_, fun y hy _ ↦ ?_, fun h' ↦ absurd h' hxp⟩
    · exact absurd (φ.left_inv hp.1) (hball _ hp.2).2
    · refine ⟨hcomp F y hy.1 (hF _ hy.2), ?_⟩
      have h1 : (F (φ y)).re = u (φ.symm (φ y)) := hFu hy.2
      rwa [φ.left_inv hy.1] at h1

end Local

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X]

-- **The genus and the fundamental group.** The genus of a compact connected Riemann surface `X`,
-- that is, a compact connected Hausdorff space with a complex-analytic atlas modelled on `ℂ`, is
-- half the rank of the abelianization of the fundamental group of `X` at any point, rounded down.
private theorem genus_eq_finrank_abelianization_div_two (x : X) :
    genus X =
      Module.finrank ℤ (Additive (Group.Abelianization (FundamentalGroup X x))) / 2 := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  have : Small.{0} X := small_of_secondCountableTopology X
  rw [genus, AlgebraicTopology.finrank_singularHomology_one X x]

/-- A compact connected Riemann surface whose fundamental group has an abelianization of rank at
most one is biholomorphic to the Riemann sphere. -/
private lemma nonempty_diffeomorph_onePoint_of_finrank_le_one (p : X)
    (hrank : Module.finrank ℤ (Additive (Group.Abelianization (FundamentalGroup X p))) ≤ 1) :
    Nonempty (X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (n := ω) (by simp)
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  -- harmonic functions with singular parts `Re (1 / z)` and `Re (i / z)` at `p`
  obtain ⟨u₁, hu₁, h₁, hh₁, hp₁⟩ := exists_harmonicAt_eventually_eq_re_div_add p 1
  obtain ⟨u₂, hu₂, h₂, hh₂, hp₂⟩ := exists_harmonicAt_eventually_eq_re_div_add p Complex.I
  choose W₁ f₁ hxW₁ hW₁ hpW₁ hf₁ hfp₁ using exists_local_holomorphic hu₁ hh₁ hp₁
  choose W₂ f₂ hxW₂ hW₂ hpW₂ hf₂ hfp₂ using exists_local_holomorphic hu₂ hh₂ hp₂
  -- the imaginary parts of the local holomorphic functions differ by locally constant functions
  have hsub : ∀ (W : X → Set X) (f : X → X → ℂ) (u : X → ℝ), (∀ x, IsOpen (W x)) →
      (∀ x, p ∈ W x → x = p) →
      (∀ x, ∀ y ∈ W x, y ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f x) y ∧ (f x y).re = u y) →
      ∀ x x', ∀ q ∈ W x ∩ W x', ∀ᶠ y in 𝓝 q,
        (f x y).im - (f x' y).im = (f x q).im - (f x' q).im := by
    intro W f u hW hp hf x x' q hq
    by_cases hqp : q = p
    · rw [hp x (hqp ▸ hq.1), hp x' (hqp ▸ hq.2)]
      simp
    have hev : ∀ᶠ y in 𝓝 q, (y ∈ W x ∧ y ∈ W x') ∧ y ≠ p :=
      ((hW x).inter (hW x')).eventually_mem hq |>.and (isOpen_ne.mem_nhds hqp)
    have := eventually_eq_of_re_eq_zero (F := fun y ↦ f x y - f x' y) (hev.mono fun y hy ↦
      ⟨(hf x y hy.1.1 hy.2).1.sub (hf x' y hy.1.2 hy.2).1, by
        rw [Complex.sub_re, (hf x y hy.1.1 hy.2).2, (hf x' y hy.1.2 hy.2).2, sub_self]⟩)
    filter_upwards [this] with y hy
    simpa using congrArg Complex.im hy
  -- some combination of the two families of imaginary parts has no periods
  obtain ⟨P, hP⟩ := FundamentalGroup.exists_periodHom (U := fun x ↦ W₁ x ∩ W₂ x)
    (fun x ↦ (hW₁ x).inter (hW₂ x))
    (fun x ↦ ⟨x, mem_of_mem_nhds (hxW₁ x), mem_of_mem_nhds (hxW₂ x)⟩)
    (v := fun x y ↦ ((f₁ x y).im, (f₂ x y).im)) (fun x x' q hq ↦ by
      filter_upwards [hsub W₁ f₁ u₁ hW₁ hpW₁ hf₁ x x' q ⟨hq.1.1, hq.2.1⟩,
        hsub W₂ f₂ u₂ hW₂ hpW₂ hf₂ x x' q ⟨hq.1.2, hq.2.2⟩] with y e₁ e₂
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, e₁, e₂]) p
  have := FundamentalGroup.fg_of_chartedSpace ℂ p
  obtain ⟨L, hL, hLP⟩ := exists_linearForm_of_finrank_lt P (by simpa using by omega)
  obtain ⟨V, hV⟩ := (hP L.toAddMonoidHom).mp hLP
  set a : ℝ := L (1, 0)
  set b : ℝ := L (0, 1)
  have hLab : ∀ s t : ℝ, L (s, t) = a * s + b * t := fun s t ↦ by
    have : ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm s, mul_comm t]
  have hab : (a + b * Complex.I : ℂ) ≠ 0 := fun h ↦ hL (by
    have h1 : a = 0 := by simpa using congrArg Complex.re h
    have h2 : b = 0 := by simpa using congrArg Complex.im h
    refine LinearMap.ext fun v ↦ ?_
    rw [← Prod.mk.eta (p := v), hLab, h1, h2]
    simp)
  -- so the corresponding function is the real part of one meromorphic function `F`
  set F : X → ℂ := fun y ↦ ((a * u₁ y + b * u₂ y : ℝ) : ℂ) + Complex.I * (V y : ℂ)
  have hF : ∀ x, ∀ y ∈ W₁ x ∩ W₂ x, y ≠ p → F y = a * f₁ x y + b * f₂ x y +
      Complex.I * ((V y - (a * (f₁ x y).im + b * (f₂ x y).im) : ℝ) : ℂ) := by
    intro x y hy hyp
    simp only [F, ← (hf₁ x y hy.1 hyp).2, ← (hf₂ x y hy.2 hyp).2]
    apply Complex.ext <;> simp
  set C : X → ℂ := fun x ↦ Complex.I * ((V x - (a * (f₁ x x).im + b * (f₂ x x).im) : ℝ) : ℂ)
  have hFC : ∀ x, ∀ᶠ y in 𝓝 x, y ≠ p → F y = a * f₁ x y + b * f₂ x y + C x := by
    intro x
    filter_upwards [hxW₁ x, hxW₂ x, hV x x ⟨mem_of_mem_nhds (hxW₁ x), mem_of_mem_nhds (hxW₂ x)⟩]
      with y hy₁ hy₂ hy hyp
    rw [hF x y ⟨hy₁, hy₂⟩ hyp]
    simp only [LinearMap.toAddMonoidHom_coe, hLab] at hy
    rw [hy]
  have hFd : ∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := by
    intro x hx
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y ↦ (a : ℂ) * f₁ x y + (b : ℂ) * f₂ x y + C x) x :=
      ((mdifferentiableAt_const.mul (hf₁ x x (mem_of_mem_nhds (hxW₁ x)) hx).1).add
        (mdifferentiableAt_const.mul (hf₂ x x (mem_of_mem_nhds (hxW₂ x)) hx).1)).add
        mdifferentiableAt_const
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hFC x, isOpen_ne.mem_nhds hx] with y hy hyp using hy hyp
  -- the singular part of `F` at `p` is `(a + i b) / z`
  have hFp : meromorphicOrderAt (F ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = -1 := by
    set z₀ := chartAt ℂ p p
    have hsymm : Tendsto (chartAt ℂ p).symm (𝓝 z₀) (𝓝 p) := by
      simpa [ContinuousAt, z₀, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] using
        (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    obtain ⟨H₁, hH₁, e₁⟩ := hfp₁ p rfl
    obtain ⟨H₂, hH₂, e₂⟩ := hfp₂ p rfl
    let g : ℂ → ℂ := fun z ↦ a + b * Complex.I + (z - z₀) * (a * H₁ z + b * H₂ z + C p)
    have hg : AnalyticAt ℂ g z₀ := by fun_prop
    have heq : ∀ᶠ z in 𝓝[≠] z₀, (F ∘ (chartAt ℂ p).symm) z = (z - z₀) ^ (-1 : ℤ) • g z := by
      filter_upwards [e₁, e₂, mem_nhdsWithin_of_mem_nhds (hsymm.eventually (hFC p)),
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)),
        self_mem_nhdsWithin] with z e₁ e₂ hz hzt hz₀
      have hne : (chartAt ℂ p).symm z ≠ p := fun h ↦ hz₀ (by
        rw [mem_singleton_iff, ← (chartAt ℂ p).right_inv hzt, h])
      have hz₀' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz₀
      rw [Function.comp_apply, hz hne, e₁, e₂, zpow_neg_one, smul_eq_mul]
      field_simp
      ring
    have hm : MeromorphicAt (fun z ↦ (z - z₀) ^ (-1 : ℤ)) z₀ := by fun_prop
    exact (meromorphicOrderAt_eq_int_iff (n := -1)
      ((hm.smul hg.meromorphicAt).congr (EventuallyEq.symm heq))).mpr
      ⟨g, hg, by simpa [g] using hab, heq⟩
  obtain ⟨Φ, -⟩ := exists_diffeomorph_onePoint_of_meromorphicOrderAt_eq_neg_one hFd hFp
  exact ⟨Φ⟩

/-- A compact connected Riemann surface homeomorphic to the sphere has genus zero. -/
private lemma genus_eq_zero_of_homeomorph_sphere
    (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : genus X = 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp)
  have : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X p))) :=
    (Group.Abelianization.surjective_of (G := FundamentalGroup X p)).subsingleton
  rw [genus_eq_finrank_abelianization_div_two p, Module.finrank_zero_of_subsingleton]

-- **Uniformization in genus zero.** A compact connected Riemann surface `X`, that is, a compact
-- connected Hausdorff space with a complex-analytic atlas modelled on `ℂ`, has genus `0` if and
-- only if it is biholomorphic to the Riemann sphere `OnePoint ℂ`.
private theorem genus_eq_zero_iff_nonempty_diffeomorph_onePoint :
    genus X = 0 ↔ Nonempty (X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) := by
  refine ⟨fun h ↦ ?_, fun ⟨Φ⟩ ↦ genus_eq_zero_of_homeomorph_sphere
    (Φ.toHomeomorph.trans (onePointEquivSphereOfFinrankEq (by simp)))⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  rw [genus_eq_finrank_abelianization_div_two p] at h
  exact nonempty_diffeomorph_onePoint_of_finrank_le_one p (by omega)

end RiemannSurface

namespace MathlibExt.Geometry.JacobianChallengeWanted.JacobianChallenge

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) ω X]

/-- **A compact Riemann surface has genus zero iff it is a sphere.** Let $X$ be a compact
Riemann surface, that is, a compact connected Hausdorff space with a complex-analytic atlas
modelled on $\mathbb{C}$. The genus of $X$ is $0$ if and only if $X$ is homeomorphic to the unit
sphere in Euclidean space $\mathbb{R}^3$.

Source:
https://leanprover.zulipchat.com/#narrow/stream/583336-Autoformalization/topic/Jacobian%20challenge
Via leanprover/lean-eval@38361be, problem `jacobian_challenge_diffgeo`. -/
theorem genus_eq_zero_iff_homeo :
    RiemannSurface.genus X = 0 ↔
      Nonempty (X ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨fun h ↦ (RiemannSurface.genus_eq_zero_iff_nonempty_diffeomorph_onePoint.mp h).map fun Φ ↦
    Φ.toHomeomorph.trans (onePointEquivSphereOfFinrankEq (by simp)),
    fun ⟨e⟩ ↦ RiemannSurface.genus_eq_zero_of_homeomorph_sphere e⟩

end MathlibExt.Geometry.JacobianChallengeWanted.JacobianChallenge
