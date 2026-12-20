/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import MathlibExt.Geometry.Manifold.MorseTheory
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import MathlibExt.Geometry.Manifold.MorseLemma

/-!
# The Morse lemma in a chart

We transport the Morse lemma in $\mathbb{R}^n$ to a finite-dimensional real normed space $E$ of
dimension $n$ and then to the charts of a smooth manifold $M$ without boundary modelled on $E$.

* A smooth function $u$ on an open subset of $E$ with a nondegenerate critical point $z_0$ can be
  written near $z_0$ as $u = u(z_0) + Q_k \circ \psi$, where $\psi \colon E \to \mathbb{R}^n$ is a
  local diffeomorphism at $z_0$ with $\psi(z_0) = 0$ and
  $Q_k(x) = -x_1^2 - \dots - x_k^2 + x_{k+1}^2 + \dots + x_n^2$.
* Extended charts of $M$ are local diffeomorphisms, and a point where the differential of a smooth
  function $g \colon M \to \mathbb{R}$ vanishes is a critical point of every local representative
  $g \circ e^{-1}$.
* Combining the two: if the local representative of $g$ in an extended chart $e$ has a
  nondegenerate critical point at $e(p)$, then $g = g(p) + Q_k \circ \psi \circ e$ on an open
  neighbourhood of $p$, and $\psi \circ e$ is a local diffeomorphism at $p$.

## Strategy

Identify $E$ with $\mathbb{R}^n$ by a linear isomorphism $T$ and translate $z_0$ to the origin. A
smooth bump function turns $w \mapsto u(z_0 + T^{-1} w)$ into a smooth function on all of
$\mathbb{R}^n$ that agrees with it near the origin; the critical point and the nondegeneracy of
the Hessian carry over, so the Morse lemma in $\mathbb{R}^n$ applies, and composing its local
diffeomorphism with $z \mapsto T(z - z_0)$ gives $\psi$.

## References

* [J. Milnor, *Morse Theory* (Lemma 2.2)][milnor1963morse]: the Morse lemma.
-/

@[expose] public section

open scoped ContDiff Manifold Topology

namespace MathlibExt.Geometry.Manifold

open MathlibExt.Geometry.Manifold.MorseTheoryWanted MathlibExt.Geometry.Manifold.MorseLemmaWanted

open Set

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Affine maps `z ↦ T0 (z - z0)` onto a Euclidean space are local diffeomorphisms.
private lemma isLocalDiffeomorphAt_affine (n : ℕ)
    (T0 : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (z0 z : E) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun z => T0 (z - z0)) z := by
  have hdiff1 : ContDiff ℝ ∞ (fun z : E => T0 (z - z0)) :=
    T0.contDiff.comp (contDiff_id.sub contDiff_const)
  have hdiff2 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) => z0 + T0.symm w) :=
    contDiff_const.add T0.symm.contDiff
  have hto : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun z => T0 (z - z0)) univ :=
    hdiff1.contMDiff.contMDiffOn
  have hinv : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      (fun w => z0 + T0.symm w) univ :=
    hdiff2.contMDiff.contMDiffOn
  let e : PartialEquiv E (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun z => T0 (z - z0)
      invFun := fun w => z0 + T0.symm w
      source := univ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun _ _ => by
        show z0 + T0.symm (T0 (_ - z0)) = _
        rw [T0.symm_apply_apply, add_sub_cancel]
      right_inv' := fun _ _ => by
        show T0 ((z0 + T0.symm _) - z0) = _
        rw [add_sub_cancel_left, T0.apply_symm_apply] }
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) E
      (EuclideanSpace ℝ (Fin n)) ∞ :=
    PartialDiffeomorph.mk e isOpen_univ isOpen_univ hto hinv
  exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ (mem_univ z)

variable [FiniteDimensional ℝ E]

/-- **The Morse lemma in a finite-dimensional space.** Let $E$ be a real normed space of finite
dimension $n$, let $s \subseteq E$ be open and let $u \colon E \to \mathbb{R}$ be smooth on $s$.
Let $z_0 \in s$ be a critical point of $u$, $Du(z_0) = 0$, at which the Hessian is nondegenerate:
if $D^2u(z_0)(v, w) = 0$ for every $w \in E$, then $v = 0$. Then there are an integer $k \le n$
and a map $\psi \colon E \to \mathbb{R}^n$ that is a smooth local diffeomorphism at $z_0$, with
$\psi(z_0) = 0$ and
$$u(z) = u(z_0) - \psi_1(z)^2 - \dots - \psi_k(z)^2 + \psi_{k+1}(z)^2 + \dots + \psi_n(z)^2$$
for every $z$ in a neighbourhood of $z_0$.

Source: [J. Milnor, *Morse Theory* (Lemma 2.2)][milnor1963morse]. -/
theorem exists_morseQuadratic_normalForm {u : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ∞ u s) {z0 : E} (hz0 : z0 ∈ s) (hcrit : fderiv ℝ u z0 = 0)
    (hnd : ∀ v : E, (∀ w : E, fderiv ℝ (fderiv ℝ u) z0 v w = 0) → v = 0) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E)
      (ψ : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ ψ z0 ∧
        ψ z0 = 0 ∧
          ∀ᶠ z in 𝓝 z0, u z = u z0 + morseQuadratic k (Module.finrank ℝ E) (ψ z) := by
  set T0 : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean with hT0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs z0 hz0
  set R : ℝ := ε / 2 with hR
  have hRpos : 0 < R := by linarith
  have hsub : Metric.closedBall z0 R ⊆ s := by
    intro y hy
    apply hball
    have hle : dist y z0 ≤ R := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at hle
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  obtain ⟨β, hrIn, hrOut⟩ :
      ∃ β : ContDiffBump (0 : E), β.rIn = R / 4 ∧ β.rOut = R / 2 :=
    ⟨⟨R / 4, R / 2, by linarith, by linarith⟩, rfl, rfl⟩
  -- A smooth function on all of `ℝⁿ` agreeing with `w ↦ u (z0 + T0⁻¹ w)` near the origin.
  set ũ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun w => β (T0.symm w) * u (z0 + T0.symm w) with hũ
  have hagree : ∀ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ‖T0.symm w‖ < R / 4 → ũ w = u (z0 + T0.symm w) := by
    intro w hw
    have h1 : β (T0.symm w) = 1 := by
      apply ContDiffBump.one_of_mem_closedBall
      rw [hrIn, Metric.mem_closedBall, dist_zero_right]
      linarith
    change β (T0.symm w) * u (z0 + T0.symm w) = _
    rw [h1, one_mul]
  have hũsmooth : ContDiff ℝ (⊤ : ℕ∞) ũ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hcase : ‖T0.symm w‖ < R
    · have hdist : dist (z0 + T0.symm w) z0 = ‖T0.symm w‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
      have hAmem : z0 + T0.symm w ∈ s :=
        hsub (by rw [Metric.mem_closedBall, hdist]; exact le_of_lt hcase)
      have huAt : ContDiffAt ℝ (⊤ : ℕ∞) u (z0 + T0.symm w) :=
        hu.contDiffAt (hs.mem_nhds hAmem)
      have hA : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => z0 + T0.symm y) :=
        contDiff_const.add T0.symm.contDiff
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => u (z0 + T0.symm y)) w :=
        ContDiffAt.fun_comp w huAt hA.contDiffAt
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => β (T0.symm y)) w :=
        (β.contDiff.comp T0.symm.contDiff).contDiffAt
      have hmul : ContDiffAt ℝ (⊤ : ℕ∞) ũ w := by
        rw [hũ]
        exact h1.mul h2
      exact hmul
    · push Not at hcase
      have hR2 : R / 2 < ‖T0.symm w‖ := by linarith
      have hSopen : IsOpen
          {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | R / 2 < ‖T0.symm y‖} :=
        isOpen_lt continuous_const (T0.symm.continuous.norm)
      have hSmem : {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) |
          R / 2 < ‖T0.symm y‖} ∈ 𝓝 w := hSopen.mem_nhds hR2
      have heq : ũ =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hSmem] with y hy
        have hβ : β (T0.symm y) = 0 := by
          apply ContDiffBump.zero_of_le_dist
          rw [hrOut, dist_zero_right]
          exact le_of_lt hy
        simp [hũ, hβ]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hmem0 : ‖T0.symm (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ < R / 4 := by
    rw [map_zero, norm_zero]
    linarith
  have hSopen : IsOpen
      {w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖T0.symm w‖ < R / 4} :=
    isOpen_lt (T0.symm.continuous.norm) continuous_const
  have h0mem : {w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) |
      ‖T0.symm w‖ < R / 4} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    hSopen.mem_nhds hmem0
  have heq : ũ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))]
      (fun w => u (z0 + T0.symm w)) := by
    filter_upwards [h0mem] with w hw
    exact hagree w hw
  have hũcrit : fderiv ℝ ũ 0 = 0 := by
    rw [heq.fderiv_eq]
    have hu_diff : DifferentiableAt ℝ u z0 :=
      (hu.contDiffAt (hs.mem_nhds hz0)).differentiableAt (by simp)
    have hA : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => z0 + T0.symm w)
        (T0.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) 0 :=
      ((T0.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E).hasFDerivAt).const_add
        z0
    have hcomp : HasFDerivAt
        (u ∘ (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => z0 + T0.symm w))
        (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ) 0 := by
      have hu0 : HasFDerivAt u (fderiv ℝ u z0)
          ((fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => z0 + T0.symm w)
            (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
        simpa using hu_diff.hasFDerivAt
      have h := hu0.comp (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) hA
      rw [hcrit, ContinuousLinearMap.zero_comp] at h
      exact h
    exact hcomp.fderiv
  -- The Hessian at the origin is the Hessian of `u` at `z0` read through `T0⁻¹`.
  have bridge : ∀ a b : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      fderiv ℝ (fderiv ℝ (fun w => u (z0 + T0.symm w))) 0 a b =
        fderiv ℝ (fderiv ℝ u) z0 (T0.symm a) (T0.symm b) := by
    intro a b
    have e1 := iteratedFDeriv_two_apply (𝕜 := ℝ)
      (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => u (z0 + T0.symm w))
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ![a, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1
    have e2 := iteratedFDeriv_two_apply (𝕜 := ℝ) u z0 ![T0.symm a, T0.symm b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2
    rw [← e1, ← e2]
    have hvv : (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => u (z0 + T0.symm w))
        = (fun z => u (z + z0)) ∘ ⇑T0.symm := by
      funext w
      simp only [Function.comp_apply]
      rw [add_comm]
    rw [hvv]
    have hcomp : iteratedFDerivWithin ℝ 2 ((fun z => u (z + z0)) ∘ ⇑T0.symm)
        (⇑T0.symm ⁻¹' (Set.univ : Set E)) 0
        = (iteratedFDerivWithin ℝ 2 (fun z => u (z + z0))
          Set.univ (T0.symm 0)).compContinuousLinearMap fun _ =>
            (↑T0.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) :=
      T0.symm.iteratedFDerivWithin_comp_right _ uniqueDiffOn_univ (Set.mem_univ _) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ, map_zero] at hcomp
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hm : (fun i => (↑T0.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
        →L[ℝ] E) (![a, b] i)) = ![T0.symm a, T0.symm b] := by
      funext i
      fin_cases i <;> simp
    rw [hm]
    have hadd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := u) 2 z0 (0 : E)
    rw [hadd, zero_add]
  have hfd0 : fderiv ℝ (fderiv ℝ ũ) 0
      = fderiv ℝ (fderiv ℝ (fun w => u (z0 + T0.symm w))) 0 := heq.fderiv.fderiv_eq
  have hũnd : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (∀ w, fderiv ℝ (fderiv ℝ ũ) 0 v w = 0) → v = 0 := by
    intro v hv
    have hv0 : T0.symm v = 0 := by
      apply hnd
      intro w'
      have e := hv (T0 w')
      rw [hfd0, bridge v (T0 w'), T0.symm_apply_apply] at e
      exact e
    have hvv : v = T0 (T0.symm v) := (T0.apply_symm_apply v).symm
    rw [hv0, map_zero] at hvv
    exact hvv
  obtain ⟨k, hk, ψ0, hψ0, hψ0_0, U0, hU0open, hU0mem, hform⟩ :=
    morse_lemma ũ hũsmooth hũcrit hũnd
  have hũ0 : ũ 0 = u z0 := by
    rw [hagree 0 hmem0, map_zero, add_zero]
  have hpt : T0 (z0 - z0) = 0 := by rw [sub_self, map_zero]
  refine ⟨k, hk, fun z => ψ0 (T0 (z - z0)), ?_, ?_, ?_⟩
  · have hψ0' : IsLocalDiffeomorphAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ ψ0
        ((fun z => T0 (z - z0)) z0) := by
      change IsLocalDiffeomorphAt _ _ _ ψ0 (T0 (z0 - z0))
      rw [hpt]
      exact hψ0
    exact (isLocalDiffeomorphAt_affine _ T0 z0 z0).comp _ _ hψ0'
  · change ψ0 (T0 (z0 - z0)) = 0
    rw [hpt, hψ0_0]
  · have hcont : Continuous fun z : E => T0 (z - z0) :=
      T0.continuous.comp (continuous_id.sub continuous_const)
    have hU0 : U0 ∈ 𝓝 (T0 (z0 - z0)) := by
      rw [hpt]
      exact hU0open.mem_nhds hU0mem
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hU0,
      Metric.ball_mem_nhds z0 (by linarith : (0 : ℝ) < R / 4)] with z hzU hzball
    rw [Metric.mem_ball, dist_eq_norm] at hzball
    have hnorm : ‖T0.symm (T0 (z - z0))‖ < R / 4 := by
      rw [T0.symm_apply_apply]
      exact hzball
    have hstep := hagree _ hnorm
    rw [T0.symm_apply_apply, show z0 + (z - z0) = z from by abel] at hstep
    have hzU' : T0 (z - z0) ∈ U0 := hzU
    change u z = u z0 + morseQuadratic k (Module.finrank ℝ E) (ψ0 (T0 (z - z0)))
    rw [← hstep, hform _ hzU', hũ0]

end Euclidean

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Extended charts are local diffeomorphisms.** Let $M$ be a smooth manifold without boundary
modelled on a real normed space $E$, and let $e \colon M \to E$ be the extended chart of $M$ at a
point $c$. Then $e$ is a smooth local diffeomorphism at every point of its domain. -/
theorem isLocalDiffeomorphAt_extChartAt {c p : M} (hp : p ∈ (extChartAt I c).source) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (extChartAt I c) p := by
  have hto : ContMDiffOn I 𝓘(ℝ, E) ∞ ⇑(extChartAt I c) (extChartAt I c).source := by
    rw [extChartAt_source I c]
    exact contMDiffOn_extChartAt
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ :=
    PartialDiffeomorph.mk (extChartAt I c) (isOpen_extChartAt_source c)
      (isOpen_extChartAt_target c) hto (contMDiffOn_extChartAt_symm c)
  exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hp

/-- **Critical points in a chart.** Let $M$ be a smooth manifold without boundary modelled on a
real normed space $E$, let $g \colon M \to \mathbb{R}$ be smooth and let $e$ be the extended chart
of $M$ at a point $c$. If $p$ lies in the domain of $e$ and the differential of $g$ at $p$
vanishes, then the derivative of the local representative $g \circ e^{-1}$ vanishes at $e(p)$. -/
theorem fderiv_comp_extChartAt_symm_eq_zero {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {c p : M} (hp : p ∈ (extChartAt I c).source) (h : mfderiv I 𝓘(ℝ, ℝ) g p = 0) :
    fderiv ℝ (g ∘ (extChartAt I c).symm) (extChartAt I c p) = 0 := by
  have hxsrc' : p ∈ (chartAt H c).source := by
    rw [← extChartAt_source I c]
    exact hp
  have he_has : HasMFDerivAt I 𝓘(ℝ, E) (⇑(extChartAt I c)) p
      (mfderiv I 𝓘(ℝ, E) (⇑(extChartAt I c)) p) :=
    (mdifferentiableAt_extChartAt hxsrc').hasMFDerivAt
  have hmem : (extChartAt I c) p ∈ (extChartAt I c).target :=
    (extChartAt I c).map_source hp
  have huD : ContDiffOn ℝ ∞ (g ∘ (extChartAt I c).symm) ((extChartAt I c).target) :=
    contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  have hg_diff : DifferentiableAt ℝ (g ∘ (extChartAt I c).symm) ((extChartAt I c) p) :=
    (huD.contDiffAt ((isOpen_extChartAt_target c).mem_nhds hmem)).differentiableAt
      (by simp)
  have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ)
      ((g ∘ (extChartAt I c).symm) ∘ (extChartAt I c)) p _ :=
    hg_diff.hasFDerivAt.hasMFDerivAt.comp p he_has
  have heq : g =ᶠ[𝓝 p] (g ∘ (extChartAt I c).symm) ∘ (extChartAt I c) := by
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hp] with y hy
    exact congrArg g ((extChartAt I c).left_inv hy).symm
  rw [(hcomp.congr_of_eventuallyEq_abuse heq).mfderiv] at h
  have hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, E) (⇑(extChartAt I c)) p) :=
    (isInvertible_mfderiv_extChartAt hp).surjective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v, hv⟩ := hsurj w
  have h1 : (fderiv ℝ (g ∘ ⇑(extChartAt I c).symm) (⇑(extChartAt I c) p))
      ((mfderiv I 𝓘(ℝ, E) ⇑(extChartAt I c) p) v) = 0 := DFunLike.congr_fun h v
  rw [hv] at h1
  simpa using h1

variable [FiniteDimensional ℝ E]

/-- **The Morse lemma in a chart.** Let $M$ be a smooth manifold without boundary modelled on a
real normed space $E$ of finite dimension $n$, let $g \colon M \to \mathbb{R}$ be smooth, let $e$
be the extended chart of $M$ at a point $c$ and let $p$ be a point of its domain. Suppose that the
local representative $u = g \circ e^{-1}$ satisfies $Du(e(p)) = 0$ and that its Hessian at $e(p)$
is nondegenerate: if $D^2u(e(p))(v, w) = 0$ for every $w \in E$, then $v = 0$. Then there are an
integer $k \le n$ and a map $\psi \colon E \to \mathbb{R}^n$, a smooth local diffeomorphism at
$e(p)$ with $\psi(e(p)) = 0$, such that $u = g(p) + Q_k \circ \psi$ near $e(p)$, where
$$Q_k(x) = -x_1^2 - \dots - x_k^2 + x_{k+1}^2 + \dots + x_n^2 .$$
Moreover $\psi \circ e$ is a smooth local diffeomorphism at $p$, and
$g = g(p) + Q_k \circ \psi \circ e$ on an open neighbourhood of $p$.

Source: [J. Milnor, *Morse Theory* (Lemma 2.2)][milnor1963morse]. -/
theorem exists_morseQuadratic_normalForm_extChartAt {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {c p : M} (hp : p ∈ (extChartAt I c).source)
    (hcrit : fderiv ℝ (g ∘ (extChartAt I c).symm) (extChartAt I c p) = 0)
    (hnd : ∀ v : E, (∀ w : E, fderiv ℝ (fderiv ℝ (g ∘ (extChartAt I c).symm))
      (extChartAt I c p) v w = 0) → v = 0) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E)
      (ψ : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ ψ
          (extChartAt I c p) ∧
        ψ (extChartAt I c p) = 0 ∧
        (∀ᶠ z in 𝓝 (extChartAt I c p),
          g ((extChartAt I c).symm z) = g p + morseQuadratic k (Module.finrank ℝ E) (ψ z)) ∧
        IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
          (ψ ∘ extChartAt I c) p ∧
        ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
          ∀ q ∈ U, g q = g p + morseQuadratic k (Module.finrank ℝ E) (ψ (extChartAt I c q)) := by
  have hu : ContDiffOn ℝ ∞ (g ∘ (extChartAt I c).symm) (extChartAt I c).target :=
    contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  obtain ⟨k, hk, ψ, hψ, hψ0, hform⟩ := exists_morseQuadratic_normalForm
    (isOpen_extChartAt_target c) hu ((extChartAt I c).map_source hp) hcrit hnd
  have hgp : (g ∘ (extChartAt I c).symm) (extChartAt I c p) = g p :=
    congrArg g ((extChartAt I c).left_inv hp)
  rw [hgp] at hform
  obtain ⟨t, hts, htopen, hpt⟩ := mem_nhds_iff.mp hform
  refine ⟨k, hk, ψ, hψ, hψ0, hform, (isLocalDiffeomorphAt_extChartAt hp).comp _ _ hψ,
    (extChartAt I c).source ∩ extChartAt I c ⁻¹' t,
    (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) htopen,
    ⟨hp, hpt⟩, ?_⟩
  rintro q ⟨hqs, hqt⟩
  have hq : (g ∘ (extChartAt I c).symm) (extChartAt I c q) =
      g p + morseQuadratic k (Module.finrank ℝ E) (ψ (extChartAt I c q)) := hts hqt
  rw [← hq]
  exact (congrArg g ((extChartAt I c).left_inv hqs)).symm

end Chart

end MathlibExt.Geometry.Manifold
