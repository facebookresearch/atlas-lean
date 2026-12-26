/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import MathlibExt.Analysis.LaplaceTransform.Basic
import MathlibExt.Analysis.LaplaceTransform.ExponentialBound

/-!
# Laplace transform of a causal convolution

For locally Bochner-integrable signals in complex Banach spaces that vanish at negative times
and obey a common almost everywhere bound $M e^{at}$ on $[0,\infty)$, where $M \ge 0$, the two
one-sided Laplace transforms and that of their forward convolution converge for
$\operatorname{Re}s > a$.
The convolution under a continuous complex bilinear map transforms to that map applied to the
input transforms. The proof splits the exponential weight and uses Mathlib's integral of a
convolution (Fubini and translation invariance).

## References

* Martin Vetterli, Jelena Kovačević and Vivek K Goyal, *Foundations of Signal Processing*,
  Cambridge University Press, free version v1.1 (2014), [§4.4.6, Definition 4.12 and Table 4.2,
  pp. 379–380](https://fourierandwavelets.org/FSP_v1.1_2014.pdf#page=370). The table gives the
  scalar convolution rule for the bilateral transform. Here causality identifies the bilateral
  integrals with one-sided integrals; the almost everywhere growth bound and the bilinear
  Banach-space formulation are explicit.
-/

public section

open MeasureTheory Set

namespace MetaMathlibExt

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

-- Apply the pointwise exponential-bound criterion to a representative clipped on the null set.
private theorem laplaceConvergent_of_ae_norm_le_exp {f : ℝ → E} {a M : ℝ} {s : ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M * Real.exp (a * t))
    (hs : a < s.re) : LaplaceConvergent f s := by
  let g (t : ℝ) := if ‖f t‖ ≤ M * Real.exp (a * t) then f t else 0
  have heq : g =ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [hbound] with t ht using ite_eq_left ht
  have hpointwise (t : ℝ) : ‖g t‖ ≤ M * Real.exp (a * t) := by
    dsimp only [g]
    split_ifs with ht
    · exact ht
    · simpa only [norm_zero] using mul_nonneg hM (Real.exp_nonneg (a * t))
  have hg := laplaceConvergent_of_norm_le_exp g a M (hf.congr heq.symm) hM
    (fun t _ ↦ hpointwise t) hs
  unfold LaplaceConvergent at hg ⊢
  exact hg.congr (by filter_upwards [heq] with t ht using congrArg (_ • ·) ht)

-- A causal function agrees almost everywhere with its restriction extended by zero.
private theorem indicator_Ioi_ae_eq_of_causal {V : Type*} [Zero V] {f : ℝ → V}
    (hf : ∀ t < 0, f t = 0) : (Ioi 0).indicator f =ᵐ[volume] f := by
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with t ht
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [indicator_of_notMem (notMem_Ioi.mpr ht.le), hf t ht]
  · exact indicator_of_mem ht _

/-- **Laplace transform of a causal convolution.** Let $B : E \times F \to G$ be continuous
and complex bilinear, where $E$, $F$ and $G$ are complex Banach spaces. Let $h : \mathbb R \to E$
and $x : \mathbb R \to F$ be locally Bochner integrable, vanish at every negative time, and satisfy
$\|h(t)\|, \|x(t)\| \le M e^{a t}$ for Lebesgue-almost every $t \ge 0$, with $M \ge 0$.
For every $s$ with $\operatorname{Re}s > a$, the one-sided transforms of $h$, $x$ and the forward
convolution $y$ converge absolutely, and $\mathcal L y(s) = B(\mathcal L h(s), \mathcal L x(s))$.
Here $y(t) = \int_0^t B(h(u), x(t-u))\,du$ for $t > 0$ (the Bochner integral, totalized to zero
when not integrable), and $y(t) = 0$ for $t \le 0$, agreeing with the zero-length integral at
$t = 0$. Scalar multiplication gives the complex scalar kernel case; the finite-dimensional
matrix-vector action gives $\mathcal L h(s)\,\mathcal L x(s)$ in kernel-then-vector order.

Source: Martin Vetterli, Jelena Kovačević and Vivek K Goyal, *Foundations of Signal Processing*,
free version v1.1 (2014), §4.4.6, Definition 4.12 and Table 4.2, pp. 379–380 (the bilateral
scalar rule; the statement here is its one-sided causal bilinear form). -/
theorem hasLaplace_posConvolution [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) {h : ℝ → E} {x : ℝ → F}
    (hh : LocallyIntegrable h volume) (hx : LocallyIntegrable x volume)
    (hh0 : ∀ t < 0, h t = 0) (hx0 : ∀ t < 0, x t = 0)
    {a M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂volume.restrict (Ici 0),
      ‖h t‖ ≤ M * Real.exp (a * t) ∧ ‖x t‖ ≤ M * Real.exp (a * t))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent h s ∧ LaplaceConvergent x s ∧
      HasLaplace (posConvolution h x (B.bilinearRestrictScalars ℝ ℝ)) s
        (B (laplace h s) (laplace x s)) := by
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖h t‖ ≤ M * Real.exp (a * t) ∧ ‖x t‖ ≤ M * Real.exp (a * t) :=
    ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hbound
  have hhL := laplaceConvergent_of_ae_norm_le_exp
    (hh.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hM
    (hb.mono fun _ ht ↦ ht.1) hs
  have hxL := laplaceConvergent_of_ae_norm_le_exp
    (hx.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hM
    (hb.mono fun _ ht ↦ ht.2) hs
  refine ⟨hhL, hxL, ?_⟩
  let w (t : ℝ) := Complex.exp (-s * (t : ℂ))
  let H (t : ℝ) := w t • h t
  let X (t : ℝ) := w t • x t
  let y := posConvolution h x (B.bilinearRestrictScalars ℝ ℝ)
  have hH : (Ioi 0).indicator H =ᵐ[volume] H :=
    indicator_Ioi_ae_eq_of_causal (fun t ht ↦ by simp [H, hh0 t ht])
  have hX : (Ioi 0).indicator X =ᵐ[volume] X :=
    indicator_Ioi_ae_eq_of_causal (fun t ht ↦ by simp [X, hx0 t ht])
  have hHi : Integrable H := (hhL.integrable_indicator measurableSet_Ioi).congr hH
  have hXi : Integrable X := (hxL.integrable_indicator measurableSet_Ioi).congr hX
  have hy : y = convolution h x (B.bilinearRestrictScalars ℝ ℝ) volume :=
    (posConvolution_eq_convolution_indicator h x (B.bilinearRestrictScalars ℝ ℝ) volume).trans
      (convolution_congr (B.bilinearRestrictScalars ℝ ℝ)
        (indicator_Ioi_ae_eq_of_causal hh0) (indicator_Ioi_ae_eq_of_causal hx0))
  have hw : (fun t ↦ w t • y t) = convolution H X B volume := by
    rw [hy]
    funext t
    simp only [convolution_def, ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
      ← integral_smul]
    congr 1
    funext u
    simp only [H, X, map_smul, smul_apply, smul_smul, w, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  change HasLaplace y s _
  unfold HasLaplace LaplaceConvergent laplace
  change IntegrableOn (fun t ↦ w t • y t) (Ioi 0) ∧
    (∫ t in Ioi 0, w t • y t) = B (∫ t in Ioi 0, H t) (∫ t in Ioi 0, X t)
  have hy0 : (Ioi 0).indicator (fun t ↦ w t • y t) =ᵐ[volume] (fun t ↦ w t • y t) :=
    indicator_Ioi_ae_eq_of_causal fun t ht ↦ by simp [y, posConvolution, notMem_Ioi.mpr ht.le]
  refine ⟨hw ▸ (hHi.integrable_convolution B hXi).integrableOn, ?_⟩
  simp_rw [← integral_indicator measurableSet_Ioi]
  rw [integral_congr_ae hy0, integral_congr_ae hH, integral_congr_ae hX, hw]
  exact integral_convolution B hHi hXi

end MetaMathlibExt
