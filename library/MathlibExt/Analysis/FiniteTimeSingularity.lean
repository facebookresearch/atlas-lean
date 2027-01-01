/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite-time singularity formation for C^{1,α} solutions to the incompressible Euler equations on
ℝ³

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.FiniteTimeSingularity` —
annals_finite_time_singularity (manifest `manifests/problems/annals_finite_time_singularity.toml`,
rev 1, submitter David Ledvinka, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.FiniteTimeSingularityWanted` namespace.
Mathematical
statements are unchanged. Source: T. M. Elgindi, `Finite-time singularity formation for C^{1,α}
solutions to the incompressible Euler equations on ℝ³`, Annals of Math, 194 (3) 2021. Statement
taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-3-FiniteTimeSingularity.lean
-/

/-
Additional modification notice (Apache License 2.0, Section 4): the present module also supplies
the proof of `theorem_1`. That proof, the private declarations it uses, and the module
documentation below are new ATLAS work, not adapted from lean-eval.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.SmoothDependence

/-!
# Finite-time singularity formation for C^{1,α} solutions to the incompressible Euler equations

This file proves that for some `α > 0` there is an odd, divergence-free initial velocity field in
`C^{1,α}(ℝ³)`, with vorticity decaying like `1 / (|x|^α + 1)`, from which a solution of the
incompressible Euler equations on `ℝ³ × [0, 1)` starts that is odd at every time, lies in
`C^{1,α}(ℝ³ × [0, T])` for every `T < 1`, and has a vorticity whose supremum norm has a divergent
time integral as `t → 1⁻`.

## Main definitions

All names below are in the namespace `MathlibExt.Analysis.FiniteTimeSingularityWanted`.

* `IsBoundedFunOn`, `IsBoundedFun`, `Holder`, `HolderOn`: bounded and Hölder continuous functions,
  on a set and on the whole space.
* `IsContDiffHolder`, `IsContDiffHolderOn`: continuously differentiable functions whose derivative
  is bounded and `α`-Hölder.
* `FiniteTimeSingularity.directionalDeriv`, `FiniteTimeSingularity.timeDeriv`,
  `FiniteTimeSingularity.spaceGrad`, `FiniteTimeSingularity.div`, `FiniteTimeSingularity.e`,
  `FiniteTimeSingularity.vorticity`: the differential operators in the equations.
* `FiniteTimeSingularity.IsLocalEulerEquationSolution`: local solutions of the incompressible Euler
  equations with given pressure and initial data.
* `FiniteTimeSingularity.IsOdd`: the odd symmetry of the velocity field.

## Main results

* `FiniteTimeSingularity.theorem_1`: existence of `α`, the initial velocity, the pressure and the
  solution described above.

## Proof outline

The Euler equations are invariant under `u(x, t) ↦ -T v(x, T (1 - t))`, so it is enough to solve
them forward in time on `0 < s < T₀` (with vorticity blowing up as `s → 0⁺`) and to reverse time.

* The data are a superposition of axisymmetric rings without swirl. The `m`-th ring lives at
  distance about `2 ^ (-m)` from the axis, has strength `(1 + δ) ^ m` and is odd in the third
  coordinate. The Biot-Savart kernel is regularised by replacing `|x|` with `√(|x|² + ε²)`, and the
  flow map of finitely many rings is obtained from an ordinary differential equation.
* The rings outside a given one act on it, up to a small error, by a pure strain that stretches it
  along the axis. The strain exponents satisfy a differential inequality that makes them grow
  logarithmically, and this damping keeps the time integral of all errors small. A continuity
  argument in time gives bounds that depend neither on the number of rings nor on `ε`.
* These bounds give Hölder estimates for the velocity, a scalar potential and their first
  derivatives, uniformly on every time interval bounded away from `0`.
* Pointwise limits along an ultrafilter, as the number of rings tends to infinity and `ε` to `0`,
  solve the Euler equations. At time `s` the ring with `(1 + δ) ^ m` comparable to `1 / s` still
  carries a vorticity at least a constant times `1 / s`, so the time integral of the supremum of
  the vorticity diverges at time `0`, which becomes time `1` after time reversal.

Source: T. M. Elgindi, *Finite-time singularity formation for C^{1,α} solutions to the
incompressible Euler equations on ℝ³*, Annals of Math. 194 (3) (2021) (not read; unverified).
-/

set_option linter.style.longFile 7200

@[expose] public section

namespace MathlibExt.Analysis.FiniteTimeSingularityWanted

set_option autoImplicit false

section Construction

open MeasureTheory Set Metric Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private noncomputable def kap : ℝ := 3 * (volume : Measure ℝ³).real (ball 0 1)

private theorem rad (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    IntegrableOn (fun w : ℝ³ ↦ ‖w‖ ^ (σ - 3)) (ball 0 ρ) ∧
      ∫ w in ball (0 : ℝ³) ρ, ‖w‖ ^ (σ - 3) = kap * (ρ ^ σ / σ) := by
  set f : ℝ → ℝ := (Iio ρ).indicator (fun y ↦ y ^ (σ - 3)) with hf
  have e1 : (ball (0 : ℝ³) ρ).indicator (fun w : ℝ³ ↦ ‖w‖ ^ (σ - 3)) = fun w ↦ f ‖w‖ := by
    funext w
    by_cases h : ‖w‖ < ρ
    · rw [indicator_of_mem (by simpa using h), hf, indicator_of_mem (by simpa using h)]
    · rw [indicator_of_notMem (by simpa using h), hf, indicator_of_notMem (by simpa using h)]
  have hfr : Module.finrank ℝ ℝ³ = 3 := by simp
  have e2 : EqOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ ℝ³ - 1) • f y)
      ((Iio ρ).indicator fun y ↦ y ^ (σ - 1)) (Ioi 0) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    simp only [hfr]
    by_cases h : y ∈ Iio ρ
    · rw [hf, indicator_of_mem h, indicator_of_mem h, smul_eq_mul, ← Real.rpow_natCast,
        ← Real.rpow_add hy']
      norm_num
      ring_nf
    · rw [hf, indicator_of_notMem h, indicator_of_notMem h, smul_zero]
  have e3 : Ioi (0 : ℝ) ∩ Iio ρ = Ioo 0 ρ := rfl
  have hi : IntervalIntegrable (fun y : ℝ ↦ y ^ (σ - 1)) volume 0 ρ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  constructor
  · rw [← integrable_indicator_iff measurableSet_ball, e1, integrable_fun_norm_addHaar volume,
      integrableOn_congr_fun e2 measurableSet_Ioi, IntegrableOn,
      integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, e3]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ.le).1 hi
  · rw [← integral_indicator measurableSet_ball, e1, integral_fun_norm_addHaar volume,
      setIntegral_congr_fun measurableSet_Ioi e2, setIntegral_indicator measurableSet_Iio, e3,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le,
      integral_rpow (Or.inl (by linarith)), hfr, kap]
    simp only [sub_add_cancel, Real.zero_rpow hσ.ne', sub_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- regularised distance -/
private noncomputable def nn (ε : ℝ) (w : ℝ³) : ℝ := √(‖w‖ ^ 2 + ε ^ 2)

/-- second derivatives of the regularised Newton kernel -/
private noncomputable def HK (ε : ℝ) (i j : Fin 3) (w : ℝ³) : ℝ :=
  -(if i = j then 1 else 0) / nn ε w ^ 3 + 3 * (w i * w j) / nn ε w ^ 5

/-- regularised delta function -/
private noncomputable def phi (ε : ℝ) (w : ℝ³) : ℝ := 3 * ε ^ 2 / nn ε w ^ 5

private theorem nn_pos {ε : ℝ} (hε : 0 < ε) (w : ℝ³) : 0 < nn ε w := Real.sqrt_pos.2 (by positivity)

private theorem nn_sq (ε : ℝ) (w : ℝ³) : nn ε w ^ 2 = ‖w‖ ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)

private theorem norm_le_nn (ε : ℝ) (w : ℝ³) : ‖w‖ ≤ nn ε w :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

private theorem eps_le_nn (ε : ℝ) (w : ℝ³) : ε ≤ nn ε w :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])

private theorem nn_continuous (ε : ℝ) : Continuous (nn ε) := by unfold nn; fun_prop

private theorem coord_le (w : ℝ³) (i : Fin 3) : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i

private theorem HK_continuous {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) : Continuous (HK ε i j) := by
  have h3 : Continuous fun w : ℝ³ ↦ nn ε w ^ 3 := (nn_continuous ε).pow 3
  have h5 : Continuous fun w : ℝ³ ↦ nn ε w ^ 5 := (nn_continuous ε).pow 5
  have h2 : Continuous fun w : ℝ³ ↦ 3 * (w i * w j) := by fun_prop
  have h1 : Continuous fun _ : ℝ³ ↦ -(if i = j then (1 : ℝ) else 0) := continuous_const
  exact (h1.div h3 fun w ↦ (pow_pos (nn_pos hε w) 3).ne').add
    (h2.div h5 fun w ↦ (pow_pos (nn_pos hε w) 5).ne')

private theorem HK_abs_le {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) (w : ℝ³) :
    |HK ε i j w| ≤ 4 / nn ε w ^ 3 := by
  have hn := nn_pos hε w
  have h1 : |w i * w j| ≤ nn ε w ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ((coord_le w i).trans (norm_le_nn ε w)) ((coord_le w j).trans (norm_le_nn ε w))
      (abs_nonneg _) hn.le
  have h2 : |-(if i = j then (1 : ℝ) else 0) / nn ε w ^ 3| ≤ 1 / nn ε w ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hn 3)]
    gcongr
    split_ifs <;> simp
  have h3 : |3 * (w i * w j) / nn ε w ^ 5| ≤ 3 / nn ε w ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hn 5), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |w i * w j| / nn ε w ^ 5 ≤ 3 * nn ε w ^ 2 / nn ε w ^ 5 := by gcongr
      _ = 3 / nn ε w ^ 3 := by field_simp
  calc |HK ε i j w| ≤ _ := abs_add_le _ _
    _ ≤ 1 / nn ε w ^ 3 + 3 / nn ε w ^ 3 := add_le_add h2 h3
    _ = _ := by ring

private theorem HK_abs_le' {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) (w : ℝ³) (hw : w ≠ 0) :
    |HK ε i j w| ≤ 4 / ‖w‖ ^ 3 := by
  refine (HK_abs_le hε i j w).trans ?_
  have := norm_pos_iff.2 hw
  gcongr
  exact norm_le_nn ε w

private theorem phi_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (phi ε) :=
  continuous_const.div ((nn_continuous ε).pow 5) fun w ↦ (pow_pos (nn_pos hε w) 5).ne'

private theorem phi_nonneg {ε : ℝ} (hε : 0 < ε) (w : ℝ³) : 0 ≤ phi ε w := by
  have := nn_pos hε w; unfold phi; positivity

private theorem phi_scale {ε : ℝ} (hε : 0 < ε) (w : ℝ³) : phi ε (ε • w) = (ε ^ 3)⁻¹ * phi 1 w := by
  have h : nn ε (ε • w) = ε * nn 1 w := by
    unfold nn
    rw [norm_smul, Real.norm_of_nonneg hε.le,
      show (ε * ‖w‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖w‖ ^ 2 + 1 ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  have := nn_pos one_pos w
  unfold phi
  rw [h]
  field_simp

private theorem phi_one_integrable : Integrable (phi 1 : ℝ³ → ℝ) := by
  have h : Integrable (fun x : ℝ³ ↦ (1 + ‖x‖ ^ 2) ^ (-(5 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  refine (h.const_mul 3).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h2 : √(1 + ‖x‖ ^ 2) ^ 5 = (1 + ‖x‖ ^ 2) ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2)) 5,
      ← Real.rpow_mul h1.le]
    norm_num
  simp only [phi, nn, one_pow, mul_one]
  rw [add_comm (‖x‖ ^ 2) 1, h2, neg_div, Real.rpow_neg h1.le, ← div_eq_mul_inv]

private theorem phi_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (phi ε : ℝ³ → ℝ) := by
  have h : Integrable (fun w : ℝ³ ↦ phi ε (ε • w)) := by
    simp only [phi_scale hε]
    exact phi_one_integrable.const_mul _
  exact (integrable_comp_smul_iff volume (phi ε) hε.ne').1 h

private theorem phi_integral {ε : ℝ} (hε : 0 < ε) : ∫ w : ℝ³, phi ε w = ∫ w : ℝ³, phi 1 w := by
  have h1 := Measure.integral_comp_smul (volume : Measure ℝ³) (phi ε) ε
  simp only [phi_scale hε, integral_const_mul] at h1
  have hfr : Module.finrank ℝ ℝ³ = 3 := by simp
  rw [hfr, abs_of_pos (by positivity), smul_eq_mul] at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

private theorem HK_trace {ε : ℝ} (hε : 0 < ε) (w : ℝ³) :
    HK ε 0 0 w + HK ε 1 1 w + HK ε 2 2 w = -phi ε w := by
  have hn := nn_pos hε w
  have h1 := nn_sq ε w
  have h2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  unfold HK phi
  simp only [ite_true]
  field_simp
  rw [h1, h2]
  ring

private theorem HK_int_ball {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) (ρ : ℝ) :
    |∫ w in ball (0 : ℝ³) ρ, HK ε i j w| ≤ ∫ w : ℝ³, phi 1 w := by
  have hbase : 0 ≤ ∫ w : ℝ³, phi 1 w := integral_nonneg fun w ↦ phi_nonneg one_pos w
  have hion : ∀ i j, IntegrableOn (HK ε i j) (ball (0 : ℝ³) ρ) := fun i j ↦
    ((HK_continuous hε i j).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  have hinv : ∀ (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → ℝ),
      ∫ w in ball (0 : ℝ³) ρ, f (L w) = ∫ w in ball (0 : ℝ³) ρ, f w := by
    intro L f
    have h1 : L ⁻¹' ball (0 : ℝ³) ρ = ball 0 ρ := by ext w; simp
    have h2 := (LinearIsometryEquiv.measurePreserving L).setIntegral_preimage_emb
      L.toHomeomorph.measurableEmbedding f (ball 0 ρ)
    rwa [h1] at h2
  by_cases hij : i = j
  · subst hij
    have hperm : ∀ a b : Fin 3, ∫ w in ball (0 : ℝ³) ρ, HK ε a a w =
        ∫ w in ball (0 : ℝ³) ρ, HK ε b b w := by
      intro a b
      rw [← hinv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)) (HK ε a a)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      have h1 : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b) w) a = w b := by
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
      simp only [HK, nn, LinearIsometryEquiv.norm_map, h1, ite_true]
    have hsum : 3 * ∫ w in ball (0 : ℝ³) ρ, HK ε i i w = -∫ w in ball (0 : ℝ³) ρ, phi ε w := by
      rw [← integral_neg]
      simp only [← HK_trace hε]
      rw [integral_add (f := fun w ↦ HK ε 0 0 w + HK ε 1 1 w) ((hion 0 0).add (hion 1 1))
          (hion 2 2), integral_add (hion 0 0) (hion 1 1),
        hperm 0 i, hperm 1 i, hperm 2 i]
      ring
    have h3 : 0 ≤ ∫ w in ball (0 : ℝ³) ρ, phi ε w := integral_nonneg fun w ↦ phi_nonneg hε w
    have h4 : ∫ w in ball (0 : ℝ³) ρ, phi ε w ≤ ∫ w : ℝ³, phi 1 w := by
      rw [← phi_integral hε]
      exact setIntegral_le_integral (phi_integrable hε)
        (Filter.Eventually.of_forall fun w ↦ phi_nonneg hε w)
    rw [abs_le]
    constructor <;> linarith
  · have h1 := hinv (LinearIsometryEquiv.piLpCongrRight 2 fun k ↦
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (HK ε i j)
    have h2 : ∀ w : ℝ³, HK ε i j (LinearIsometryEquiv.piLpCongrRight 2 (fun k ↦
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) w) =
        -HK ε i j w := by
      intro w
      simp only [HK, nn, LinearIsometryEquiv.norm_map, ite_eq_right hij]
      simp [LinearIsometryEquiv.piLpCongrRight_apply, Ne.symm hij, neg_div]
    simp only [h2, integral_neg] at h1
    have h3 : ∫ w in ball (0 : ℝ³) ρ, HK ε i j w = 0 := by linarith
    rw [h3, abs_zero]
    exact hbase

private theorem kap_nonneg : 0 ≤ kap := by unfold kap; positivity

private theorem HK_bdd {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) (w : ℝ³) : |HK ε i j w| ≤ 4 / ε ^ 3 := by
  refine (HK_abs_le hε i j w).trans ?_
  gcongr
  exact eps_le_nn ε w

/-- a density: measurable, bounded by `M`, Hölder, support volume `≤ ENNReal.ofReal W` -/
private structure Dens (σ M L W : ℝ) (g : ℝ³ → ℝ) : Prop where
  meas : Measurable g
  bdd : ∀ y, |g y| ≤ M
  hol : ∀ y y', |g y - g y'| ≤ L * ‖y - y'‖ ^ σ
  supp : ∃ S : Set ℝ³, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal W ∧ ∀ y ∉ S, g y = 0

private theorem Dens.int {σ M L W : ℝ} {g : ℝ³ → ℝ} (h : Dens σ M L W g) (hW : 0 ≤ W) :
    Integrable g ∧ ∫ y, |g y| ≤ M * W := by
  obtain ⟨S, hS, hvol, h0⟩ := h.supp
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.bdd 0)
  have hfin : volume S < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable (S.indicator fun _ ↦ M) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  have hle : ∀ y, |g y| ≤ S.indicator (fun _ ↦ M) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact h.bdd y
    · rw [indicator_of_notMem hy, h0 y hy, abs_zero]
  have hg : Integrable g :=
    hi.mono' h.meas.aestronglyMeasurable (Filter.Eventually.of_forall hle)
  refine ⟨hg, (integral_mono hg.abs hi hle).trans ?_⟩
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hW hvol

/-- singular integral, sup bound with a free splitting radius -/
private theorem T_sup (σ t v : ℝ) (hσ : 0 < σ) (ht : 0 < t) (hv : 0 ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ i j : Fin 3, ∀ (g : ℝ³ → ℝ) (M L R ρ : ℝ), 0 < ρ → ρ ≤ R →
      Dens σ M L (v * R ^ 3) g → ∀ x : ℝ³,
        |∫ y, HK ε i j (x - y) * g y| ≤ C * (L * ρ ^ σ + M * (R / ρ) ^ t) := by
  set c₀ : ℝ := ∫ w : ℝ³, phi 1 w with hc₀
  have hc₀' : 0 ≤ c₀ := integral_nonneg fun w ↦ phi_nonneg one_pos w
  have hkap := kap_nonneg
  refine ⟨4 * kap / σ + c₀ + 4 * kap / t + 4 * v + 1, by positivity, ?_⟩
  intro ε hε i j g M L R ρ hρ hρR hg x
  have hR : 0 < R := hρ.trans_le hρR
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.bdd 0)
  have hL : 0 ≤ L := by
    have h1 := (abs_nonneg _).trans (hg.hol (EuclideanSpace.single 0 1) 0)
    simpa using h1
  obtain ⟨hgi, hgn⟩ := hg.int (by positivity)
  set f : ℝ³ → ℝ := fun w ↦ HK ε i j w * g (x - w) with hf
  have hgt : Integrable fun w ↦ g (x - w) := hgi.comp_sub_left x
  have hKm : AEStronglyMeasurable (HK ε i j) volume := (HK_continuous hε i j).aestronglyMeasurable
  have hfi : Integrable f :=
    hgt.bdd_mul hKm (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]; exact HK_bdd hε i j w)
  have e0 : ∫ y, HK ε i j (x - y) * g y = ∫ w, f w := by
    rw [← integral_sub_left_eq_self f volume x]
    simp [hf]
  have e1 : ∫ w, f w = (∫ w in ball (0 : ℝ³) ρ, f w) + ∫ w in (ball (0 : ℝ³) ρ)ᶜ, f w :=
    (integral_add_compl measurableSet_ball hfi).symm
  have e2 : ∫ w in (ball (0 : ℝ³) ρ)ᶜ, f w = (∫ w in ball (0 : ℝ³) R \ ball 0 ρ, f w) +
      ∫ w in (ball (0 : ℝ³) R)ᶜ, f w := by
    rw [← setIntegral_union _ measurableSet_ball.compl hfi.integrableOn hfi.integrableOn]
    · congr 2
      ext w
      simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
      constructor
      · intro h; by_cases h' : w ∈ ball (0 : ℝ³) R
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr h'
      · rintro (h | h)
        · exact h.2
        · exact fun h' ↦ h (ball_subset_ball hρR h')
    · exact disjoint_left.2 fun w h h' ↦ h' h.1
  -- inner part
  have hKi : IntegrableOn (HK ε i j) (ball (0 : ℝ³) ρ) :=
    ((HK_continuous hε i j).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  have b1 : |∫ w in ball (0 : ℝ³) ρ, f w| ≤ 4 * L * (kap * (ρ ^ σ / σ)) + M * c₀ := by
    have h1 : ∫ w in ball (0 : ℝ³) ρ, f w =
        (∫ w in ball (0 : ℝ³) ρ, HK ε i j w * (g (x - w) - g x)) +
          (∫ w in ball (0 : ℝ³) ρ, HK ε i j w) * g x := by
      rw [← integral_mul_const, ← integral_add _ (hKi.mul_const _)]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by simp only [hf]; ring)
      · have := hfi.integrableOn (s := ball (0 : ℝ³) ρ) |>.sub (hKi.mul_const (g x))
        exact this.congr (Filter.Eventually.of_forall fun w ↦ by simp only [hf, Pi.sub_apply]; ring)
    obtain ⟨r1, r2⟩ := rad ρ σ hρ hσ
    have h2 : |∫ w in ball (0 : ℝ³) ρ, HK ε i j w * (g (x - w) - g x)| ≤
        ∫ w in ball (0 : ℝ³) ρ, 4 * L * ‖w‖ ^ (σ - 3) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (r1.const_mul _) (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hw : w = 0
      · subst hw; simp only [sub_zero, sub_self, abs_zero, mul_zero]; positivity
      · have hw' := norm_pos_iff.2 hw
        have h3 := hg.hol (x - w) x
        rw [show x - w - x = -w by abel, norm_neg] at h3
        calc _ ≤ 4 / ‖w‖ ^ 3 * (L * ‖w‖ ^ σ) :=
              mul_le_mul (HK_abs_le' hε i j w hw) h3 (abs_nonneg _) (by positivity)
          _ = _ := by rw [Real.rpow_sub hw', show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                        Real.rpow_natCast]; ring
    rw [integral_const_mul, r2] at h2
    have h4 : |(∫ w in ball (0 : ℝ³) ρ, HK ε i j w) * g x| ≤ c₀ * M := by
      rw [abs_mul]
      exact mul_le_mul (HK_int_ball hε i j ρ) (hg.bdd x) (abs_nonneg _) hc₀'
    rw [h1]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h2 h4
      _ = _ := by ring
  -- middle part
  have b2 : |∫ w in ball (0 : ℝ³) R \ ball 0 ρ, f w| ≤ 4 * M * (kap / t) * (R / ρ) ^ t := by
    obtain ⟨r1, r2⟩ := rad R t hR ht
    have hms : MeasurableSet (ball (0 : ℝ³) R \ ball 0 ρ) :=
        measurableSet_ball.diff measurableSet_ball
    have h1 : |∫ w in ball (0 : ℝ³) R \ ball 0 ρ, f w| ≤
        ∫ w in ball (0 : ℝ³) R \ ball 0 ρ, 4 * M * ρ ^ (-t) * ‖w‖ ^ (t - 3) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((r1.mono_set sdiff_subset).const_mul _) ?_
      refine (ae_restrict_iff' hms).2 (Filter.Eventually.of_forall fun w hw ↦ ?_)
      have hw1 : ρ ≤ ‖w‖ := by simpa using hw.2
      have hw' : 0 < ‖w‖ := hρ.trans_le hw1
      rw [Real.norm_eq_abs, abs_mul]
      have h5 : 1 ≤ ρ ^ (-t) * ‖w‖ ^ t := by
        rw [Real.rpow_neg hρ.le, ← div_eq_inv_mul, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hρ.le hw1 ht.le
      calc _ ≤ 4 / ‖w‖ ^ 3 * M := mul_le_mul (HK_abs_le' hε i j w (norm_pos_iff.1 hw')) (hg.bdd _)
              (abs_nonneg _) (by positivity)
        _ ≤ 4 / ‖w‖ ^ 3 * M * (ρ ^ (-t) * ‖w‖ ^ t) := le_mul_of_one_le_right (by positivity) h5
        _ = _ := by rw [Real.rpow_sub hw', show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                      Real.rpow_natCast]; ring
    have h2 : ∫ w in ball (0 : ℝ³) R \ ball 0 ρ, 4 * M * ρ ^ (-t) * ‖w‖ ^ (t - 3) ≤
        ∫ w in ball (0 : ℝ³) R, 4 * M * ρ ^ (-t) * ‖w‖ ^ (t - 3) :=
      setIntegral_mono_set (r1.const_mul _) (Filter.Eventually.of_forall fun w ↦ by
        simp only [Pi.zero_apply]; positivity) (Filter.Eventually.of_forall fun w hw ↦ hw.1)
    refine (h1.trans h2).trans (le_of_eq ?_)
    rw [integral_const_mul, r2]
    rw [Real.div_rpow hR.le hρ.le, Real.rpow_neg hρ.le]
    field_simp
  -- outer part
  have b3 : |∫ w in (ball (0 : ℝ³) R)ᶜ, f w| ≤ 4 * v * M := by
    have h1 : |∫ w in (ball (0 : ℝ³) R)ᶜ, f w| ≤
        ∫ w in (ball (0 : ℝ³) R)ᶜ, 4 / R ^ 3 * |g (x - w)| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hgt.abs.integrableOn.const_mul _) ?_
      refine (ae_restrict_iff' measurableSet_ball.compl).2 (Filter.Eventually.of_forall fun w hw ↦
          ?_)
      have hw1 : R ≤ ‖w‖ := by simpa using hw
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      refine (HK_abs_le' hε i j w (norm_pos_iff.1 (hR.trans_le hw1))).trans ?_
      gcongr
    have h2 : ∫ w in (ball (0 : ℝ³) R)ᶜ, 4 / R ^ 3 * |g (x - w)| ≤ ∫ w, 4 / R ^ 3 * |g (x - w)| :=
      setIntegral_le_integral (hgt.abs.const_mul _)
        (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.zero_apply]; positivity)
    refine (h1.trans h2).trans ?_
    rw [integral_const_mul, integral_sub_left_eq_self (fun w ↦ |g w|) volume x]
    calc 4 / R ^ 3 * ∫ y, |g y| ≤ 4 / R ^ 3 * (M * (v * R ^ 3)) := by gcongr
      _ = _ := by field_simp
  have h1 : 1 ≤ (R / ρ) ^ t := Real.one_le_rpow ((one_le_div hρ).2 hρR) ht.le
  set X := (R / ρ) ^ t with hX
  have hρσ : 0 ≤ ρ ^ σ := by positivity
  rw [e0, e1, e2]
  have t1 := abs_add_le (∫ w in ball (0 : ℝ³) ρ, f w)
    ((∫ w in ball (0 : ℝ³) R \ ball 0 ρ, f w) + ∫ w in (ball (0 : ℝ³) R)ᶜ, f w)
  have t2 := abs_add_le (∫ w in ball (0 : ℝ³) R \ ball 0 ρ, f w) (∫ w in (ball (0 : ℝ³) R)ᶜ, f w)
  have p1 : 4 * L * (kap * (ρ ^ σ / σ)) = 4 * kap / σ * (L * ρ ^ σ) := by ring
  have p2 : M * c₀ ≤ c₀ * (M * X) := by nlinarith [mul_nonneg hc₀' hM]
  have p3 : 4 * M * (kap / t) * X = 4 * kap / t * (M * X) := by ring
  have p4 : 4 * v * M ≤ 4 * v * (M * X) := by nlinarith [mul_nonneg hv hM]
  have q1 : 0 ≤ L * ρ ^ σ := by positivity
  have q2 : 0 ≤ M * X := by positivity
  have q3 : 0 ≤ 4 * kap / σ := by positivity
  have q4 : 0 ≤ 4 * kap / t := by positivity
  nlinarith [mul_nonneg q3 q2, mul_nonneg q4 q1, mul_nonneg hc₀' q1, mul_nonneg hv q1]

private theorem T_translate {ε : ℝ} (i j : Fin 3) (g : ℝ³ → ℝ) (x h : ℝ³) :
    ∫ y, HK ε i j (x + h - y) * g y = ∫ y, HK ε i j (x - y) * g (y + h) := by
  rw [← integral_add_right_eq_self (fun y ↦ HK ε i j (x + h - y) * g y) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only
  congr 2
  abel

/-- singular integral, scale-invariant sup and Hölder bounds -/
private theorem T_main (σ τ v : ℝ) (hσ : 0 < σ) (_hσ1 : σ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hv : 0 ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ i j : Fin 3, ∀ (g : ℝ³ → ℝ) (M L R Q : ℝ), 0 < R → 1 ≤ Q →
      L * R ^ σ ≤ M * Q → Dens σ M L (v * R ^ 3) g →
        (∀ x : ℝ³, |∫ y, HK ε i j (x - y) * g y| ≤ C * M * Q ^ τ) ∧
        ∀ x h : ℝ³, |(∫ y, HK ε i j (x + h - y) * g y) - ∫ y, HK ε i j (x - y) * g y| ≤
          C * M * Q ^ τ * (‖h‖ / R) ^ (τ * σ / 4) := by
  obtain ⟨C, hC, H⟩ := T_sup σ (σ * τ / 2) (2 * v) hσ (by positivity) (by positivity)
  refine ⟨4 * C, by positivity, ?_⟩
  intro ε hε i j g M L R Q hR hQ hLQ hg
  have hQ0 : 0 < Q := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.bdd 0)
  have hL : 0 ≤ L := by
    have h1 := (abs_nonneg _).trans (hg.hol (EuclideanSpace.single 0 1) 0)
    simpa using h1
  have hg2 : Dens σ M L (2 * v * R ^ 3) g := by
    obtain ⟨S, h1, h2, h3⟩ := hg.supp
    refine ⟨hg.meas, hg.bdd, hg.hol, S, h1, h2.trans (ENNReal.ofReal_le_ofReal ?_), h3⟩
    have : 0 ≤ v * R ^ 3 := by positivity
    linarith
  have hsup : ∀ x : ℝ³, |∫ y, HK ε i j (x - y) * g y| ≤ 2 * C * M * Q ^ τ := by
    intro x
    have hρ : 0 < R * Q ^ (-(1 / σ)) := by positivity
    have hle : R * Q ^ (-(1 / σ)) ≤ R := by
      refine mul_le_of_le_one_right hR.le (Real.rpow_le_one_of_one_le_of_nonpos hQ ?_)
      rw [neg_nonpos]; positivity
    refine (H ε hε i j g M L R _ hρ hle hg2 x).trans ?_
    have h1 : L * (R * Q ^ (-(1 / σ))) ^ σ ≤ M := by
      rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hQ0.le,
        show -(1 / σ) * σ = -1 by field_simp, Real.rpow_neg_one, ← mul_assoc,
        ← div_eq_mul_inv, div_le_iff₀ hQ0]
      exact hLQ
    have h2 : (R / (R * Q ^ (-(1 / σ)))) ^ (σ * τ / 2) ≤ Q ^ τ := by
      rw [show R / (R * Q ^ (-(1 / σ))) = Q ^ (1 / σ) by
        rw [Real.rpow_neg hQ0.le]; field_simp, ← Real.rpow_mul hQ0.le]
      refine Real.rpow_le_rpow_of_exponent_le hQ ?_
      rw [show 1 / σ * (σ * τ / 2) = τ / 2 by field_simp]; linarith
    have h3 : 1 ≤ Q ^ τ := Real.one_le_rpow hQ hτ.le
    calc C * (L * (R * Q ^ (-(1 / σ))) ^ σ + M * (R / (R * Q ^ (-(1 / σ)))) ^ (σ * τ / 2))
        ≤ C * (M * Q ^ τ + M * Q ^ τ) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (h1.trans (le_mul_of_one_le_right hM h3))
            (mul_le_mul_of_nonneg_left h2 hM)) hC.le
      _ = _ := by ring
  have hQτ : 0 < Q ^ τ := by positivity
  refine ⟨fun x ↦ (hsup x).trans ?_, fun x h ↦ ?_⟩
  · have : 0 ≤ C * M * Q ^ τ := by positivity
    nlinarith
  rcases le_or_gt R ‖h‖ with hh | hh
  · have h1 : 1 ≤ (‖h‖ / R) ^ (τ * σ / 4) := Real.one_le_rpow ((one_le_div hR).2 hh) (by positivity)
    calc _ ≤ 2 * C * M * Q ^ τ + 2 * C * M * Q ^ τ :=
          (abs_sub _ _).trans (add_le_add (hsup _) (hsup _))
      _ = 4 * C * M * Q ^ τ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  rcases eq_or_ne h 0 with rfl | hne
  · simp only [add_zero, sub_self, abs_zero]; positivity
  have hh0 : 0 < ‖h‖ := norm_pos_iff.2 hne
  set q : ℝ := ‖h‖ / R with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hR).2 hh.le
  have hhq : ‖h‖ = R * q := by rw [hq]; field_simp
  set M' : ℝ := 2 * M * (Q * q ^ σ) ^ (τ / 2) with hM'
  have hgh : Dens σ M' (2 * L) (2 * v * R ^ 3) (fun y ↦ g (y + h) - g y) := by
    refine ⟨(hg.meas.comp (measurable_id.add_const h)).sub hg.meas, fun y ↦ ?_, fun y y' ↦ ?_, ?_⟩
    · have h1 : |g (y + h) - g y| ≤ 2 * M := by
        have := hg.bdd (y + h); have := hg.bdd y
        exact (abs_sub _ _).trans (by linarith)
      have h2 : |g (y + h) - g y| ≤ M * (Q * q ^ σ) := by
        have := hg.hol (y + h) y
        rw [add_sub_cancel_left, hhq, Real.mul_rpow hR.le hq0.le] at this
        refine this.trans ?_
        calc L * (R ^ σ * q ^ σ) = L * R ^ σ * q ^ σ := by ring
          _ ≤ M * Q * q ^ σ := by gcongr
          _ = _ := by ring
      rcases le_or_gt 1 (Q * q ^ σ) with h3 | h3
      · refine h1.trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow h3 (by positivity)))
      · have h4 : Q * q ^ σ ≤ (Q * q ^ σ) ^ (τ / 2) := by
          have := Real.rpow_le_rpow_of_exponent_ge (x := Q * q ^ σ) (by positivity) h3.le
            (show τ / 2 ≤ 1 by linarith)
          rwa [Real.rpow_one] at this
        have h5 := mul_le_mul_of_nonneg_left h4 hM
        have h6 : 0 ≤ M * (Q * q ^ σ) ^ (τ / 2) := by positivity
        rw [hM']; linarith
    · have h1 := hg.hol (y + h) (y' + h)
      have h2 := hg.hol y y'
      rw [add_sub_add_right_eq_sub] at h1
      calc |g (y + h) - g y - (g (y' + h) - g y')|
          = |(g (y + h) - g (y' + h)) - (g y - g y')| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h2)
        _ = _ := by ring
    · obtain ⟨S, h1, h2, h3⟩ := hg.supp
      refine ⟨S ∪ (fun y ↦ y + h) ⁻¹' S, h1.union (measurable_id.add_const h h1), ?_, ?_⟩
      · refine (measure_union_le _ _).trans ?_
        rw [measure_preimage_add_right]
        refine (add_le_add h2 h2).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · intro y hy
        simp only [mem_union, mem_preimage, not_or] at hy
        rw [h3 _ hy.1, h3 _ hy.2, sub_zero]
  have hdiff : (∫ y, HK ε i j (x + h - y) * g y) - ∫ y, HK ε i j (x - y) * g y =
      ∫ y, HK ε i j (x - y) * (g (y + h) - g y) := by
    obtain ⟨hgi, -⟩ := hg.int (by positivity)
    have hKm : AEStronglyMeasurable (fun y ↦ HK ε i j (x - y)) volume :=
      ((HK_continuous hε i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hb : ∀ᵐ y : ℝ³, ‖HK ε i j (x - y)‖ ≤ 4 / ε ^ 3 := Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact HK_bdd hε i j _
    rw [T_translate, ← integral_sub ((hgi.comp_add_right h).bdd_mul hKm hb) (hgi.bdd_mul hKm hb)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [hdiff]
  have hρ : 0 < R * (Q ^ (-(1 / σ)) * q ^ (τ / 2)) := by positivity
  have hle : R * (Q ^ (-(1 / σ)) * q ^ (τ / 2)) ≤ R := by
    refine mul_le_of_le_one_right hR.le ((mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hQ ?_)).trans
      (Real.rpow_le_one hq0.le hq1 (by positivity)))
    rw [neg_nonpos]; positivity
  refine (H ε hε i j _ M' (2 * L) R _ hρ hle hgh x).trans ?_
  set q' := q ^ (τ * σ / 4) with hq'
  have hqle : ∀ a, τ * σ / 4 ≤ a → q ^ a ≤ q' := fun a ha ↦
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 ha
  have h1 : 2 * L * (R * (Q ^ (-(1 / σ)) * q ^ (τ / 2))) ^ σ ≤ 2 * M * q' := by
    rw [Real.mul_rpow hR.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hQ0.le, show -(1 / σ) * σ = -1 by field_simp, Real.rpow_neg_one,
      ← Real.rpow_mul hq0.le]
    have h2 := hqle (τ / 2 * σ) (by nlinarith [mul_pos hτ hσ])
    calc 2 * L * (R ^ σ * (Q⁻¹ * q ^ (τ / 2 * σ))) = 2 * (L * R ^ σ / Q) * q ^ (τ / 2 * σ) :=
        by ring
      _ ≤ 2 * M * q' := by
        gcongr
        rw [div_le_iff₀ hQ0]; exact hLQ
  have h2 : M' * (R / (R * (Q ^ (-(1 / σ)) * q ^ (τ / 2)))) ^ (σ * τ / 2) ≤ 2 * M * Q ^ τ * q' := by
    have e1 : R / (R * (Q ^ (-(1 / σ)) * q ^ (τ / 2))) = Q ^ (1 / σ) * q ^ (-(τ / 2)) := by
      rw [Real.rpow_neg hQ0.le, Real.rpow_neg hq0.le]; field_simp
    rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ0.le,
      ← Real.rpow_mul hq0.le, hM', Real.mul_rpow hQ0.le (by positivity), ← Real.rpow_mul hq0.le,
      show 1 / σ * (σ * τ / 2) = τ / 2 by field_simp]
    have e2 : Q ^ τ = Q ^ (τ / 2) * Q ^ (τ / 2) := by rw [← Real.rpow_add hQ0]; ring_nf
    have e3 : q ^ (σ * (τ / 2)) * q ^ (-(τ / 2) * (σ * τ / 2)) ≤ q' := by
      rw [← Real.rpow_add hq0]
      refine hqle _ ?_
      have : 0 < σ * τ := by positivity
      nlinarith
    calc 2 * M * (Q ^ (τ / 2) * q ^ (σ * (τ / 2))) * (Q ^ (τ / 2) * q ^ (-(τ / 2) * (σ * τ / 2)))
        = 2 * M * (Q ^ (τ / 2) * Q ^ (τ / 2)) *
          (q ^ (σ * (τ / 2)) * q ^ (-(τ / 2) * (σ * τ / 2))) := by ring
      _ ≤ _ := by rw [← e2]; gcongr
  have h3 : 1 ≤ Q ^ τ := Real.one_le_rpow hQ hτ.le
  have h4 : 0 ≤ M * q' := by positivity
  calc _ ≤ C * (2 * M * q' + 2 * M * Q ^ τ * q') :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
    _ ≤ C * (4 * (M * Q ^ τ * q')) := by gcongr; nlinarith
    _ = _ := by ring

/-- gradient of the regularised Newton kernel -/
private noncomputable def NJ (ε : ℝ) (i : Fin 3) (w : ℝ³) : ℝ := -(w i) / nn ε w ^ 3

private theorem nn_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (w : ℝ³) :
    HasFDerivAt (nn ε) ((nn ε w)⁻¹ • innerSL ℝ w) w := by
  have h1 : HasFDerivAt (fun w : ℝ³ ↦ ‖w‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.add_const _
  have h2 := h1.sqrt (by positivity : ‖w‖ ^ 2 + ε ^ 2 ≠ 0)
  refine h2.congr_fderiv ?_
  have h3 := (nn_pos hε w).ne'
  change (1 / (2 * nn ε w)) • (2 • innerSL ℝ w) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
  congr 1
  push_cast
  field_simp

private theorem inner_coord (w h : ℝ³) : innerSL ℝ w h = ∑ j, w j * h j := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem NJ_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (w : ℝ³) :
    HasFDerivAt (NJ ε i) (∑ j, HK ε i j w • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)) w := by
  have hn := (nn_pos hε w).ne'
  have h1 : HasFDerivAt (fun w : ℝ³ ↦ -(w i)) (-(EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ)) w :=
    ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt).neg
  have h2 := (nn_hasFDerivAt hε w).pow 3
  have h3 := h1.mul ((hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt w h2)
  have h4 : NJ ε i = (fun w : ℝ³ ↦ -(w i)) * ((fun y ↦ y⁻¹) ∘ fun w ↦ nn ε w ^ 3) := by
    funext w; simp [NJ, div_eq_mul_inv]
  rw [h4]
  refine h3.congr_fderiv ?_
  ext h
  have h5 := inner_coord w h
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, h5, FunLike.coe_sum,
    Finset.sum_apply, Function.comp_apply, nsmul_eq_mul]
  simp only [Fin.sum_univ_three, HK]
  fin_cases i <;> simp <;> field_simp <;> ring

private theorem NJ_continuous {ε : ℝ} (hε : 0 < ε) (i : Fin 3) : Continuous (NJ ε i) :=
  continuous_iff_continuousAt.2 fun w ↦ (NJ_hasFDerivAt hε i w).continuousAt

private theorem NJ_abs_le {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (w : ℝ³) : |NJ ε i w| ≤ 1 / nn ε w ^ 2 :=
    by
  have hn := nn_pos hε w
  have h1 := (coord_le w i).trans (norm_le_nn ε w)
  rw [NJ, abs_div, abs_neg, abs_of_pos (pow_pos hn 3), div_le_div_iff₀ (by positivity)
      (by positivity)]
  have : 0 < nn ε w ^ 2 := by positivity
  nlinarith

private theorem NJ_bdd {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (w : ℝ³) : |NJ ε i w| ≤ 1 / ε ^ 2 := by
  refine (NJ_abs_le hε i w).trans ?_
  gcongr
  exact eps_le_nn ε w

private theorem NJ_abs_le' {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (w : ℝ³) (hw : w ≠ 0) :
    |NJ ε i w| ≤ 1 / ‖w‖ ^ 2 := by
  refine (NJ_abs_le hε i w).trans ?_
  have := norm_pos_iff.2 hw
  gcongr
  exact norm_le_nn ε w

private theorem dNJ_norm {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (w : ℝ³) :
    ‖∑ j, HK ε i j w • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)‖ ≤ 12 / ε ^ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j, ‖HK ε i j w * (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) h‖ ≤ 4 / ε ^ 3 * ‖h‖ := by
    intro j
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (HK_bdd hε i j w) (coord_le h j) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

private theorem dNJ_continuous {ε : ℝ} (hε : 0 < ε) (i : Fin 3) :
    Continuous fun w ↦ ∑ j, HK ε i j w • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) :=
  continuous_finsetSum _ fun j _ ↦ (HK_continuous hε i j).smul continuous_const

private theorem NJ_contDiff {ε : ℝ} (hε : 0 < ε) (i : Fin 3) : ContDiff ℝ 1 (NJ ε i) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_, dNJ_continuous hε i, NJ_hasFDerivAt hε i⟩

/-- the potentials with kernel `NJ`, `HK` -/
private noncomputable def Wp (ε : ℝ) (i : Fin 3) (g : ℝ³ → ℝ) (x : ℝ³) : ℝ := ∫ y,
    NJ ε i (x - y) * g y
private noncomputable def Tp (ε : ℝ) (i j : Fin 3) (g : ℝ³ → ℝ) (x : ℝ³) : ℝ := ∫ y,
    HK ε i j (x - y) * g y
private noncomputable def Pp (ε : ℝ) (g : ℝ³ → ℝ) (x : ℝ³) : ℝ := ∫ y, phi ε (x - y) * g y

private theorem HK_symm (ε : ℝ) (i j : Fin 3) (w : ℝ³) : HK ε i j w = HK ε j i w := by
  unfold HK
  rw [mul_comm (w i) (w j)]
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]

private theorem Wp_int {ε : ℝ} (hε : 0 < ε) (i : Fin 3) {g : ℝ³ → ℝ} (hg : Integrable g) (x : ℝ³) :
    Integrable fun y ↦ NJ ε i (x - y) * g y :=
  hg.bdd_mul (c := 1 / ε ^ 2)
    ((NJ_continuous hε i).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ NJ_bdd hε i _)

private theorem Tp_int {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) {g : ℝ³ → ℝ} (hg : Integrable g) (x : ℝ³)
    :
    Integrable fun y ↦ HK ε i j (x - y) * g y :=
  hg.bdd_mul (c := 4 / ε ^ 3)
    ((HK_continuous hε i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ HK_bdd hε i j _)

private theorem Wp_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (i : Fin 3) {g : ℝ³ → ℝ} (hg : Integrable g)
    (x : ℝ³) :
    HasFDerivAt (Wp ε i g) (∑ j, Tp ε i j g x • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)) x := by
  have hm : ∀ x : ℝ³, Continuous fun y : ℝ³ ↦ x - y := fun x ↦ continuous_const.sub continuous_id
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := (volume : Measure ℝ³))
    (F := fun x y ↦ NJ ε i (x - y) * g y)
    (F' := fun x y ↦ g y • ∑ j, HK ε i j (x - y) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ))
    (bound := fun y ↦ |g y| * (12 / ε ^ 3)) (x₀ := x) (s := univ) univ_mem
    (Eventually.of_forall fun x ↦ (Wp_int hε i hg x).aestronglyMeasurable) (Wp_int hε i hg x)
    (hg.aestronglyMeasurable.smul ((dNJ_continuous hε i).comp (hm x)).aestronglyMeasurable)
    (Eventually.of_forall fun y x _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (dNJ_norm hε i _) (abs_nonneg _))
    (hg.abs.mul_const _)
    (Eventually.of_forall fun y x _ ↦ by
      have h2 := ((NJ_hasFDerivAt hε i (x - y)).comp x ((hasFDerivAt_id x).sub_const y)).mul_const
        (g y)
      simpa using h2)
  refine h1.congr_fderiv ?_
  have h3 : ∀ y, g y • ∑ j, HK ε i j (x - y) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) =
      ∑ j, (HK ε i j (x - y) * g y) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) := fun y ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  simp only [h3]
  rw [integral_finsetSum _ fun j _ ↦ (Tp_int hε i j hg x).smul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _

/-- `C¹` functions that are bounded with bounded first derivative -/
private def BD {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ C, (∀ p, ‖f p‖ ≤ C) ∧ ∀ p, ‖fderiv ℝ f p‖ ≤ C

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

private theorem BD.mul {f g : E → ℝ} (hf : BD f) (hg : BD g) : BD fun p ↦ f p * g p := by
  obtain ⟨f1, A, f2, f3⟩ := hf
  obtain ⟨g1, B, g2, g3⟩ := hg
  have hA := (norm_nonneg _).trans (f2 0)
  have hB := (norm_nonneg _).trans (g2 0)
  refine ⟨f1.mul g1, A * B + A * B, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [norm_mul]
    have := mul_le_mul (f2 p) (g2 p) (norm_nonneg _) hA
    have : 0 ≤ A * B := by positivity
    linarith
  · rw [fderiv_fun_mul ((f1.differentiable one_ne_zero) p) ((g1.differentiable one_ne_zero) p)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul (f2 p) (g3 p) (norm_nonneg _) hA
    · rw [norm_smul, mul_comm A]; exact mul_le_mul (g2 p) (f3 p) (norm_nonneg _) hB

private theorem BD.add {f g : E → F} (hf : BD f) (hg : BD g) : BD fun p ↦ f p + g p := by
  obtain ⟨f1, A, f2, f3⟩ := hf
  obtain ⟨g1, B, g2, g3⟩ := hg
  refine ⟨f1.add g1, A + B, fun p ↦ (norm_add_le _ _).trans (add_le_add (f2 p) (g2 p)), fun p ↦ ?_⟩
  rw [fderiv_fun_add ((f1.differentiable one_ne_zero) p) ((g1.differentiable one_ne_zero) p)]
  exact (norm_add_le _ _).trans (add_le_add (f3 p) (g3 p))

private theorem BD.smul_const {f : E → ℝ} (hf : BD f) (v : F) : BD fun p ↦ f p • v := by
  obtain ⟨f1, A, f2, f3⟩ := hf
  have hA := (norm_nonneg _).trans (f2 0)
  refine ⟨f1.smul contDiff_const, A * ‖v‖, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [norm_smul]; gcongr; exact f2 p
  · rw [(((f1.differentiable one_ne_zero) p).hasFDerivAt.smul_const v).fderiv]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    gcongr; exact f3 p

private theorem BD.comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}
    (hf : BD f)
    (A : G →L[ℝ] E) : BD fun p ↦ f (A p) := by
  obtain ⟨f1, C, f2, f3⟩ := hf
  have hC := (norm_nonneg _).trans (f2 0)
  refine ⟨f1.comp A.contDiff, C + C * ‖A‖, fun p ↦ (f2 _).trans (by
    have : 0 ≤ C * ‖A‖ := by positivity
    linarith), fun p ↦ ?_⟩
  have h1 := (((f1.differentiable one_ne_zero) (A p)).hasFDerivAt.comp p A.hasFDerivAt).fderiv
  rw [show (fun p ↦ f (A p)) = f ∘ A from rfl, h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have : ‖fderiv ℝ f (A p)‖ * ‖A‖ ≤ C * ‖A‖ := by gcongr; exact f3 _
  linarith

private theorem BD.of_compact {f : E → F} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : BD f :=
    by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  exact ⟨hf, max A B, fun p ↦ (hA p).trans (le_max_left _ _),
      fun p ↦ (hB p).trans (le_max_right _ _)⟩
end

/-- cutoff at radius `M` -/
private noncomputable def cut (M : ℝ) (y : ℝ³) : ℝ := Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)

private theorem cut_eq_one {M : ℝ} (hM : 0 < M) {y : ℝ³} (hy : ‖y‖ ≤ M) : cut M y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖y‖ ^ 2 / M ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
  linarith

private theorem cut_contDiff (M : ℝ) : ContDiff ℝ 1 (cut M) := by
  unfold cut
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

private theorem cut_compact {M : ℝ} (hM : 0 < M) : HasCompactSupport (cut M) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (2 * M)) fun y hy ↦ ?_
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 2 * M < ‖y‖ := by simpa using hy
  have : 2 ≤ ‖y‖ ^ 2 / M ^ 2 := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  linarith

/-- the regularised Biot-Savart kernel for `ω = ξ (-y₁, y₀, 0)`, clamped at radius `M` -/
private noncomputable def BSk (ε M : ℝ) (p : ℝ³ × ℝ³) : ℝ³ :=
  (cut M p.2 * -(p.2 0) * NJ ε 2 (p.1 - p.2)) • EuclideanSpace.single 0 1 +
  (cut M p.2 * -(p.2 1) * NJ ε 2 (p.1 - p.2)) • EuclideanSpace.single 1 1 +
  ((cut M p.2 * p.2 0) * NJ ε 0 (p.1 - p.2) + (cut M p.2 * p.2 1) * NJ ε 1 (p.1 - p.2)) •
    EuclideanSpace.single 2 1

private theorem BSk_BD {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) : BD (BSk ε M) := by
  have hN : ∀ i, BD fun p : ℝ³ × ℝ³ ↦ NJ ε i (p.1 - p.2) := by
    intro i
    have h1 : BD (NJ ε i) := ⟨NJ_contDiff hε i, 1 / ε ^ 2 + 12 / ε ^ 3, fun p ↦
      (NJ_bdd hε i p).trans (by have : 0 < 12 / ε ^ 3 := by positivity
                                linarith), fun p ↦ by
      rw [(NJ_hasFDerivAt hε i p).fderiv]
      exact (dNJ_norm hε i p).trans (by have : 0 < 1 / ε ^ 2 := by positivity
                                        linarith)⟩
    exact h1.comp_clm (ContinuousLinearMap.fst ℝ ℝ³ ℝ³ - ContinuousLinearMap.snd ℝ ℝ³ ℝ³)
  have hc : ∀ i : Fin 3, BD fun p : ℝ³ × ℝ³ ↦ cut M p.2 * p.2 i := by
    intro i
    have h1 : BD fun y : ℝ³ ↦ cut M y * y i :=
      BD.of_compact ((cut_contDiff M).mul (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff)
        ((cut_compact hM).mul_right)
    exact h1.comp_clm (ContinuousLinearMap.snd ℝ ℝ³ ℝ³)
  have hc' : ∀ i : Fin 3, BD fun p : ℝ³ × ℝ³ ↦ cut M p.2 * -(p.2 i) := by
    intro i
    have h1 : BD fun y : ℝ³ ↦ cut M y * -(y i) :=
      BD.of_compact ((cut_contDiff M).mul (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.neg)
        ((cut_compact hM).mul_right)
    exact h1.comp_clm (ContinuousLinearMap.snd ℝ ℝ³ ℝ³)
  exact ((((hc' 0).mul (hN 2)).smul_const _).add (((hc' 1).mul (hN 2)).smul_const _)).add
    ((((hc 0).mul (hN 0)).add ((hc 1).mul (hN 1))).smul_const _)

private theorem BSk_apply (ε M : ℝ) (x y : ℝ³) :
    BSk ε M (x, y) 0 = cut M y * -(y 0) * NJ ε 2 (x - y) ∧
    BSk ε M (x, y) 1 = cut M y * -(y 1) * NJ ε 2 (x - y) ∧
    BSk ε M (x, y) 2 = (cut M y * y 0) * NJ ε 0 (x - y) + (cut M y * y 1) * NJ ε 1 (x - y) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [BSk]

/-- the symmetries of axisymmetric flows without swirl -/
private noncomputable def iso (p q δ e : ℝ) (h : p ^ 2 + q ^ 2 = 1) (hδ : δ ^ 2 = 1)
    (he : e ^ 2 = 1) :
    ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := !₂[p * v 0 - δ * q * v 1, q * v 0 + δ * p * v 1, e * v 2]
  invFun v := !₂[p * v 0 + q * v 1, -(δ * q) * v 0 + δ * p * v 1, e * v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination (v 0) * h
    · linear_combination (v 1) * (δ ^ 2 * h + hδ)
    · linear_combination (v 2) * he
  right_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination (v 0) * (h + q ^ 2 * hδ) - v 1 * p * q * hδ
    · linear_combination (v 1) * (h + p ^ 2 * hδ) - v 0 * p * q * hδ
    · linear_combination (v 2) * he
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]
    linear_combination (v 0 ^ 2 + v 1 ^ 2 * δ ^ 2) * h + v 1 ^ 2 * hδ + v 2 ^ 2 * he

private theorem iso_apply (p q δ e : ℝ) (h : p ^ 2 + q ^ 2 = 1) (hδ : δ ^ 2 = 1) (he : e ^ 2 = 1)
    (v : ℝ³) :
    iso p q δ e h hδ he v 0 = p * v 0 - δ * q * v 1 ∧
    iso p q δ e h hδ he v 1 = q * v 0 + δ * p * v 1 ∧ iso p q δ e h hδ he v 2 = e * v 2 :=
  ⟨rfl, rfl, rfl⟩

private theorem BSk_iso (ε M p q δ e : ℝ) (h : p ^ 2 + q ^ 2 = 1) (hδ : δ ^ 2 = 1) (he : e ^ 2 = 1)
    (x y : ℝ³) : BSk ε M (iso p q δ e h hδ he x, iso p q δ e h hδ he y) =
      e • iso p q δ e h hδ he (BSk ε M (x, y)) := by
  set g := iso p q δ e h hδ he with hg
  obtain ⟨a0, a1, a2⟩ := BSk_apply ε M (g x) (g y)
  obtain ⟨b0, b1, b2⟩ := BSk_apply ε M x y
  obtain ⟨c0, c1, c2⟩ := iso_apply p q δ e h hδ he (BSk ε M (x, y))
  have hcut : cut M (g y) = cut M y := by simp only [cut, LinearIsometryEquiv.norm_map]
  have hnn : nn ε (g x - g y) = nn ε (x - y) := by
    rw [← map_sub]; simp only [nn, LinearIsometryEquiv.norm_map]
  obtain ⟨y0, y1, y2⟩ := iso_apply p q δ e h hδ he y
  obtain ⟨w0, w1, w2⟩ := iso_apply p q δ e h hδ he (x - y)
  rw [← hg] at c0 c1 c2 y0 y1 y2 w0 w1 w2
  rw [map_sub] at w0 w1 w2
  have n : ∀ i, NJ ε i (g x - g y) = -((g x - g y) i) / nn ε (x - y) ^ 3 := fun i ↦ by rw [NJ, hnn]
  ext i
  fin_cases i
  · change BSk ε M (g x, g y) 0 = e * g (BSk ε M (x, y)) 0
    rw [a0, c0, b0, b1, hcut, n, w2, y0]; simp only [NJ]; ring
  · change BSk ε M (g x, g y) 1 = e * g (BSk ε M (x, y)) 1
    rw [a1, c1, b0, b1, hcut, n, w2, y1]; simp only [NJ]; ring
  · change BSk ε M (g x, g y) 2 = e * g (BSk ε M (x, y)) 2
    rw [a2, c2, b2, hcut, n, n, w0, w1, y0, y1]; simp only [NJ]
    linear_combination (-(cut M y) * ((x - y) 0 * y 0 + (x - y) 1 * y 1 * δ ^ 2) / nn ε (x -
        y) ^ 3) * h
      + (-(cut M y) * ((x - y) 1 * y 1) / nn ε (x - y) ^ 3) * hδ
      - (-(cut M y) * ((x - y) 0 * y 0 + (x - y) 1 * y 1) / nn ε (x - y) ^ 3) * he

/-- sup bound for the weakly singular potential -/
private theorem Wp_sup {ε : ℝ} (hε : 0 < ε) (i : Fin 3) {σ M L W : ℝ} {g : ℝ³ → ℝ}
    (hg : Dens σ M L W g)
    (hW : 0 ≤ W) (x : ℝ³) : |Wp ε i g x| ≤ M * (kap + W) := by
  obtain ⟨hgi, hgn⟩ := hg.int hW
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.bdd 0)
  obtain ⟨r1, r2⟩ := rad 1 1 one_pos one_pos
  have hgt : Integrable fun w ↦ g (x - w) := hgi.comp_sub_left x
  have e0 : Wp ε i g x = ∫ w, NJ ε i w * g (x - w) := by
    unfold Wp
    rw [← integral_sub_left_eq_self (fun w ↦ NJ ε i w * g (x - w)) volume x]
    simp
  have hfi : Integrable fun w ↦ NJ ε i w * g (x - w) :=
    hgt.bdd_mul (c := 1 / ε ^ 2) (NJ_continuous hε i).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ NJ_bdd hε i w)
  rw [e0, ← integral_add_compl measurableSet_ball hfi (s := ball (0 : ℝ³) 1)]
  refine (abs_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have h1 : |∫ w in ball (0 : ℝ³) 1, NJ ε i w * g (x - w)| ≤
        ∫ w in ball (0 : ℝ³) 1, M * ‖w‖ ^ ((1 : ℝ) - 3) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (r1.const_mul _) (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hw : w = 0
      · subst hw; simp only [NJ, PiLp.zero_apply, neg_zero, zero_div, abs_zero,
          zero_mul]; positivity
      · have hw' := norm_pos_iff.2 hw
        calc _ ≤ 1 / ‖w‖ ^ 2 * M := mul_le_mul (NJ_abs_le' hε i w hw) (hg.bdd _) (abs_nonneg _)
                (by positivity)
          _ = _ := by rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw'.le,
                        Real.rpow_natCast]; ring
    rw [integral_const_mul, r2] at h1
    simpa using h1
  · have h1 : |∫ w in (ball (0 : ℝ³) 1)ᶜ, NJ ε i w * g (x - w)| ≤
        ∫ w in (ball (0 : ℝ³) 1)ᶜ, |g (x - w)| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hgt.abs.integrableOn ?_
      refine (ae_restrict_iff' measurableSet_ball.compl).2 (Eventually.of_forall fun w hw ↦ ?_)
      have hw1 : 1 ≤ ‖w‖ := by simpa using hw
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ((NJ_abs_le' hε i w
        (norm_pos_iff.1 (by linarith))).trans ?_)
      rw [div_le_one (by positivity)]
      nlinarith
    refine h1.trans ((setIntegral_le_integral hgt.abs
      (Eventually.of_forall fun w ↦ abs_nonneg _)).trans ?_)
    rw [integral_sub_left_eq_self (fun w ↦ |g w|) volume x]
    exact hgn

/-- far away from the support the singular integral is a plain integral -/
private theorem Tp_far {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) {g : ℝ³ → ℝ} (hgi : Integrable g) (ρ : ℝ)
    (hρ : ∀ y, g y ≠ 0 → ‖y‖ ≤ ρ) (x : ℝ³) (hx : 0 < ‖x‖) (hx2 : 2 * ρ ≤ ‖x‖) :
    |Tp ε i j g x| ≤ 32 / ‖x‖ ^ 3 * ∫ y, |g y| := by
  unfold Tp
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hgi.abs.const_mul _) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hy : g y = 0
  · simp [hy]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := hρ y hy
  have h2 : ‖x‖ / 2 ≤ ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
  refine (HK_abs_le' hε i j _ (norm_pos_iff.1 (by linarith))).trans ?_
  calc 4 / ‖x - y‖ ^ 3 ≤ 4 / (‖x‖ / 2) ^ 3 := by gcongr
    _ = _ := by field_simp; norm_num

private theorem rpow_weaken {A d γ γ' t : ℝ} (hd : 0 ≤ d) (h0 : 0 ≤ γ') (h : γ' ≤ γ) (hA : 0 ≤ A)
    (h1 : t ≤ A) (h2 : t ≤ A * d ^ γ) : t ≤ A * d ^ γ' := by
  rcases le_total 1 d with h3 | h3
  · exact h1.trans (le_mul_of_one_le_right hA (Real.one_le_rpow h3 h0))
  · rcases eq_or_lt_of_le hd with h4 | h4
    · subst h4
      rcases eq_or_lt_of_le h0 with h5 | h5
      · rw [← h5, Real.rpow_zero, mul_one]; exact h1
      · rw [Real.zero_rpow h5.ne']; rwa [Real.zero_rpow (by linarith)] at h2
    · exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h4 h3 h) hA)

/-- families of functions on `ℝ³ × S`, uniformly bounded and uniformly Hölder -/
private def UH (S : Set ℝ) (γ : ℝ) (g : ℕ → ℝ³ → ℝ → ℝ) : Prop :=
  ∃ M, 0 ≤ M ∧ ∀ k, ∀ s ∈ S, (∀ x, |g k x s| ≤ M) ∧
    (∀ x x', |g k x s - g k x' s| ≤ M * ‖x - x'‖ ^ γ) ∧
    ∀ s' ∈ S, ∀ x, |g k x s - g k x s'| ≤ M * |s - s'| ^ γ

section
variable {S : Set ℝ} {γ : ℝ} {f g : ℕ → ℝ³ → ℝ → ℝ}

private theorem UH.mono {γ' : ℝ} (hg : UH S γ g) (h0 : 0 ≤ γ') (h : γ' ≤ γ) : UH S γ' g := by
  obtain ⟨M, hM, H⟩ := hg
  refine ⟨2 * M, by positivity, fun k s hs ↦ ?_⟩
  obtain ⟨a, b, c⟩ := H k s hs
  have h2 : ∀ d : ℝ, 0 ≤ d → M * d ^ γ ≤ 2 * M * d ^ γ := fun d hd ↦ by
    have : 0 ≤ M * d ^ γ := by positivity
    linarith
  refine ⟨fun x ↦ (a x).trans (by linarith), fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩
  · exact rpow_weaken (norm_nonneg _) h0 h (by positivity)
      ((abs_sub _ _).trans (by linarith [a x, a x'])) ((b x x').trans (h2 _ (norm_nonneg _)))
  · exact rpow_weaken (abs_nonneg _) h0 h (by positivity)
      ((abs_sub _ _).trans (by linarith [a x, (H k s' hs').1 x]))
      ((c s' hs' x).trans (h2 _ (abs_nonneg _)))

private theorem UH.add (hf : UH S γ f) (hg : UH S γ g) : UH S γ fun k x s ↦ f k x s + g k x s := by
  obtain ⟨A, hA, HA⟩ := hf
  obtain ⟨B, hB, HB⟩ := hg
  have key : ∀ a b a' b' c d : ℝ, |a - a'| ≤ c → |b - b'| ≤ d → |a + b - (a' + b')| ≤ c + d := by
    intro a b a' b' c d h1 h2
    rw [add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨A + B, by positivity, fun k s hs ↦ ⟨fun x ↦ ?_, fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add ((HA k s hs).1 x) ((HB k s hs).1 x))
  · rw [add_mul]; exact key _ _ _ _ _ _ ((HA k s hs).2.1 x x') ((HB k s hs).2.1 x x')
  · rw [add_mul]; exact key _ _ _ _ _ _ ((HA k s hs).2.2 s' hs' x) ((HB k s hs).2.2 s' hs' x)

private theorem UH.neg (hf : UH S γ f) : UH S γ fun k x s ↦ -f k x s := by
  obtain ⟨A, hA, HA⟩ := hf
  refine ⟨A, hA, fun k s hs ↦ ⟨fun x ↦ ?_, fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · rw [abs_neg]; exact (HA k s hs).1 x
  · rw [neg_sub_neg, abs_sub_comm]; exact (HA k s hs).2.1 x x'
  · rw [neg_sub_neg, abs_sub_comm]; exact (HA k s hs).2.2 s' hs' x

private theorem UH.sub (hf : UH S γ f) (hg : UH S γ g) : UH S γ fun k x s ↦ f k x s - g k x s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem UH.mul (hf : UH S γ f) (hg : UH S γ g) : UH S γ fun k x s ↦ f k x s * g k x s := by
  obtain ⟨A, hA, HA⟩ := hf
  obtain ⟨B, hB, HB⟩ := hg
  have key : ∀ a b a' b' d : ℝ, 0 ≤ d → |a| ≤ A → |b'| ≤ B → |a - a'| ≤ A * d → |b - b'| ≤ B * d →
      |a * b - a' * b'| ≤ 2 * (A * B) * d := by
    intro a b a' b' d hd h1 h2 h3 h4
    have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h5 := mul_le_mul h1 h4 (abs_nonneg _) hA
    have h6 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    linarith
  refine ⟨2 * (A * B), by positivity, fun k s hs ↦ ⟨fun x ↦ ?_, fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · rw [abs_mul]
    have := mul_le_mul ((HA k s hs).1 x) ((HB k s hs).1 x) (abs_nonneg _) hA
    have : 0 ≤ A * B := by positivity
    linarith
  · exact key _ _ _ _ _ (by positivity) ((HA k s hs).1 x) ((HB k s hs).1 x') ((HA k s hs).2.1 x x')
      ((HB k s hs).2.1 x x')
  · exact key _ _ _ _ _ (by positivity) ((HA k s hs).1 x) ((HB k s' hs').1 x)
      ((HA k s hs).2.2 s' hs' x) ((HB k s hs).2.2 s' hs' x)

private theorem holder_continuous {γ : ℝ} (hγ : 0 < γ) {M : ℝ} {g : ℝ³ → ℝ}
    (h : ∀ x x', |g x - g x'| ≤ M * ‖x - x'‖ ^ γ) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun y ↦ M * ‖y - x‖ ^ γ) (𝓝 x) (𝓝 0) := by
    have h2 : Continuous fun y : ℝ³ ↦ M * ‖y - x‖ ^ γ :=
      continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ.le)
    simpa [Real.zero_rpow hγ.ne'] using h2.tendsto x
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ h y x) h1

/-- the slices and differences of slices of a uniform family are densities -/
private theorem slice_dens (hγ : 0 < γ) {M ρ : ℝ}
    (H : ∀ k, ∀ s ∈ S, (∀ x, |g k x s| ≤ M) ∧ (∀ x x', |g k x s - g k x' s| ≤ M * ‖x - x'‖ ^ γ) ∧
      ∀ s' ∈ S, ∀ x, |g k x s - g k x s'| ≤ M * |s - s'| ^ γ)
    (hρ : ∀ k, ∀ s ∈ S, ∀ x, ρ < ‖x‖ → g k x s = 0) (k : ℕ) (s : ℝ) (hs : s ∈ S) :
    Dens γ M M (volume (closedBall (0 : ℝ³) ρ)).toReal (g k · s) ∧
    ∀ s' ∈ S, Dens γ (M * |s - s'| ^ γ) (2 * M) (volume (closedBall (0 : ℝ³) ρ)).toReal
      (fun x ↦ g k x s - g k x s') := by
  have hfin : volume (closedBall (0 : ℝ³) ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hv := (ENNReal.ofReal_toReal hfin).ge
  have h1 := (holder_continuous hγ (H k s hs).2.1).measurable
  refine ⟨⟨h1, (H k s hs).1, (H k s hs).2.1, _, measurableSet_closedBall, hv, fun y hy ↦
    hρ k s hs y (by simpa using hy)⟩, fun s' hs' ↦ ⟨h1.sub
      (holder_continuous hγ (H k s' hs').2.1).measurable, (H k s hs).2.2 s' hs', fun y y' ↦ ?_, _,
      measurableSet_closedBall, hv, fun y hy ↦ ?_⟩⟩
  · have h2 := (H k s hs).2.1 y y'
    have h3 := (H k s' hs').2.1 y y'
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith
  · have hy' : ρ < ‖y‖ := by simpa using hy
    rw [hρ k s hs y hy', hρ k s' hs' y hy', sub_zero]

variable {ε : ℕ → ℝ} {ρ : ℝ}

private theorem UH.W (hε : ∀ k, 0 < ε k) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hg : UH S γ g)
    (hρ : ∀ k, ∀ s ∈ S, ∀ x, ρ < ‖x‖ → g k x s = 0) (i : Fin 3) :
    UH S γ fun k x s ↦ Wp (ε k) i (g k · s) x := by
  obtain ⟨M, hM, H⟩ := hg
  set v := (volume (closedBall (0 : ℝ³) ρ)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨C, hC, HT⟩ := T_main γ 1 v hγ hγ1 one_pos le_rfl hv0
  have hk := kap_nonneg
  have hd := slice_dens hγ H hρ
  have hT : ∀ k, ∀ s ∈ S, ∀ j x, |Tp (ε k) i j (g k · s) x| ≤ C * M := by
    intro k s hs j x
    have h1 := (HT (ε k) (hε k) i j (g k · s) M M 1 1 one_pos le_rfl (by simp)
      (by simpa using (hd k s hs).1)).1 x
    simpa [Tp] using h1
  set A := 2 * (M * (kap + v)) + 3 * (C * M) with hA
  have hA0 : 0 ≤ M * (kap + v) := by positivity
  have hA1 : 0 ≤ C * M := by positivity
  have hsup : ∀ k, ∀ s ∈ S, ∀ x, |Wp (ε k) i (g k · s) x| ≤ M * (kap + v) := fun k s hs x ↦
    Wp_sup (hε k) i (hd k s hs).1 hv0 x
  refine ⟨A, by positivity, fun k s hs ↦ ⟨fun x ↦ (hsup k s hs x).trans (by linarith),
    fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · refine rpow_weaken (γ := 1) (norm_nonneg _) hγ.le hγ1 (by positivity)
      ((abs_sub _ _).trans (by linarith [hsup k s hs x, hsup k s hs x'])) ?_
    rw [Real.rpow_one]
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := Wp (ε k) i (g k · s)) (C := 3 * (C * M))
      (fun x _ ↦ (Wp_hasFDerivAt (hε k) i ((hd k s hs).1.int hv0).1 x).hasFDerivWithinAt)
      (fun x _ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ j, ‖Tp (ε k) i j (g k · s) x * (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) h‖ ≤
            C * M * ‖h‖ := by
          intro j
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hT k s hs j x) (coord_le h j) (norm_nonneg _) (by positivity)
        refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring) (mem_univ x') (mem_univ x)
    refine h1.trans ?_
    gcongr
    linarith
  · have h1 : Wp (ε k) i (g k · s) x - Wp (ε k) i (g k · s') x =
        Wp (ε k) i (fun x ↦ g k x s - g k x s') x := by
      unfold Wp
      rw [← integral_sub (Wp_int (hε k) i ((hd k s hs).1.int hv0).1 x)
        (Wp_int (hε k) i ((hd k s' hs').1.int hv0).1 x)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [h1]
    refine (Wp_sup (hε k) i ((hd k s hs).2 s' hs') hv0 x).trans ?_
    have h2 : 0 ≤ |s - s'| ^ γ := by positivity
    nlinarith

private theorem UH.T (hε : ∀ k, 0 < ε k) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hg : UH S γ g)
    (hρ : ∀ k, ∀ s ∈ S, ∀ x, ρ < ‖x‖ → g k x s = 0) (i j : Fin 3) :
    UH S (γ / 8) fun k x s ↦ Tp (ε k) i j (g k · s) x := by
  obtain ⟨M, hM, H⟩ := hg
  set v := (volume (closedBall (0 : ℝ³) ρ)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  obtain ⟨C, hC, HT⟩ := T_main γ (1 / 2) v hγ hγ1 (by norm_num) (by norm_num) hv0
  have hd := slice_dens hγ H hρ
  have hT : ∀ k, ∀ s ∈ S, (∀ x, |Tp (ε k) i j (g k · s) x| ≤ C * M) ∧
      ∀ x h, |Tp (ε k) i j (g k · s) (x + h) - Tp (ε k) i j (g k · s) x| ≤
        C * M * ‖h‖ ^ (γ / 8) := by
    intro k s hs
    obtain ⟨h1, h2⟩ := HT (ε k) (hε k) i j (g k · s) M M 1 1 one_pos le_rfl (by simp)
      (by simpa using (hd k s hs).1)
    refine ⟨fun x ↦ by simpa [Tp] using h1 x, fun x h ↦ ?_⟩
    have h3 := h2 x h
    rw [Real.one_rpow, mul_one, div_one, show 1 / 2 * γ / 4 = γ / 8 by ring] at h3
    exact h3
  have hCM : 0 ≤ C * M := by positivity
  refine ⟨4 * (C * M), by positivity, fun k s hs ↦ ⟨fun x ↦ ((hT k s hs).1 x).trans (by linarith),
    fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · have h1 := (hT k s hs).2 x' (x - x')
    rw [add_sub_cancel] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine rpow_weaken (γ := γ / 2) (abs_nonneg _) (by positivity) (by linarith) (by positivity)
      ((abs_sub _ _).trans (by linarith [(hT k s hs).1 x, (hT k s' hs').1 x])) ?_
    have hb : |Tp (ε k) i j (g k · s) x - Tp (ε k) i j (g k · s') x| ≤ 2 * (C * M) :=
      (abs_sub _ _).trans (by linarith [(hT k s hs).1 x, (hT k s' hs').1 x])
    rcases eq_or_ne s s' with rfl | hne
    · simp only [sub_self, abs_zero]; positivity
    have hss : 0 < |s - s'| := abs_pos.2 (sub_ne_zero.2 hne)
    set a := |s - s'| ^ γ with ha
    have ha0 : 0 < a := by positivity
    have ha2 : |s - s'| ^ (γ / 2) = a ^ (1 / 2 : ℝ) := by
      rw [ha, ← Real.rpow_mul hss.le]; congr 1; ring
    rw [ha2]
    rcases le_total 2 a with h2 | h2
    · have h3 : 1 ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    · have h1 : Tp (ε k) i j (g k · s) x - Tp (ε k) i j (g k · s') x =
          Tp (ε k) i j (fun x ↦ g k x s - g k x s') x := by
        unfold Tp
        rw [← integral_sub (Tp_int (hε k) i j ((hd k s hs).1.int hv0).1 x)
          (Tp_int (hε k) i j ((hd k s' hs').1.int hv0).1 x)]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
      rw [h1]
      have h4 := (HT (ε k) (hε k) i j (fun x ↦ g k x s - g k x s') (M * a) (2 * M) 1 (2 / a) one_pos
        ((one_le_div ha0).2 h2) (by rw [Real.one_rpow, mul_one]; exact le_of_eq (by field_simp))
        (by simpa using (hd k s hs).2 s' hs')).1 x
      refine h4.trans ?_
      rw [Real.div_rpow (by norm_num) ha0.le]
      have h5 : a = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add ha0]; norm_num
      have h6 : 0 < a ^ (1 / 2 : ℝ) := by positivity
      have h7 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h8 : C * (M * a) * (2 ^ (1 / 2 : ℝ) / a ^ (1 / 2 : ℝ)) =
          C * M * 2 ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
        nth_rewrite 1 [h5]; field_simp
      rw [h8]
      refine mul_le_mul_of_nonneg_right ?_ h6.le
      nlinarith

private theorem phi_conv {ε : ℝ} (_hε : 0 < ε) (g : ℝ³ → ℝ) (x : ℝ³) :
    Pp ε g x = ∫ w, phi ε w * g (x - w) := by
  unfold Pp
  rw [← integral_sub_left_eq_self (fun w ↦ phi ε w * g (x - w)) volume x]
  simp

private theorem Pp_bound {ε : ℝ} (hε : 0 < ε) (g : ℝ³ → ℝ) (M : ℝ) (hg : ∀ x, |g x| ≤ M) (x : ℝ³) :
    |Pp ε g x| ≤ (∫ w : ℝ³, phi 1 w) * M := by
  rw [phi_conv hε, ← phi_integral hε, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((phi_integrable hε).mul_const _)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg hε w)]
  exact mul_le_mul_of_nonneg_left (hg _) (phi_nonneg hε w)

private theorem phi_mul_int {ε : ℝ} (hε : 0 < ε) (g : ℝ³ → ℝ) (M : ℝ) (hg : ∀ x, |g x| ≤ M)
    (hgc : Continuous g) (x : ℝ³) : Integrable fun w ↦ phi ε w * g (x - w) :=
  (phi_integrable hε).mul_bdd (c := M)
    (hgc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ hg _)

private theorem UH.P (hε : ∀ k, 0 < ε k) (hγ : 0 < γ) (hg : UH S γ g) :
    UH S γ fun k x s ↦ Pp (ε k) (g k · s) x := by
  obtain ⟨M, hM, H⟩ := hg
  set c₀ : ℝ := ∫ w : ℝ³, phi 1 w with hc₀
  have hc₀' : 0 ≤ c₀ := integral_nonneg fun w ↦ phi_nonneg one_pos w
  have hi : ∀ k, ∀ s ∈ S, ∀ x, Integrable fun w ↦ phi (ε k) w * g k (x - w) s := fun k s hs x ↦
    phi_mul_int (hε k) (g k · s) M (H k s hs).1 (holder_continuous hγ (H k s hs).2.1) x
  have key : ∀ k, ∀ f : ℝ³ → ℝ, ∀ D : ℝ, (∀ w, |f w| ≤ D) → |∫ w, phi (ε k) w * f w| ≤ c₀ * D := by
    intro k f D hf
    rw [hc₀, ← phi_integral (hε k), ← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((phi_integrable (hε k)).mul_const _)
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg (hε k) w)]
    exact mul_le_mul_of_nonneg_left (hf _) (phi_nonneg (hε k) w)
  refine ⟨c₀ * M, by positivity, fun k s hs ↦ ⟨fun x ↦ Pp_bound (hε k) _ M (H k s hs).1 x,
    fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · simp only [phi_conv (hε k)]
    rw [← integral_sub (hi k s hs x) (hi k s hs x'), mul_assoc]
    simp only [← mul_sub]
    refine key k _ _ fun w ↦ ?_
    have := (H k s hs).2.1 (x - w) (x' - w)
    rwa [sub_sub_sub_cancel_right] at this
  · simp only [phi_conv (hε k)]
    rw [← integral_sub (hi k s hs x) (hi k s' hs' x), mul_assoc]
    simp only [← mul_sub]
    exact key k _ _ fun w ↦ (H k s hs).2.2 s' hs' _

/-- `Pp ε g` approximates `(∫ w, phi 1 w) * g` on Hölder functions as `ε → 0⁺` -/
private theorem Pp_approx (hγ : 0 < γ) (hγ1 : γ ≤ 1) : ∃ C, ∀ ε > 0, ∀ (g : ℝ³ → ℝ) (M : ℝ), 0 ≤ M →
    (∀ x, |g x| ≤ M) → (∀ x x', |g x - g x'| ≤ M * ‖x - x'‖ ^ γ) → ∀ x,
      |Pp ε g x - (∫ w : ℝ³, phi 1 w) * g x| ≤ C * M * ε ^ γ := by
  have h1 : Integrable fun w : ℝ³ ↦ phi 1 w * ‖w‖ ^ γ := by
    have h2 : Integrable (fun x : ℝ³ ↦ (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
    refine (h2.const_mul 3).mono' ((phi_continuous one_pos).mul
      (Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hγ.le)).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ ?_)
    have h3 : 0 < nn 1 w := nn_pos one_pos w
    have h4 : 1 ≤ nn 1 w := eps_le_nn 1 w
    have h5 : ‖w‖ ^ γ ≤ nn 1 w := by
      calc ‖w‖ ^ γ ≤ nn 1 w ^ γ := Real.rpow_le_rpow (norm_nonneg _) (norm_le_nn 1 w) hγ.le
        _ ≤ nn 1 w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4 hγ1
        _ = nn 1 w := Real.rpow_one _
    have h6 : (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ) / 2) = 1 / nn 1 w ^ 4 := by
      have h7 : 1 + ‖w‖ ^ 2 = nn 1 w ^ 2 := by rw [nn_sq]; ring
      rw [h7, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
      norm_num
    rw [h6, Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg one_pos w),
      abs_of_nonneg (by positivity)]
    calc phi 1 w * ‖w‖ ^ γ ≤ phi 1 w * nn 1 w :=
          mul_le_mul_of_nonneg_left h5 (phi_nonneg one_pos w)
      _ = _ := by unfold phi; field_simp
  refine ⟨∫ w : ℝ³, phi 1 w * ‖w‖ ^ γ, fun ε hε g M hM hb hh x ↦ ?_⟩
  have hgc := holder_continuous hγ hh
  have h2 : Pp ε g x - (∫ w : ℝ³, phi 1 w) * g x = ∫ w, phi ε w * (g (x - w) - g x) := by
    rw [phi_conv hε, ← phi_integral hε, ← integral_mul_const,
      ← integral_sub (phi_mul_int hε g M hb hgc x) ((phi_integrable hε).mul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by ring)
  have h3 : ∀ w : ℝ³, phi ε (ε • w) * ‖ε • w‖ ^ γ = (ε ^ 3)⁻¹ * ε ^ γ * (phi 1 w * ‖w‖ ^ γ) := by
    intro w
    rw [phi_scale hε, norm_smul, Real.norm_of_nonneg hε.le, Real.mul_rpow hε.le (norm_nonneg _)]
    ring
  have h4 : Integrable fun w : ℝ³ ↦ phi ε w * ‖w‖ ^ γ := by
    refine (integrable_comp_smul_iff volume (fun w : ℝ³ ↦ phi ε w * ‖w‖ ^ γ) hε.ne').1 ?_
    simp only [h3]
    exact h1.const_mul _
  have h5 : ∫ w : ℝ³, phi ε w * ‖w‖ ^ γ = ε ^ γ * ∫ w : ℝ³, phi 1 w * ‖w‖ ^ γ := by
    have h6 := Measure.integral_comp_smul (volume : Measure ℝ³) (fun w : ℝ³ ↦ phi ε w * ‖w‖ ^ γ) ε
    simp only [h3, integral_const_mul] at h6
    have hfr : Module.finrank ℝ ℝ³ = 3 := by simp
    rw [hfr, abs_of_pos (by positivity), smul_eq_mul, mul_assoc] at h6
    exact (mul_left_cancel₀ (by positivity) h6).symm
  rw [h2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h4.const_mul M) (Eventually.of_forall fun w ↦ ?_)).trans
    (le_of_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg hε w)]
    have h7 := hh (x - w) x
    rw [show x - w - x = -w by abel, norm_neg] at h7
    calc _ ≤ phi ε w * (M * ‖w‖ ^ γ) := mul_le_mul_of_nonneg_left h7 (phi_nonneg hε w)
      _ = _ := by ring
  · rw [integral_const_mul, h5]; ring

end

/-- odd power profile -/
private noncomputable def psi (t : ℝ) : ℝ := if 0 ≤ t then t ^ (1 / 9 : ℝ) else -(-t) ^ (1 / 9 : ℝ)

private theorem abs_psi (t : ℝ) : |psi t| = |t| ^ (1 / 9 : ℝ) := by
  unfold psi
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (by positivity)]
  · have h' : t < 0 := not_le.1 h
    rw [abs_neg, abs_of_neg h', abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

private theorem psi_neg (t : ℝ) : psi (-t) = -psi t := by
  unfold psi
  rcases lt_trichotomy t 0 with h | h | h
  · simp [h.le, not_le.2 h]
  · subst h; simp
  · simp [h.le, not_le.2 h]

private theorem psi_mul_nonneg (t : ℝ) : 0 ≤ t * psi t := by
  unfold psi
  split_ifs with h
  · positivity
  · have h' : t < 0 := not_le.1 h
    have : 0 ≤ (-t) ^ (1 / 9 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith

private theorem psi_holder (a b : ℝ) : |psi a - psi b| ≤ 2 * |a - b| ^ (1 / 9 : ℝ) := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → |psi a - psi b| ≤ 2 * |a - b| ^ (1 / 9 : ℝ) := by
    intro a b hb hab
    have ha := hb.trans hab
    have h1 : a ^ (1 / 9 : ℝ) ≤ b ^ (1 / 9 : ℝ) + (a - b) ^ (1 / 9 : ℝ) := by
      have := Real.rpow_add_le_add_rpow (p := 1 / 9) hb (sub_nonneg.2 hab) (by norm_num)
          (by norm_num)
      rwa [add_sub_cancel] at this
    have h2 : b ^ (1 / 9 : ℝ) ≤ a ^ (1 / 9 : ℝ) := Real.rpow_le_rpow hb hab (by norm_num)
    have h3 : 0 ≤ (a - b) ^ (1 / 9 : ℝ) := Real.rpow_nonneg (sub_nonneg.2 hab) _
    simp only [psi, ha, hb, ite_true]
    rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 hab)]
    linarith
  have key2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |psi a - psi b| ≤ 2 * |a - b| ^ (1 / 9 : ℝ) := by
    intro a b ha hb
    rcases le_total b a with h | h
    · exact key a b hb h
    · rw [abs_sub_comm, abs_sub_comm a]; exact key b a ha h
  have key3 : ∀ a b : ℝ, 0 ≤ a → b ≤ 0 → |psi a - psi b| ≤ 2 * |a - b| ^ (1 / 9 : ℝ) := by
    intro a b ha hb
    refine (abs_sub _ _).trans ?_
    rw [abs_psi, abs_psi]
    have h1 : |a| ^ (1 / 9 : ℝ) ≤ |a - b| ^ (1 / 9 : ℝ) := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
    have h2 : |b| ^ (1 / 9 : ℝ) ≤ |a - b| ^ (1 / 9 : ℝ) := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      rw [abs_of_nonpos hb, abs_of_nonneg (by linarith)]; linarith
    linarith
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact key2 a b ha hb
  · exact key3 a b ha hb
  · rw [abs_sub_comm, abs_sub_comm a]; exact key3 b a hb ha
  · have h1 := key2 (-a) (-b) (by linarith) (by linarith)
    rw [psi_neg, psi_neg, neg_sub_neg, neg_sub_neg, abs_sub_comm, abs_sub_comm b] at h1
    exact h1

private theorem psi_continuous : Continuous psi := by
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun y ↦ 2 * |y - x| ^ (1 / 9 : ℝ)) (𝓝 x) (𝓝 0) := by
    have h2 : Continuous fun y : ℝ ↦ 2 * |y - x| ^ (1 / 9 : ℝ) :=
      continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num))
    have h3 := h2.tendsto x
    rw [sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero] at h3
    exact h3
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ psi_holder y x) h1

/-- squared distance to the axis -/
private noncomputable def rr (b : ℝ³) : ℝ := b 0 ^ 2 + b 1 ^ 2

private theorem rr_nonneg (b : ℝ³) : 0 ≤ rr b := by unfold rr; positivity

private theorem norm_sq_rr (b : ℝ³) : ‖b‖ ^ 2 = rr b + b 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [rr]

private theorem mul_le_one_aux {a b : ℝ} (h1 : a ≤ 1) (h2 : 0 ≤ b) (h3 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private noncomputable def tht (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1) *
    Real.smoothTransition (4 - t)

private noncomputable def GK (K : ℝ) (b : ℝ³) : ℝ :=
  b 2 * Real.smoothTransition (2 - b 2 ^ 2 / K ^ 2) * tht (rr b)

/-- the unit ring -/
private def Rg (K : ℝ) (b : ℝ³) : Prop := 1 / 4 ≤ rr b ∧ rr b ≤ 4 ∧ |b 2| ≤ 2 * K

private theorem tht_nonneg (t : ℝ) : 0 ≤ tht t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem tht_le_one (t : ℝ) : tht t ≤ 1 :=
  mul_le_one_aux (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private theorem tht_ne {t : ℝ} (h : tht t ≠ 0) : 1 / 4 ≤ t ∧ t ≤ 4 := by
  constructor
  · by_contra h1
    exact h (by rw [tht, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · by_contra h1
    exact h (by rw [tht, Real.smoothTransition.zero_of_nonpos (x := 4 - t) (by linarith), mul_zero])

private theorem tht_eq_one {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 3) : tht t = 1 := by
  rw [tht, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem GK_ring {K : ℝ} (hK : 0 < K) {b : ℝ³} (h : GK K b ≠ 0) : Rg K b := by
  have h1 : tht (rr b) ≠ 0 := right_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨(tht_ne h1).1, (tht_ne h1).2, ?_⟩
  by_contra h3
  rw [not_le] at h3
  refine h2 (Real.smoothTransition.zero_of_nonpos ?_)
  have h4 : (2 * K) ^ 2 ≤ b 2 ^ 2 := by
    rw [← sq_abs (b 2)]; exact pow_le_pow_left₀ (by positivity) h3.le 2
  have h5 : 2 ≤ b 2 ^ 2 / K ^ 2 := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  linarith

private theorem GK_abs_le (K : ℝ) (b : ℝ³) : |GK K b| ≤ |b 2| := by
  unfold GK
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (tht_nonneg _),
    mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one_aux (Real.smoothTransition.le_one _)
    (tht_nonneg _) (tht_le_one _))

private theorem GK_sign (K : ℝ) (b : ℝ³) : ∃ c, 0 ≤ c ∧ GK K b = c * b 2 :=
  ⟨Real.smoothTransition (2 - b 2 ^ 2 / K ^ 2) * tht (rr b),
    mul_nonneg (Real.smoothTransition.nonneg _) (tht_nonneg _), by unfold GK; ring⟩

private theorem rr_contDiff : ContDiff ℝ 1 rr := by
  unfold rr
  exact ((EuclideanSpace.proj 0 : ℝ³ →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj 1 : ℝ³ →L[ℝ] ℝ).contDiff.pow 2)

private theorem GK_contDiff (K : ℝ) : ContDiff ℝ 1 (GK K) := by
  have h2 : ContDiff ℝ 1 fun b : ℝ³ ↦ b 2 := (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).contDiff
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold GK tht
  exact (h2.mul (hS.comp (contDiff_const.sub ((h2.pow 2).div_const _)))).mul
    ((hS.comp ((contDiff_const.mul rr_contDiff).sub contDiff_const)).mul
      (hS.comp (contDiff_const.sub rr_contDiff)))

private theorem Rg_closed (K : ℝ) : IsClosed {b : ℝ³ | Rg K b} := by
  have h1 := rr_contDiff.continuous
  have h2 : Continuous fun b : ℝ³ ↦ b 2 := (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).continuous
  exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
    (isClosed_le h2.abs continuous_const))

private theorem Rg_norm {K : ℝ} (hK : 0 < K) {b : ℝ³} (h : Rg K b)
    : 1 / 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 2 + 2 * K := by
  have h1 := norm_sq_rr b
  obtain ⟨a, b', c⟩ := h
  have h2 := norm_nonneg b
  have h3 : b 2 ^ 2 ≤ (2 * K) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c 2
  constructor
  · nlinarith [sq_nonneg (b 2)]
  · nlinarith

private theorem GK_compact {K : ℝ} (hK : 0 < K) : HasCompactSupport (GK K) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (2 + 2 * K)) fun b hb ↦ ?_
  by_contra h
  exact hb (by simpa using (Rg_norm hK (GK_ring hK h)).2)

private theorem GK_fderiv {K : ℝ} (hK : 0 < K) : (∃ C, 0 ≤ C ∧ ∀ b, ‖fderiv ℝ (GK K) b‖ ≤ C) ∧
    ∀ b, ¬Rg K b → fderiv ℝ (GK K) b = 0 := by
  obtain ⟨C, hC⟩ := ((GK_compact hK).fderiv ℝ).exists_bound_of_continuous
    ((GK_contDiff K).continuous_fderiv one_ne_zero)
  refine ⟨⟨C, (norm_nonneg _).trans (hC 0), hC⟩, fun b hb ↦ ?_⟩
  by_contra h
  have h1 : b ∈ tsupport (GK K) := support_fderiv_subset ℝ h
  exact hb (closure_minimal (fun x hx ↦ GK_ring hK hx) (Rg_closed K) h1)

/-- the label density of the `m`-th ring -/
private noncomputable def xi (K dl : ℝ) (m : ℕ) (b : ℝ³) : ℝ :=
  (1 + dl) ^ m * 2 ^ m * psi (GK K ((2 : ℝ) ^ m • b))

private theorem xi_ring {K dl : ℝ} (hK : 0 < K) {m : ℕ} {b : ℝ³} (h : xi K dl m b ≠ 0) :
    Rg K ((2 : ℝ) ^ m • b) := by
  refine GK_ring hK fun h1 ↦ h ?_
  rw [xi, h1]; simp [psi]

private theorem xi_abs {K dl : ℝ} (hdl : 0 ≤ dl) (m : ℕ) (b : ℝ³) :
    |xi K dl m b| = (1 + dl) ^ m * 2 ^ m * |GK K ((2 : ℝ) ^ m • b)| ^ (1 / 9 : ℝ) := by
  rw [xi, abs_mul, abs_psi, abs_of_nonneg (by positivity)]

private theorem xi_abs_le {K dl : ℝ} (hK : 1 ≤ K) (hdl : 0 ≤ dl) (m : ℕ) (b : ℝ³) :
    |xi K dl m b| ≤ (1 + dl) ^ m * 2 ^ m * (2 * K) := by
  by_cases h : xi K dl m b = 0
  · rw [h, abs_zero]; positivity
  have h1 := (xi_ring (by linarith) h).2.2
  rw [xi_abs hdl]
  gcongr
  calc |GK K ((2 : ℝ) ^ m • b)| ^ (1 / 9 : ℝ) ≤ (2 * K) ^ (1 / 9 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) ((GK_abs_le _ _).trans h1) (by norm_num)
    _ ≤ (2 * K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = 2 * K := Real.rpow_one _

private theorem xi_sign {K dl : ℝ} (hdl : 0 ≤ dl) (m : ℕ) (b : ℝ³) : 0 ≤ xi K dl m b * b 2 := by
  obtain ⟨c, hc, h⟩ := GK_sign K ((2 : ℝ) ^ m • b)
  have h1 := psi_mul_nonneg (GK K ((2 : ℝ) ^ m • b))
  have h3 : ((2 : ℝ) ^ m • b) 2 = 2 ^ m * b 2 := by simp
  rcases eq_or_lt_of_le hc with h0 | h0
  · rw [← h0, zero_mul] at h
    rw [xi, h]; simp [psi]
  · have h2 : 0 ≤ psi (GK K ((2 : ℝ) ^ m • b)) * b 2 := by
      have h4 : GK K ((2 : ℝ) ^ m • b) * psi (GK K ((2 : ℝ) ^ m • b)) =
          (c * 2 ^ m) * (psi (GK K ((2 : ℝ) ^ m • b)) * b 2) := by
        nth_rewrite 1 [h]; rw [h3]; ring
      rw [h4] at h1
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
    calc (0 : ℝ) ≤ (1 + dl) ^ m * 2 ^ m * (psi (GK K ((2 : ℝ) ^ m • b)) * b 2) := by positivity
      _ = _ := by unfold xi; ring

private theorem xi_continuous (K dl : ℝ) (m : ℕ) : Continuous (xi K dl m) :=
  continuous_const.mul (psi_continuous.comp ((GK_contDiff K).continuous.comp
    (continuous_const_smul ((2 : ℝ) ^ m))))

private theorem xi_compact {K : ℝ} (dl : ℝ) (hK : 0 < K) (m : ℕ) : HasCompactSupport (xi K dl m) :=
    by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (2 + 2 * K)) fun b hb ↦ ?_
  by_contra h
  have h1 := (Rg_norm hK (xi_ring hK h)).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  exact hb (by simpa using (le_mul_of_one_le_left (norm_nonneg b) h2).trans h1)

private theorem xi_integrable {K : ℝ} (dl : ℝ) (hK : 0 < K) (m : ℕ) : Integrable (xi K dl m) :=
  (xi_continuous K dl m).integrable_of_hasCompactSupport (xi_compact dl hK m)

private theorem pow52 {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (5 / 2 : ℝ) = x ^ 5 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← Real.rpow_natCast x 5]; norm_num

/-- the limiting strain integrand -/
private noncomputable def jj (b : ℝ³) : ℝ :=
  |b 2| ^ (1 / 9 : ℝ) * |b 2| * rr b / (rr b + b 2 ^ 2) ^ (5 / 2 : ℝ)

private theorem jj_nonneg (b : ℝ³) : 0 ≤ jj b := by
  have := rr_nonneg b
  unfold jj; positivity

private theorem jj_measurable : Measurable jj := by
  have h1 : Continuous fun b : ℝ³ ↦ b 2 := (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).continuous
  have h2 := rr_contDiff.continuous
  unfold jj
  exact ((((h1.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).mul h1.abs).mul h2).measurable).div
    (((h2.add (h1.pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)).measurable)

private theorem jj_int : Integrable fun b : ℝ³ ↦ jj b * tht (rr b) ^ (1 / 9 : ℝ) := by
  have h1 : Integrable fun b : ℝ³ ↦ (1 + ‖b‖) ^ (-(35 / 9 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  have hc : Continuous fun b : ℝ³ ↦ tht (rr b) := by
    unfold tht
    have hS : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    have := rr_contDiff.continuous
    fun_prop
  refine (h1.const_mul (4 * 3 ^ (35 / 9 : ℝ))).mono' (jj_measurable.aestronglyMeasurable.mul
    (hc.rpow_const fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable) (Eventually.of_forall fun b ↦
        ?_)
  have hj := jj_nonneg b
  have ht := tht_nonneg (rr b)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h : tht (rr b) = 0
  · rw [h, Real.zero_rpow (by norm_num), mul_zero]; positivity
  obtain ⟨h2, h3⟩ := tht_ne h
  have h4 := norm_sq_rr b
  have h5 : 1 / 2 ≤ ‖b‖ := by nlinarith [norm_nonneg b, sq_nonneg (b 2)]
  have h6 : 0 < ‖b‖ := by linarith
  have h7 : tht (rr b) ^ (1 / 9 : ℝ) ≤ 1 := Real.rpow_le_one ht (tht_le_one _) (by norm_num)
  have h8 : jj b ≤ 4 * ‖b‖ ^ (-(35 / 9 : ℝ)) := by
    unfold jj
    rw [← h4, pow52 h6.le]
    have h9 : |b 2| ≤ ‖b‖ := coord_le b 2
    calc |b 2| ^ (1 / 9 : ℝ) * |b 2| * rr b / ‖b‖ ^ 5 ≤ ‖b‖ ^ (1 / 9 : ℝ) * ‖b‖ * 4 / ‖b‖ ^ 5 := by
          gcongr
      _ = _ := by
          rw [show (-(35 / 9 : ℝ)) = 1 / 9 + 1 - (5 : ℕ) by norm_num, Real.rpow_sub h6,
            Real.rpow_add h6, Real.rpow_one, Real.rpow_natCast]; ring
  have h10 : ‖b‖ ^ (-(35 / 9 : ℝ)) ≤ 3 ^ (35 / 9 : ℝ) * (1 + ‖b‖) ^ (-(35 / 9 : ℝ)) := by
    have h11 : (3 * ‖b‖) ^ (-(35 / 9 : ℝ)) ≤ (1 + ‖b‖) ^ (-(35 / 9 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) h6.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      inv_mul_le_iff₀ (by positivity)] at h11
    exact h11
  calc jj b * tht (rr b) ^ (1 / 9 : ℝ) ≤ jj b * 1 := by gcongr
    _ ≤ 4 * (3 ^ (35 / 9 : ℝ) * (1 + ‖b‖) ^ (-(35 / 9 : ℝ))) := by
        rw [mul_one]; exact h8.trans (by gcongr)
    _ = _ := by ring

/-- the strain integrand of a stretched ring -/
private noncomputable def SI (K dl : ℝ) (m : ℕ) (l : ℝ) (b : ℝ³) : ℝ :=
  |xi K dl m b| * |b 2| * rr b / (rr b * Real.exp (-2 * l) + b 2 ^ 2 * Real.exp (4 *
      l)) ^ (5 / 2 : ℝ)

private noncomputable def etK (K l : ℝ) (b : ℝ³) : ℝ :=
  Real.smoothTransition (2 - b 2 ^ 2 * Real.exp (-6 * l) / K ^ 2)

private theorem SI_alg {ρ E u v w : ℝ} (hρ : 0 < ρ) (hE : 0 < E) (hw : 0 < w)
    (h : u * E * E = v * w ^ 5)
    (A a t r Z Y : ℝ) : A * ρ⁻¹ * (u * a * Z) * (ρ * E * t) * (ρ ^ 2 * r) / ((ρ * w) ^ 5 * Y) =
      A * v * (ρ ^ 3 * E)⁻¹ * (a * t * r / Y * Z) := by
  have h1 : ρ⁻¹ * u * (ρ * E) * ρ ^ 2 * ((ρ * w) ^ 5)⁻¹ = v * (ρ ^ 3 * E)⁻¹ := by
    field_simp
    linear_combination h
  rw [div_mul_eq_div_div, div_eq_mul_inv _ Y, div_eq_mul_inv _ Y, div_eq_mul_inv]
  linear_combination (A * a * t * r * Z * Y⁻¹) * h1

private theorem SI_change (K dl : ℝ) (hdl : 0 ≤ dl) (m : ℕ) (l : ℝ) :
    ∫ b, SI K dl m l b = (1 + dl) ^ m * Real.exp (-(4 / 3) * l) *
      ∫ b, jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ) := by
  set ρ : ℝ := ((2 : ℝ) ^ m)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  set E : ℝ := Real.exp (-3 * l) with hE
  have hE0 : 0 < E := Real.exp_pos _
  let bs := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let f : ℝ³ →ₗ[ℝ] ℝ³ := Matrix.toLin bs bs (Matrix.diagonal ![ρ, ρ, ρ * E])
  have hdet : LinearMap.det f = ρ ^ 3 * E := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
    simp; ring
  have hdet0 : 0 < LinearMap.det f := by rw [hdet]; positivity
  have hf : ∀ b, f b 0 = ρ * b 0 ∧ f b 1 = ρ * b 1 ∧ f b 2 = ρ * E * b 2 := by
    intro b
    have h1 : f b = ∑ j, (Matrix.mulVec (Matrix.diagonal ![ρ, ρ, ρ * E]) (bs.repr b)) j • bs j :=
      Matrix.toLin_apply bs bs _ b
    refine ⟨?_, ?_, ?_⟩ <;> rw [h1] <;> simp [bs, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℝ³) hdet0.ne'
  have hfm : Measurable f := (LinearMap.continuous_of_finiteDimensional f).measurable
  have hemb : MeasurableEmbedding f :=
    (LinearMap.equivOfDetNeZero f
      hdet0.ne').toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h2 : ∫ b, SI K dl m l (f b) = (LinearMap.det f)⁻¹ * ∫ b, SI K dl m l b := by
    rw [← hemb.integral_map, hmap, integral_smul_measure, abs_of_pos (inv_pos.2 hdet0),
      ENNReal.toReal_ofReal (inv_pos.2 hdet0).le, smul_eq_mul]
  have h3 : ∀ b, SI K dl m l (f b) = (1 + dl) ^ m * Real.exp (-(4 / 3) * l) * (LinearMap.det f)⁻¹ *
      (jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ)) := by
    intro b
    obtain ⟨f0, f1, f2⟩ := hf b
    have e1 : rr (f b) = ρ ^ 2 * rr b := by simp only [rr, f0, f1]; ring
    have e2 : ((2 : ℝ) ^ m • f b) 2 = E * b 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul, f2, hρ]; field_simp
    have e3 : rr ((2 : ℝ) ^ m • f b) = rr b := by
      simp only [rr, PiLp.smul_apply, smul_eq_mul, f0, f1, hρ]; field_simp
    have e4 : (E * b 2) ^ 2 = b 2 ^ 2 * Real.exp (-6 * l) := by
      rw [mul_pow, hE, ← Real.exp_nat_mul]; push_cast; ring_nf
    have e5 : |GK K ((2 : ℝ) ^ m • f b)| ^ (1 / 9 : ℝ) =
        Real.exp (-(1 / 3) * l) * |b 2| ^ (1 / 9 : ℝ) * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ) := by
      have h4 : 0 ≤ etK K l b := Real.smoothTransition.nonneg _
      have h5 := tht_nonneg (rr b)
      rw [GK, e2, e3, e4, mul_assoc, abs_mul, abs_mul, abs_of_pos hE0]
      change (E * |b 2| * |etK K l b * tht (rr b)|) ^ (1 / 9 : ℝ) = _
      rw [abs_of_nonneg (mul_nonneg h4 h5), Real.mul_rpow (by positivity) (mul_nonneg h4 h5),
        Real.mul_rpow hE0.le (abs_nonneg _), hE, ← Real.exp_mul]
      congr 3; ring_nf
    have e6 : ρ ^ 2 * rr b * Real.exp (-2 * l) + (ρ * E * b 2) ^ 2 * Real.exp (4 * l) =
        (ρ * Real.exp (-l)) ^ 2 * (rr b + b 2 ^ 2) := by
      have h6 : Real.exp (-2 * l) = Real.exp (-l) ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      have h7 : E ^ 2 * Real.exp (4 * l) = Real.exp (-l) ^ 2 := by
        rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      rw [h6]; linear_combination ρ ^ 2 * b 2 ^ 2 * h7
    unfold SI
    rw [xi_abs hdl, e5, e1, f2, e6, Real.mul_rpow (by positivity)
      (add_nonneg (rr_nonneg b) (sq_nonneg _)), pow52 (by positivity), hdet, abs_mul,
      abs_of_pos (by positivity : 0 < ρ * E)]
    have h8 : Real.exp (-(1 / 3) * l) * E * E = Real.exp (-(4 / 3) * l) * Real.exp (-l) ^ 5 := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      push_cast; ring_nf
    have h9 : (2 : ℝ) ^ m = ρ⁻¹ := by rw [hρ, inv_inv]
    rw [h9]
    unfold jj
    exact SI_alg hρ0 hE0 (Real.exp_pos _) h8 _ _ _ _ _ _
  have h4 : ∫ b, SI K dl m l (f b) = (1 + dl) ^ m * Real.exp (-(4 / 3) * l) * (LinearMap.det f)⁻¹ *
      ∫ b, jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ) := by
    simp only [h3]; rw [integral_const_mul]
  rw [h4] at h2
  have h5 : (LinearMap.det f)⁻¹ ≠ 0 := (inv_pos.2 hdet0).ne'
  refine mul_left_cancel₀ h5 ?_
  rw [← h2]; ring

private theorem SI_int {K dl : ℝ} (hK : 1 ≤ K) (m : ℕ) (l : ℝ) : Integrable (SI K dl m l) := by
  have hK0 : 0 < K := by linarith
  have h2 : Continuous fun b : ℝ³ ↦ b 2 := (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).continuous
  have hr := rr_contDiff.continuous
  have hx := xi_continuous K dl m
  set δ : ℝ := (1 / 4 * ((2 ^ m) ^ 2)⁻¹) * Real.exp (-2 * l) with hδ
  have hδ0 : 0 < δ := by positivity
  have hm : Measurable (SI K dl m l) := by
    unfold SI
    exact (((hx.abs.mul h2.abs).mul hr).measurable).div
      ((((hr.mul continuous_const).add ((h2.pow 2).mul continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num)).measurable)
  refine ((xi_integrable dl hK0 m).abs.mul_const (2 * K * 4 / δ ^ (5 / 2 : ℝ))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun b ↦ ?_)
  have h0 := rr_nonneg b
  rw [Real.norm_of_nonneg (by unfold SI; positivity)]
  by_cases h : xi K dl m b = 0
  · unfold SI; rw [h]; simp
  obtain ⟨a1, a2, a3⟩ := xi_ring hK0 h
  have h3 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have e1 : rr ((2 : ℝ) ^ m • b) = (2 ^ m) ^ 2 * rr b := by
    simp only [rr, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : ((2 : ℝ) ^ m • b) 2 = 2 ^ m * b 2 := by simp
  rw [e1] at a1 a2
  rw [e2, abs_mul, abs_of_pos (by positivity)] at a3
  have h4 : |b 2| ≤ 2 * K := (le_mul_of_one_le_left (abs_nonneg _) h3).trans a3
  have h5 : rr b ≤ 4 := (le_mul_of_one_le_left h0 (one_le_pow₀ h3)).trans a2
  have h6 : δ ≤ rr b * Real.exp (-2 * l) + b 2 ^ 2 * Real.exp (4 * l) := by
    have h7 : 1 / 4 * ((2 ^ m) ^ 2)⁻¹ ≤ rr b := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have h8 : 0 ≤ b 2 ^ 2 * Real.exp (4 * l) := by positivity
    have h9 : δ ≤ rr b * Real.exp (-2 * l) := by rw [hδ]; gcongr
    linarith
  unfold SI
  rw [mul_assoc, mul_div_assoc]
  gcongr

private theorem profile_int : ∃ K c₂ : ℝ, 1 ≤ K ∧ 0 < c₂ ∧ ∀ dl ≥ 0, ∀ (m : ℕ) (l : ℝ), 0 ≤ l →
    93 / 100 * c₂ * ((1 + dl) ^ m * Real.exp (-(4 / 3) * l)) ≤ ∫ b, SI K dl m l b ∧
    ∫ b, SI K dl m l b ≤ c₂ * ((1 + dl) ^ m * Real.exp (-(4 / 3) * l)) := by
  set J : ℝ := ∫ b, jj b * tht (rr b) ^ (1 / 9 : ℝ) with hJ
  have hr := rr_contDiff.continuous
  have h2 : Continuous fun b : ℝ³ ↦ b 2 := (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).continuous
  have hS : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hnn : ∀ b : ℝ³, 0 ≤ jj b * tht (rr b) ^ (1 / 9 : ℝ) := fun b ↦
    mul_nonneg (jj_nonneg b) (Real.rpow_nonneg (tht_nonneg _) _)
  have hJ0 : 0 < J := by
    rw [hJ, integral_pos_iff_support_of_nonneg hnn jj_int]
    have hU : IsOpen {b : ℝ³ | 1 / 2 < rr b ∧ rr b < 3 ∧ 0 < b 2} :=
      by
        simp only [ofPred_and]
        exact (isOpen_lt continuous_const hr).inter ((isOpen_lt hr continuous_const).inter
          (isOpen_lt continuous_const h2))
    have hne : ({b : ℝ³ | 1 / 2 < rr b ∧ rr b < 3 ∧ 0 < b 2}).Nonempty :=
      ⟨!₂[1, 0, 1], by simp [rr]; norm_num⟩
    refine (hU.measure_pos volume hne).trans_le (measure_mono fun b hb ↦ ?_)
    obtain ⟨a, b', c⟩ := hb
    have h3 : 0 < rr b := by linarith
    have h4 : tht (rr b) = 1 := tht_eq_one a.le b'.le
    have h5 : 0 < jj b := by
      have := abs_pos.2 c.ne'
      unfold jj; positivity
    change jj b * tht (rr b) ^ (1 / 9 : ℝ) ≠ 0
    rw [h4, Real.one_rpow, mul_one]; exact h5.ne'
  have het : ∀ K l b, 0 ≤ etK K l b ∧ etK K l b ≤ 1 := fun K l b ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hle : ∀ K l b, jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ) ≤
      jj b * tht (rr b) ^ (1 / 9 : ℝ) := fun K l b ↦ by
    have h3 := tht_nonneg (rr b)
    have h4 := het K l b
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg h4.1 h3) ?_ (by norm_num))
      (jj_nonneg b)
    exact mul_le_of_le_one_left h3 h4.2
  have hnn' : ∀ K l b, 0 ≤ jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ) := fun K l b ↦
    mul_nonneg (jj_nonneg b) (Real.rpow_nonneg (mul_nonneg (het K l b).1 (tht_nonneg _)) _)
  have hm : ∀ K l, AEStronglyMeasurable
      (fun b : ℝ³ ↦ jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ)) volume := by
    intro K l
    refine jj_measurable.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by norm_num)
    unfold etK tht
    fun_prop
  have hint : ∀ K l, Integrable fun b : ℝ³ ↦ jj b * (etK K l b * tht (rr b)) ^ (1 / 9 : ℝ) :=
    fun K l ↦ jj_int.mono' (hm K l) (Eventually.of_forall fun b ↦ by
      rw [Real.norm_of_nonneg (hnn' K l b)]; exact hle K l b)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ b, jj b * (etK (n + 1) 0 b * tht (rr b)) ^ (1 / 9 : ℝ)) atTop
      (𝓝 J) := by
    refine tendsto_integral_of_dominated_convergence (fun b ↦ jj b * tht (rr b) ^ (1 / 9 : ℝ))
      (fun n ↦ hm _ _) jj_int (fun n ↦ Eventually.of_forall fun b ↦ by
        rw [Real.norm_of_nonneg (hnn' _ _ b)]; exact hle _ _ b) (Eventually.of_forall fun b ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge |b 2|
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h3 : |b 2| ≤ n + 1 := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h4 : etK (n + 1) 0 b = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h5 : b 2 ^ 2 * Real.exp (-6 * 0) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [mul_zero, Real.exp_zero, mul_one, div_le_one (by positivity), ← sq_abs]
        gcongr
      linarith
    rw [h4, one_mul]
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (show 93 / 100 * J < J by linarith))).exists
  refine ⟨n + 1, J, by have : (0 : ℝ) ≤ n := by positivity
                       linarith, hJ0, fun dl hdl m l hl ↦ ?_⟩
  rw [SI_change _ dl hdl m l]
  have hA : 0 < (1 + dl) ^ m * Real.exp (-(4 / 3) * l) := by positivity
  constructor
  · rw [mul_comm (93 / 100 * J)]
    refine mul_le_mul_of_nonneg_left (hn.le.trans (integral_mono (hint _ _) (hint _ _) fun b ↦
        ?_)) hA.le
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (het _ _ b).1 (tht_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (tht_nonneg _)) (by norm_num)) (jj_nonneg b)
    refine Real.smoothTransition.monotone ?_
    have h3 : Real.exp (-6 * l) ≤ Real.exp (-6 * 0) := Real.exp_le_exp.2 (by linarith)
    gcongr
  · rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (integral_mono (hint _ _) jj_int fun b ↦ hle _ _ b) hA.le

/-- comparison for a scalar differential inequality -/
private theorem q_up {q q' P p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : ∀ s ∈ Icc a b, HasDerivAt q (q' s) s) (hP : ∀ s ∈ Icc a b, HasDerivAt P (p s) s)
    (h : ∀ s ∈ Icc a b, q' s ≤ p s * q s) : q b ≤ q a * Real.exp (P b - P a) := by
  have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s ↦ q s * Real.exp (-P s))
      (q' s * Real.exp (-P s) + q s * (Real.exp (-P s) * -p s)) s := fun s hs ↦
    (hq s hs).mul ((hP s hs).neg.exp)
  have hanti : AntitoneOn (fun s ↦ q s * Real.exp (-P s)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) (fun s hs ↦
        (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hd s (interior_subset hs)).deriv]
    have h1 := h s (interior_subset hs)
    have h2 := Real.exp_pos (-P s)
    nlinarith
  have h1 := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (P b)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_assoc,
    ← Real.exp_add] at h2
  rwa [show P b - P a = -P a + P b by ring]

private theorem q_low {q q' P p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : ∀ s ∈ Icc a b, HasDerivAt q (q' s) s) (hP : ∀ s ∈ Icc a b, HasDerivAt P (p s) s)
    (h : ∀ s ∈ Icc a b, p s * q s ≤ q' s) : q a * Real.exp (P b - P a) ≤ q b := by
  have h1 := q_up (q := fun s ↦ -q s) (q' := fun s ↦ -q' s) hab (fun s hs ↦ (hq s hs).neg) hP
    (fun s hs ↦ by have := h s hs; linarith)
  linarith

/-- decay ratio between neighbouring rings -/
private noncomputable def mu : ℝ := (2 : ℝ) ^ (-(1 / 720 : ℝ))

private theorem mu_pos : 0 < mu := by unfold mu; positivity

private theorem mu_lt_one : mu < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem ratio_rpow (m n : ℕ) (h : m ≤ n) (x : ℝ) :
    ((2 : ℝ) ^ m * (2 ^ n)⁻¹ * Real.exp x) ^ (1 / 720 : ℝ) = mu ^ (n - m) * Real.exp (x / 720) := by
  have h1 : (2 : ℝ) ^ m * (2 ^ n)⁻¹ = ((2 : ℝ) ^ (n - m))⁻¹ := by
    rw [← div_eq_mul_inv, div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity),
      ← pow_add]
    congr 1; omega
  rw [h1, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mu,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- influence of the `m`-th ring on the scale of the `n`-th ring -/
private theorem ring_T (v C₁ C₃ : ℝ) (hv : 0 ≤ v) (hC₁ : 0 < C₁) (hC₃ : 1 ≤ C₃) :
    ∃ C, 0 < C ∧ ∀ ε > 0, ∀ (i j : Fin 3) (m n : ℕ) (A Lm Ln : ℝ) (f : ℝ³ → ℝ), 0 ≤ A → 0 ≤ Lm →
      0 ≤ Ln → Dens (1 / 9) (C₁ * A * Real.exp (-Lm)) (C₁ * A * ((2 : ℝ) ^ m) ^ (1 / 9 : ℝ))
        (v * ((2 : ℝ) ^ m)⁻¹ ^ 3) f →
      (∀ y, f y ≠ 0 → ‖y‖ ≤ C₃ * ((2 : ℝ) ^ m)⁻¹ * Real.exp (2 * Lm)) →
      ∀ x : ℝ³, ((2 : ℝ) ^ n)⁻¹ * Real.exp (-Ln) / 4 ≤ ‖x‖ →
        ‖x‖ ≤ C₃ * ((2 : ℝ) ^ n)⁻¹ * Real.exp (2 * Ln) →
        (m < n → |Tp ε i j f x - Tp ε i j f 0| ≤
          C * (A * mu ^ (n - m) * Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln))) ∧
        (n ≤ m → |Tp ε i j f x| ≤
          C * (A * mu ^ (m - n) * Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln))) := by
  obtain ⟨C₀, hC₀, HT⟩ := T_main (1 / 9) (1 / 20) v (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hv
  refine ⟨C₀ * C₁ * (8 * C₃) + 2048 * C₁ * v, by positivity, ?_⟩
  intro ε hε i j m n A Lm Ln f hA hLm hLn hd hsupp x hx1 hx2
  have hμ := mu_pos
  have hR : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
  have hex : ∀ t : ℝ, 0 < Real.exp t := Real.exp_pos
  obtain ⟨hs, hh⟩ := HT ε hε i j f _ _ _ (Real.exp Lm) hR (Real.one_le_exp hLm) (by
    rw [Real.inv_rpow (by positivity), mul_assoc, mul_inv_cancel₀ (by positivity),
        mul_assoc _ _ (Real.exp Lm),
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]) hd
  have e0 : C₀ * (C₁ * A * Real.exp (-Lm)) * Real.exp Lm ^ (1 / 20 : ℝ) =
      C₀ * C₁ * A * Real.exp (-(19 / 20) * Lm) := by
    rw [← Real.exp_mul, show -(19 / 20) * Lm = -Lm + Lm * (1 / 20) by ring, Real.exp_add]; ring
  rw [e0] at hs hh
  have hbase : 0 ≤ C₀ * C₁ * A * Real.exp (-(19 / 20) * Lm) := by positivity
  have h8 : ∀ t : ℝ, 0 ≤ t → t ^ (1 / 720 : ℝ) ≤ 1 + t := fun t ht ↦ by
    rcases le_total 1 t with h | h
    · calc t ^ (1 / 720 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
        _ ≤ 1 + t := by rw [Real.rpow_one]; linarith
    · exact (Real.rpow_le_one ht h (by norm_num)).trans (by linarith)
  constructor
  · intro hmn
    have h1 := hh 0 x
    rw [zero_add] at h1
    refine h1.trans ?_
    have h2 : (‖x‖ / ((2 : ℝ) ^ m)⁻¹) ^ (1 / 20 * (1 / 9 : ℝ) / 4) ≤
        (2 * C₃) * (mu ^ (n - m) * Real.exp ((2 * Ln) / 720)) := by
      rw [← ratio_rpow m n hmn.le, show (1 / 20 * (1 / 9 : ℝ) / 4) = 1 / 720 by norm_num]
      have h3 : ‖x‖ / ((2 : ℝ) ^ m)⁻¹ ≤ C₃ * (2 ^ m * (2 ^ n)⁻¹ * Real.exp (2 * Ln)) := by
        rw [div_inv_eq_mul]
        calc ‖x‖ * 2 ^ m ≤ (C₃ * ((2 : ℝ) ^ n)⁻¹ * Real.exp (2 * Ln)) * 2 ^ m := by gcongr
          _ = _ := by ring
      refine (Real.rpow_le_rpow (by positivity) h3 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity)]
      gcongr
      exact (h8 _ (by positivity)).trans (by linarith)
    have h4 : Real.exp (-(19 / 20) * Lm) * Real.exp ((2 * Ln) / 720) ≤
        Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc C₀ * C₁ * A * Real.exp (-(19 / 20) * Lm) * (‖x‖ / ((2 : ℝ) ^ m)⁻¹) ^ (1 / 20 *
        (1 / 9 : ℝ) / 4)
        ≤ C₀ * C₁ * A * Real.exp (-(19 / 20) * Lm) *
          ((2 * C₃) * (mu ^ (n - m) * Real.exp ((2 * Ln) / 720))) := by gcongr
      _ = C₀ * C₁ * (2 * C₃) * (A * mu ^ (n - m) *
          (Real.exp (-(19 / 20) * Lm) * Real.exp ((2 * Ln) / 720))) := by ring
      _ ≤ (C₀ * C₁ * (8 * C₃) + 2048 * C₁ * v) * (A * mu ^ (n - m) *
          Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln)) := by
          have h5 : C₀ * C₁ * (2 * C₃) ≤ C₀ * C₁ * (8 * C₃) + 2048 * C₁ * v := by
            have : 0 ≤ C₀ * C₁ * C₃ := by positivity
            have : 0 ≤ 2048 * C₁ * v := by positivity
            nlinarith
          gcongr
  · intro hnm
    set q : ℝ := 2 ^ n * (2 ^ m)⁻¹ * Real.exp (2 * Lm + Ln) with hq
    have hq0 : 0 < q := by positivity
    have hqθ : q ^ (1 / 720 : ℝ) = mu ^ (m - n) * Real.exp ((2 * Lm + Ln) / 720) :=
      ratio_rpow n m hnm _
    have h4 : ∀ c : ℝ, c ≤ -(19 / 20) * Lm → Real.exp c * q ^ (1 / 720 : ℝ) ≤
        mu ^ (m - n) * Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln) := by
      intro c hc
      rw [hqθ, mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    have hqp : 0 < q ^ (1 / 720 : ℝ) := by positivity
    set Y := A * mu ^ (m - n) * Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln) with hY
    have hY0 : 0 ≤ Y := by positivity
    rcases le_or_gt 1 (8 * C₃ * q) with h1 | h1
    · have h2 : 1 ≤ (8 * C₃) * q ^ (1 / 720 : ℝ) := by
        have h3 : 1 ≤ (8 * C₃ * q) ^ (1 / 720 : ℝ) := Real.one_le_rpow h1 (by norm_num)
        rw [Real.mul_rpow (by positivity) hq0.le] at h3
        refine h3.trans ?_
        gcongr
        calc (8 * C₃) ^ (1 / 720 : ℝ) ≤ (8 * C₃) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 8 * C₃ := Real.rpow_one _
      refine (hs x).trans ((le_mul_of_one_le_right hbase h2).trans ?_)
      calc C₀ * C₁ * A * Real.exp (-(19 / 20) * Lm) * (8 * C₃ * q ^ (1 / 720 : ℝ))
          = C₀ * C₁ * (8 * C₃) * A * (Real.exp (-(19 / 20) * Lm) * q ^ (1 / 720 : ℝ)) := by ring
        _ ≤ C₀ * C₁ * (8 * C₃) * A * (mu ^ (m - n) * Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln)) := by
            exact mul_le_mul_of_nonneg_left (h4 _ le_rfl) (by positivity)
        _ = C₀ * C₁ * (8 * C₃) * Y := by rw [hY]; ring
        _ ≤ _ := by
            have : 0 ≤ 2048 * C₁ * v * Y := by positivity
            linarith
    · have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx1
      have hq1 : q ≤ 1 := by nlinarith
      have h2 : ((2 : ℝ) ^ m)⁻¹ ≤ 4 * (2 ^ n * (2 ^ m)⁻¹ * Real.exp Ln) * ‖x‖ := by
        calc ((2 : ℝ) ^ m)⁻¹ = 4 * (2 ^ n * (2 ^ m)⁻¹ * Real.exp Ln) *
              (((2 : ℝ) ^ n)⁻¹ * Real.exp (-Ln) / 4) := by
              rw [Real.exp_neg]; field_simp
          _ ≤ _ := by gcongr
      have h2' : ((2 : ℝ) ^ m)⁻¹ / ‖x‖ ≤ 4 * q := by
        rw [div_le_iff₀ hx0]
        refine h2.trans ?_
        rw [hq]
        gcongr
        linarith
      have h3 : 2 * (C₃ * ((2 : ℝ) ^ m)⁻¹ * Real.exp (2 * Lm)) ≤ ‖x‖ := by
        refine le_trans ?_ hx1
        have h5 : 8 * C₃ * (2 ^ n * (2 ^ m)⁻¹ * (Real.exp (2 * Lm) * Real.exp Ln)) < 1 := by
          rw [← Real.exp_add]; exact h1
        have h6 : ((2 : ℝ) ^ n)⁻¹ * Real.exp (-Ln) / 4 = ((2 : ℝ) ^ n * Real.exp Ln)⁻¹ / 4 := by
          rw [mul_inv, Real.exp_neg]
        rw [h6, le_div_iff₀ (by norm_num), inv_eq_one_div ((2 : ℝ) ^ n * Real.exp Ln),
          le_div_iff₀ (by positivity)]
        exact le_trans (le_of_eq (by ring)) h5.le
      obtain ⟨hfi, hfn⟩ := hd.int (by positivity)
      have h5 := Tp_far hε i j hfi _ hsupp x hx0 h3
      refine h5.trans ?_
      have h6 : q ^ 3 ≤ q ^ (1 / 720 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by norm_num)
      calc 32 / ‖x‖ ^ 3 * ∫ y, |f y|
          ≤ 32 / ‖x‖ ^ 3 * (C₁ * A * Real.exp (-Lm) * (v * ((2 : ℝ) ^ m)⁻¹ ^ 3)) := by gcongr
        _ = 32 * C₁ * A * v * Real.exp (-Lm) * (((2 : ℝ) ^ m)⁻¹ / ‖x‖) ^ 3 := by
            rw [div_pow]; ring
        _ ≤ 32 * C₁ * A * v * Real.exp (-Lm) * (4 * q) ^ 3 := by gcongr
        _ = 2048 * C₁ * v * A * (Real.exp (-Lm) * q ^ 3) := by ring
        _ ≤ 2048 * C₁ * v * A * (Real.exp (-Lm) * q ^ (1 / 720 : ℝ)) := by gcongr
        _ ≤ 2048 * C₁ * v * A * (mu ^ (m - n) * Real.exp (-(9 / 10) * Lm + 1 / 20 * Ln)) := by
            exact mul_le_mul_of_nonneg_left (h4 _ (by linarith)) (by positivity)
        _ = 2048 * C₁ * v * Y := by rw [hY]; ring
        _ ≤ _ := by
            have : 0 ≤ C₀ * C₁ * (8 * C₃) * Y := by positivity
            linarith

section
open scoped BoundedContinuousFunction

/-- an interaction kernel, bounded together with its derivative -/
private structure Ker (k : ℝ³ × ℝ³ → ℝ³) (C : ℝ) : Prop where
  smooth : ContDiff ℝ 1 k
  bdd : ∀ p, ‖k p‖ ≤ C
  dbdd : ∀ p, ‖fderiv ℝ k p‖ ≤ C

private theorem Ker.nonneg {k : ℝ³ × ℝ³ → ℝ³} {C : ℝ} (hk : Ker k C) : 0 ≤ C :=
  (norm_nonneg _).trans (hk.bdd 0)

private theorem Ker.lip {k : ℝ³ × ℝ³ → ℝ³} {C : ℝ} (hk : Ker k C) (p q : ℝ³ × ℝ³) :
    ‖k p - k q‖ ≤ C * ‖p - q‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ ↦ (hk.smooth.differentiable one_ne_zero) x) (fun x _ ↦ hk.dbdd x) (mem_univ q)
    (mem_univ p)

private theorem Ker.int {k : ℝ³ × ℝ³ → ℝ³} {C : ℝ} (hk : Ker k C) {ξ : ℝ³ → ℝ} (hξ : Integrable ξ)
    (x : ℝ³) (Φ : ℝ³ → ℝ³) (hΦ : Continuous Φ) : Integrable fun b ↦ ξ b • k (x, Φ b) := by
  have h1 : Continuous fun b ↦ k (x, Φ b) := hk.smooth.continuous.comp (continuous_const.prodMk hΦ)
  exact hξ.smul_bdd C h1.aestronglyMeasurable (Eventually.of_forall fun b ↦ hk.bdd _)

private theorem Ker.int_le {k : ℝ³ × ℝ³ → ℝ³} {C : ℝ} (hk : Ker k C) {ξ : ℝ³ → ℝ}
    (hξ : Integrable ξ)
    (x : ℝ³) (Φ : ℝ³ → ℝ³) : ‖∫ b, ξ b • k (x, Φ b)‖ ≤ (∫ b, |ξ b|) * C := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hξ.abs.mul_const C) (Eventually.of_forall fun b ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hk.bdd _) (abs_nonneg _)

private theorem Ker.int_sub {k : ℝ³ × ℝ³ → ℝ³} {C : ℝ} (hk : Ker k C) {ξ : ℝ³ → ℝ}
    (hξ : Integrable ξ)
    (x x' : ℝ³) (Φ Φ' : ℝ³ → ℝ³) (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (D : ℝ)
    (hx : ‖x - x'‖ ≤ D) (hD : ∀ b, ‖Φ b - Φ' b‖ ≤ D) :
    ‖(∫ b, ξ b • k (x, Φ b)) - ∫ b, ξ b • k (x', Φ' b)‖ ≤ (∫ b, |ξ b|) * (C * D) := by
  rw [← integral_sub (hk.int hξ x Φ hΦ) (hk.int hξ x' Φ' hΦ'), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hξ.abs.mul_const _) (Eventually.of_forall fun b ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((hk.lip _ _).trans ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hk.nonneg
  rw [Prod.mk_sub_mk, Prod.norm_mk]
  exact max_le hx (hD b)

/-- conjugation of a displacement by an isometry -/
private noncomputable def conjL (g : ℝ³ ≃ₗᵢ[ℝ] ℝ³) : (ℝ³ →ᵇ ℝ³) →L[ℝ] (ℝ³ →ᵇ ℝ³) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BoundedContinuousFunction.ofNormedAddCommGroup (fun b ↦ g.symm (u (g b)))
        (g.symm.continuous.comp (u.continuous.comp g.continuous)) ‖u‖
        (fun b ↦ by rw [LinearIsometryEquiv.norm_map]; exact u.norm_coe_le_norm _)
      map_add' := fun u v ↦ by ext b : 1; simp
      map_smul' := fun c u ↦ by ext b : 1; simp } 1
    (fun u ↦ by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun b ↦ ?_
      change ‖g.symm (u (g b))‖ ≤ ‖u‖
      rw [LinearIsometryEquiv.norm_map]
      exact u.norm_coe_le_norm _)

private theorem conjL_apply (g : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (u : ℝ³ →ᵇ ℝ³) (b : ℝ³) :
    conjL g u b = g.symm (u (g b)) := rfl

private theorem flow_exists (ξ : ℝ³ → ℝ) (hξ : Integrable ξ) (k : ℝ³ × ℝ³ → ℝ³) (C : ℝ)
    (hk : Ker k C) :
    ∃ X : ℝ → ℝ³ → ℝ³, (∀ b, X 0 b = b) ∧ (∀ s, Continuous (X s)) ∧
      (∀ s b, HasDerivAt (fun r ↦ X r b) (∫ b', ξ b' • k (X s b, X s b')) s) ∧
      ∀ (g : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ), c * c = 1 → (∀ b, ξ (g b) = c * ξ b) →
        (∀ x y, k (g x, g y) = c • g (k (x, y))) → ∀ s b, X s (g b) = g (X s b) := by
  set I : ℝ := ∫ b, |ξ b| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun b ↦ abs_nonneg _
  have hC := hk.nonneg
  have hΦ : ∀ u : ℝ³ →ᵇ ℝ³, Continuous fun b ↦ b + u b := fun u ↦ continuous_id.add u.continuous
  have hc : ∀ u : ℝ³ →ᵇ ℝ³, Continuous fun b ↦ ∫ b', ξ b' • k (b + u b, b' + u b') := by
    intro u
    refine continuous_of_dominated (bound := fun b' ↦ |ξ b'| * C)
      (fun b ↦ (hk.int hξ _ _ (hΦ u)).aestronglyMeasurable)
      (fun b ↦ Eventually.of_forall fun b' ↦ ?_) (hξ.abs.mul_const C)
      (Eventually.of_forall fun b' ↦ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hk.bdd _) (abs_nonneg _)
    · have h1 : Continuous fun b ↦ k (b + u b, b' + u b') :=
        hk.smooth.continuous.comp ((hΦ u).prodMk continuous_const)
      exact h1.const_smul (ξ b')
  let f : (ℝ³ →ᵇ ℝ³) → (ℝ³ →ᵇ ℝ³) := fun u ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun b ↦ ∫ b', ξ b' • k (b + u b, b' + u b')) (hc u) (I * C) (fun b ↦ hk.int_le hξ _ _)
  have hf : ∀ u b, f u b = ∫ b', ξ b' • k (b + u b, b' + u b') := fun u b ↦ rfl
  have hfl : LipschitzWith (Real.toNNReal (I * C)) f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun b ↦ ?_
    rw [sub_apply, hf, hf]
    have huv : ∀ b, ‖b + u b - (b + v b)‖ ≤ ‖u - v‖ := fun b ↦ by
      rw [add_sub_add_left_eq_sub]; exact (u - v).norm_coe_le_norm b
    refine (hk.int_sub hξ _ _ _ _ (hΦ u) (hΦ v) ‖u - v‖ (huv b) huv).trans (le_of_eq ?_)
    ring
  obtain ⟨u, ⟨hu0, hud⟩, huniq⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ ↦ f) 0 (0 : ℝ³ →ᵇ ℝ³) _ (hfl.continuous.comp continuous_snd) (fun _ ↦ hfl)
  refine ⟨fun s b ↦ b + u s b, fun b ↦ by simp [hu0], fun s ↦ hΦ (u s), fun s b ↦ ?_, ?_⟩
  · have h1 := ((BoundedContinuousFunction.evalCLM ℝ b : (ℝ³ →ᵇ ℝ³) →L[ℝ] ℝ³).hasFDerivAt
      (x := u s)).comp_hasDerivAt s (hud s)
    exact h1.const_add b
  · intro g c hcc hξg hkg s b
    have hconj : ∀ v, f (conjL g v) = conjL g (f v) := by
      intro v
      ext b : 1
      rw [conjL_apply, hf, hf]
      have h1 := (LinearIsometryEquiv.measurePreserving g).integral_comp
        g.toHomeomorph.measurableEmbedding (fun b' ↦ ξ b' • k (g b + v (g b), b' + v b'))
      rw [← h1]
      refine Eq.trans ?_ (g.symm.toContinuousLinearEquiv.integral_comp_comm _)
      refine integral_congr_ae (Eventually.of_forall fun b' ↦ ?_)
      simp only [conjL_apply]
      have e1 : ∀ a, g (a + g.symm (v (g a))) = g a + v (g a) := fun a ↦ by simp
      change _ = g.symm (ξ (g b') • k (g b + v (g b), g b' + v (g b')))
      rw [← e1 b, ← e1 b', hkg, hξg, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply,
        smul_smul]
      congr 1
      linear_combination -ξ b' * hcc
    have h2 := huniq (fun s ↦ conjL g (u s)) ⟨by simp [hu0], fun t ↦ by
      have h3 := ((conjL g).hasFDerivAt (x := u t)).comp_hasDerivAt t (hud t)
      simp only [hconj]
      exact h3⟩
    have h4 := congrArg (fun w : ℝ³ →ᵇ ℝ³ ↦ w b) (congrFun h2 s)
    simp only [conjL_apply] at h4
    change g b + u s (g b) = g (b + u s b)
    rw [map_add, ← h4, LinearIsometryEquiv.apply_symm_apply]

/-- the velocity field of a flow -/
private noncomputable def vel (ξ : ℝ³ → ℝ) (k : ℝ³ × ℝ³ → ℝ³) (X : ℝ → ℝ³ → ℝ³) (z : ℝ³ × ℝ) : ℝ³ :=
  ∫ b, ξ b • k (z.1, X z.2 b)

private theorem vel_contDiff (ξ : ℝ³ → ℝ) (hξ : Integrable ξ) (k : ℝ³ × ℝ³ → ℝ³) (C : ℝ)
    (hk : Ker k C)
    (X : ℝ → ℝ³ → ℝ³) (hXc : ∀ s, Continuous (X s))
    (hX : ∀ s b, HasDerivAt (fun r ↦ X r b) (vel ξ k X (X s b, s)) s) :
    ContDiff ℝ 1 (vel ξ k X) ∧ (∀ z, ‖vel ξ k X z‖ ≤ (∫ b, |ξ b|) * C) ∧
      (∀ z h r, fderiv ℝ (vel ξ k X) z (h, r) =
        ∫ b, ξ b • fderiv ℝ k (z.1, X z.2 b) (h, r • vel ξ k X (X z.2 b, z.2))) ∧
      ∃ L, ∀ z, ‖fderiv ℝ (vel ξ k X) z‖ ≤ L := by
  set V := vel ξ k X with hV
  set I : ℝ := ∫ b, |ξ b| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun b ↦ abs_nonneg _
  have hC := hk.nonneg
  have hVb : ∀ z, ‖V z‖ ≤ I * C := fun z ↦ hk.int_le hξ _ _
  have hXs : ∀ b, Continuous fun s ↦ X s b := fun b ↦
    continuous_iff_continuousAt.2 fun s ↦ (hX s b).continuousAt
  have hpt : ∀ b, Continuous fun z : ℝ³ × ℝ ↦ (z.1, X z.2 b) := fun b ↦
    continuous_fst.prodMk ((hXs b).comp continuous_snd)
  have hVc : Continuous V := by
    refine continuous_of_dominated (bound := fun b' ↦ |ξ b'| * C)
      (fun z ↦ (hk.int hξ _ _ (hXc z.2)).aestronglyMeasurable)
      (fun z ↦ Eventually.of_forall fun b' ↦ ?_) (hξ.abs.mul_const C)
      (Eventually.of_forall fun b' ↦ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hk.bdd _) (abs_nonneg _)
    · have h1 : Continuous fun z : ℝ³ × ℝ ↦ k (z.1, X z.2 b') := hk.smooth.continuous.comp (hpt b')
      exact h1.const_smul (ξ b')
  -- the derivative of the integrand
  let P : ℝ³ → (ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ³) := fun v ↦
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ³ ℝ).smulRight v)
  have hPc : Continuous P := by
    have h1 : Continuous fun v : ℝ³ ↦ (ContinuousLinearMap.snd ℝ ℝ³ ℝ).smulRight v :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ³ × ℝ) ℝ³ (ContinuousLinearMap.snd ℝ ℝ³ ℝ)).continuous
    have h2 : P = fun v ↦ (ContinuousLinearMap.inl ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.fst ℝ ℝ³ ℝ) +
        (ContinuousLinearMap.inr ℝ ℝ³ ℝ³).comp ((ContinuousLinearMap.snd ℝ ℝ³ ℝ).smulRight v) := by
      funext v
      refine ContinuousLinearMap.ext fun z ↦ ?_
      simp [P]
    rw [h2]
    exact continuous_const.add (continuous_const.clm_comp h1)
  have hPn : ∀ v, ‖P v‖ ≤ 1 + ‖v‖ := by
    intro v
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    change ‖(z.1, z.2 • v)‖ ≤ _
    rw [Prod.norm_mk, norm_smul]
    refine max_le ?_ ?_
    · nlinarith [norm_nonneg v, norm_nonneg z, mul_nonneg (norm_nonneg v) (norm_nonneg z)]
    · nlinarith [norm_nonneg v, norm_nonneg z, mul_le_mul_of_nonneg_right h2 (norm_nonneg v)]
  let F' : ℝ³ × ℝ → ℝ³ → (ℝ³ × ℝ) →L[ℝ] ℝ³ := fun z b ↦
    ξ b • (fderiv ℝ k (z.1, X z.2 b)).comp (P (V (X z.2 b, z.2)))
  have hF'b : ∀ z b, ‖F' z b‖ ≤ |ξ b| * (C * (1 + I * C)) := by
    intro z b
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (abs_nonneg _)
    exact mul_le_mul (hk.dbdd _) ((hPn _).trans (by have := hVb (X z.2 b, z.2); linarith))
      (norm_nonneg _) hC
  have hkd : Continuous (fderiv ℝ k) := hk.smooth.continuous_fderiv one_ne_zero
  have hF'cz : ∀ b, Continuous fun z ↦ F' z b := by
    intro b
    have h1 : Continuous fun z : ℝ³ × ℝ ↦ (X z.2 b, z.2) :=
      ((hXs b).comp continuous_snd).prodMk continuous_snd
    have h2 : Continuous fun z : ℝ³ × ℝ ↦
        (fderiv ℝ k (z.1, X z.2 b)).comp (P (V (X z.2 b, z.2))) :=
      (hkd.comp (hpt b)).clm_comp (hPc.comp (hVc.comp h1))
    exact h2.const_smul (ξ b)
  have hF'm : ∀ z, AEStronglyMeasurable (F' z) volume := by
    intro z
    refine hξ.aestronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_)
    refine (hkd.comp (continuous_const.prodMk (hXc z.2))).clm_comp (hPc.comp (hVc.comp ?_))
    exact (hXc z.2).prodMk continuous_const
  have hder : ∀ z, HasFDerivAt V (∫ b, F' z b) z := by
    intro z
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun (z : ℝ³ × ℝ) b ↦ ξ b • k (z.1, X z.2 b)) (F' := F')
      (bound := fun b ↦ |ξ b| * (C * (1 + I * C))) (s := univ) univ_mem
      (Eventually.of_forall fun z ↦ (hk.int hξ _ _ (hXc z.2)).aestronglyMeasurable)
      (hk.int hξ _ _ (hXc z.2)) (hF'm z)
      (Eventually.of_forall fun b z _ ↦ hF'b z b) (hξ.abs.mul_const _)
      (Eventually.of_forall fun b z _ ↦ ?_)
    have h1 : HasFDerivAt (fun z : ℝ³ × ℝ ↦ (z.1, X z.2 b)) (P (V (X z.2 b, z.2))) z := by
      refine hasFDerivAt_fst.prodMk ?_
      have h2 := (hX z.2 b).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ³) (F := ℝ) (p :=
          z))
      refine h2.congr_fderiv ?_
      ext w <;> simp
    exact (((hk.smooth.differentiable one_ne_zero) _).hasFDerivAt.comp z h1).const_smul (ξ b)
  have hF'i : ∀ z, Integrable (F' z) := fun z ↦
    (hξ.abs.mul_const (C * (1 + I * C))).mono' (hF'm z) (Eventually.of_forall (hF'b z))
  refine ⟨?_, hVb, ?_, ⟨I * (C * (1 + I * C)), ?_⟩⟩
  · refine contDiff_one_iff_hasFDerivAt.2 ⟨fun z ↦ ∫ b, F' z b, ?_, hder⟩
    exact continuous_of_dominated (bound := fun b ↦ |ξ b| * (C * (1 + I * C))) hF'm
      (fun z ↦ Eventually.of_forall (hF'b z)) (hξ.abs.mul_const _) (Eventually.of_forall hF'cz)
  · intro z h r
    rw [(hder z).fderiv, ContinuousLinearMap.integral_apply (hF'i z)]
    rfl
  · intro z
    rw [(hder z).fderiv, hI, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hξ.abs.mul_const _) (Eventually.of_forall (hF'b z))

end

/-- the flow of a field with bounded derivative is a diffeomorphism and solves the
variational equation -/
private theorem flow_diffeo (V : ℝ³ × ℝ → ℝ³) (hV : ContDiff ℝ 1 V) (L : ℝ)
    (hL : ∀ z, ‖fderiv ℝ V z‖ ≤ L) (X : ℝ → ℝ³ → ℝ³) (h0 : ∀ b, X 0 b = b)
    (hX : ∀ s b, HasDerivAt (fun r ↦ X r b) (V (X s b, s)) s) :
    ∃ Y : ℝ → ℝ³ → ℝ³, (∀ s y, X s (Y s y) = y) ∧ (∀ s b, Y s (X s b) = b) ∧
      (∀ s, Differentiable ℝ (X s)) ∧ (∀ s, Differentiable ℝ (Y s)) ∧
      ∀ b h s, HasDerivAt (fun r ↦ fderiv ℝ (X r) b h)
        (fderiv ℝ V (X s b, s) (fderiv ℝ (X s) b h, 0)) s := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  let W : ℝ³ × ℝ → ℝ³ × ℝ := fun z ↦ (V z, 1)
  have hW : ContDiff ℝ 1 W := hV.prodMk contDiff_const
  have hWl : LipschitzWith ⟨L, hL0⟩ W := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ ↦ (hV.differentiable one_ne_zero) x) (fun x _ ↦ hL x) (mem_univ w) (mem_univ z)
    rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _)]
    exact h1
  have hex := fun z : ℝ³ × ℝ ↦
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ ↦ W) 0 z _ (hWl.continuous.comp continuous_snd) (fun _ ↦ hWl)
  choose φ hφ huniq using hex
  have hφ0 : ∀ z, φ z 0 = z := fun z ↦ (hφ z).1
  have hφd : ∀ z t, HasDerivAt (φ z) (W (φ z t)) t := fun z ↦ (hφ z).2
  have hgroup : ∀ z t s, φ (φ z t) s = φ z (s + t) := by
    intro z t s
    refine (congrFun (huniq (φ z t) (fun s ↦ φ z (s + t)) ⟨by simp, fun r ↦ ?_⟩) s).symm
    simpa [Function.comp_def] using (hφd z (r + t)).scomp r ((hasDerivAt_id' r).add_const t)
  have hsnd : ∀ z t, (φ z t).2 = z.2 + t := by
    intro z t
    have h1 : ∀ r, HasDerivAt (fun r ↦ (φ z r).2 - r) 0 r := by
      intro r
      have h2 := (ContinuousLinearMap.snd ℝ ℝ³ ℝ).hasFDerivAt.comp_hasDerivAt r (hφd z r)
      have h3 := h2.sub (hasDerivAt_id' r)
      refine h3.congr_deriv ?_
      simp [W]
    have h4 := is_const_of_deriv_eq_zero (fun r ↦ (h1 r).differentiableAt) (fun r ↦
        (h1 r).deriv) t 0
    simp only [hφ0, sub_zero] at h4
    linarith
  have hXφ : ∀ b s, φ (b, 0) s = (X s b, s) := by
    intro b s
    refine (congrFun (huniq (b, 0) (fun s ↦ (X s b, s)) ⟨by simp [h0], fun r ↦ ?_⟩) s).symm
    exact (hX r b).prodMk (hasDerivAt_id' r)
  have hback : ∀ y s, φ (y, s) (-s) = ((φ (y, s) (-s)).1, 0) := by
    intro y s
    have := hsnd (y, s) (-s)
    simp only [add_neg_cancel] at this
    exact Prod.ext rfl this
  let θ : ℝ × (ℝ³ × ℝ) → ℝ³ × ℝ := fun q ↦ φ q.2 q.1
  have hθ0 : ∀ x ∈ (univ : Set (ℝ³ × ℝ)), θ (0, x) = x := fun x _ ↦ hφ0 x
  have hθ : ∀ x ∈ (univ : Set (ℝ³ × ℝ)), IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ W) univ :=
    fun x _ s _ ↦ (hφd x s).hasDerivWithinAt
  have hdiff : ∀ s, Differentiable ℝ fun z ↦ φ z s := fun s z ↦
    (ODE.hasFDerivAt_solutions_initial isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      hW.contDiffOn (mapsTo_univ θ _) hθ0 hθ (mem_univ 0) (mem_univ s)
          (mem_univ z)).differentiableAt
  have hvar : ∀ z v s, HasDerivAt (fun r ↦ fderiv ℝ (fun y ↦ φ y r) z v)
      (fderiv ℝ W (φ z s) (fderiv ℝ (fun y ↦ φ y s) z v)) s := fun z v s ↦
    ODE.hasDerivAt_fderiv_solutions_apply isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      hW.contDiffOn (mapsTo_univ θ _) hθ0 hθ (mem_univ 0) (mem_univ s) (mem_univ z) v
  have hXeq : ∀ s, X s = fun b ↦ (φ (b, 0) s).1 := fun s ↦ funext fun b ↦ by rw [hXφ]
  have hXd : ∀ s b, HasFDerivAt (fun b ↦ φ (b, 0) s)
      ((fderiv ℝ (fun y ↦ φ y s) (b, 0)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) b := fun s b ↦
    HasFDerivAt.comp (g := fun y ↦ φ y s) (f := fun b : ℝ³ ↦ (b, (0 : ℝ))) b
      ((hdiff s) (b, 0)).hasFDerivAt (hasFDerivAt_prodMk_left b 0)
  have hXd' : ∀ s, Differentiable ℝ (X s) := fun s b ↦ by
    rw [hXeq s]; exact (hXd s b).differentiableAt.fst
  have hXf : ∀ s b h, fderiv ℝ (fun y ↦ φ y s) (b, 0) (h, 0) = (fderiv ℝ (X s) b h, 0) := by
    intro s b h
    have h1 : HasFDerivAt (fun b ↦ (X s b, s)) ((fderiv ℝ (X s) b).prod 0) b :=
      ((hXd' s) b).hasFDerivAt.prodMk (hasFDerivAt_const s b)
    have h2 := (hXd s b)
    simp only [hXφ] at h2
    have h3 := congrArg (fun A : ℝ³ →L[ℝ] ℝ³ × ℝ ↦ A h) (h2.unique h1)
    simpa using h3
  refine ⟨fun s y ↦ (φ (y, s) (-s)).1, fun s y ↦ ?_, fun s b ↦ ?_, hXd', fun s ↦ ?_, fun b h s ↦ ?_⟩
  · have h1 := hgroup (y, s) (-s) s
    rw [hback, hXφ, add_neg_cancel, hφ0] at h1
    exact congrArg Prod.fst h1
  · have h1 := hgroup (b, 0) s (-s)
    rw [hXφ, neg_add_cancel, hφ0] at h1
    exact congrArg Prod.fst h1
  · intro y
    have h1 : DifferentiableAt ℝ (fun y : ℝ³ ↦ (y, s)) y :=
      differentiableAt_id.prodMk (differentiableAt_const s)
    exact (DifferentiableAt.comp (g := fun z ↦ φ z (-s)) (f := fun y : ℝ³ ↦ (y, s)) y
      ((hdiff (-s)) (y, s)) h1).fst
  · have h1 := (ContinuousLinearMap.fst ℝ ℝ³ ℝ).hasFDerivAt.comp_hasDerivAt s (hvar (b, 0) (h, 0) s)
    simp only [Function.comp_def, hXf, hXφ, ContinuousLinearMap.coe_fst'] at h1
    refine h1.congr_deriv ?_
    have h2 : HasFDerivAt W ((fderiv ℝ V (X s b, s)).prod 0) (X s b, s) :=
      ((hV.differentiable one_ne_zero) _).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
    rw [h2.fderiv]
    simp

private theorem flow_measurePreserving (X : ℝ → ℝ³ → ℝ³) (h0 : ∀ b, X 0 b = b)
    (hXd : ∀ s, Differentiable ℝ (X s)) (A : ℝ → ℝ³ → ℝ³ →L[ℝ] ℝ³)
    (hA : ∀ b h s, HasDerivAt (fun r ↦ fderiv ℝ (X r) b h) (A s b (fderiv ℝ (X s) b h)) s)
    (htr : ∀ s b, ∑ i, A s b (EuclideanSpace.single i 1) i = 0)
    (hbij : ∀ s, Function.Bijective (X s)) (s : ℝ) :
    MeasurePreserving (X s) volume volume := by
  have hdet : ∀ b, (fderiv ℝ (X s) b).det = 1 := by
    intro b
    let c : Fin 3 → Fin 3 → ℝ → ℝ := fun i a r ↦ fderiv ℝ (X r) b (EuclideanSpace.single i 1) a
    have hc : ∀ i a r, HasDerivAt (c i a)
        (∑ j, c i j r * A r b (EuclideanSpace.single j 1) a) r := by
      intro i a r
      have h1 := (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r
        (hA b (EuclideanSpace.single i 1) r)
      refine h1.congr_deriv ?_
      set w := fderiv ℝ (X r) b (EuclideanSpace.single i 1) with hw
      have h2 : w = ∑ j, w j • (EuclideanSpace.single j (1 : ℝ) : ℝ³) := by
        ext a; fin_cases a <;> simp [Fin.sum_univ_three]
      change (A r b w) a = ∑ j, w j * A r b (EuclideanSpace.single j 1) a
      conv_lhs => rw [h2, map_sum]
      simp [Fin.sum_univ_three]
    let D : ℝ → ℝ := fun r ↦ (Matrix.of fun a i ↦ c i a r).det
    have hD : ∀ r, HasDerivAt D 0 r := by
      intro r
      have h1 := htr r b
      rw [Fin.sum_univ_three] at h1
      have h2 := ((((((hc 0 0 r).mul (hc 1 1 r)).mul (hc 2 2 r)).sub
        (((hc 0 0 r).mul (hc 2 1 r)).mul (hc 1 2 r))).sub
        (((hc 1 0 r).mul (hc 0 1 r)).mul (hc 2 2 r))).add
        (((hc 1 0 r).mul (hc 2 1 r)).mul (hc 0 2 r))).add
        (((hc 2 0 r).mul (hc 0 1 r)).mul (hc 1 2 r)) |>.sub
        (((hc 2 0 r).mul (hc 1 1 r)).mul (hc 0 2 r))
      have h3 : D = fun r ↦ c 0 0 r * c 1 1 r * c 2 2 r - c 0 0 r * c 2 1 r * c 1 2 r -
          c 1 0 r * c 0 1 r * c 2 2 r + c 1 0 r * c 2 1 r * c 0 2 r +
          c 2 0 r * c 0 1 r * c 1 2 r - c 2 0 r * c 1 1 r * c 0 2 r := by
        funext r; simp only [D, Matrix.det_fin_three, Matrix.of_apply]
      rw [h3]
      refine h2.congr_deriv ?_
      simp only [Fin.sum_univ_three, Pi.mul_apply]
      have h4 : (c 0 0 r * c 1 1 r * c 2 2 r - c 0 0 r * c 2 1 r * c 1 2 r -
          c 1 0 r * c 0 1 r * c 2 2 r + c 1 0 r * c 2 1 r * c 0 2 r +
          c 2 0 r * c 0 1 r * c 1 2 r - c 2 0 r * c 1 1 r * c 0 2 r) *
          (A r b (EuclideanSpace.single 0 1) 0 + A r b (EuclideanSpace.single 1 1) 1 +
            A r b (EuclideanSpace.single 2 1) 2) = 0 := by rw [h1, mul_zero]
      linear_combination h4
    have h5 := is_const_of_deriv_eq_zero (fun r ↦ (hD r).differentiableAt) (fun r ↦
        (hD r).deriv) s 0
    have h6 : D 0 = 1 := by
      have h7 : X 0 = id := funext h0
      simp only [D, c, h7, fderiv_id]
      rw [Matrix.det_fin_three]
      simp
    have h8 : (fderiv ℝ (X s) b).det = D s := by
      change LinearMap.det (fderiv ℝ (X s) b : ℝ³ →ₗ[ℝ] ℝ³) = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      congr 1
    rw [h8, h5, h6]
  refine ⟨(hXd s).continuous.measurable, ?_⟩
  have h1 := map_withDensity_abs_det_fderiv_eq_addHaar volume MeasurableSet.univ.nullMeasurableSet
    (fun b _ ↦ ((hXd s) b).hasFDerivAt.hasFDerivWithinAt) (hbij s).1.injOn
  simpa [hdet, image_univ, (hbij s).2.range_eq] using h1

section
open Finset

private theorem tri_sum (w : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, w m * ∑ k ∈ range m, w k ≤ (∑ m ∈ range n, w m) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ]; nlinarith [sq_nonneg (w n)]

/-- growth of the accumulated strain -/
private theorem growth (dl β cm cp s₁ : ℝ) (hdl : 0 < dl) (hβ : 0 < β) (hcm : 0 < cm) (hcp : 0 < cp)
    (hs₁ : 0 < s₁) (l S : ℕ → ℝ → ℝ) (n : ℕ)
    (h0 : ∀ m ≤ n, l m 0 = 0) (hc : ∀ m ≤ n, ContinuousOn (l m) (Icc 0 s₁))
    (hd : ∀ m ≤ n, ∀ s ∈ Ioo 0 s₁, HasDerivAt (l m) (S m s) s)
    (hlo : ∀ m ≤ n, ∀ s ∈ Ioo 0 s₁,
      cm * ∑ k ∈ range m, (1 + dl) ^ k * Real.exp (-β * l k s) ≤ S m s)
    (hup : ∀ m ≤ n, ∀ s ∈ Ioo 0 s₁,
      S m s ≤ cp * ∑ k ∈ range m, (1 + dl) ^ k * Real.exp (-β * l k s))
    (s : ℝ) (hs : s ∈ Icc 0 s₁) :
    2 / β * (cm / cp) * Real.log (1 + β * cp / 2 * (((1 + dl) ^ n - 1) / dl) * s) ≤ l n s := by
  set B : ℝ := ((1 + dl) ^ n - 1) / dl with hB
  set w : ℕ → ℝ → ℝ := fun k s ↦ (1 + dl) ^ k * Real.exp (-β * l k s) with hw
  set U : ℝ → ℝ := fun s ↦ ∑ k ∈ range n, w k s with hU
  have hwpos : ∀ k s, 0 < w k s := fun k s ↦ by positivity
  have hB0 : U 0 = B := by
    simp only [hU, hw]
    rw [hB, sum_congr rfl (g := fun k ↦ (1 + dl) ^ k), geom_sum_eq (by linarith)]
    · simp
    · intro k hk; rw [h0 k (Finset.mem_range.1 hk).le]; simp
  have hBnn : 0 ≤ B := by rw [← hB0]; exact sum_nonneg fun k _ ↦ (hwpos k 0).le
  have hκ : 0 < β * cp / 2 := by positivity
  have hpos : ∀ t, 0 ≤ t → 0 < 1 + β * cp / 2 * B * t := fun t ht ↦ by positivity
  -- lower bound for `U`
  have hUlow : ∀ t ∈ Icc 0 s₁, B / (1 + β * cp / 2 * B * t) ≤ U t := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; intro t ht; simp [hB, hU]
    have hUpos : ∀ t, 0 < U t := fun t ↦ sum_pos (fun k _ ↦ hwpos k t) ⟨0, by simpa using hn⟩
    have hUc : ContinuousOn U (Icc 0 s₁) := by
      refine continuousOn_finsetSum _ fun k hk ↦ ?_
      exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hc k (Finset.mem_range.1 hk).le)))
    have hUd : ∀ t ∈ Ioo 0 s₁, HasDerivAt U (∑ k ∈ range n, w k t * (-β * S k t)) t := by
      intro t ht
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      have := (((hd k (Finset.mem_range.1 hk).le t ht).const_mul (-β)).exp).const_mul ((1 + dl) ^ k)
      convert this using 1
      simp only [hw]; ring
    have hmono : MonotoneOn (fun t ↦ β * cp / 2 * t - (U t)⁻¹) (Icc 0 s₁) := by
      have hder : ∀ t ∈ Ioo 0 s₁, HasDerivAt (fun t ↦ β * cp / 2 * t - (U t)⁻¹)
          (β * cp / 2 * 1 - -(∑ k ∈ range n, w k t * (-β * S k t)) / U t ^ 2) t := fun t ht ↦
        ((hasDerivAt_id t).const_mul _).sub ((hUd t ht).inv (hUpos t).ne')
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s₁) ?_ ?_ ?_
      · exact (continuousOn_const.mul continuousOn_id).sub (hUc.inv₀ fun t _ ↦ (hUpos t).ne')
      · rw [interior_Icc]; exact fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        rw [(hder t ht).deriv]
        have h1 : ∑ k ∈ range n, w k t * (β * S k t) ≤ β * cp * (U t ^ 2 / 2) := by
          calc ∑ k ∈ range n, w k t * (β * S k t)
              ≤ ∑ k ∈ range n, β * cp * (w k t * ∑ j ∈ range k, w j t) := by
                refine sum_le_sum fun k hk ↦ ?_
                have := hup k (Finset.mem_range.1 hk).le t ht
                have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg (hwpos k t).le hβ.le)
                calc w k t * (β * S k t) = w k t * β * S k t := by ring
                  _ ≤ _ := h2
                  _ = _ := by simp only [hw]; ring
            _ = β * cp * ∑ k ∈ range n, w k t * ∑ j ∈ range k, w j t := by rw [mul_sum]
            _ ≤ _ := by gcongr; exact tri_sum (fun k ↦ w k t) n
        have h3 : ∑ k ∈ range n, w k t * (-β * S k t) = -∑ k ∈ range n, w k t * (β * S k t) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ ↦ by ring
        rw [h3, neg_neg, mul_one, sub_nonneg, div_le_iff₀ (by have := hUpos t; positivity)]
        linarith
    intro t ht
    have h4 := hmono (left_mem_Icc.2 hs₁.le) ht ht.1
    simp only [mul_zero, zero_sub] at h4
    rw [hB0] at h4
    have hBpos : 0 < B := by rw [← hB0]; exact hUpos 0
    have h5 : (U t)⁻¹ ≤ β * cp / 2 * t + B⁻¹ := by linarith
    have h6 : β * cp / 2 * t + B⁻¹ = (1 + β * cp / 2 * B * t) / B := by field_simp; ring
    rw [h6] at h5
    have := inv_anti₀ (inv_pos.2 (hUpos t)) h5
    rwa [inv_inv, inv_div] at this
  have hm2 : MonotoneOn (fun t ↦ l n t -
      2 / β * (cm / cp) * Real.log (1 + β * cp / 2 * B * t)) (Icc 0 s₁) := by
    have hder : ∀ t ∈ Ioo 0 s₁, HasDerivAt (fun t ↦ l n t -
        2 / β * (cm / cp) * Real.log (1 + β * cp / 2 * B * t))
        (S n t - 2 / β * (cm / cp) * ((β * cp / 2 * B * 1) / (1 + β * cp / 2 * B * t))) t := by
      intro t ht
      exact (hd n le_rfl t ht).sub (((((hasDerivAt_id t).const_mul _).const_add 1).log
        (hpos t ht.1.le).ne').const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s₁) ?_ ?_ ?_
    · refine (hc n le_rfl).sub (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
      · fun_prop
      · exact fun t ht ↦ (hpos t ht.1).ne'
    · rw [interior_Icc]; exact fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      rw [(hder t ht).deriv]
      have h1 := hlo n le_rfl t ht
      have h2 := mul_le_mul_of_nonneg_left (hUlow t (Ioo_subset_Icc_self ht)) hcm.le
      have h3 : 2 / β * (cm / cp) * ((β * cp / 2 * B * 1) / (1 + β * cp / 2 * B * t)) =
          cm * (B / (1 + β * cp / 2 * B * t)) := by
        have := (hpos t ht.1.le).ne'
        field_simp
      rw [h3]
      have h4 : cm * U t ≤ S n t := h1
      linarith
  have h7 := hm2 (left_mem_Icc.2 hs₁.le) hs hs.1
  simp only [h0 n le_rfl, mul_zero, add_zero, Real.log_one, sub_self] at h7
  linarith

/-- the resulting time integrals are small -/
private theorem growth_integral (dl κ p s₁ : ℝ) (hdl : 0 < dl) (hκ : 0 < κ) (hp : 1 < p)
    (_hs₁ : 0 < s₁) (hs₁' : s₁ ≤ dl) (B : ℝ) (hB : 0 ≤ B) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 s₁)) (hle : ∀ s ∈ Icc 0 s₁, g s ≤ (1 + κ * B * s) ^ (-p))
    (s : ℝ) (hs : s ∈ Icc 0 s₁) :
    ∫ t in (0 : ℝ)..s, (1 + dl * B) * g t ≤ (1 + 1 / (κ * (p - 1))) * dl := by
  have hpos : ∀ t, 0 ≤ t → 0 < 1 + κ * B * t := fun t ht ↦ by positivity
  have hp1 : 0 < p - 1 := by linarith
  set F : ℝ → ℝ := fun t ↦ t + dl * (1 / (κ * (p - 1)) * (1 - (1 + κ * B * t) ^ (1 - p))) with hF
  have hder : ∀ t ∈ uIcc 0 s, HasDerivAt F ((1 + dl * B * (1 + κ * B * t) ^ (-p))) t := by
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    have h1 : HasDerivAt (fun t ↦ 1 + κ * B * t) (κ * B * 1) t :=
      ((hasDerivAt_id t).const_mul _).const_add 1
    have h2 := h1.rpow_const (p := 1 - p) (Or.inl (hpos t ht.1).ne')
    have h3 := (hasDerivAt_id t).add (((h2.const_sub 1).const_mul (1 / (κ * (p - 1)))).const_mul dl)
    refine h3.congr_deriv ?_
    rw [show 1 - p - 1 = -p by ring]
    field_simp
    ring
  have hint : ∫ t in (0 : ℝ)..s, (1 + dl * B * (1 + κ * B * t) ^ (-p)) = F s - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hder ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs.1]
    refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_))
    · fun_prop
    · exact fun t ht ↦ Or.inl (hpos t ht.1).ne'
  have hsub : Icc 0 s ⊆ Icc 0 s₁ := Icc_subset_Icc_right hs.2
  calc ∫ t in (0 : ℝ)..s, (1 + dl * B) * g t
      ≤ ∫ t in (0 : ℝ)..s, (1 + dl * B * (1 + κ * B * t) ^ (-p)) := by
        refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hs.1]
          exact continuousOn_const.mul (hg.mono hsub)
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hs.1]
          refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.rpow_const ?_ ?_))
          · fun_prop
          · exact fun t ht ↦ Or.inl (hpos t ht.1).ne'
        · intro t ht
          have h1 := hle t (hsub ht)
          have h2 : (1 + κ * B * t) ^ (-p) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos
              (le_add_of_nonneg_right (mul_nonneg (by positivity) ht.1)) (by linarith)
          have h3 : dl * B * g t ≤ dl * B * (1 + κ * B * t) ^ (-p) := by gcongr
          nlinarith
    _ = F s - F 0 := hint
    _ ≤ _ := by
        simp only [hF, mul_zero, add_zero, Real.one_rpow, sub_self, zero_add, sub_zero]
        have h1 : 0 ≤ (1 + κ * B * s) ^ (1 - p) := (Real.rpow_pos_of_pos (hpos s hs.1) _).le
        have h2 : 1 / (κ * (p - 1)) * (1 - (1 + κ * B * s) ^ (1 - p)) ≤ 1 / (κ * (p - 1)) * 1 := by
          gcongr; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hdl.le
        nlinarith [hs.2]

end

/-- the isometries of the axisymmetric symmetry group -/
private noncomputable def Ug (a b t c : ℝ) (h : a ^ 2 + b ^ 2 = 1 ∧ t ^ 2 = 1 ∧ c ^ 2 = 1)
    : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun y ↦ !₂[a * y 0 - t * b * y 1, b * y 0 + t * a * y 1, c * y 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      norm_map' := fun y ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        obtain ⟨h1, h2, h3⟩ := h
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination (y 0 ^ 2 + t ^ 2 * y 1 ^ 2) * h1 + y 1 ^ 2 * h2 + y 2 ^ 2 * h3 } rfl

private theorem Ug_apply (a b t c : ℝ) (h) (y : ℝ³) : Ug a b t c h y =
    !₂[a * y 0 - t * b * y 1, b * y 0 + t * a * y 1, c * y 2] := rfl

private theorem Ug_rr (a b t c : ℝ) (h) (y : ℝ³) : rr (Ug a b t c h y) = rr y := by
  rw [Ug_apply]
  obtain ⟨h1, h2, h3⟩ := h
  simp only [rr, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (y 0 ^ 2 + t ^ 2 * y 1 ^ 2) * h1 + y 1 ^ 2 * h2

private theorem Ug_two (a b t c : ℝ) (h) (y : ℝ³) : Ug a b t c h y 2 = c * y 2 := by
  rw [Ug_apply]; simp

private theorem xi_Ug (K dl : ℝ) (m : ℕ) (a b t c : ℝ) (h) (y : ℝ³) :
    xi K dl m (Ug a b t c h y) = c * xi K dl m y := by
  have h3 : c = 1 ∨ c = -1 := by
    have h5 : (c - 1) * (c + 1) = 0 := by linear_combination h.2.2
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h4 : GK K ((2 : ℝ) ^ m • Ug a b t c h y) = c * GK K ((2 : ℝ) ^ m • y) := by
    rw [← map_smul]
    unfold GK
    rw [Ug_rr, Ug_two, mul_pow, h.2.2]; ring_nf
  unfold xi
  rw [h4]
  rcases h3 with h3 | h3
  · rw [h3]; ring_nf
  · rw [h3, neg_one_mul, psi_neg]; ring

/-- the total label density -/
private noncomputable def xs (K dl : ℝ) (N : ℕ) (b : ℝ³) : ℝ := ∑ m ∈ Finset.range N, xi K dl m b

private theorem xs_Ug (K dl : ℝ) (N : ℕ) (a b t c : ℝ) (h) (y : ℝ³) :
    xs K dl N (Ug a b t c h y) = c * xs K dl N y := by
  simp only [xs, xi_Ug, Finset.mul_sum]

private theorem xs_continuous (K dl : ℝ) (N : ℕ) : Continuous (xs K dl N) :=
  continuous_finsetSum _ fun m _ ↦ xi_continuous K dl m

private theorem xs_integrable {K : ℝ} (dl : ℝ) (hK : 0 < K) (N : ℕ) : Integrable (xs K dl N) :=
  integrable_finsetSum _ fun m _ ↦ xi_integrable dl hK m

/-- a radial cutoff -/
private noncomputable def chi (M : ℝ) (y : ℝ³) : ℝ := Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)

private theorem chi_one {M : ℝ} (hM : 0 < M) {y : ℝ³} (h : ‖y‖ ≤ M) : chi M y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ‖y‖ ^ 2 / M ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
  linarith

private theorem chi_contDiff (M : ℝ) : ContDiff ℝ 1 (chi M) := by
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact hS.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

/-- the regularised, truncated Biot--Savart kernel -/
private noncomputable def kk (ε M : ℝ) (p : ℝ³ × ℝ³) : ℝ³ :=
  chi M p.2 • !₂[-(NJ ε 2 (p.1 - p.2) * p.2 0), -(NJ ε 2 (p.1 - p.2) * p.2 1),
    NJ ε 0 (p.1 - p.2) * p.2 0 + NJ ε 1 (p.1 - p.2) * p.2 1]

private theorem nn_iso (ε : ℝ) (g : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (w : ℝ³) : nn ε (g w) = nn ε w := by
  unfold nn; rw [LinearIsometryEquiv.norm_map]

private theorem kk_Ug (ε M a b t c : ℝ) (h) (x y : ℝ³) :
    kk ε M (Ug a b t c h x, Ug a b t c h y) = c • Ug a b t c h (kk ε M (x, y)) := by
  unfold kk NJ chi
  simp only [← map_sub, nn_iso, LinearIsometryEquiv.norm_map]
  obtain ⟨h1, h2, h3⟩ := h
  generalize nn ε (x - y) ^ 3 = n
  ext i
  simp only [Ug_apply]
  fin_cases i
  · simp; ring
  · simp; ring
  · simp
    linear_combination (Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) *
      (-((x 0 - y 0) * y 0) / n - t ^ 2 * ((x 1 - y 1) * y 1) / n) * h1 -
      (Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) * ((x 1 - y 1) * y 1) / n * h2 -
      (Real.smoothTransition (2 - ‖y‖ ^ 2 / M ^ 2)) *
      (-((x 0 - y 0) * y 0) / n - ((x 1 - y 1) * y 1) / n) * h3

private theorem NJ_fderiv_bdd {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (w : ℝ³) :
    ‖fderiv ℝ (NJ ε i) w‖ ≤ 12 / ε ^ 3 := by
  rw [(NJ_hasFDerivAt hε i w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
  change |HK ε i 0 w * h 0 + HK ε i 1 w * h 1 + HK ε i 2 w * h 2| ≤ _
  have h1 : ∀ j, |HK ε i j w * h j| ≤ 4 / ε ^ 3 * ‖h‖ := fun j ↦ by
    rw [abs_mul]; exact mul_le_mul (HK_bdd hε i j w) (coord_le h j) (abs_nonneg _) (by positivity)
  have h2 := abs_add_three (HK ε i 0 w * h 0) (HK ε i 1 w * h 1) (HK ε i 2 w * h 2)
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  have h6 : 12 / ε ^ 3 * ‖h‖ = 4 / ε ^ 3 * ‖h‖ + 4 / ε ^ 3 * ‖h‖ + 4 / ε ^ 3 * ‖h‖ := by ring
  linarith

/-- bounded functions with bounded continuous derivative -/
private def B1 (q : ℝ³ × ℝ³ → ℝ) : Prop :=
  ContDiff ℝ 1 q ∧ ∃ C, (∀ p, |q p| ≤ C) ∧ ∀ p, ‖fderiv ℝ q p‖ ≤ C

private theorem B1.add {q r : ℝ³ × ℝ³ → ℝ} (hq : B1 q) (hr : B1 r) : B1 fun p ↦ q p + r p := by
  obtain ⟨h1, C, h2, h3⟩ := hq
  obtain ⟨h4, D, h5, h6⟩ := hr
  refine ⟨h1.add h4, C + D, fun p ↦ (abs_add_le _ _).trans (add_le_add (h2 p) (h5 p)), fun p ↦ ?_⟩
  rw [fderiv_fun_add (h1.differentiable one_ne_zero p) (h4.differentiable one_ne_zero p)]
  exact (norm_add_le _ _).trans (add_le_add (h3 p) (h6 p))

private theorem B1.neg {q : ℝ³ × ℝ³ → ℝ} (hq : B1 q) : B1 fun p ↦ -q p := by
  obtain ⟨h1, C, h2, h3⟩ := hq
  refine ⟨h1.neg, C, fun p ↦ by rw [abs_neg]; exact h2 p, fun p ↦ ?_⟩
  rw [fderiv_fun_neg, norm_neg]; exact h3 p

private theorem B1.mul {q r : ℝ³ × ℝ³ → ℝ} (hq : B1 q) (hr : B1 r) : B1 fun p ↦ q p * r p := by
  obtain ⟨h1, C, h2, h3⟩ := hq
  obtain ⟨h4, D, h5, h6⟩ := hr
  have hC : 0 ≤ C := (abs_nonneg _).trans (h2 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (h5 0)
  refine ⟨h1.mul h4, C * D + C * D, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (h2 p) (h5 p) (abs_nonneg _) hC
    have := mul_nonneg hC hD
    linarith
  · rw [fderiv_fun_mul (h1.differentiable one_ne_zero p) (h4.differentiable one_ne_zero p)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm C D]
    refine add_le_add ?_ ?_
    · rw [mul_comm D C]; exact mul_le_mul (h2 p) (h6 p) (norm_nonneg _) hC
    · exact mul_le_mul (h5 p) (h3 p) (norm_nonneg _) hD

private theorem B1.ker {ε : ℝ} (hε : 0 < ε) (i : Fin 3) : B1 fun p ↦ NJ ε i (p.1 - p.2) := by
  have hc := NJ_contDiff hε i
  have hs : ContDiff ℝ 1 fun p : ℝ³ × ℝ³ ↦ p.1 - p.2 := contDiff_fst.sub contDiff_snd
  refine ⟨hc.comp hs, 1 / ε ^ 2 + 12 / ε ^ 3 * 2, fun p ↦ (NJ_bdd hε i _).trans
    (le_add_of_nonneg_right (by positivity)), fun p ↦ ?_⟩
  have h1 : HasFDerivAt (fun p : ℝ³ × ℝ³ ↦ p.1 - p.2)
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ³ - ContinuousLinearMap.snd ℝ ℝ³ ℝ³) p :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have h2 := ((hc.differentiable one_ne_zero (p.1 - p.2)).hasFDerivAt.comp p h1).fderiv
  change ‖fderiv ℝ (NJ ε i ∘ fun p : ℝ³ × ℝ³ ↦ p.1 - p.2) p‖ ≤ _
  rw [h2]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h3 : ‖ContinuousLinearMap.fst ℝ ℝ³ ℝ³ - ContinuousLinearMap.snd ℝ ℝ³ ℝ³‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := ContinuousLinearMap.norm_fst_le ℝ ℝ³ ℝ³
    have := ContinuousLinearMap.norm_snd_le ℝ ℝ³ ℝ³
    linarith
  refine (mul_le_mul (NJ_fderiv_bdd hε i _) h3 (norm_nonneg _) (by positivity)).trans ?_
  exact le_add_of_nonneg_left (by positivity)

private theorem B1.cut {M : ℝ} (hM : 0 < M) (i : Fin 3) : B1 fun p ↦ chi M p.2 * p.2 i := by
  have hc : ContDiff ℝ 1 fun y : ℝ³ ↦ chi M y * y i :=
    (chi_contDiff M).mul (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff
  have hcs : HasCompactSupport fun y : ℝ³ ↦ chi M y * y i := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (2 * M)) fun y hy ↦ ?_
    have h1 : 2 * M < ‖y‖ := by simpa using hy
    have h2 : 2 ≤ ‖y‖ ^ 2 / M ^ 2 := (le_div_iff₀ (by positivity)).2 (by nlinarith)
    have h3 : chi M y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h3, zero_mul]
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc.continuous
  obtain ⟨D, hD⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  have hC0 := (norm_nonneg _).trans (hC 0)
  have hD0 := (norm_nonneg _).trans (hD 0)
  refine ⟨hc.comp contDiff_snd, C + D, fun p ↦ (hC p.2).trans (by linarith), fun p ↦ ?_⟩
  have h2 := ((hc.differentiable one_ne_zero p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ³) (F := ℝ³) (p := p))).fderiv
  change ‖fderiv ℝ ((fun y : ℝ³ ↦ chi M y * y i) ∘ Prod.snd) p‖ ≤ _
  rw [h2]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (hD p.2) (ContinuousLinearMap.norm_snd_le ℝ ℝ³ ℝ³)
      (norm_nonneg _) hD0).trans ?_
  linarith

private theorem norm_le_three (w : ℝ³) (C : ℝ) (h : ∀ i, |w i| ≤ C) : ‖w‖ ≤ 3 * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h 2) 2
  nlinarith

private theorem kk_coord (ε M : ℝ) (p : ℝ³ × ℝ³) :
    kk ε M p 0 = -(NJ ε 2 (p.1 - p.2) * (chi M p.2 * p.2 0)) ∧
    kk ε M p 1 = -(NJ ε 2 (p.1 - p.2) * (chi M p.2 * p.2 1)) ∧
    kk ε M p 2 = NJ ε 0 (p.1 - p.2) * (chi M p.2 * p.2 0) +
      NJ ε 1 (p.1 - p.2) * (chi M p.2 * p.2 1) := by
  unfold kk
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

private theorem kk_Ker {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) : ∃ C, Ker (kk ε M) C := by
  have h0 : ∀ i : Fin 3, B1 fun p ↦ kk ε M p i := by
    intro i
    fin_cases i
    · have h := ((B1.ker hε 2).mul (B1.cut hM 0)).neg
      exact (funext fun p ↦ (kk_coord ε M p).1 : (fun p ↦ kk ε M p 0) = _) ▸ h
    · have h := ((B1.ker hε 2).mul (B1.cut hM 1)).neg
      exact (funext fun p ↦ (kk_coord ε M p).2.1 : (fun p ↦ kk ε M p 1) = _) ▸ h
    · have h := ((B1.ker hε 0).mul (B1.cut hM 0)).add ((B1.ker hε 1).mul (B1.cut hM 1))
      exact (funext fun p ↦ (kk_coord ε M p).2.2 : (fun p ↦ kk ε M p 2) = _) ▸ h
  choose hc C hC hD using h0
  have hcd : ContDiff ℝ 1 (kk ε M) := (contDiff_piLp 2).2 hc
  have hC0 : ∀ i, 0 ≤ C i := fun i ↦ (abs_nonneg _).trans (hC i 0)
  have hCi : ∀ i, C i ≤ C 0 + C 1 + C 2 := by
    have := hC0 0
    have := hC0 1
    have := hC0 2
    intro i; fin_cases i <;> simp <;> linarith
  refine ⟨3 * (C 0 + C 1 + C 2), hcd, fun p ↦ norm_le_three _ _ fun i ↦ (hC i p).trans (hCi i),
    fun p ↦ ?_⟩
  have := hC0 0
  have := hC0 1
  have := hC0 2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [mul_assoc]
  refine norm_le_three _ _ fun i ↦ ?_
  have h1 : fderiv ℝ (fun p ↦ kk ε M p i) p h = (fderiv ℝ (kk ε M) p h) i := by
    have h2 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp p
      (hcd.differentiable one_ne_zero p).hasFDerivAt
    exact congrArg (fun A : ℝ³ × ℝ³ →L[ℝ] ℝ ↦ A h) h2.fderiv
  rw [← h1, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((hD i p).trans (hCi i)) (norm_nonneg _))

/-- the truncated flow of the ring system, with its velocity field -/
private structure FL (K dl M ε : ℝ) (N : ℕ) (X Y : ℝ → ℝ³ → ℝ³) (V : ℝ³ × ℝ → ℝ³) : Prop where
  X0 : ∀ b, X 0 b = b
  Xc : ∀ s, Continuous (X s)
  Xd : ∀ s b, HasDerivAt (fun r ↦ X r b) (V (X s b, s)) s
  XY : ∀ s y, X s (Y s y) = y
  YX : ∀ s b, Y s (X s b) = b
  Xdf : ∀ s, Differentiable ℝ (X s)
  Ydf : ∀ s, Differentiable ℝ (Y s)
  var : ∀ b h s, HasDerivAt (fun r ↦ fderiv ℝ (X r) b h)
    (fderiv ℝ V (X s b, s) (fderiv ℝ (X s) b h, 0)) s
  mp : ∀ s, MeasurePreserving (X s) volume volume
  eqv : ∀ a b t c h s y, X s (Ug a b t c h y) = Ug a b t c h (X s y)
  Vdef : ∀ z, V z = ∫ b, xs K dl N b • kk ε M (z.1, X z.2 b)
  Vcd : ContDiff ℝ 1 V
  Vbd : ∃ L, 0 ≤ L ∧ (∀ z, ‖fderiv ℝ V z‖ ≤ L) ∧ ∀ z, ‖V z‖ ≤ L
  Vder : ∀ z h r, fderiv ℝ V z (h, r) =
    ∫ b, xs K dl N b • fderiv ℝ (kk ε M) (z.1, X z.2 b) (h, r • V (X z.2 b, z.2))

private theorem int_add3 {f g h : ℝ³ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    Integrable (fun y ↦ f y + g y + h y) ∧
      (∫ y, f y) + (∫ y, g y) + (∫ y, h y) = ∫ y, (f y + g y + h y) :=
  ⟨(hf.add hg).add hh, by
    have e := integral_add (hf.add hg) hh
    simp only [Pi.add_apply] at e
    rw [e, integral_add hf hg]⟩

private theorem kk_fderiv_fst {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (x y h : ℝ³) :
    fderiv ℝ (kk ε M) (x, y) (h, 0) = chi M y • !₂[-((∑ j, HK ε 2 j (x - y) * h j) * y 0),
      -((∑ j, HK ε 2 j (x - y) * h j) * y 1),
      (∑ j, HK ε 0 j (x - y) * h j) * y 0 + (∑ j, HK ε 1 j (x - y) * h j) * y 1] := by
  obtain ⟨C, hC⟩ := kk_Ker hε hM
  have h1 := HasFDerivAt.comp (g := kk ε M) (f := fun x : ℝ³ ↦ (x, y)) x
    (hC.smooth.differentiable one_ne_zero (x, y)).hasFDerivAt (hasFDerivAt_prodMk_left x y)
  have h2 : ∀ i, HasFDerivAt (fun x : ℝ³ ↦ NJ ε i (x - y))
      (∑ j, HK ε i j (x - y) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)) x := fun i ↦
    (HasFDerivAt.comp (g := NJ ε i) (f := fun x : ℝ³ ↦ x - y) x (NJ_hasFDerivAt hε i (x - y))
      ((hasFDerivAt_id x).sub_const y)).congr_fderiv (by
      ext; rfl)
  have h3 : ∀ i, fderiv ℝ (kk ε M) (x, y) (h, 0) i =
      fderiv ℝ (fun x ↦ kk ε M (x, y) i) x h := by
    intro i
    have h4 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x h1
    exact (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) h4.fderiv).symm
  ext i
  rw [h3]
  fin_cases i
  · have h4 := ((h2 2).mul_const (chi M y * y 0)).neg
    change fderiv ℝ (fun x ↦ kk ε M (x, y) 0) x h = _
    rw [funext fun x ↦ (kk_coord ε M (x, y)).1]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring
  · have h4 := ((h2 2).mul_const (chi M y * y 1)).neg
    change fderiv ℝ (fun x ↦ kk ε M (x, y) 1) x h = _
    rw [funext fun x ↦ (kk_coord ε M (x, y)).2.1]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring
  · have h4 := ((h2 0).mul_const (chi M y * y 0)).add ((h2 1).mul_const (chi M y * y 1))
    change fderiv ℝ (fun x ↦ kk ε M (x, y) 2) x h = _
    rw [funext fun x ↦ (kk_coord ε M (x, y)).2.2]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring

private theorem kk_fderiv_snd {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (x y u : ℝ³) (hy : ‖y‖ < M) :
    fderiv ℝ (kk ε M) (x, y) (0, u) =
      !₂[(∑ j, HK ε 2 j (x - y) * u j) * y 0 - NJ ε 2 (x - y) * u 0,
      (∑ j, HK ε 2 j (x - y) * u j) * y 1 - NJ ε 2 (x - y) * u 1,
      -((∑ j, HK ε 0 j (x - y) * u j) * y 0) + NJ ε 0 (x - y) * u 0 -
        (∑ j, HK ε 1 j (x - y) * u j) * y 1 + NJ ε 1 (x - y) * u 1] := by
  obtain ⟨C, hC⟩ := kk_Ker hε hM
  have h1 := HasFDerivAt.comp (g := kk ε M) (f := fun y : ℝ³ ↦ (x, y)) y
    (hC.smooth.differentiable one_ne_zero (x, y)).hasFDerivAt (hasFDerivAt_prodMk_right x y)
  have h2 : ∀ i, HasFDerivAt (fun y : ℝ³ ↦ NJ ε i (x - y))
      (-∑ j, HK ε i j (x - y) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)) y := fun i ↦
    (HasFDerivAt.comp (g := NJ ε i) (f := fun y : ℝ³ ↦ x - y) y (NJ_hasFDerivAt hε i (x - y))
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by
      ext; simp)
  have hp : ∀ i, HasFDerivAt (fun y : ℝ³ ↦ y i) (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) y := fun i ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt
  have hev : ∀ᶠ y' in 𝓝 y, chi M y' = 1 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with y' hy'
    exact chi_one hM (le_of_lt hy')
  have h3 : ∀ i, fderiv ℝ (kk ε M) (x, y) (0, u) i =
      fderiv ℝ (fun y ↦ kk ε M (x, y) i) y u := by
    intro i
    have h4 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp y h1
    exact (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A u) h4.fderiv).symm
  ext i
  rw [h3]
  fin_cases i
  · have h4 := ((h2 2).mul (hp 0)).neg
    have h5 : (fun y ↦ kk ε M (x, y) 0) =ᶠ[𝓝 y] -((fun y ↦ NJ ε 2 (x - y)) * fun y ↦ y 0) := by
      filter_upwards [hev] with y' hy'
      rw [(kk_coord ε M (x, y')).1, hy', one_mul]; rfl
    change fderiv ℝ (fun y ↦ kk ε M (x, y) 0) y u = _
    rw [h5.fderiv_eq]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A u) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring
  · have h4 := ((h2 2).mul (hp 1)).neg
    have h5 : (fun y ↦ kk ε M (x, y) 1) =ᶠ[𝓝 y] -((fun y ↦ NJ ε 2 (x - y)) * fun y ↦ y 1) := by
      filter_upwards [hev] with y' hy'
      rw [(kk_coord ε M (x, y')).2.1, hy', one_mul]; rfl
    change fderiv ℝ (fun y ↦ kk ε M (x, y) 1) y u = _
    rw [h5.fderiv_eq]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A u) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring
  · have h4 := ((h2 0).mul (hp 0)).add ((h2 1).mul (hp 1))
    have h5 : (fun y ↦ kk ε M (x, y) 2) =ᶠ[𝓝 y] ((fun y ↦ NJ ε 0 (x - y)) * fun y ↦ y 0) +
        ((fun y ↦ NJ ε 1 (x - y)) * fun y ↦ y 1) := by
      filter_upwards [hev] with y' hy'
      rw [(kk_coord ε M (x, y')).2.2, hy', one_mul, one_mul]; rfl
    change fderiv ℝ (fun y ↦ kk ε M (x, y) 2) y u = _
    rw [h5.fderiv_eq]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A u) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring

private theorem FL_exists {K dl M ε : ℝ} (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) (N : ℕ) :
    ∃ X Y V, FL K dl M ε N X Y V := by
  obtain ⟨C, hC⟩ := kk_Ker hε hM
  have hξ := xs_integrable dl hK N
  obtain ⟨X, h0, hc, hd, heq⟩ := flow_exists (xs K dl N) hξ (kk ε M) C hC
  obtain ⟨v1, v2, v3, L, v4⟩ := vel_contDiff (xs K dl N) hξ (kk ε M) C hC X hc hd
  set V := vel (xs K dl N) (kk ε M) X with hV
  obtain ⟨Y, y1, y2, y3, y4, y5⟩ := flow_diffeo V v1 L v4 X h0 hd
  have hL : 0 ≤ L := (norm_nonneg _).trans (v4 0)
  refine ⟨X, Y, V, h0, hc, hd, y1, y2, y3, y4, y5, fun s ↦ ?_, ?_, fun z ↦ rfl, v1,
    ⟨L + (∫ b, |xs K dl N b|) * C, ?_, fun z ↦ (v4 z).trans ?_, fun z ↦ (v2 z).trans ?_⟩, v3⟩
  · refine flow_measurePreserving X h0 y3
      (fun s b ↦ (fderiv ℝ V (X s b, s)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) (fun b h s ↦ ?_)
      (fun s b ↦ ?_) (fun s ↦ ⟨fun a b hab ↦ ?_, fun y ↦ ⟨Y s y, y1 s y⟩⟩) s
    · simpa using y5 b h s
    · have h1 : ∀ i, (fderiv ℝ V (X s b, s)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)
          (EuclideanSpace.single i 1) i = ∫ b', xs K dl N b' *
            (fderiv ℝ (kk ε M) (X s b, X s b') (EuclideanSpace.single i 1, 0) i) := by
        intro i
        have h2 := v3 (X s b, s) (EuclideanSpace.single i 1) 0
        simp only [zero_smul] at h2
        have h3 : Integrable fun b' ↦ xs K dl N b' •
            fderiv ℝ (kk ε M) (X s b, X s b') (EuclideanSpace.single i 1, 0) := by
          refine hξ.smul_bdd (C * ‖((EuclideanSpace.single i 1 : ℝ³), (0 : ℝ³))‖) ?_
            (Eventually.of_forall fun b' ↦ (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hC.dbdd _) (norm_nonneg _)))
          refine Continuous.aestronglyMeasurable ?_
          exact ((hC.smooth.continuous_fderiv one_ne_zero).comp
            (continuous_const.prodMk (hc s))).clm_apply continuous_const
        change (fderiv ℝ V (X s b, s) (EuclideanSpace.single i 1, 0)) i = _
        rw [h2]
        have h4 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).integral_comp_comm h3
        simpa using h4.symm
      have h5 : ∀ b' : ℝ³, ∀ i, (fderiv ℝ (kk ε M) (X s b, X s b') (EuclideanSpace.single i 1, 0) i)
          = chi M (X s b') * ![-(HK ε 2 0 (X s b - X s b') * X s b' 0),
            -(HK ε 2 1 (X s b - X s b') * X s b' 1),
            HK ε 0 2 (X s b - X s b') * X s b' 0 + HK ε 1 2 (X s b - X s b') * X s b' 1] i := by
        intro b' i
        rw [kk_fderiv_fst hε hM]
        fin_cases i <;> simp
      have h6 : ∀ i, Integrable fun b' ↦ xs K dl N b' *
            (fderiv ℝ (kk ε M) (X s b, X s b') (EuclideanSpace.single i 1, 0) i) := by
        intro i
        refine hξ.mul_bdd (c := C * ‖((EuclideanSpace.single i 1 : ℝ³), (0 : ℝ³))‖) ?_
            (Eventually.of_forall fun b' ↦ ?_)
        · refine Continuous.aestronglyMeasurable ?_
          exact (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous.comp
            (((hC.smooth.continuous_fderiv one_ne_zero).comp
              (continuous_const.prodMk (hc s))).clm_apply continuous_const)
        · exact (coord_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hC.dbdd _) (norm_nonneg _)))
      rw [Fin.sum_univ_three, h1, h1, h1, (int_add3 (h6 0) (h6 1) (h6 2)).2]
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (Eventually.of_forall fun b' ↦ ?_)).trans (by simp)
      simp only [h5]
      rw [HK_symm ε 0 2, HK_symm ε 1 2]
      simp; ring
    · rw [← y2 s a, ← y2 s b, hab]
  · intro a b t c h s y
    exact heq (Ug a b t c h) c (by have := h.2.2; nlinarith) (fun b' ↦ xs_Ug K dl N a b t c h b')
      (fun x y ↦ kk_Ug ε M a b t c h x y) s y
  · have := (norm_nonneg _).trans (v2 0); linarith
  · have := (norm_nonneg _).trans (v2 0); linarith
  · linarith

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.emb (F : FL K dl M ε N X Y V) (s : ℝ) : MeasurableEmbedding (X s) :=
  (Homeomorph.mk ⟨X s, Y s, F.YX s, F.XY s⟩ (F.Xc s) (F.Ydf s).continuous).measurableEmbedding

private theorem FL.push (F : FL K dl M ε N X Y V) (s : ℝ) (q : ℝ³ → ℝ) (H : ℝ³ → ℝ) :
    ∫ b, q b * H (X s b) = ∫ y, q (Y s y) * H y := by
  have h := (F.mp s).integral_comp (F.emb s) (fun y ↦ q (Y s y) * H y)
  simp only [F.YX] at h
  exact h

private theorem FL.Yeqv (F : FL K dl M ε N X Y V) (a b t c : ℝ) (h) (s : ℝ) (y : ℝ³) :
    Y s (Ug a b t c h y) = Ug a b t c h (Y s y) := by
  rw [← F.YX s (Ug a b t c h (Y s y)), F.eqv, F.XY]

private theorem FL.Veqv (F : FL K dl M ε N X Y V) (a b t c : ℝ) (h) (s : ℝ) (y : ℝ³) :
    V (Ug a b t c h y, s) = Ug a b t c h (V (y, s)) := by
  have h1 := F.Xd s (Ug a b t c h (Y s y))
  have h0 := (Ug a b t c h).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := X s (Y s y))
  have h2 := h0.comp_hasDerivAt s (F.Xd s (Y s y))
  rw [F.eqv, F.XY] at h1
  rw [F.XY] at h2
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_))
  exact F.eqv a b t c h r (Y s y)

private theorem rot_ok (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 ∧ (1 : ℝ) ^ 2 = 1 ∧
    (1 : ℝ) ^ 2 = 1 :=
  ⟨by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ, by norm_num, by norm_num⟩

private theorem rot_deriv (y : ℝ³) (θ : ℝ) :
    HasDerivAt (fun θ ↦ Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ) y)
      !₂[-Real.sin θ * y 0 - Real.cos θ * y 1, Real.cos θ * y 0 - Real.sin θ * y 1, 0] θ := by
  have h1 := (((Real.hasDerivAt_cos θ).smul_const (!₂[y 0, y 1, 0] : ℝ³)).add
    ((Real.hasDerivAt_sin θ).smul_const (!₂[-(y 1), y 0, 0] : ℝ³))).add_const (!₂[0, 0, y 2] : ℝ³)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
  · simp only [Ug_apply]
    ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring

/-- the generator of the rotations about the axis -/
private noncomputable def Jr (y : ℝ³) : ℝ³ := !₂[-(y 1), y 0, 0]

private theorem rot_zero (y : ℝ³) : Ug (Real.cos 0) (Real.sin 0) 1 1 (rot_ok 0) y = y := by
  rw [Ug_apply]; ext i; fin_cases i <;> simp

private theorem FL.VJ (F : FL K dl M ε N X Y V) (s : ℝ) (x : ℝ³) :
    fderiv ℝ V (x, s) (Jr x, 0) = Jr (V (x, s)) := by
  have h1 := (rot_deriv x 0).prodMk (hasDerivAt_const (0 : ℝ) s)
  have h2 := (F.Vcd.differentiable one_ne_zero (x, s)).hasFDerivAt
  rw [← rot_zero x] at h2
  have h3 := h2.comp_hasDerivAt 0 h1
  have h4 := (rot_deriv (V (x, s)) 0)
  have h5 := h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦
    F.Veqv _ _ _ _ (rot_ok θ) s x))
  rw [rot_zero] at h5
  simpa [Jr] using h5

set_option linter.flexible false in
/-- rotation invariance integrates to zero -/
private theorem axi_zero (q : ℝ³ → ℝ) (hq : Continuous q) (hqc : HasCompactSupport q)
    (hqr : ∀ θ y, q (Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ) y) = q y)
    (h : ℝ³ → ℝ) (hh : ContDiff ℝ 1 h) : ∫ y, q y * fderiv ℝ h y (Jr y) = 0 := by
  have hUc : Continuous fun p : ℝ × ℝ³ ↦ Ug (Real.cos p.1) (Real.sin p.1) 1 1 (rot_ok p.1) p.2 := by
    simp only [Ug_apply]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp <;> fun_prop
  let D : ℝ × ℝ³ → ℝ³ := fun p ↦ !₂[-Real.sin p.1 * p.2 0 - Real.cos p.1 * p.2 1,
    Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1, 0]
  have hDc : Continuous D := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp <;> fun_prop
  let G : ℝ × ℝ³ → ℝ := fun p ↦
    fderiv ℝ h (Ug (Real.cos p.1) (Real.sin p.1) 1 1 (rot_ok p.1) p.2) (D p)
  have hG : Continuous G := ((hh.continuous_fderiv one_ne_zero).comp hUc).clm_apply hDc
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hqc).exists_bound_of_continuousOn
    hG.continuousOn
  have hd : ∀ θ y, HasDerivAt
      (fun θ ↦ q y * h (Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ) y)) (q y * G (θ, y)) θ :=
    fun θ y ↦ ((hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ
      (rot_deriv y θ)).const_mul (q y)
  have hcs : ∀ g : ℝ³ → ℝ, Continuous g → Integrable fun y ↦ q y * g y := fun g hg ↦
    (hq.mul hg).integrable_of_hasCompactSupport hqc.mul_right
  have hU1 : ∀ θ, Continuous fun y ↦ Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ) y := fun θ ↦
    (Ug _ _ _ _ _).continuous
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
    (F := fun θ y ↦ q y * h (Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ) y))
    (F' := fun θ y ↦ q y * G (θ, y)) (bound := fun y ↦ |q y| * C) (s := Icc (-1) 1)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun θ ↦ (hcs _ (hh.continuous.comp (hU1 θ))).aestronglyMeasurable)
    (hcs _ (hh.continuous.comp (hU1 0)))
    (hcs _ (hG.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun y θ hθ ↦ ?_)
    (((hq.integrable_of_hasCompactSupport hqc).abs).mul_const C)
    (Eventually.of_forall fun y θ _ ↦ hd θ y)).2
  · have h2 : ∀ θ, ∫ y, q y * h (Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ) y) =
        ∫ y, q y * h y := by
      intro θ
      have h3 := (LinearIsometryEquiv.measurePreserving
        (Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ))).integral_comp
        (Ug (Real.cos θ) (Real.sin θ) 1 1 (rot_ok θ)).toHomeomorph.measurableEmbedding
        (fun y ↦ q y * h y)
      simpa only [hqr] using h3
    simp only [h2] at h1
    have h4 := h1.unique (hasDerivAt_const (0 : ℝ) _)
    rw [← h4]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have h5 : D (0, y) = Jr y := by
      simp only [D, Jr]; ext i; fin_cases i <;> simp
    change _ = q y * fderiv ℝ h (Ug (Real.cos 0) (Real.sin 0) 1 1 (rot_ok 0) y) (D (0, y))
    rw [rot_zero, h5]
  · rw [norm_mul, Real.norm_eq_abs]
    by_cases h0 : q y = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hC (θ, y) ⟨hθ, subset_tsupport q h0⟩) (abs_nonneg _)
end

/-- continuous functions with compact support -/
private def CC (g : ℝ³ → ℝ) : Prop := Continuous g ∧ HasCompactSupport g

private theorem CC.int {g : ℝ³ → ℝ} (h : CC g) : Integrable g :=
    h.1.integrable_of_hasCompactSupport h.2

private theorem CC.mul {g : ℝ³ → ℝ} (h : CC g) {u : ℝ³ → ℝ} (hu : Continuous u) : CC fun y ↦
    u y * g y :=
  ⟨hu.mul h.1, h.2.mul_left⟩

private theorem coord_cont (i : Fin 3) : Continuous fun y : ℝ³ ↦ y i :=
  (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous

private theorem xs_CC {K : ℝ} (dl : ℝ) (hK : 0 < K) (N : ℕ) : CC (xs K dl N) := by
  refine ⟨xs_continuous K dl N, ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (2 + 2 * K)) fun b hb ↦ ?_
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_contra h
  have h1 := (Rg_norm hK (xi_ring hK h)).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  exact hb (by simpa using (le_mul_of_one_le_left (norm_nonneg b) h2).trans h1)

private theorem xi_CC {K : ℝ} (dl : ℝ) (hK : 0 < K) (m : ℕ) : CC (xi K dl m) :=
  ⟨xi_continuous K dl m, xi_compact dl hK m⟩

/-- first moments of a transported density -/
private def ff (q : ℝ³ → ℝ) (Y : ℝ → ℝ³ → ℝ³) (i : Fin 3) (s : ℝ) (y : ℝ³) : ℝ := y i * q (Y s y)

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.CCY (F : FL K dl M ε N X Y V) {q : ℝ³ → ℝ} (hq : CC q) (s : ℝ) :
    CC fun y ↦ q (Y s y) :=
  ⟨hq.1.comp (F.Ydf s).continuous, hq.2.comp_homeomorph
    (Homeomorph.mk ⟨Y s, X s, F.XY s, F.YX s⟩ (F.Ydf s).continuous (F.Xc s))⟩

private theorem FL.CCf (F : FL K dl M ε N X Y V) {q : ℝ³ → ℝ} (hq : CC q) (i : Fin 3) (s : ℝ) :
    CC (ff q Y i s) := (F.CCY hq s).mul (coord_cont i)

private theorem FL.Vc (F : FL K dl M ε N X Y V) (s : ℝ) (i : Fin 3) : Continuous fun y ↦ V (y,
    s) i :=
  (coord_cont i).comp (F.Vcd.continuous.comp (continuous_id.prodMk continuous_const))

/-- the truncation is not felt at time `s` -/
private def Gd (K dl M : ℝ) (N : ℕ) (X : ℝ → ℝ³ → ℝ³) (s : ℝ) : Prop :=
  ∀ b, xs K dl N b ≠ 0 → ‖X s b‖ < M

private theorem FL.V_eul (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x : ℝ³) :
    V (x, s) 0 = -Wp ε 2 (ff (xs K dl N) Y 0 s) x ∧
    V (x, s) 1 = -Wp ε 2 (ff (xs K dl N) Y 1 s) x ∧
    V (x, s) 2 = Wp ε 0 (ff (xs K dl N) Y 0 s) x + Wp ε 1 (ff (xs K dl N) Y 1 s) x := by
  obtain ⟨C, hC⟩ := kk_Ker hε hM
  have hq := xs_CC dl hK N
  have h1 : ∀ i, V (x, s) i = ∫ b, xs K dl N b * kk ε M (x, X s b) i := by
    intro i
    rw [F.Vdef]
    have h2 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).integral_comp_comm
      (hC.int hq.int x (X s) (F.Xc s))
    simpa using h2.symm
  have h3 : ∀ b, xs K dl N b ≠ 0 → chi M (X s b) = 1 := fun b hb ↦ chi_one hM (hg b hb).le
  have hI : ∀ i j, Integrable fun y ↦ NJ ε i (x - y) * ff (xs K dl N) Y j s y := fun i j ↦
    Wp_int hε i (F.CCf hq j s).int x
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Wp, ← integral_neg]
    have h4 := F.push s (xs K dl N) fun y ↦ -(NJ ε 2 (x - y) * y 0)
    refine (integral_congr_ae (Eventually.of_forall fun b ↦ ?_)).trans (h4.trans
      (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)))
    · by_cases hb : xs K dl N b = 0
      · simp [hb]
      · simp only [(kk_coord ε M (x, X s b)).1, h3 b hb, one_mul]
    · simp only [ff]; ring
  · rw [h1, Wp, ← integral_neg]
    have h4 := F.push s (xs K dl N) fun y ↦ -(NJ ε 2 (x - y) * y 1)
    refine (integral_congr_ae (Eventually.of_forall fun b ↦ ?_)).trans (h4.trans
      (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)))
    · by_cases hb : xs K dl N b = 0
      · simp [hb]
      · simp only [(kk_coord ε M (x, X s b)).2.1, h3 b hb, one_mul]
    · simp only [ff]; ring
  · rw [h1, Wp, Wp, ← integral_add (hI 0 0) (hI 1 1)]
    have h4 := F.push s (xs K dl N) fun y ↦ NJ ε 0 (x - y) * y 0 + NJ ε 1 (x - y) * y 1
    refine (integral_congr_ae (Eventually.of_forall fun b ↦ ?_)).trans (h4.trans
      (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)))
    · by_cases hb : xs K dl N b = 0
      · simp [hb]
      · simp only [(kk_coord ε M (x, X s b)).2.2, h3 b hb, one_mul]
    · simp only [ff]; ring

/-- the space derivative of the velocity -/
private theorem FL.DV (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x h : ℝ³) :
    fderiv ℝ V (x, s) (h, 0) 0 = -∑ j, Tp ε 2 j (ff (xs K dl N) Y 0 s) x * h j ∧
    fderiv ℝ V (x, s) (h, 0) 1 = -∑ j, Tp ε 2 j (ff (xs K dl N) Y 1 s) x * h j ∧
    fderiv ℝ V (x, s) (h, 0) 2 = ∑ j, (Tp ε 0 j (ff (xs K dl N) Y 0 s) x +
      Tp ε 1 j (ff (xs K dl N) Y 1 s) x) * h j := by
  have hq := xs_CC dl hK N
  have h1 := HasFDerivAt.comp (g := V) (f := fun x : ℝ³ ↦ (x, s)) x
    (F.Vcd.differentiable one_ne_zero (x, s)).hasFDerivAt (hasFDerivAt_prodMk_left x s)
  have h3 : ∀ i, fderiv ℝ V (x, s) (h, 0) i = fderiv ℝ (fun x ↦ V (x, s) i) x h := by
    intro i
    have h4 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x h1
    exact (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) h4.fderiv).symm
  have hW : ∀ i j, HasFDerivAt (Wp ε i (ff (xs K dl N) Y j s)) _ x := fun i j ↦
    Wp_hasFDerivAt hε i (F.CCf hq j s).int x
  have hE := F.V_eul hK hM hε hg
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, funext fun x ↦ (hE x).1]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) (hW 2 0).neg.fderiv).trans ?_
    simp [Fin.sum_univ_three]
  · rw [h3, funext fun x ↦ (hE x).2.1]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) (hW 2 1).neg.fderiv).trans ?_
    simp [Fin.sum_univ_three]
  · rw [h3, funext fun x ↦ (hE x).2.2]
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) ((hW 0 0).add (hW 1 1)).fderiv).trans ?_
    simp [Fin.sum_univ_three]; ring

/-- the time derivative of the velocity -/
private theorem FL.DT (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x : ℝ³) :
    fderiv ℝ V (x, s) (0, 1) 0 =
      (∑ j, Tp ε 2 j (fun y ↦ V (y, s) j * ff (xs K dl N) Y 0 s y) x) -
        Wp ε 2 (fun y ↦ V (y, s) 0 * xs K dl N (Y s y)) x ∧
    fderiv ℝ V (x, s) (0, 1) 1 =
      (∑ j, Tp ε 2 j (fun y ↦ V (y, s) j * ff (xs K dl N) Y 1 s y) x) -
        Wp ε 2 (fun y ↦ V (y, s) 1 * xs K dl N (Y s y)) x ∧
    fderiv ℝ V (x, s) (0, 1) 2 =
      -(∑ j, Tp ε 0 j (fun y ↦ V (y, s) j * ff (xs K dl N) Y 0 s y) x) +
        Wp ε 0 (fun y ↦ V (y, s) 0 * xs K dl N (Y s y)) x -
      (∑ j, Tp ε 1 j (fun y ↦ V (y, s) j * ff (xs K dl N) Y 1 s y) x) +
        Wp ε 1 (fun y ↦ V (y, s) 1 * xs K dl N (Y s y)) x := by
  obtain ⟨C, hC⟩ := kk_Ker hε hM
  have hq := xs_CC dl hK N
  have hT : ∀ i j k, Integrable fun y ↦
      HK ε i j (x - y) * (V (y, s) j * ff (xs K dl N) Y k s y) := fun i j k ↦
    Tp_int hε i j ((F.CCf hq k s).mul (F.Vc s j)).int x
  have hW : ∀ i j, Integrable fun y ↦ NJ ε i (x - y) * (V (y, s) j * xs K dl N (Y s y)) :=
    fun i j ↦ Wp_int hε i ((F.CCY hq s).mul (F.Vc s j)).int x
  have h0 : Integrable fun b ↦ xs K dl N b • fderiv ℝ (kk ε M) (x, X s b) (0, V (X s b, s)) := by
    obtain ⟨L, hL, -, hL2⟩ := F.Vbd
    refine hq.int.smul_bdd (C * L) ?_ (Eventually.of_forall fun b' ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hC.dbdd _) ?_ (norm_nonneg _) hC.nonneg))
    · refine Continuous.aestronglyMeasurable ?_
      exact ((hC.smooth.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk (F.Xc s))).clm_apply
        (continuous_const.prodMk (F.Vcd.continuous.comp ((F.Xc s).prodMk continuous_const)))
    · rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact hL2 _
  have h1 : ∀ i, fderiv ℝ V (x, s) (0, 1) i =
      ∫ b, xs K dl N b * fderiv ℝ (kk ε M) (x, X s b) (0, V (X s b, s)) i := by
    intro i
    rw [F.Vder]
    have h2 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).integral_comp_comm h0
    simpa using h2.symm
  have h3 : ∀ b, xs K dl N b ≠ 0 → _ := fun b hb ↦
    kk_fderiv_snd hε hM x (X s b) (V (X s b, s)) (hg b hb)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    have h4 := F.push s (xs K dl N) fun y ↦
      (∑ j, HK ε 2 j (x - y) * V (y, s) j) * y 0 - NJ ε 2 (x - y) * V (y, s) 0
    refine (integral_congr_ae (Eventually.of_forall fun b ↦ ?_)).trans (h4.trans ?_)
    · by_cases hb : xs K dl N b = 0
      · simp [hb]
      · simp only [h3 b hb]; simp
    · simp only [Tp, Wp, Fin.sum_univ_three]
      obtain ⟨i1, i2⟩ := int_add3 (hT 2 0 0) (hT 2 1 0) (hT 2 2 0)
      rw [i2, ← integral_sub i1 (hW 2 0)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [ff]; ring
  · rw [h1]
    have h4 := F.push s (xs K dl N) fun y ↦
      (∑ j, HK ε 2 j (x - y) * V (y, s) j) * y 1 - NJ ε 2 (x - y) * V (y, s) 1
    refine (integral_congr_ae (Eventually.of_forall fun b ↦ ?_)).trans (h4.trans ?_)
    · by_cases hb : xs K dl N b = 0
      · simp [hb]
      · simp only [h3 b hb]; simp
    · simp only [Tp, Wp, Fin.sum_univ_three]
      obtain ⟨i1, i2⟩ := int_add3 (hT 2 0 1) (hT 2 1 1) (hT 2 2 1)
      rw [i2, ← integral_sub i1 (hW 2 1)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [ff]; ring
  · rw [h1]
    have h4 := F.push s (xs K dl N) fun y ↦
      -((∑ j, HK ε 0 j (x - y) * V (y, s) j) * y 0) + NJ ε 0 (x - y) * V (y, s) 0 -
        (∑ j, HK ε 1 j (x - y) * V (y, s) j) * y 1 + NJ ε 1 (x - y) * V (y, s) 1
    refine (integral_congr_ae (Eventually.of_forall fun b ↦ ?_)).trans (h4.trans ?_)
    · by_cases hb : xs K dl N b = 0
      · simp [hb]
      · simp only [h3 b hb]; simp
    · simp only [Tp, Wp, Fin.sum_univ_three]
      obtain ⟨i1, i2⟩ := int_add3 (hT 0 0 0) (hT 0 1 0) (hT 0 2 0)
      obtain ⟨i3, i4⟩ := int_add3 (hT 1 0 1) (hT 1 1 1) (hT 1 2 1)
      rw [i2, i4]
      have e1 := (int_add3 i1.neg (hW 0 0) (i3.neg.add (hW 1 1))).2
      have e2 := integral_add i3.neg (hW 1 1)
      simp only [Pi.add_apply, Pi.neg_apply, integral_neg] at e1 e2
      rw [e2] at e1
      refine Eq.trans ?_ (e1.symm.trans (by ring))
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [ff]; ring
end

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

set_option linter.flexible false in
/-- integration by parts along the rotations -/
private theorem FL.ax (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (s : ℝ) (x : ℝ³)
    (a : Fin 3)
    (u : ℝ³ → ℝ) (hu : ContDiff ℝ 1 u) :
    Tp ε a 0 (fun y ↦ u y * ff (xs K dl N) Y 1 s y) x -
      Tp ε a 1 (fun y ↦ u y * ff (xs K dl N) Y 0 s y) x +
      Wp ε a (fun y ↦ fderiv ℝ u y (Jr y) * xs K dl N (Y s y)) x = 0 := by
  have hq := F.CCY (xs_CC dl hK N) s
  have hs : ContDiff ℝ 1 fun y : ℝ³ ↦ x - y := contDiff_const.sub contDiff_id
  have hn : ContDiff ℝ 1 fun y ↦ NJ ε a (x - y) := (NJ_contDiff hε a).comp hs
  have h1 := axi_zero (fun y ↦ xs K dl N (Y s y)) hq.1 hq.2 (fun θ y ↦ by
    simp only [F.Yeqv, xs_Ug, one_mul]) (fun y ↦ NJ ε a (x - y) * u y) (hn.mul hu)
  have hJc : Continuous Jr := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp <;> fun_prop
  have hDu : Continuous fun y ↦ fderiv ℝ u y (Jr y) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply hJc
  have h2 : ∀ y, fderiv ℝ (fun y ↦ NJ ε a (x - y) * u y) y (Jr y) =
      HK ε a 0 (x - y) * y 1 * u y - HK ε a 1 (x - y) * y 0 * u y +
        NJ ε a (x - y) * fderiv ℝ u y (Jr y) := by
    intro y
    have h3 : HasFDerivAt (fun y : ℝ³ ↦ NJ ε a (x - y))
        (-∑ j, HK ε a j (x - y) • (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ)) y :=
      (HasFDerivAt.comp (g := NJ ε a) (f := fun y : ℝ³ ↦ x - y) y (NJ_hasFDerivAt hε a (x - y))
        ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by
        ext; simp)
    have h4 := h3.mul (hu.differentiable one_ne_zero y).hasFDerivAt
    refine (congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (Jr y)) h4.fderiv).trans ?_
    simp [Fin.sum_univ_three, Jr]; ring
  have i1 := Tp_int hε a 0 ((F.CCf (xs_CC dl hK N) 1 s).mul hu.continuous).int x
  have i2 := Tp_int hε a 1 ((F.CCf (xs_CC dl hK N) 0 s).mul hu.continuous).int x
  have i3 := Wp_int hε a (hq.mul hDu).int x
  have e1 := (int_add3 i1 i2.neg i3).2
  simp only [Pi.neg_apply, integral_neg] at e1
  rw [Tp, Tp, Wp, sub_eq_add_neg, e1, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [h2, ff]; ring

private theorem FL.uC (F : FL K dl M ε N X Y V) (s : ℝ) (i : Fin 3) : ContDiff ℝ 1 fun y ↦ V (y,
    s) i :=
  (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp
    (F.Vcd.comp (contDiff_id.prodMk contDiff_const))

private theorem FL.uJ (F : FL K dl M ε N X Y V) (s : ℝ) (i : Fin 3) (y : ℝ³) (h : ℝ³) :
    fderiv ℝ (fun y ↦ V (y, s) i) y h = fderiv ℝ V (y, s) (h, 0) i := by
  have h1 := HasFDerivAt.comp (g := V) (f := fun x : ℝ³ ↦ (x, s)) y
    (F.Vcd.differentiable one_ne_zero (y, s)).hasFDerivAt (hasFDerivAt_prodMk_left y s)
  have h4 := (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp y h1
  exact congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A h) h4.fderiv

private theorem FL.ax0 (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (s : ℝ) (x : ℝ³)
    (a : Fin 3) :
    Tp ε a 0 (ff (xs K dl N) Y 1 s) x = Tp ε a 1 (ff (xs K dl N) Y 0 s) x ∧
    Tp ε a 0 (fun y ↦ V (y, s) 0 * ff (xs K dl N) Y 1 s y) x -
      Tp ε a 1 (fun y ↦ V (y, s) 0 * ff (xs K dl N) Y 0 s y) x -
      Wp ε a (fun y ↦ V (y, s) 1 * xs K dl N (Y s y)) x = 0 ∧
    Tp ε a 0 (fun y ↦ V (y, s) 1 * ff (xs K dl N) Y 1 s y) x -
      Tp ε a 1 (fun y ↦ V (y, s) 1 * ff (xs K dl N) Y 0 s y) x +
      Wp ε a (fun y ↦ V (y, s) 0 * xs K dl N (Y s y)) x = 0 ∧
    Tp ε a 0 (fun y ↦ V (y, s) 2 * ff (xs K dl N) Y 1 s y) x =
      Tp ε a 1 (fun y ↦ V (y, s) 2 * ff (xs K dl N) Y 0 s y) x := by
  have hz : ∀ g : ℝ³ → ℝ, (∀ y, g y = 0) → Wp ε a g x = 0 := fun g hg ↦ by
    simp [Wp, hg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := F.ax hK hε s x a (fun _ ↦ 1) contDiff_const
    simp only [one_mul] at h
    rw [hz _ (fun y ↦ by simp)] at h
    linarith
  · have h := F.ax hK hε s x a (fun y ↦ V (y, s) 0) (F.uC s 0)
    simp only [F.uJ, F.VJ] at h
    have h2 : Wp ε a (fun y ↦ Jr (V (y, s)) 0 * xs K dl N (Y s y)) x =
        -Wp ε a (fun y ↦ V (y, s) 1 * xs K dl N (Y s y)) x := by
      rw [Wp, Wp, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [Jr]
    rw [h2] at h
    linarith
  · have h := F.ax hK hε s x a (fun y ↦ V (y, s) 1) (F.uC s 1)
    simp only [F.uJ, F.VJ] at h
    simpa [Jr] using h
  · have h := F.ax hK hε s x a (fun y ↦ V (y, s) 2) (F.uC s 2)
    simp only [F.uJ, F.VJ] at h
    rw [hz _ (fun y ↦ by simp [Jr])] at h
    linarith

/-- the Lamb vector of the ring system, per unit density -/
private def lb (V : ℝ³ × ℝ → ℝ³) (j : Fin 3) (z : ℝ³ × ℝ) : ℝ :=
  ![-(V z 2 * z.1 0), -(V z 2 * z.1 1), V z 0 * z.1 0 + V z 1 * z.1 1] j

/-- the Lamb vector -/
private def FF (q : ℝ³ → ℝ) (Y : ℝ → ℝ³ → ℝ³) (V : ℝ³ × ℝ → ℝ³) (j : Fin 3) (s : ℝ) (y : ℝ³) : ℝ :=
  ![-(V (y, s) 2 * ff q Y 0 s y), -(V (y, s) 2 * ff q Y 1 s y),
    V (y, s) 0 * ff q Y 0 s y + V (y, s) 1 * ff q Y 1 s y] j

private theorem FF_lb (q : ℝ³ → ℝ) (j : Fin 3) (s : ℝ) (y : ℝ³) :
    FF q Y V j s y = lb V j (y, s) * q (Y s y) := by
  fin_cases j <;> simp [FF, lb, ff] <;> ring

private theorem Tp_neg (ε : ℝ) (i j : Fin 3) (g : ℝ³ → ℝ) (x : ℝ³) :
    Tp ε i j (fun y ↦ -g y) x = -Tp ε i j g x := by
  rw [Tp, Tp, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

private theorem Tp_add {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) {f g : ℝ³ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (x : ℝ³) :
    Tp ε i j (fun y ↦ f y + g y) x = Tp ε i j f x + Tp ε i j g x := by
  rw [Tp, Tp, Tp, ← integral_add (Tp_int hε i j hf x) (Tp_int hε i j hg x)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

private theorem Tp_symm (ε : ℝ) (i j : Fin 3) (g : ℝ³ → ℝ) (x : ℝ³) : Tp ε i j g x = Tp ε j i g x :=
    by
  simp only [Tp, HK_symm ε i j]

private theorem Pp_eq {ε : ℝ} (hε : 0 < ε) {g : ℝ³ → ℝ} (hg : Integrable g) (x : ℝ³) :
    Pp ε g x = -(Tp ε 0 0 g x + Tp ε 1 1 g x + Tp ε 2 2 g x) := by
  rw [Tp, Tp, Tp, (int_add3 (Tp_int hε 0 0 hg x) (Tp_int hε 1 1 hg x) (Tp_int hε 2 2 hg x)).2, Pp,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  have := HK_trace hε (x - y)
  linear_combination (g y) * this

/-- the momentum equation of the regularised system -/
private theorem FL.mom (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x : ℝ³) (i : Fin 3) :
    fderiv ℝ V (x, s) (0, 1) i = Pp ε (FF (xs K dl N) Y V i s) x +
      ∑ j, Tp ε j i (FF (xs K dl N) Y V j s) x := by
  have hc : ∀ j k, Integrable fun y ↦ V (y, s) j * ff (xs K dl N) Y k s y := fun j k ↦
    ((F.CCf (xs_CC dl hK N) k s).mul (F.Vc s j)).int
  have t0 : ∀ a b, Tp ε a b (FF (xs K dl N) Y V 0 s) x =
      -Tp ε a b (fun y ↦ V (y, s) 2 * ff (xs K dl N) Y 0 s y) x := fun a b ↦ Tp_neg ε a b _ x
  have t1 : ∀ a b, Tp ε a b (FF (xs K dl N) Y V 1 s) x =
      -Tp ε a b (fun y ↦ V (y, s) 2 * ff (xs K dl N) Y 1 s y) x := fun a b ↦ Tp_neg ε a b _ x
  have t2 : ∀ a b, Tp ε a b (FF (xs K dl N) Y V 2 s) x =
      Tp ε a b (fun y ↦ V (y, s) 0 * ff (xs K dl N) Y 0 s y) x +
      Tp ε a b (fun y ↦ V (y, s) 1 * ff (xs K dl N) Y 1 s y) x := fun a b ↦
    Tp_add hε a b (hc 0 0) (hc 1 1) x
  have i0 : Integrable (FF (xs K dl N) Y V 0 s) := (hc 2 0).neg
  have i1 : Integrable (FF (xs K dl N) Y V 1 s) := (hc 2 1).neg
  have i2 : Integrable (FF (xs K dl N) Y V 2 s) := (hc 0 0).add (hc 1 1)
  obtain ⟨d0, d1, d2⟩ := F.DT hK hM hε hg x
  obtain ⟨-, a0, a1, a2⟩ := F.ax0 hK hε s x 0
  obtain ⟨-, b0, b1, b2⟩ := F.ax0 hK hε s x 1
  obtain ⟨-, c0, c1, c2⟩ := F.ax0 hK hε s x 2
  simp only [Fin.sum_univ_three] at d0 d1 d2 ⊢
  fin_cases i
  · change fderiv ℝ V (x, s) (0, 1) 0 = Pp ε (FF (xs K dl N) Y V 0 s) x + _
    simp only [d0, Pp_eq hε i0, t0, t1, t2, Fin.zero_eta]
    linarith
  · change fderiv ℝ V (x, s) (0, 1) 1 = Pp ε (FF (xs K dl N) Y V 1 s) x + _
    simp only [d1, Pp_eq hε i1, t0, t1, t2, Fin.mk_one, Tp_symm ε 0 1, Tp_symm ε 1 2,
      Tp_symm ε 0 2] at *
    linarith
  · change fderiv ℝ V (x, s) (0, 1) 2 = Pp ε (FF (xs K dl N) Y V 2 s) x + _
    simp only [d2, Pp_eq hε i2, t0, t1, t2, Fin.reduceFinMk, Tp_symm ε 0 1, Tp_symm ε 1 2,
      Tp_symm ε 0 2] at *
    linarith

/-- the curl and the divergence of the velocity -/
private theorem FL.curl (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x : ℝ³) (D : Fin 3 → Fin 3 → ℝ)
    (hD : ∀ i j, D i j = fderiv ℝ V (x, s) (EuclideanSpace.single j 1, 0) i) :
    D 2 1 - D 1 2 = -Pp ε (ff (xs K dl N) Y 1 s) x ∧ D 0 2 - D 2 0 = Pp ε (ff (xs K dl N) Y 0 s) x ∧
      D 1 0 - D 0 1 = 0 ∧ D 0 0 + D 1 1 + D 2 2 = 0 := by
  have i0 := fun k ↦ (F.CCf (xs_CC dl hK N) k s).int
  have h := fun j ↦ F.DV hK hM hε hg x (EuclideanSpace.single j 1)
  obtain ⟨a, -⟩ := F.ax0 hK hε s x 0
  obtain ⟨b, -⟩ := F.ax0 hK hε s x 1
  obtain ⟨c, -⟩ := F.ax0 hK hε s x 2
  simp only [hD, (h _).1, (h _).2.1, (h _).2.2, Pp_eq hε (i0 _), Fin.sum_univ_three]
  simp only [Tp_symm ε 0 1, Tp_symm ε 1 2, Tp_symm ε 0 2] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
end

/-- the strain kernel at the origin -/
private noncomputable def hs (ε : ℝ) (y : ℝ³) : ℝ := y 2 * rr y / nn ε y ^ 5

private theorem hs_cont {ε : ℝ} (hε : 0 < ε) : Continuous (hs ε) :=
  ((coord_cont 2).mul rr_contDiff.continuous).div ((nn_continuous ε).pow 5) fun y ↦
    (pow_pos (nn_pos hε y) 5).ne'

private theorem hs_bdd {ε : ℝ} (hε : 0 < ε) (y : ℝ³) : |hs ε y| ≤ 1 / ε ^ 2 := by
  have h1 := nn_pos hε y
  have h2 := (coord_le y 2).trans (norm_le_nn ε y)
  have h3 : rr y ≤ nn ε y ^ 2 := by
    rw [nn_sq, norm_sq_rr]; nlinarith [sq_nonneg (y 2), sq_nonneg ε]
  have h4 := rr_nonneg y
  rw [hs, abs_div, abs_mul, abs_of_nonneg h4, abs_of_pos (pow_pos h1 5)]
  calc |y 2| * rr y / nn ε y ^ 5 ≤ nn ε y * nn ε y ^ 2 / nn ε y ^ 5 := by gcongr
    _ = 1 / nn ε y ^ 2 := by field_simp
    _ ≤ 1 / ε ^ 2 := by gcongr; exact eps_le_nn ε y

/-- the strain exerted by one ring at the origin -/
private noncomputable def am (ε : ℝ) (q : ℝ³ → ℝ) (X : ℝ → ℝ³ → ℝ³) (s : ℝ) : ℝ :=
  3 / 2 * ∫ b, q b * hs ε (X s b)

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.am_cont (F : FL K dl M ε N X Y V) (hε : 0 < ε) {q : ℝ³ → ℝ} (hq : CC q) :
    Continuous (am ε q X) := by
  refine continuous_const.mul (continuous_of_dominated (bound := fun b ↦ |q b| * (1 / ε ^ 2))
    (fun s ↦ (hq.1.mul ((hs_cont hε).comp (F.Xc s))).aestronglyMeasurable)
    (fun s ↦ Eventually.of_forall fun b ↦ ?_) (hq.int.abs.mul_const _)
    (Eventually.of_forall fun b ↦ ?_))
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hs_bdd hε _) (abs_nonneg _)
  · exact continuous_const.mul ((hs_cont hε).comp
      (continuous_iff_continuousAt.2 fun s ↦ (F.Xd s b).continuousAt))

private theorem FL.sym (F : FL K dl M ε N X Y V) (m : ℕ) (s : ℝ) (a b t c : ℝ) (h) (H : ℝ³ → ℝ) :
    ∫ y, xi K dl m (Y s y) * H y = c * ∫ y, xi K dl m (Y s y) * H (Ug a b t c h y) := by
  have h1 := (LinearIsometryEquiv.measurePreserving (Ug a b t c h)).integral_comp
    (Ug a b t c h).toHomeomorph.measurableEmbedding (fun y ↦ xi K dl m (Y s y) * H y)
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [F.Yeqv, xi_Ug]; ring

/-- entries of the velocity gradient induced by a density -/
private noncomputable def DR (ε : ℝ) (q : ℝ³ → ℝ) (Y : ℝ → ℝ³ → ℝ³) (s : ℝ) (x : ℝ³) (i j : Fin 3)
    : ℝ :=
  ![-Tp ε 2 j (ff q Y 0 s) x, -Tp ε 2 j (ff q Y 1 s) x,
    Tp ε 0 j (ff q Y 0 s) x + Tp ε 1 j (ff q Y 1 s) x] i

/-- the axisymmetric strain matrix -/
private def Ds (i j : Fin 3) : ℝ := if i = j then ![-1, -1, 2] i else 0

set_option linter.flexible false in
private theorem FL.DR0 (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (m : ℕ) (s : ℝ)
    (i j : Fin 3) :
    DR ε (xi K dl m) Y s 0 i j = am ε (xi K dl m) X s * Ds i j := by
  have e0 : ∀ i j k, Tp ε i j (ff (xi K dl m) Y k s) 0 =
      ∫ y, xi K dl m (Y s y) * (HK ε i j y * y k) := by
    intro i j k
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have : HK ε i j (0 - y) = HK ε i j y := by
      simp only [HK, nn, zero_sub, norm_neg, PiLp.neg_apply, neg_mul_neg]
    simp only [this, ff]; ring
  have hz : ∀ i j k : Fin 3, k ≠ 2 → (i = 2 ↔ j = 2) → Tp ε i j (ff (xi K dl m) Y k s) 0 = 0 := by
    intro i j k hk hij
    rw [e0]
    have h1 := F.sym m s 1 0 1 (-1) ⟨by norm_num, by norm_num, by norm_num⟩
      fun y ↦ HK ε i j y * y k
    have h2 : ∀ y, HK ε i j (Ug 1 0 1 (-1) ⟨by norm_num, by norm_num, by norm_num⟩ y) *
        (Ug 1 0 1 (-1) ⟨by norm_num, by norm_num, by norm_num⟩ y) k = HK ε i j y * y k := by
      intro y
      simp only [HK, nn_iso]
      simp only [Ug_apply]
      revert hk hij
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
    simp only [h2] at h1
    linarith
  have ho : ∀ j k : Fin 3, j ≠ 2 → k ≠ 2 → j ≠ k → Tp ε 2 j (ff (xi K dl m) Y k s) 0 = 0 := by
    intro j k hj hk hjk
    rw [e0]
    have h1 := F.sym m s (-1) 0 (-1) 1 ⟨by norm_num, by norm_num, by norm_num⟩
      fun y ↦ HK ε 2 j y * y k
    have h2 : ∀ y, HK ε 2 j (Ug (-1) 0 (-1) 1 ⟨by norm_num, by norm_num, by norm_num⟩ y) *
        (Ug (-1) 0 (-1) 1 ⟨by norm_num, by norm_num, by norm_num⟩ y) k = -(HK ε 2 j y * y k) := by
      intro y
      simp only [HK, nn_iso]
      simp only [Ug_apply]
      revert hj hk hjk
      fin_cases j <;> fin_cases k <;> simp
      ring
    simp only [h2, mul_neg, integral_neg] at h1
    linarith
  have hsw : Tp ε 2 0 (ff (xi K dl m) Y 0 s) 0 = Tp ε 2 1 (ff (xi K dl m) Y 1 s) 0 := by
    rw [e0, e0]
    have h1 := F.sym m s 0 1 (-1) 1 ⟨by norm_num, by norm_num, by norm_num⟩
      fun y ↦ HK ε 2 0 y * y 0
    have h2 : ∀ y, HK ε 2 0 (Ug 0 1 (-1) 1 ⟨by norm_num, by norm_num, by norm_num⟩ y) *
        (Ug 0 1 (-1) 1 ⟨by norm_num, by norm_num, by norm_num⟩ y) 0 = HK ε 2 1 y * y 1 := by
      intro y
      simp only [HK, nn_iso]
      simp only [Ug_apply]
      simp
    simp only [h2, one_mul] at h1
    exact h1
  have hsum : Tp ε 2 0 (ff (xi K dl m) Y 0 s) 0 + Tp ε 2 1 (ff (xi K dl m) Y 1 s) 0 =
      2 * am ε (xi K dl m) X s := by
    have hq := xi_CC dl hK m
    have h1 := (Tp_int hε 2 0 (F.CCf hq 0 s).int 0)
    have h2 := (Tp_int hε 2 1 (F.CCf hq 1 s).int 0)
    rw [Tp, Tp, ← integral_add h1 h2, am, F.push s, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [HK, ff, hs, rr, nn, zero_sub, norm_neg, PiLp.neg_apply]
    simp; ring
  have e1 : Tp ε 2 0 (ff (xi K dl m) Y 0 s) 0 = am ε (xi K dl m) X s := by linarith
  have e2 : Tp ε 2 1 (ff (xi K dl m) Y 1 s) 0 = am ε (xi K dl m) X s := by linarith
  unfold DR Ds
  fin_cases i <;> fin_cases j <;> simp
  · exact e1
  · exact ho 1 0 (by decide) (by decide) (by decide)
  · exact hz 2 2 0 (by decide) (by decide)
  · exact ho 0 1 (by decide) (by decide) (by decide)
  · exact e2
  · exact hz 2 2 1 (by decide) (by decide)
  · rw [hz 0 0 0 (by decide) (by decide), hz 1 0 1 (by decide) (by decide), add_zero]
  · rw [hz 0 1 0 (by decide) (by decide), hz 1 1 1 (by decide) (by decide), add_zero]
  · rw [Tp_symm, e1, Tp_symm, e2]; ring

/-- the flow does not cross the equatorial plane -/
private theorem FL.sgn (F : FL K dl M ε N X Y V) (s : ℝ) (b : ℝ³) :
    (b 2 = 0 → X s b 2 = 0) ∧ 0 ≤ b 2 * X s b 2 := by
  have hg : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ∧ (1 : ℝ) ^ 2 = 1 ∧ (-1 : ℝ) ^ 2 = 1 :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have h1 : ∀ y : ℝ³, y 2 = 0 → Ug 1 0 1 (-1) hg y = y := by
    intro y hy
    rw [Ug_apply]; ext i; fin_cases i <;> simp [hy]
  have h2 : ∀ r (b : ℝ³), b 2 = 0 → X r b 2 = 0 := by
    intro r b hb
    have h3 := congrArg (fun y : ℝ³ ↦ y 2) (F.eqv 1 0 1 (-1) hg r b)
    simp only [h1 b hb, Ug_two] at h3
    linarith
  have h3 : ∀ r (b : ℝ³), X r b 2 = 0 → b 2 = 0 := by
    intro r b hb
    have h4 := F.eqv 1 0 1 (-1) hg r b
    rw [h1 _ hb] at h4
    have h5 := congrArg (Y r) h4
    rw [F.YX, F.YX] at h5
    have h6 := congrArg (fun y : ℝ³ ↦ y 2) h5
    simp only [Ug_two] at h6
    linarith
  refine ⟨h2 s b, ?_⟩
  by_contra h
  rw [not_le] at h
  have hc : Continuous fun r ↦ b 2 * X r b 2 := continuous_const.mul ((coord_cont 2).comp
    (continuous_iff_continuousAt.2 fun s ↦ (F.Xd s b).continuousAt))
  have h0 : 0 ≤ b 2 * X 0 b 2 := by rw [F.X0]; exact mul_self_nonneg _
  obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ 0)
    hc.continuousOn ⟨h.le, h0⟩
  rcases mul_eq_zero.1 hr with h4 | h4
  · rw [h4, zero_mul] at h; exact lt_irrefl _ h
  · rw [h3 r b h4, zero_mul] at h; exact lt_irrefl _ h

/-- quantitative control of the `m`-th ring at time `s`, with stretching exponent `l` -/
private structure Bt (K : ℝ) (X : ℝ → ℝ³ → ℝ³) (δ l : ℝ) (m : ℕ) (s : ℝ) (b : ℝ³) : Prop where
  r1 : rr b * Real.exp (-2 * l - δ) ≤ rr (X s b)
  r2 : rr (X s b) ≤ rr b * Real.exp (-2 * l + δ)
  z1 : b 2 ^ 2 * Real.exp (4 * l - δ) ≤ X s b 2 ^ 2
  z2 : X s b 2 ^ 2 ≤ b 2 ^ 2 * Real.exp (4 * l + δ)
  d : ∀ h, ‖h‖ ^ 2 * Real.exp (-2 * l - δ) ≤ ‖fderiv ℝ (X s) b h‖ ^ 2

private theorem Rg_bounds {K : ℝ} {m : ℕ} {b : ℝ³} (h : Rg K ((2 : ℝ) ^ m • b)) :
    1 / 4 * ((2 : ℝ) ^ m)⁻¹ ^ 2 ≤ rr b ∧ rr b ≤ 4 * ((2 : ℝ) ^ m)⁻¹ ^ 2 ∧
      |b 2| ≤ 2 * K * ((2 : ℝ) ^ m)⁻¹ := by
  obtain ⟨a1, a2, a3⟩ := h
  have e1 : rr ((2 : ℝ) ^ m • b) = (2 ^ m) ^ 2 * rr b := by
    simp only [rr, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : ((2 : ℝ) ^ m • b) 2 = 2 ^ m * b 2 := by simp
  have h0 : (0 : ℝ) < 2 ^ m := by positivity
  rw [e1] at a1 a2
  rw [e2, abs_mul, abs_of_pos h0] at a3
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  · rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ h0]; linarith

private theorem FL.am_bounds (F : FL K dl M ε N X Y V) (hK : 1 ≤ K) (hdl : 0 ≤ dl) (hε : 0 < ε)
    (m : ℕ)
    (s l δ : ℝ) (hδ : 0 ≤ δ) (hB : ∀ b, Rg K ((2 : ℝ) ^ m • b) → Bt K X δ l m s b) :
    0 ≤ am ε (xi K dl m) X s ∧
    am ε (xi K dl m) X s ≤ 3 / 2 * Real.exp (4 * δ) * ∫ b, SI K dl m l b ∧
    (ε ^ 2 ≤ δ * (1 / 4 * ((2 : ℝ) ^ m)⁻¹ ^ 2 * Real.exp (-2 * l)) →
      3 / 2 * Real.exp (-7 * δ) * ∫ b, SI K dl m l b ≤ am ε (xi K dl m) X s) := by
  have hK0 : 0 < K := by linarith
  have hi : Integrable fun b ↦ xi K dl m b * hs ε (X s b) :=
    (xi_integrable dl hK0 m).mul_bdd (c := 1 / ε ^ 2)
        ((hs_cont hε).comp (F.Xc s)).aestronglyMeasurable
      (Eventually.of_forall fun b ↦ hs_bdd hε _)
  have hn : ∀ b, 0 ≤ xi K dl m b * X s b 2 := by
    intro b
    obtain ⟨h1, h2⟩ := F.sgn s b
    have h3 := xi_sign (K := K) hdl m b
    by_cases hb : b 2 = 0
    · rw [h1 hb, mul_zero]
    · have h4 : 0 ≤ (xi K dl m b * X s b 2) * b 2 ^ 2 := by nlinarith [mul_nonneg h3 h2]
      exact nonneg_of_mul_nonneg_left h4 (by positivity)
  have he : ∀ b, xi K dl m b * hs ε (X s b) =
      |xi K dl m b| * |X s b 2| * rr (X s b) / (nn ε (X s b) ^ 2) ^ (5 / 2 : ℝ) := by
    intro b
    rw [pow52 (nn_pos hε _).le, ← abs_mul, abs_of_nonneg (hn b), hs]; ring
  have hSI : ∀ b, SI K dl m l b = |xi K dl m b| * |b 2| * rr b /
    (rr b * Real.exp (-2 * l) + b 2 ^ 2 * Real.exp (4 * l)) ^ (5 / 2 : ℝ) := fun b ↦ rfl
  have hnn : ∀ b, nn ε (X s b) ^ 2 = rr (X s b) + X s b 2 ^ 2 + ε ^ 2 := fun b ↦ by
    rw [nn_sq, norm_sq_rr]
  have hSn : ∀ b, 0 ≤ SI K dl m l b := fun b ↦ by
    have := rr_nonneg b
    rw [hSI]; positivity
  have key : ∀ b, xi K dl m b ≠ 0 → |X s b 2| ≤ |b 2| * Real.exp (2 * l + δ / 2) ∧
      |b 2| * Real.exp (2 * l - δ / 2) ≤ |X s b 2| := by
    intro b hb
    have h := hB b (xi_ring hK0 hb)
    constructor
    · refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul]
      refine h.z2.trans (le_of_eq ?_)
      push_cast; ring_nf
    · refine (sq_le_sq₀ (by positivity) (abs_nonneg _)).1 ?_
      rw [mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul]
      refine le_trans (le_of_eq ?_) h.z1
      push_cast; ring_nf
  refine ⟨?_, ?_, fun hεs ↦ ?_⟩
  · refine mul_nonneg (by norm_num) (integral_nonneg fun b ↦ ?_)
    rw [he]
    have := rr_nonneg (X s b)
    have := (nn_pos hε (X s b)).le
    positivity
  · rw [am, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← integral_const_mul]
    refine integral_mono hi ((SI_int hK m l).const_mul _) fun b ↦ ?_
    simp only
    by_cases hb : xi K dl m b = 0
    · rw [hb, zero_mul]; exact mul_nonneg (Real.exp_pos _).le (hSn b)
    have h := hB b (xi_ring hK0 hb)
    have hk := (key b hb).1
    have r0 := rr_nonneg b
    have r1 : 0 < rr b := lt_of_lt_of_le (by positivity) (Rg_bounds (xi_ring hK0 hb)).1
    rw [he, hSI]
    set D := rr b * Real.exp (-2 * l) + b 2 ^ 2 * Real.exp (4 * l) with hD
    have hD0 : 0 < D := by positivity
    have h1 : Real.exp (-δ) * D ≤ nn ε (X s b) ^ 2 := by
      rw [hnn, hD, mul_add]
      have e1 : Real.exp (-δ) * (rr b * Real.exp (-2 * l)) = rr b * Real.exp (-2 * l - δ) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
      have e2 : Real.exp (-δ) * (b 2 ^ 2 * Real.exp (4 * l)) = b 2 ^ 2 * Real.exp (4 * l - δ) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
      have := h.r1
      have := h.z1
      nlinarith [sq_nonneg ε]
    have h2 : Real.exp (-(5 / 2) * δ) * D ^ (5 / 2 : ℝ) ≤ (nn ε (X s b) ^ 2) ^ (5 / 2 : ℝ) := by
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
      rw [Real.mul_rpow (Real.exp_pos _).le hD0.le, ← Real.exp_mul]; ring_nf
    have h3 : |X s b 2| * rr (X s b) ≤ |b 2| * rr b * Real.exp (3 / 2 * δ) := by
      calc |X s b 2| * rr (X s b) ≤ (|b 2| * Real.exp (2 * l + δ / 2)) *
            (rr b * Real.exp (-2 * l + δ)) := mul_le_mul hk h.r2 (rr_nonneg _) (by positivity)
        _ = |b 2| * rr b * (Real.exp (2 * l + δ / 2) * Real.exp (-2 * l + δ)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    calc |xi K dl m b| * |X s b 2| * rr (X s b) / (nn ε (X s b) ^ 2) ^ (5 / 2 : ℝ)
        ≤ |xi K dl m b| * (|b 2| * rr b * Real.exp (3 / 2 * δ)) /
          (Real.exp (-(5 / 2) * δ) * D ^ (5 / 2 : ℝ)) := by
          rw [mul_assoc]
          gcongr
      _ = _ := by
          have e3 : Real.exp (4 * δ) = Real.exp (3 / 2 * δ) * (Real.exp (-(5 / 2) * δ))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
          have := (Real.rpow_pos_of_pos hD0 (5 / 2 : ℝ)).ne'
          rw [e3]; field_simp
  · rw [am, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← integral_const_mul]
    refine integral_mono ((SI_int hK m l).const_mul _) hi fun b ↦ ?_
    simp only
    by_cases hb : xi K dl m b = 0
    · rw [hb, zero_mul, hSI, hb]; simp
    have hR := Rg_bounds (xi_ring hK0 hb)
    have h := hB b (xi_ring hK0 hb)
    have hk := (key b hb).2
    have r1 : 0 < rr b := lt_of_lt_of_le (by positivity) hR.1
    rw [he, hSI]
    set D := rr b * Real.exp (-2 * l) + b 2 ^ 2 * Real.exp (4 * l) with hD
    have hD0 : 0 < D := by positivity
    have h1 : nn ε (X s b) ^ 2 ≤ Real.exp (2 * δ) * D := by
      have e1 : Real.exp δ * (rr b * Real.exp (-2 * l)) = rr b * Real.exp (-2 * l + δ) := by
        rw [Real.exp_add]; ring
      have e2 : Real.exp δ * (b 2 ^ 2 * Real.exp (4 * l)) = b 2 ^ 2 * Real.exp (4 * l + δ) := by
        rw [Real.exp_add]; ring
      have e3 : ε ^ 2 ≤ δ * D := by
        refine hεs.trans (mul_le_mul_of_nonneg_left ?_ hδ)
        have := mul_le_mul_of_nonneg_right hR.1 (Real.exp_pos (-2 * l)).le
        have : 0 ≤ b 2 ^ 2 * Real.exp (4 * l) := by positivity
        linarith
      have e4 : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
        rw [two_mul, Real.exp_add]
        nlinarith [Real.add_one_le_exp δ, Real.one_le_exp hδ]
      have e5 := mul_le_mul_of_nonneg_right e4 hD0.le
      have := h.r2
      have := h.z2
      have e6 : Real.exp δ * D = Real.exp δ * (rr b * Real.exp (-2 * l)) +
        Real.exp δ * (b 2 ^ 2 * Real.exp (4 * l)) := by rw [hD, mul_add]
      rw [hnn]
      nlinarith
    have h2 : (nn ε (X s b) ^ 2) ^ (5 / 2 : ℝ) ≤ Real.exp (5 * δ) * D ^ (5 / 2 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (Real.exp_pos _).le hD0.le, ← Real.exp_mul]; ring_nf
    have h3 : |b 2| * rr b * Real.exp (-(3 / 2) * δ) ≤ |X s b 2| * rr (X s b) := by
      calc |b 2| * rr b * Real.exp (-(3 / 2) * δ)
          = |b 2| * rr b * (Real.exp (2 * l - δ / 2) * Real.exp (-2 * l - δ)) := by
            rw [← Real.exp_add]; ring_nf
        _ = (|b 2| * Real.exp (2 * l - δ / 2)) * (rr b * Real.exp (-2 * l - δ)) := by ring
        _ ≤ _ := mul_le_mul hk h.r1 (by positivity) (abs_nonneg _)
    have hn0 : 0 < nn ε (X s b) := nn_pos hε _
    have hp := Real.rpow_pos_of_pos hD0 (5 / 2 : ℝ)
    calc Real.exp (-7 * δ) * (|xi K dl m b| * |b 2| * rr b / D ^ (5 / 2 : ℝ))
        ≤ Real.exp (-(13 / 2) * δ) * (|xi K dl m b| * |b 2| * rr b / D ^ (5 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
      _ = |xi K dl m b| * (|b 2| * rr b * Real.exp (-(3 / 2) * δ)) /
          (Real.exp (5 * δ) * D ^ (5 / 2 : ℝ)) := by
          have e3 : Real.exp (-(13 / 2) * δ) = Real.exp (-(3 / 2) * δ) * (Real.exp (5 * δ))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
          rw [e3]; field_simp
      _ ≤ |xi K dl m b| * |X s b 2| * rr (X s b) / (nn ε (X s b) ^ 2) ^ (5 / 2 : ℝ) := by
          rw [mul_assoc |xi K dl m b| |X s b 2|]
          have := rr_nonneg (X s b)
          gcongr
end

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

/-- the velocity gradient -/
private noncomputable def DD (V : ℝ³ × ℝ → ℝ³) (s : ℝ) (x : ℝ³) (i j : Fin 3) : ℝ :=
  fderiv ℝ V (x, s) (EuclideanSpace.single j 1, 0) i

private theorem DD_apply (s : ℝ) (x h : ℝ³) (i : Fin 3) :
    fderiv ℝ V (x, s) (h, 0) i = ∑ j, DD V s x i j * h j := by
  have h1 : h = ∑ j, h j • (EuclideanSpace.single j (1 : ℝ) : ℝ³) := by
    ext a; fin_cases a <;> simp [Fin.sum_univ_three]
  have h2 : (h, (0 : ℝ)) = ∑ j, h j • ((EuclideanSpace.single j (1 : ℝ) : ℝ³), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; exact h1
    · rw [Prod.snd_sum]; simp
  rw [h2, map_sum]
  simp only [Fin.sum_univ_three, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, DD]
  ring

/-- the segment from the equatorial plane to a point -/
private noncomputable def vs (x : ℝ³) (t : ℝ) : ℝ³ := !₂[x 0, x 1, t]

private theorem FL.V2_zero (F : FL K dl M ε N X Y V) (s : ℝ) (x : ℝ³) (h : x 2 = 0) : V (x,
    s) 2 = 0 := by
  have hg : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ∧ (1 : ℝ) ^ 2 = 1 ∧ (-1 : ℝ) ^ 2 = 1 :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have h1 : Ug 1 0 1 (-1) hg x = x := by
    rw [Ug_apply]; ext i; fin_cases i <;> simp [h]
  have h3 := congrArg (fun y : ℝ³ ↦ y 2) (F.Veqv 1 0 1 (-1) hg s x)
  simp only [h1, Ug_two] at h3
  linarith

private theorem FL.V2_est (F : FL K dl M ε N X Y V) (s : ℝ) (x : ℝ³) (c e : ℝ)
    (h : ∀ t ∈ uIcc 0 (x 2), |DD V s (vs x t) 2 2 - c| ≤ e) : |V (x,
        s) 2 - c * x 2| ≤ e * |x 2| := by
  have hv : ∀ t, HasDerivAt (vs x) (EuclideanSpace.single 2 1) t := by
    intro t
    have h1 := (((hasDerivAt_id t).smul_const (EuclideanSpace.single 2 (1 : ℝ) : ℝ³))).const_add
      (!₂[x 0, x 1, 0] : ℝ³)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by simp)
    ext i; fin_cases i <;> simp [vs]
  have hd : ∀ t, HasDerivAt (fun t ↦ V (vs x t, s) 2 - c * t) (DD V s (vs x t) 2 2 - c) t := by
    intro t
    have h1 := (hv t).prodMk (hasDerivAt_const t s)
    have h2 := (F.Vcd.differentiable one_ne_zero (vs x t, s)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h2
    exact h3.sub (by simpa using (hasDerivAt_id t).const_mul c)
  have h4 := (convex_uIcc 0 (x 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) h left_mem_uIcc right_mem_uIcc
  have h5 : vs x (x 2) = x := by ext i; fin_cases i <;> simp [vs]
  have h6 : V (vs x 0, s) 2 = 0 := F.V2_zero s _ (by simp [vs])
  simpa [h5, h6] using h4

set_option linter.flexible false in
private theorem FL.Vh_est (F : FL K dl M ε N X Y V) (s : ℝ) (x : ℝ³) (S e : ℝ)
    (h : ∀ i j, |DD V s x i j - S * Ds i j| ≤ e) :
    |x 0 * V (x, s) 0 + x 1 * V (x, s) 1 + S * rr x| ≤ 2 * e * rr x := by
  have h1 := F.VJ s x
  have a0 := congrArg (fun y : ℝ³ ↦ y 0) h1
  have a1 := congrArg (fun y : ℝ³ ↦ y 1) h1
  simp only [DD_apply, Fin.sum_univ_three] at a0 a1
  simp [Jr] at a0 a1
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp [Ds] at h00 h01 h10 h11
  rw [abs_le] at h00 h01 h10 h11 ⊢
  obtain ⟨b1, b2⟩ := h00
  obtain ⟨b3, b4⟩ := h01
  obtain ⟨b5, b6⟩ := h10
  obtain ⟨b7, b8⟩ := h11
  have hrr : rr x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have key : x 0 * V (x, s) 0 + x 1 * V (x, s) 1 + S * rr x =
      (DD V s x 1 1 + S) * x 0 ^ 2 + (DD V s x 0 0 + S) * x 1 ^ 2 -
        (DD V s x 1 0 + DD V s x 0 1) * (x 0 * x 1) := by
    rw [hrr]; linear_combination (-x 0) * a1 + x 1 * a0
  rw [key, hrr]
  have p0 := sq_nonneg (x 0)
  have p1 := sq_nonneg (x 1)
  have p2 := sq_nonneg (x 0 - x 1)
  have p3 := sq_nonneg (x 0 + x 1)
  have q1 : 0 ≤ 2 * e - (DD V s x 1 0 + DD V s x 0 1) := by linarith
  have q2 : 0 ≤ 2 * e + (DD V s x 1 0 + DD V s x 0 1) := by linarith
  constructor
  · nlinarith [mul_nonneg q1 p3, mul_nonneg q2 p2, mul_nonneg q1 p2, mul_nonneg q2 p3,
      mul_nonneg (by linarith : 0 ≤ DD V s x 1 1 + S + e) p0,
      mul_nonneg (by linarith : 0 ≤ DD V s x 0 0 + S + e) p1]
  · nlinarith [mul_nonneg q1 p3, mul_nonneg q2 p2, mul_nonneg q1 p2, mul_nonneg q2 p3,
      mul_nonneg (by linarith : 0 ≤ e - (DD V s x 1 1 + S)) p0,
      mul_nonneg (by linarith : 0 ≤ e - (DD V s x 0 0 + S)) p1]

private theorem quad_low (D : Fin 3 → Fin 3 → ℝ) (S e : ℝ) (hS : 0 ≤ S)
    (h : ∀ i j, |D i j - S * Ds i j| ≤ e) (w : ℝ³) :
    -(S + 3 * e) * ‖w‖ ^ 2 ≤ ∑ i, w i * ∑ j, D i j * w j := by
  have hw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by rw [norm_sq_rr]; rfl
  have hp : ∀ i j, -(e * ((w i ^ 2 + w j ^ 2) / 2)) ≤ (D i j - S * Ds i j) * (w i * w j) := by
    intro i j
    have h1 : |(D i j - S * Ds i j) * (w i * w j)| ≤ e * ((w i ^ 2 + w j ^ 2) / 2) := by
      rw [abs_mul]
      refine mul_le_mul (h i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (h i j))
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w i - w j), sq_nonneg (w i + w j)]
    exact (abs_le.1 h1).1
  have h2 := sq_nonneg (w 2)
  have h3 := mul_nonneg hS h2
  simp only [Fin.sum_univ_three]
  have a := hp 0 0
  have b := hp 0 1
  have c := hp 0 2
  have d := hp 1 0
  have e' := hp 1 1
  have f := hp 1 2
  have g := hp 2 0
  have i := hp 2 1
  have j := hp 2 2
  simp [Ds] at a b c d e' f g i j
  rw [hw]
  nlinarith

/-- evolution of one trajectory under a controlled velocity gradient -/
private theorem FL.evo (F : FL K dl M ε N X Y V) (b : ℝ³) (a₀ a₁ : ℝ) (ha : a₀ ≤ a₁)
    (S e l P : ℝ → ℝ)
    (hS : ∀ r ∈ Icc a₀ a₁, 0 ≤ S r) (hl : ∀ r ∈ Icc a₀ a₁, HasDerivAt l (S r) r)
    (hP : ∀ r ∈ Icc a₀ a₁, HasDerivAt P (e r) r)
    (hD : ∀ r ∈ Icc a₀ a₁, ∀ t, |t| ≤ |X r b 2| → ∀ i j,
      |DD V r (vs (X r b) t) i j - S r * Ds i j| ≤ e r) :
    rr (X a₁ b) ≤ rr (X a₀ b) * Real.exp (-2 * (l a₁ - l a₀) + 4 * (P a₁ - P a₀)) ∧
    rr (X a₀ b) * Real.exp (-2 * (l a₁ - l a₀) - 4 * (P a₁ - P a₀)) ≤ rr (X a₁ b) ∧
    X a₁ b 2 ^ 2 ≤ X a₀ b 2 ^ 2 * Real.exp (4 * (l a₁ - l a₀) + 2 * (P a₁ - P a₀)) ∧
    X a₀ b 2 ^ 2 * Real.exp (4 * (l a₁ - l a₀) - 2 * (P a₁ - P a₀)) ≤ X a₁ b 2 ^ 2 ∧
    ∀ h, ‖fderiv ℝ (X a₀) b h‖ ^ 2 * Real.exp (-2 * (l a₁ - l a₀) - 6 * (P a₁ - P a₀)) ≤
      ‖fderiv ℝ (X a₁) b h‖ ^ 2 := by
  have hc : ∀ i r, HasDerivAt (fun r ↦ X r b i) (V (X r b, r) i) r := fun i r ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (F.Xd r b)
  have hvs : ∀ r, vs (X r b) (X r b 2) = X r b := fun r ↦ by ext i; fin_cases i <;> simp [vs]
  have hD0 : ∀ r ∈ Icc a₀ a₁, ∀ i j, |DD V r (X r b) i j - S r * Ds i j| ≤ e r := fun r hr i j ↦ by
    have := hD r hr (X r b 2) le_rfl i j
    rwa [hvs] at this
  have q1 : ∀ r, HasDerivAt (fun r ↦ rr (X r b))
      (2 * (X r b 0 * V (X r b, r) 0 + X r b 1 * V (X r b, r) 1)) r := fun r ↦
    (((hc 0 r).pow 2).add ((hc 1 r).pow 2)).congr_deriv (by push_cast; ring)
  have q2 : ∀ r, HasDerivAt (fun r ↦ X r b 2 ^ 2) (2 * (X r b 2 * V (X r b, r) 2)) r := fun r ↦
    ((hc 2 r).pow 2).congr_deriv (by push_cast; ring)
  have e1 : ∀ r ∈ Icc a₀ a₁, _ := fun r hr ↦ abs_le.1 (F.Vh_est r (X r b) (S r) (e r) (hD0 r hr))
  have e2 : ∀ r ∈ Icc a₀ a₁, |2 * (X r b 2 * V (X r b, r) 2) - 4 * S r * X r b 2 ^ 2| ≤
      2 * e r * X r b 2 ^ 2 := by
    intro r hr
    have h1 := F.V2_est r (X r b) (2 * S r) (e r) (fun t ht ↦ by
      have h2 : |t| ≤ |X r b 2| := by simpa using abs_sub_left_of_mem_uIcc ht
      have := hD r hr t h2 2 2
      simpa [Ds, mul_comm] using this)
    have h3 : 2 * (X r b 2 * V (X r b, r) 2) - 4 * S r * X r b 2 ^ 2 =
        2 * X r b 2 * (V (X r b, r) 2 - 2 * S r * X r b 2) := by ring
    rw [h3, abs_mul, abs_mul, abs_two]
    calc 2 * |X r b 2| * |V (X r b, r) 2 - 2 * S r * X r b 2| ≤
          2 * |X r b 2| * (e r * |X r b 2|) := by gcongr
      _ = 2 * e r * |X r b 2| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have hlP : ∀ c d : ℝ, ∀ r ∈ Icc a₀ a₁, HasDerivAt (fun r ↦ c * l r + d * P r)
      (c * S r + d * e r) r := fun c d r hr ↦ ((hl r hr).const_mul c).add ((hP r hr).const_mul d)
  refine ⟨?_, ?_, ?_, ?_, fun h ↦ ?_⟩
  · have := q_up ha (fun r _ ↦ q1 r) (hlP (-2) 4) (fun r hr ↦ by have := (e1 r hr).2; nlinarith)
    convert this using 3; ring
  · have := q_low ha (fun r _ ↦ q1 r) (hlP (-2) (-4)) (fun r hr ↦ by have := (e1 r hr).1; nlinarith)
    convert this using 3; ring
  · have := q_up ha (fun r _ ↦ q2 r) (hlP 4 2) (fun r hr ↦ by
      have := (abs_le.1 (e2 r hr)).2; nlinarith)
    convert this using 3; ring
  · have := q_low ha (fun r _ ↦ q2 r) (hlP 4 (-2)) (fun r hr ↦ by
      have := (abs_le.1 (e2 r hr)).1; nlinarith)
    convert this using 3; ring
  · have q3 : ∀ r, HasDerivAt (fun r ↦ ‖fderiv ℝ (X r) b h‖ ^ 2)
        (2 * ∑ i, fderiv ℝ (X r) b h i * fderiv ℝ V (X r b, r) (fderiv ℝ (X r) b h, 0) i) r := by
      intro r
      have h1 := fun i ↦
        (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (F.var b h r)
      have h2 := (((h1 0).pow 2).add ((h1 1).pow 2)).add ((h1 2).pow 2)
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · rw [norm_sq_rr]; rfl
      · simp only [Fin.sum_univ_three]; simp; ring
    have := q_low ha (fun r _ ↦ q3 r) (hlP (-2) (-6)) (fun r hr ↦ by
      have h1 := quad_low (DD V r (X r b)) (S r) (e r) (hS r hr) (hD0 r hr) (fderiv ℝ (X r) b h)
      simp only [← DD_apply] at h1
      linarith)
    convert this using 3; ring
end

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.fderiv_inv (F : FL K dl M ε N X Y V) (s : ℝ) (y k : ℝ³) :
    fderiv ℝ (X s) (Y s y) (fderiv ℝ (Y s) y k) = k := by
  have h1 := HasFDerivAt.comp (g := X s) (f := Y s) y ((F.Xdf s) (Y s y)).hasFDerivAt
    ((F.Ydf s) y).hasFDerivAt
  have h2 : X s ∘ Y s = id := funext fun y ↦ F.XY s y
  rw [h2] at h1
  exact congrArg (fun A : ℝ³ →L[ℝ] ℝ³ ↦ A k) (h1.unique (hasFDerivAt_id y))

/-- positions of the points of a controlled ring -/
private theorem Bt.pos {K δ l : ℝ} {m : ℕ} {s : ℝ} {b : ℝ³} (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 1000)
    (hl : 0 ≤ l) (hR : Rg K ((2 : ℝ) ^ m • b)) (h : Bt K X δ l m s b) :
    (((2 : ℝ) ^ m)⁻¹ * Real.exp (-l) / 4) ^ 2 ≤ rr (X s b) ∧
    rr (X s b) ≤ (3 * ((2 : ℝ) ^ m)⁻¹ * Real.exp (-l)) ^ 2 ∧
    ‖X s b‖ ≤ 6 * K * ((2 : ℝ) ^ m)⁻¹ * Real.exp (2 * l) := by
  obtain ⟨a1, a2, a3⟩ := Rg_bounds hR
  set ρ := ((2 : ℝ) ^ m)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have e1 : Real.exp (-2 * l) = Real.exp (-l) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have e2 : Real.exp (4 * l) = Real.exp (2 * l) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have e3 : Real.exp δ ≤ 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hδ (by linarith : δ < 1)
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have e4 : 1 / 4 ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
  have r0 := rr_nonneg b
  have r1 : (ρ * Real.exp (-l) / 4) ^ 2 ≤ rr (X s b) := by
    refine le_trans ?_ h.r1
    rw [sub_eq_add_neg, Real.exp_add, e1]
    calc (ρ * Real.exp (-l) / 4) ^ 2 ≤ (1 / 4 * ρ ^ 2) * (Real.exp (-l) ^ 2 * (1 / 4)) := by
          have : 0 ≤ ρ ^ 2 * Real.exp (-l) ^ 2 := by positivity
          nlinarith
      _ ≤ _ := by gcongr
  have r2 : rr (X s b) ≤ (3 * ρ * Real.exp (-l)) ^ 2 := by
    refine h.r2.trans ?_
    rw [Real.exp_add, e1]
    calc rr b * (Real.exp (-l) ^ 2 * Real.exp δ) ≤ (4 * ρ ^ 2) * (Real.exp (-l) ^ 2 * 2) :=
        by gcongr
      _ ≤ _ := by
          have : 0 ≤ ρ ^ 2 * Real.exp (-l) ^ 2 := by positivity
          nlinarith
  refine ⟨r1, r2, ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_rr]
  have r3 : X s b 2 ^ 2 ≤ (2 * K * ρ) ^ 2 * (Real.exp (2 * l) ^ 2 * 2) := by
    refine h.z2.trans ?_
    rw [Real.exp_add, e2, ← sq_abs (b 2)]
    gcongr
  have r4 : Real.exp (-l) ^ 2 ≤ Real.exp (2 * l) ^ 2 := by
    gcongr; linarith
  have r5 : 0 ≤ ρ ^ 2 * Real.exp (2 * l) ^ 2 := by positivity
  have r6 : 1 ≤ K ^ 2 := by nlinarith
  have r7 : ρ ^ 2 * Real.exp (-l) ^ 2 ≤ ρ ^ 2 * Real.exp (2 * l) ^ 2 := by gcongr
  have r8 : ρ ^ 2 * Real.exp (2 * l) ^ 2 ≤ K ^ 2 * (ρ ^ 2 * Real.exp (2 * l) ^ 2) :=
    le_mul_of_one_le_left r5 r6
  calc rr (X s b) + X s b 2 ^ 2 ≤ (3 * ρ * Real.exp (-l)) ^ 2 +
        (2 * K * ρ) ^ 2 * (Real.exp (2 * l) ^ 2 * 2) := add_le_add r2 r3
    _ = 9 * (ρ ^ 2 * Real.exp (-l) ^ 2) + 8 * (K ^ 2 * (ρ ^ 2 * Real.exp (2 * l) ^ 2)) := by ring
    _ ≤ 36 * (K ^ 2 * (ρ ^ 2 * Real.exp (2 * l) ^ 2)) := by linarith
    _ = _ := by ring

private theorem rpow_ninth_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ t ^ (1 / 9 : ℝ) := by
  calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num)

set_option linter.flexible false in
/-- the vorticity of a controlled ring is an admissible density -/
private theorem ring_dens (K : ℝ) (hK : 1 ≤ K) : ∃ C₁ v, 0 < C₁ ∧ 0 ≤ v ∧
    ∀ {dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}, FL K dl M ε N X Y V → 0 ≤ dl →
      ∀ (m : ℕ) (s l δ : ℝ), 0 ≤ δ → δ ≤ 1 / 1000 → 0 ≤ l →
      (∀ b, Rg K ((2 : ℝ) ^ m • b) → Bt K X δ l m s b) → ∀ i : Fin 3, i ≠ 2 →
      Dens (1 / 9) (C₁ * (1 + dl) ^ m * Real.exp (-l))
        (C₁ * (1 + dl) ^ m * ((2 : ℝ) ^ m) ^ (1 / 9 : ℝ)) (v * ((2 : ℝ) ^ m)⁻¹ ^ 3)
        (ff (xi K dl m) Y i s) ∧
      ∀ y, ff (xi K dl m) Y i s y ≠ 0 → ‖y‖ ≤ 6 * K * ((2 : ℝ) ^ m)⁻¹ * Real.exp (2 * l) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨⟨D, hD0, hD⟩, hD'⟩ := GK_fderiv hK0
  set S : Set ℝ³ := {b | Rg K b} with hS
  have hSc : IsClosed S := Rg_closed K
  have hSb : S ⊆ closedBall 0 (2 + 2 * K) := fun b hb ↦ by simpa using (Rg_norm hK0 hb).2
  have hSv : volume S ≠ ⊤ := ((measure_mono hSb).trans_lt measure_closedBall_lt_top).ne
  refine ⟨12 * K + 12 * (2 * D + 1), (volume S).toReal, by positivity, ENNReal.toReal_nonneg, ?_⟩
  intro dl M ε N X Y V F hdl m s l δ hδ hδ1 hl hB i hi
  set A : ℝ := (1 + dl) ^ m with hA
  have hA0 : 0 < A := by positivity
  set ρ := ((2 : ℝ) ^ m)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have h2m : (2 : ℝ) ^ m = ρ⁻¹ := by rw [hρ, inv_inv]
  set C₁ := 12 * K + 12 * (2 * D + 1) with hC₁
  have hq := F.CCf (xi_CC dl hK0 m) i s
  have hBY : ∀ y, Rg K ((2 : ℝ) ^ m • Y s y) → Bt K X δ l m s (Y s y) := fun y hy ↦ hB _ hy
  have hpos : ∀ y, Rg K ((2 : ℝ) ^ m • Y s y) →
      |y i| ≤ 3 * ρ * Real.exp (-l) ∧ ‖y‖ ≤ 6 * K * ρ * Real.exp (2 * l) := by
    intro y hy
    obtain ⟨-, p2, p3⟩ := (hBY y hy).pos hK hδ hδ1 hl hy
    rw [F.XY] at p2 p3
    refine ⟨abs_le_of_sq_le_sq (le_trans ?_ p2) (by positivity), p3⟩
    unfold rr
    fin_cases i
    · simp; positivity
    · simp; positivity
    · exact absurd rfl hi
  have hψ : ∀ y, |psi (GK K ((2 : ℝ) ^ m • Y s y))| ≤ 2 * K := by
    intro y
    rw [abs_psi]
    by_cases h : GK K ((2 : ℝ) ^ m • Y s y) = 0
    · rw [h, abs_zero, Real.zero_rpow (by norm_num)]; positivity
    calc |GK K ((2 : ℝ) ^ m • Y s y)| ^ (1 / 9 : ℝ) ≤ (2 * K) ^ (1 / 9 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) ((GK_abs_le _ _).trans (GK_ring hK0 h).2.2) (by norm_num)
      _ ≤ (2 * K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * K := Real.rpow_one _
  have hf : ∀ y, ff (xi K dl m) Y i s y = y i * (A * ρ⁻¹ * psi (GK K ((2 : ℝ) ^ m • Y s y))) :=
    fun y ↦ by rw [ff, xi, ← h2m]
  have hz : ∀ y, ¬Rg K ((2 : ℝ) ^ m • Y s y) → psi (GK K ((2 : ℝ) ^ m • Y s y)) = 0 := by
    intro y hy
    have h : GK K ((2 : ℝ) ^ m • Y s y) = 0 := by
      by_contra h; exact hy (GK_ring hK0 h)
    rw [h]; simp [psi]
  have hbd : ∀ y, |ff (xi K dl m) Y i s y| ≤ 6 * K * A * Real.exp (-l) := by
    intro y
    by_cases hy : Rg K ((2 : ℝ) ^ m • Y s y)
    · rw [hf, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A * ρ⁻¹)]
      calc |y i| * (A * ρ⁻¹ * |psi (GK K ((2 : ℝ) ^ m • Y s y))|) ≤
            (3 * ρ * Real.exp (-l)) * (A * ρ⁻¹ * (2 * K)) := by
            gcongr
            · exact (hpos y hy).1
            · exact hψ y
        _ = _ := by field_simp; ring
    · rw [hf, hz y hy, mul_zero, mul_zero, abs_zero]; positivity
  have hel : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the label function is Lipschitz
  have hu : ∀ y y', |GK K ((2 : ℝ) ^ m • Y s y) - GK K ((2 : ℝ) ^ m • Y s y')| ≤
      D * ρ⁻¹ * (2 * Real.exp l) * ‖y - y'‖ := by
    intro y y'
    have hdf : ∀ y, HasFDerivAt (fun y ↦ GK K ((2 : ℝ) ^ m • Y s y))
        ((fderiv ℝ (GK K) ((2 : ℝ) ^ m • Y s y)).comp ((2 : ℝ) ^ m • fderiv ℝ (Y s) y)) y := fun y ↦
      HasFDerivAt.comp (g := GK K) (f := fun y ↦ (2 : ℝ) ^ m • Y s y) y
        ((GK_contDiff K).differentiable one_ne_zero _).hasFDerivAt
        (((F.Ydf s) y).hasFDerivAt.fun_const_smul ((2 : ℝ) ^ m))
    refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun y _ ↦ (hdf y).hasFDerivWithinAt) (fun y _ ↦ ?_) (mem_univ y') (mem_univ y)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    by_cases hy : Rg K ((2 : ℝ) ^ m • Y s y)
    · have h1 := (hBY y hy).d (fderiv ℝ (Y s) y k)
      rw [F.fderiv_inv] at h1
      have h2 : ‖fderiv ℝ (Y s) y k‖ ≤ 2 * Real.exp l * ‖k‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        have h3 : 1 / 4 * Real.exp (-2 * l) ≤ Real.exp (-2 * l - δ) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_comm]
          have := Real.add_one_le_exp (-δ)
          gcongr; linarith
        have h4 : ‖fderiv ℝ (Y s) y k‖ ^ 2 * (1 / 4 * Real.exp (-2 * l)) ≤ ‖k‖ ^ 2 :=
          le_trans (by gcongr) h1
        have h5 : Real.exp (-2 * l) * Real.exp l ^ 2 = 1 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; push_cast; ring_nf
        have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 4 * Real.exp l ^ 2)
        calc ‖fderiv ℝ (Y s) y k‖ ^ 2 =
              ‖fderiv ℝ (Y s) y k‖ ^ 2 * (1 / 4 * Real.exp (-2 * l)) * (4 * Real.exp l ^ 2) := by
              linear_combination (-‖fderiv ℝ (Y s) y k‖ ^ 2) * h5
          _ ≤ _ := h6
          _ = _ := by ring
      change ‖fderiv ℝ (GK K) ((2 : ℝ) ^ m • Y s y) ((2 : ℝ) ^ m • fderiv ℝ (Y s) y k)‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), h2m]
      calc ‖fderiv ℝ (GK K) (ρ⁻¹ • Y s y)‖ * (ρ⁻¹ * ‖fderiv ℝ (Y s) y k‖) ≤
            D * (ρ⁻¹ * (2 * Real.exp l * ‖k‖)) := by gcongr; exact hD _
        _ = _ := by ring
    · rw [hD' _ hy, ContinuousLinearMap.zero_comp, zero_apply, norm_zero]; positivity
  -- Hölder estimate, first point in the support
  have key : ∀ y y', Rg K ((2 : ℝ) ^ m • Y s y) → |ff (xi K dl m) Y i s y -
      ff (xi K dl m) Y i s y'| ≤
      C₁ * A * ((2 : ℝ) ^ m) ^ (1 / 9 : ℝ) * ‖y - y'‖ ^ (1 / 9 : ℝ) := by
    intro y y' hy
    set d := ‖y - y'‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hd0, h2m]
    set r := ρ⁻¹ * d with hr
    have hr0 : 0 ≤ r := by positivity
    have hrp : 0 ≤ r ^ (1 / 9 : ℝ) := by positivity
    rcases le_or_gt r 1 with h1 | h1
    · have h2 := rpow_ninth_le hr0 h1
      have h3 : |psi (GK K ((2 : ℝ) ^ m • Y s y)) - psi (GK K ((2 : ℝ) ^ m • Y s y'))| ≤
          2 * ((2 * D + 1) * Real.exp l * r ^ (1 / 9 : ℝ)) := by
        refine (psi_holder _ _).trans ?_
        gcongr
        calc |GK K ((2 : ℝ) ^ m • Y s y) - GK K ((2 : ℝ) ^ m • Y s y')| ^ (1 / 9 : ℝ)
            ≤ ((2 * D + 1) * Real.exp l * r) ^ (1 / 9 : ℝ) := by
              refine Real.rpow_le_rpow (abs_nonneg _) ((hu y y').trans ?_) (by norm_num)
              have : 0 ≤ Real.exp l * r := by positivity
              calc D * ρ⁻¹ * (2 * Real.exp l) * d = 2 * D * (Real.exp l * r) := by rw [hr]; ring
                _ ≤ _ := by linarith
          _ = ((2 * D + 1) * Real.exp l) ^ (1 / 9 : ℝ) * r ^ (1 / 9 : ℝ) :=
              Real.mul_rpow (by positivity) hr0
          _ ≤ ((2 * D + 1) * Real.exp l) ^ (1 : ℝ) * r ^ (1 / 9 : ℝ) := by
              gcongr
              · have := Real.one_le_exp hl
                nlinarith
              · norm_num
          _ = _ := by rw [Real.rpow_one]
      have h4 : |y i - y' i| ≤ d := by simpa using coord_le (y - y') i
      have h5 : ff (xi K dl m) Y i s y - ff (xi K dl m) Y i s y' =
          y i * (A * ρ⁻¹ * (psi (GK K ((2 : ℝ) ^ m • Y s y)) - psi (GK K ((2 : ℝ) ^ m • Y s y')))) +
          (y i - y' i) * (A * ρ⁻¹ * psi (GK K ((2 : ℝ) ^ m • Y s y'))) := by
        rw [hf, hf]; ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (y i), abs_mul (A * ρ⁻¹), abs_mul (y i - y' i), abs_mul (A * ρ⁻¹),
        abs_of_pos (by positivity : 0 < A * ρ⁻¹)]
      have h6 : |y i| * (A * ρ⁻¹ * |psi (GK K ((2 : ℝ) ^ m • Y s y)) -
          psi (GK K ((2 : ℝ) ^ m • Y s y'))|) ≤ 6 * (2 * D + 1) * A * r ^ (1 / 9 : ℝ) := by
        calc _ ≤ (3 * ρ * Real.exp (-l)) *
              (A * ρ⁻¹ * (2 * ((2 * D + 1) * Real.exp l * r ^ (1 / 9 : ℝ)))) := by
              gcongr
              exact (hpos y hy).1
          _ = 6 * (2 * D + 1) * A * r ^ (1 / 9 : ℝ) * (ρ * ρ⁻¹) * (Real.exp (-l) * Real.exp l) := by
              ring
          _ = _ := by rw [mul_inv_cancel₀ hρ0.ne', ← Real.exp_add, neg_add_cancel,
              Real.exp_zero]; ring
      have h7 : |y i - y' i| * (A * ρ⁻¹ * |psi (GK K ((2 : ℝ) ^ m • Y s y'))|) ≤
          2 * K * A * r ^ (1 / 9 : ℝ) := by
        calc _ ≤ d * (A * ρ⁻¹ * (2 * K)) := by gcongr; exact hψ y'
          _ = 2 * K * A * r := by rw [hr]; ring
          _ ≤ _ := by gcongr
      have h8 : 0 ≤ A * r ^ (1 / 9 : ℝ) := by positivity
      have h9 : 0 ≤ D * (A * r ^ (1 / 9 : ℝ)) := by positivity
      have h10 : 0 ≤ K * (A * r ^ (1 / 9 : ℝ)) := by positivity
      rw [hC₁]
      nlinarith
    · have h2 : 1 ≤ r ^ (1 / 9 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      have h3 : 6 * K * A * Real.exp (-l) ≤ 6 * K * A := mul_le_of_le_one_right (by positivity) hel
      calc |ff (xi K dl m) Y i s y - ff (xi K dl m) Y i s y'| ≤ 6 * K * A + 6 * K * A :=
            (abs_sub _ _).trans (add_le_add ((hbd y).trans h3) ((hbd y').trans h3))
        _ = 12 * K * A * 1 := by ring
        _ ≤ C₁ * A * r ^ (1 / 9 : ℝ) := by
            gcongr
            rw [hC₁]; linarith
  refine ⟨⟨hq.1.measurable, fun y ↦ (hbd y).trans ?_, fun y y' ↦ ?_, ?_⟩, fun y hy ↦ ?_⟩
  · have : 0 ≤ A * Real.exp (-l) := by positivity
    calc 6 * K * A * Real.exp (-l) = 6 * K * (A * Real.exp (-l)) := by ring
      _ ≤ C₁ * (A * Real.exp (-l)) := by gcongr; rw [hC₁]; nlinarith
      _ = _ := by ring
  · by_cases hy : Rg K ((2 : ℝ) ^ m • Y s y)
    · exact key y y' hy
    by_cases hy' : Rg K ((2 : ℝ) ^ m • Y s y')
    · rw [abs_sub_comm, norm_sub_rev]; exact key y' y hy'
    · rw [hf, hf, hz y hy, hz y' hy']; simp; positivity
  · refine ⟨Y s ⁻¹' ((fun b ↦ (2 : ℝ) ^ m • b) ⁻¹' S), ?_, ?_, fun y hy ↦ ?_⟩
    · exact (F.Ydf s).continuous.measurable ((continuous_const_smul _).measurable hSc.measurableSet)
    · have h1 : MeasurableSet ((fun b : ℝ³ ↦ (2 : ℝ) ^ m • b) ⁻¹' S) :=
        (continuous_const_smul ((2 : ℝ) ^ m)).measurable hSc.measurableSet
      have h2 : volume (Y s ⁻¹' ((fun b : ℝ³ ↦ (2 : ℝ) ^ m • b) ⁻¹' S)) =
          volume ((fun b : ℝ³ ↦ (2 : ℝ) ^ m • b) ⁻¹' S) := by
        have h3 := (F.mp s).measure_preimage
          ((F.Ydf s).continuous.measurable h1).nullMeasurableSet
        rw [← h3]
        congr 1
        ext b
        simp only [mem_preimage, F.YX]
      rw [h2, Measure.addHaar_preimage_smul _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
      have hfr : Module.finrank ℝ ℝ³ = 3 := by simp
      rw [hfr, ← inv_pow, abs_of_pos (by positivity), mul_comm (volume S).toReal,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hSv]
    · have h1 : ¬Rg K ((2 : ℝ) ^ m • Y s y) := hy
      rw [hf, hz y h1]; simp
  · refine (hpos y ?_).2
    by_contra h1
    exact hy (by rw [hf, hz y h1]; simp)
end

/-- total strain of the rings outside the `n`-th one -/
private noncomputable def SS (ε K dl : ℝ) (X : ℝ → ℝ³ → ℝ³) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, am ε (xi K dl m) X r

/-- the stretching exponent of the `n`-th ring -/
private noncomputable def ll (ε K dl : ℝ) (X : ℝ → ℝ³ → ℝ³) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, SS ε K dl X n r

/-- the bootstrap hypothesis -/
private def Hy (ε K dl : ℝ) (N : ℕ) (X : ℝ → ℝ³ → ℝ³) (δ s₁ : ℝ) : Prop :=
  ∀ r ∈ Icc 0 s₁, ∀ m < N, ∀ b, Rg K ((2 : ℝ) ^ m • b) → Bt K X δ (ll ε K dl X m r) m r b

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.SS_cont (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (n : ℕ) :
    Continuous (SS ε K dl X n) :=
  continuous_finsetSum _ fun m _ ↦ F.am_cont hε (xi_CC dl hK m)

private theorem FL.ll_deriv (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (n : ℕ) (s : ℝ) :
    HasDerivAt (ll ε K dl X n) (SS ε K dl X n s) s :=
  intervalIntegral.integral_hasDerivAt_right ((F.SS_cont hK hε n).intervalIntegrable _ _)
    ((F.SS_cont hK hε n).stronglyMeasurableAtFilter _ _) (F.SS_cont hK hε n).continuousAt

private theorem ll_zero (ε K dl : ℝ) (X : ℝ → ℝ³ → ℝ³) (n : ℕ) : ll ε K dl X n 0 = 0 := by simp [ll]

private theorem geo (dl : ℝ) (hdl : 0 < dl) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 + dl) ^ k = ((1 + dl) ^ n - 1) / dl := by
  rw [geom_sum_eq (by linarith : 1 + dl ≠ 1)]; congr 1; ring

private theorem gro (K c₂ : ℝ) (hK : 1 ≤ K) (hc₂ : 0 < c₂)
    (hprof : ∀ dl ≥ 0, ∀ (m : ℕ) (l : ℝ), 0 ≤ l →
      93 / 100 * c₂ * ((1 + dl) ^ m * Real.exp (-(4 / 3) * l)) ≤ ∫ b, SI K dl m l b ∧
      ∫ b, SI K dl m l b ≤ c₂ * ((1 + dl) ^ m * Real.exp (-(4 / 3) * l))) :
    ∃ cp κ CI, 0 < cp ∧ 0 < κ ∧ 0 < CI ∧ ∀ {dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³}
      {V : ℝ³ × ℝ → ℝ³}, FL K dl M ε N X Y V → 0 < dl → dl ≤ 1 → 0 < ε →
      ε ^ 2 ≤ 1 / 1000 * (1 / 4 * ((2 : ℝ) ^ N)⁻¹ ^ 2 *
        Real.exp (-2 * (cp * (((1 + dl) ^ N - 1) / dl)))) →
      ∀ s₁, 0 < s₁ → s₁ ≤ dl → Hy ε K dl N X (1 / 1000) s₁ → ∀ n ≤ N,
      (∀ r ∈ Icc 0 s₁, 0 ≤ SS ε K dl X n r ∧ 0 ≤ ll ε K dl X n r ∧
        ll ε K dl X n r ≤ cp * (((1 + dl) ^ n - 1) / dl) * r ∧
        Real.exp (-(17 / 20) * ll ε K dl X n r) ≤
          (1 + κ * (((1 + dl) ^ n - 1) / dl) * r) ^ (-(11 / 10) : ℝ) ∧
        ∫ t in (0 : ℝ)..r, (1 + dl) ^ n * Real.exp (-(17 / 20) * ll ε K dl X n t) ≤ CI * dl) ∧
      ∀ m ≤ n, ∀ r ∈ Icc 0 s₁, ll ε K dl X m r ≤ ll ε K dl X n r ∧
        ll ε K dl X n r ≤ ll ε K dl X m r + cp * CI * dl * (n - m : ℕ) := by
  set cp : ℝ := 3 / 2 * Real.exp (4 * (1 / 1000)) * c₂ with hcp
  set cm : ℝ := 3 / 2 * Real.exp (-7 * (1 / 1000)) * (93 / 100 * c₂) with hcm
  have hcp0 : 0 < cp := by positivity
  have hcm0 : 0 < cm := by positivity
  set κ : ℝ := 4 / 3 * cp / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨cp, κ, 1 + 1 / (κ * (11 / 10 - 1)), hcp0, hκ0, by positivity, ?_⟩
  set CI : ℝ := 1 + 1 / (κ * (11 / 10 - 1)) with hCI
  intro dl M ε N X Y V F hdl hdl1 hε hεs s₁ hs₁ hs₁' H
  have hK0 : 0 < K := by linarith
  set A : ℕ → ℝ := fun n ↦ (1 + dl) ^ n with hA
  have hA1 : ∀ n, 1 ≤ A n := fun n ↦ one_le_pow₀ (by linarith)
  have hB0 : ∀ n, 0 ≤ (A n - 1) / dl := fun n ↦ div_nonneg (by linarith [hA1 n]) hdl.le
  have ham0 : ∀ m < N, ∀ r ∈ Icc 0 s₁, 0 ≤ am ε (xi K dl m) X r := fun m hm r hr ↦
    (F.am_bounds hK hdl.le hε m r _ (1 / 1000) (by norm_num) (H r hr m hm)).1
  have hS0 : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁, 0 ≤ SS ε K dl X n r := fun n hn r hr ↦
    Finset.sum_nonneg fun m hm ↦ ham0 m (lt_of_lt_of_le (Finset.mem_range.1 hm) hn) r hr
  have hSi : ∀ n a b, IntervalIntegrable (SS ε K dl X n) volume a b := fun n a b ↦
    (F.SS_cont hK0 hε n).intervalIntegrable _ _
  have hl0 : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁, 0 ≤ ll ε K dl X n r := fun n hn r hr ↦
    intervalIntegral.integral_nonneg hr.1 fun t ht ↦ hS0 n hn t ⟨ht.1, ht.2.trans hr.2⟩
  have hup : ∀ m < N, ∀ r ∈ Icc 0 s₁, am ε (xi K dl m) X r ≤
      cp * (A m * Real.exp (-(4 / 3) * ll ε K dl X m r)) := by
    intro m hm r hr
    refine (F.am_bounds hK hdl.le hε m r _ (1 / 1000) (by norm_num) (H r hr m hm)).2.1.trans ?_
    have h1 := (hprof dl hdl.le m _ (hl0 m hm.le r hr)).2
    calc 3 / 2 * Real.exp (4 * (1 / 1000)) * ∫ b, SI K dl m (ll ε K dl X m r) b ≤
          3 / 2 * Real.exp (4 * (1 / 1000)) *
            (c₂ * ((1 + dl) ^ m * Real.exp (-(4 / 3) * ll ε K dl X m r))) := by gcongr
      _ = _ := by rw [hcp]; ring
  have hSup : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁, SS ε K dl X n r ≤
      cp * ∑ k ∈ Finset.range n, A k * Real.exp (-(4 / 3) * ll ε K dl X k r) := by
    intro n hn r hr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ hup m (lt_of_lt_of_le (Finset.mem_range.1 hm) hn) r hr
  have hScr : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁, SS ε K dl X n r ≤ cp * ((A n - 1) / dl) := by
    intro n hn r hr
    refine (hSup n hn r hr).trans (mul_le_mul_of_nonneg_left ?_ hcp0.le)
    rw [← geo dl hdl n]
    refine Finset.sum_le_sum fun m hm ↦ mul_le_of_le_one_right (by positivity) ?_
    have := hl0 m ((Finset.mem_range.1 hm).le.trans hn) r hr
    exact Real.exp_le_one_iff.2 (by linarith)
  have hlcr : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁, ll ε K dl X n r ≤ cp * ((A n - 1) / dl) * r := by
    intro n hn r hr
    have h1 := intervalIntegral.integral_mono_on hr.1 (hSi n 0 r)
      (intervalIntegrable_const (c := cp * ((A n - 1) / dl)))
      fun t ht ↦ hScr n hn t ⟨ht.1, ht.2.trans hr.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm r] at h1
    exact h1
  have hlow : ∀ m < N, ∀ r ∈ Icc 0 s₁,
      cm * (A m * Real.exp (-(4 / 3) * ll ε K dl X m r)) ≤ am ε (xi K dl m) X r := by
    intro m hm r hr
    refine le_trans ?_ ((F.am_bounds hK hdl.le hε m r _ (1 / 1000) (by norm_num)
        (H r hr m hm)).2.2 ?_)
    · have h1 := (hprof dl hdl.le m _ (hl0 m hm.le r hr)).1
      calc cm * (A m * Real.exp (-(4 / 3) * ll ε K dl X m r)) =
            3 / 2 * Real.exp (-7 * (1 / 1000)) *
            (93 / 100 * c₂ * ((1 + dl) ^ m * Real.exp (-(4 / 3) * ll ε K dl X m r))) := by
              rw [hcm]; ring
        _ ≤ _ := by gcongr
    · refine hεs.trans ?_
      have h1 : A m ≤ A N := pow_le_pow_right₀ (by linarith) hm.le
      have h2 : ((2 : ℝ) ^ N)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := by
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm.le)
      have h3 : ll ε K dl X m r ≤ cp * ((A N - 1) / dl) := by
        refine (hlcr m hm.le r hr).trans ?_
        calc cp * ((A m - 1) / dl) * r ≤ cp * ((A m - 1) / dl) * 1 :=
              mul_le_mul_of_nonneg_left (hr.2.trans (hs₁'.trans hdl1)) (mul_nonneg hcp0.le (hB0 m))
          _ ≤ _ := by rw [mul_one]; gcongr
      have h4 : Real.exp (-2 * (cp * ((A N - 1) / dl))) ≤ Real.exp (-2 * ll ε K dl X m r) :=
        Real.exp_le_exp.2 (by linarith)
      gcongr
  have hSlow : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁,
      cm * ∑ k ∈ Finset.range n, A k * Real.exp (-(4 / 3) * ll ε K dl X k r) ≤ SS ε K dl X n r := by
    intro n hn r hr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m hm ↦ hlow m (lt_of_lt_of_le (Finset.mem_range.1 hm) hn) r hr
  have hlc : ∀ n, Continuous (ll ε K dl X n) := fun n ↦
    continuous_iff_continuousAt.2 fun s ↦ (F.ll_deriv hK0 hε n s).continuousAt
  have hratio : 11 / 10 ≤ 17 / 20 * (2 / (4 / 3) * (cm / cp)) := by
    have h1 : cm / cp = 93 / 100 * Real.exp (-(11 / 1000)) := by
      have h2 : Real.exp (-7 * (1 / 1000)) = Real.exp (-(11 / 1000)) * Real.exp (4 * (1 / 1000)) :=
          by
        rw [← Real.exp_add]; norm_num
      rw [hcm, hcp, h2]; field_simp
    rw [h1]
    have := Real.add_one_le_exp (-(11 / 1000) : ℝ)
    linarith
  have hexp : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁, Real.exp (-(17 / 20) * ll ε K dl X n r) ≤
      (1 + κ * ((A n - 1) / dl) * r) ^ (-(11 / 10) : ℝ) := by
    intro n hn r hr
    have h1 := growth dl (4 / 3) cm cp s₁ hdl (by norm_num) hcm0 hcp0 hs₁ (ll ε K dl X)
      (SS ε K dl X) n (fun m _ ↦ ll_zero ε K dl X m) (fun m _ ↦ (hlc m).continuousOn)
      (fun m _ s _ ↦ F.ll_deriv hK0 hε m s)
      (fun m hm s hs ↦ hSlow m (hm.trans hn) s ⟨hs.1.le, hs.2.le⟩)
      (fun m hm s hs ↦ hSup m (hm.trans hn) s ⟨hs.1.le, hs.2.le⟩) r hr
    have h2 : 1 ≤ 1 + κ * ((A n - 1) / dl) * r := by
      have := mul_nonneg (mul_nonneg hκ0.le (hB0 n)) hr.1
      linarith
    have h3 := Real.log_nonneg h2
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_right hratio h3
    change 2 / (4 / 3) * (cm / cp) * Real.log (1 + κ * ((A n - 1) / dl) * r) ≤ _ at h1
    nlinarith
  have hInt : ∀ n ≤ N, ∀ r ∈ Icc 0 s₁,
      ∫ t in (0 : ℝ)..r, A n * Real.exp (-(17 / 20) * ll ε K dl X n t) ≤ CI * dl := by
    intro n hn r hr
    have h1 := growth_integral dl κ (11 / 10) s₁ hdl hκ0 (by norm_num) hs₁ hs₁' ((A n - 1) / dl)
      (hB0 n) (fun t ↦ Real.exp (-(17 / 20) * ll ε K dl X n t))
      (Real.continuous_exp.comp (continuous_const.mul (hlc n))).continuousOn (hexp n hn) r hr
    have h2 : 1 + dl * ((A n - 1) / dl) = A n := by field_simp; ring
    rwa [h2] at h1
  intro n hn
  refine ⟨fun r hr ↦ ⟨hS0 n hn r hr, hl0 n hn r hr, hlcr n hn r hr, hexp n hn r hr, hInt n hn r hr⟩,
    ?_⟩
  intro m hm r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hstep : ∀ j, m + j < N → ll ε K dl X (m + j) r ≤ ll ε K dl X (m + j + 1) r ∧
      ll ε K dl X (m + j + 1) r ≤ ll ε K dl X (m + j) r + cp * CI * dl := by
    intro j hj
    have hai := (F.am_cont hε (xi_CC dl hK0 (m + j)))
    have e1 : ll ε K dl X (m + j + 1) r = ll ε K dl X (m + j) r +
        ∫ t in (0 : ℝ)..r, am ε (xi K dl (m + j)) X t := by
      rw [ll, ll, ← intervalIntegral.integral_add (hSi _ _ _) (hai.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [SS, Finset.sum_range_succ]
    have e2 : 0 ≤ ∫ t in (0 : ℝ)..r, am ε (xi K dl (m + j)) X t :=
      intervalIntegral.integral_nonneg hr.1 fun t ht ↦ ham0 _ hj t ⟨ht.1, ht.2.trans hr.2⟩
    have e3 : ∫ t in (0 : ℝ)..r, am ε (xi K dl (m + j)) X t ≤
        ∫ t in (0 : ℝ)..r, cp * (A (m + j) * Real.exp (-(17 / 20) * ll ε K dl X (m + j) t)) := by
      refine intervalIntegral.integral_mono_on hr.1 (hai.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (continuous_const.mul (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (hlc _))))) _ _) fun t ht ↦ ?_
      have ht' : t ∈ Icc 0 s₁ := ⟨ht.1, ht.2.trans hr.2⟩
      refine (hup _ hj t ht').trans ?_
      have h5 := hl0 _ hj.le t ht'
      have h6 : Real.exp (-(4 / 3) * ll ε K dl X (m + j) t) ≤
          Real.exp (-(17 / 20) * ll ε K dl X (m + j) t) := Real.exp_le_exp.2 (by linarith)
      have h7 := hA1 (m + j)
      gcongr
    rw [intervalIntegral.integral_const_mul] at e3
    have e4 := mul_le_mul_of_nonneg_left (hInt _ hj.le r hr) hcp0.le
    rw [e1]
    exact ⟨by linarith, by nlinarith⟩
  rw [Nat.add_sub_cancel_left]
  have : ∀ k, m + k ≤ N → ll ε K dl X m r ≤ ll ε K dl X (m + k) r ∧
      ll ε K dl X (m + k) r ≤ ll ε K dl X m r + cp * CI * dl * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      rw [← add_assoc]
      push_cast
      exact ⟨h1.1.trans h2.1, by linarith [h1.2, h2.2]⟩
  exact this k hn
end

set_option linter.flexible false in
private theorem dist_sum (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) (N n : ℕ) :
    ∑ m ∈ Finset.range N, ν ^ ((n - m) + (m - n)) ≤ 2 / (1 - ν) := by
  rw [le_div_iff₀ (by linarith)]
  have a : ∀ N ≤ n, (∑ m ∈ Finset.range N, ν ^ ((n - m) + (m - n))) * (1 - ν) ≤ ν ^ (n + 1 - N) :=
      by
    intro N
    induction N with
    | zero => intro _; simp; positivity
    | succ N ih =>
      intro hN
      rw [Finset.sum_range_succ, add_mul]
      have h2 := ih (by omega)
      have e1 : n - N + (N - n) = n - N := by omega
      have e2 : n + 1 - N = (n - N) + 1 := by omega
      have e3 : n + 1 - (N + 1) = n - N := by omega
      rw [e2, pow_succ] at h2
      rw [e1, e3]; linarith
  have b : ∀ j, (∑ m ∈ Finset.range (n + j), ν ^ ((n - m) + (m - n))) * (1 - ν) ≤ 2 - ν ^ j := by
    intro j
    induction j with
    | zero =>
      have := a n le_rfl
      rw [Nat.add_sub_cancel_left, pow_one] at this
      simp only [add_zero, pow_zero]; linarith
    | succ j ih =>
      rw [← add_assoc, Finset.sum_range_succ, add_mul]
      have e1 : n - (n + j) + (n + j - n) = j := by omega
      rw [e1, pow_succ]; linarith
  rcases le_total N n with h | h
  · exact (a N h).trans ((pow_le_one₀ h0.le h1.le).trans (by norm_num))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := pow_pos h0 j
    exact (b j).trans (by linarith)

/-- the error in the strain approximation at the `n`-th ring -/
private noncomputable def er (C ε K dl : ℝ) (N : ℕ) (X : ℝ → ℝ³ → ℝ³) (n : ℕ) (r : ℝ) : ℝ :=
  C * ∑ m ∈ Finset.range N, (1 + dl) ^ m * mu ^ ((n - m) + (m - n)) *
    Real.exp (-(9 / 10) * ll ε K dl X m r + 1 / 20 * ll ε K dl X n r)

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.DR_sum (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (s : ℝ) (x : ℝ³)
    (i j : Fin 3) :
    DR ε (xs K dl N) Y s x i j = ∑ m ∈ Finset.range N, DR ε (xi K dl m) Y s x i j := by
  have h1 : ∀ a b k, Tp ε a b (ff (xs K dl N) Y k s) x =
      ∑ m ∈ Finset.range N, Tp ε a b (ff (xi K dl m) Y k s) x := by
    intro a b k
    simp only [Tp]
    rw [← integral_finsetSum _ fun m _ ↦ Tp_int hε a b (F.CCf (xi_CC dl hK m) k s).int x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [ff, xs, Finset.mul_sum]
  unfold DR
  fin_cases i <;> simp [h1, Finset.sum_add_distrib]

private theorem FL.DD_DR (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x : ℝ³) (i j : Fin 3) :
    DD V s x i j = DR ε (xs K dl N) Y s x i j := by
  obtain ⟨a, b, c⟩ := F.DV hK hM hε hg x (EuclideanSpace.single j 1)
  unfold DD DR
  fin_cases i
  · refine a.trans ?_
    fin_cases j <;> simp
  · refine b.trans ?_
    fin_cases j <;> simp
  · refine c.trans ?_
    fin_cases j <;> simp

private theorem Bt.mono {δ δ' l : ℝ} {m : ℕ} {s : ℝ} {b : ℝ³} (h : Bt K X δ l m s b) (hd : δ ≤ δ') :
    Bt K X δ' l m s b := by
  have h0 := rr_nonneg b
  have e1 : Real.exp (-2 * l - δ') ≤ Real.exp (-2 * l - δ) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-2 * l + δ) ≤ Real.exp (-2 * l + δ') := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (4 * l - δ') ≤ Real.exp (4 * l - δ) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (4 * l + δ) ≤ Real.exp (4 * l + δ') := Real.exp_le_exp.2 (by linarith)
  exact ⟨(mul_le_mul_of_nonneg_left e1 h0).trans h.r1, h.r2.trans (mul_le_mul_of_nonneg_left e2 h0),
    (mul_le_mul_of_nonneg_left e3 (sq_nonneg _)).trans h.z1,
    h.z2.trans (mul_le_mul_of_nonneg_left e4 (sq_nonneg _)),
    fun k ↦ (mul_le_mul_of_nonneg_left e1 (sq_nonneg _)).trans (h.d k)⟩

/-- pass from an evolution estimate to ring control -/
private theorem Bt.next {δ δ' l l' u p : ℝ} {m : ℕ} {s s' : ℝ} {b : ℝ³} (h : Bt K X δ l m s b)
    (h1 : rr (X s' b) ≤ rr (X s b) * Real.exp (-2 * u + 4 * p))
    (h2 : rr (X s b) * Real.exp (-2 * u - 4 * p) ≤ rr (X s' b))
    (h3 : X s' b 2 ^ 2 ≤ X s b 2 ^ 2 * Real.exp (4 * u + 2 * p))
    (h4 : X s b 2 ^ 2 * Real.exp (4 * u - 2 * p) ≤ X s' b 2 ^ 2)
    (h5 : ∀ h, ‖fderiv ℝ (X s) b h‖ ^ 2 * Real.exp (-2 * u - 6 * p) ≤ ‖fderiv ℝ (X s') b h‖ ^ 2)
    (hp : 0 ≤ p) (hd : δ + 6 * p + 4 * |l' - (l + u)| ≤ δ') : Bt K X δ' l' m s' b := by
  obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |l' - (l + u)|)
  have h0 := rr_nonneg b
  refine ⟨?_, ?_, ?_, ?_, fun k ↦ ?_⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.r1 (Real.exp_pos _).le).trans h2)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h0
  · refine (h1.trans (mul_le_mul_of_nonneg_right h.r2 (Real.exp_pos _).le)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) h0
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.z1 (Real.exp_pos _).le).trans h4)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
  · refine (h3.trans (mul_le_mul_of_nonneg_right h.z2 (Real.exp_pos _).le)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h.d k) (Real.exp_pos _).le).trans (h5 k))
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)

private theorem FL.Bt_zero (F : FL K dl M ε N X Y V) (m : ℕ) (b : ℝ³) : Bt K X 0 0 m 0 b := by
  have h : X 0 = id := funext F.X0
  refine ⟨?_, ?_, ?_, ?_, fun k ↦ ?_⟩ <;> simp [h]

private theorem vs_norm (x : ℝ³) (t : ℝ) (h : |t| ≤ |x 2|) : rr (vs x t) = rr x ∧ ‖vs x t‖ ≤ ‖x‖ :=
    by
  have h1 : rr (vs x t) = rr x := by simp [rr, vs]
  refine ⟨h1, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [norm_sq_rr, norm_sq_rr, h1]
  have h2 : (vs x t) 2 = t := by simp [vs]
  have := sq_le_sq.2 h
  rw [h2]; linarith

/-- extension of ring control by a short time -/
private theorem FL.extend (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) : ∃ h₀ > 0, ∀ s₁,
    0 ≤ s₁ →
    s₁ ≤ dl → Hy ε K dl N X (1 / 2000) s₁ → Hy ε K dl N X (1 / 1000) (min (s₁ + h₀) dl) := by
  obtain ⟨L, hL, hL1, -⟩ := F.Vbd
  have h1 : ∀ n, ∃ C, ∀ r ∈ Icc 0 dl, ‖SS ε K dl X n r‖ ≤ C := fun n ↦
    isCompact_Icc.exists_bound_of_continuousOn (F.SS_cont hK hε n).continuousOn
  choose C hC using h1
  set S := ∑ n ∈ Finset.range N, |C n| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC' : ∀ n < N, ∀ r ∈ Icc 0 dl, ‖SS ε K dl X n r‖ ≤ S := fun n hn r hr ↦
    ((hC n r hr).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun n ↦ |C n|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hn))
  refine ⟨1 / (2000 * (6 * L + 4 * S + 1)), by positivity, fun s₁ h0 h1 H r hr n hn b hb ↦ ?_⟩
  rcases le_or_gt r s₁ with hrs | hrs
  · exact (H r ⟨hr.1, hrs⟩ n hn b hb).mono (by norm_num)
  have hr1 : r - s₁ ≤ 1 / (2000 * (6 * L + 4 * S + 1)) := by
    have := hr.2.trans (min_le_left _ _); linarith
  have hr2 : r ≤ dl := hr.2.trans (min_le_right _ _)
  obtain ⟨e1, e2, e3, e4, e5⟩ := F.evo b s₁ r hrs.le (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0)
    (fun r ↦ L * r) (fun _ _ ↦ le_rfl) (fun r _ ↦ hasDerivAt_const r 0)
    (fun r _ ↦ by simpa using (hasDerivAt_id r).const_mul L) (fun r _ t _ i j ↦ by
      rw [zero_mul, sub_zero]
      refine (coord_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      have h2 : ‖((EuclideanSpace.single j 1 : ℝ³), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_mk]
      calc _ ≤ L * 1 := mul_le_mul (hL1 _) h2 (norm_nonneg _) hL
        _ = L := mul_one L)
  have hl : |ll ε K dl X n r - (ll ε K dl X n s₁ + (0 - 0))| ≤ S * (r - s₁) := by
    have h3 := (convex_Icc (0 : ℝ) dl).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (F.ll_deriv hK hε n t).hasDerivWithinAt) (hC' n hn) ⟨h0, h1⟩ ⟨hr.1, hr2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r - s₁)] at h3
    simpa using h3
  have hp : 0 ≤ L * r - L * s₁ := by nlinarith
  refine (H s₁ ⟨h0, le_rfl⟩ n hn b hb).next e1 e2 e3 e4 e5 hp ?_
  have h4 : (6 * L + 4 * S + 1) * (r - s₁) ≤ 1 / 2000 := by
    refine (mul_le_mul_of_nonneg_left hr1 (by positivity)).trans (le_of_eq ?_)
    field_simp
  calc 1 / 2000 + 6 * (L * r - L * s₁) + 4 * |ll ε K dl X n r - (ll ε K dl X n s₁ + (0 - 0))|
      ≤ 1 / 2000 + 6 * (L * r - L * s₁) + 4 * (S * (r - s₁)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hl (by norm_num)) _
    _ = 1 / 2000 + ((6 * L + 4 * S + 1) * (r - s₁) - (r - s₁)) := by ring
    _ ≤ 1 / 1000 := by linarith

/-- improvement of the ring control on `(0, dl]` implies it through time `dl` -/
private theorem FL.close (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (hdl : 0 ≤ dl)
    (hI : ∀ s₁, 0 < s₁ → s₁ ≤ dl → Hy ε K dl N X (1 / 1000) s₁ → Hy ε K dl N X (1 / 2000) s₁) :
    Hy ε K dl N X (1 / 1000) dl := by
  obtain ⟨h₀, hh, hE⟩ := F.extend hK hε
  have hz : Hy ε K dl N X (1 / 2000) 0 := by
    intro r hr m _ b _
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    rw [hr0, ll_zero]
    exact (F.Bt_zero m b).mono (by norm_num)
  have key : ∀ j : ℕ, Hy ε K dl N X (1 / 1000) (min (j * h₀) dl) := by
    intro j
    induction j with
    | zero =>
      intro r hr m hm b hb
      have h1 : r ≤ 0 := by simpa [hdl] using hr.2
      exact (hz r ⟨hr.1, h1⟩ m hm b hb).mono (by norm_num)
    | succ j ih =>
      have h0 : 0 ≤ min (j * h₀) dl := le_min (by positivity) hdl
      have h2 : Hy ε K dl N X (1 / 2000) (min (j * h₀) dl) := by
        rcases h0.eq_or_lt with h3 | h3
        · rw [← h3]; exact hz
        · exact hI _ h3 (min_le_right _ _) ih
      have h4 := hE _ h0 (min_le_right _ _) h2
      intro r hr
      refine h4 r ⟨hr.1, hr.2.trans (le_min ?_ (min_le_right _ _))⟩
      rcases le_total (j * h₀) dl with h5 | h5
      · rw [min_eq_left h5]
        refine (min_le_left _ _).trans (le_of_eq ?_)
        push_cast; ring
      · rw [min_eq_right h5]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨j, hj⟩ := exists_nat_ge (dl / h₀)
  have h1 := key j
  rwa [min_eq_right ((div_le_iff₀ hh).1 hj)] at h1
end

private theorem sum_ite_range (f : ℕ → ℝ) {n N : ℕ} (h : n ≤ N) :
    ∑ m ∈ Finset.range N, (if m < n then f m else 0) = ∑ m ∈ Finset.range n, f m := by
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem Ds_abs (i j : Fin 3) : |Ds i j| ≤ 2 := by
  unfold Ds
  fin_cases i <;> fin_cases j <;> simp

/-- the ring system stays under control on a time interval independent of the number of rings -/
private theorem boot : ∃ K dl cp κ, 1 ≤ K ∧ 0 < dl ∧ dl ≤ 1 ∧ 0 < cp ∧ 0 < κ ∧ ∀ N : ℕ, ∃ ε₀ > 0,
    ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}, FL K dl (7 * K) ε N X Y V →
      Hy ε K dl N X (1 / 1000) dl ∧
      (∀ n ≤ N, ∀ r ∈ Icc 0 dl, 0 ≤ ll ε K dl X n r ∧
        ll ε K dl X n r ≤ cp * (((1 + dl) ^ n - 1) / dl) * r ∧
        Real.exp (-(17 / 20) * ll ε K dl X n r) ≤
          (1 + κ * (((1 + dl) ^ n - 1) / dl) * r) ^ (-(11 / 10) : ℝ)) ∧
      ∀ r ∈ Icc 0 dl, ∀ b, xs K dl N b ≠ 0 → ‖X r b‖ ≤ 6 * K := by
  obtain ⟨K, c₂, hK, hc₂, hprof⟩ := profile_int
  have hK0 : 0 < K := by linarith
  obtain ⟨cp, κ, CI, hcp, hκ, hCI, hgro⟩ := gro K c₂ hK hc₂ hprof
  obtain ⟨C₁, v, hC₁, hv, hdens⟩ := ring_dens K hK
  obtain ⟨CT, hCT, hring⟩ := ring_T v C₁ (6 * K) hv hC₁ (by linarith)
  have hμ := mu_pos
  have hμ1 := mu_lt_one
  set ν : ℝ := (1 + mu) / 2 with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν < 1 := by rw [hν]; linarith
  have hμν : mu < ν := by rw [hν]; linarith
  have hlog : 0 < Real.log (ν / mu) := Real.log_pos ((one_lt_div hμ).2 hμν)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set CE : ℝ := 2 * CT * (CI * (2 / (1 - ν))) with hCE
  have h1ν : 0 < 1 - ν := by linarith
  have hCE0 : 0 < CE := by positivity
  set dl : ℝ := min 1 (min (Real.log (ν / mu) / (cp * CI / 20)) (min (Real.log 2 / (2 * (cp * CI)))
    (1 / (12000 * CE)))) with hdl
  have hdl0 : 0 < dl := by
    rw [hdl]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hd1 : dl ≤ 1 := min_le_left _ _
  have hd2 : cp * CI / 20 * dl ≤ Real.log (ν / mu) := by
    have : dl ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hd3 : 2 * (cp * CI) * dl ≤ Real.log 2 := by
    have : dl ≤ _ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hd4 : 6 * (CE * dl) ≤ 1 / 2000 := by
    have : dl ≤ _ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  clear_value dl
  refine ⟨K, dl, cp, κ, hK, hdl0, hd1, hcp, hκ, fun N ↦ ?_⟩
  set ε₁ : ℝ := 1 / 1000 * (1 / 4 * ((2 : ℝ) ^ N)⁻¹ ^ 2 *
        Real.exp (-2 * (cp * (((1 + dl) ^ N - 1) / dl)))) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  refine ⟨√ε₁, Real.sqrt_pos.2 hε₁0, fun ε hε hεs X Y V F ↦ ?_⟩
  have hε2 : ε ^ 2 ≤ ε₁ := by
    calc ε ^ 2 ≤ √ε₁ ^ 2 := by gcongr
      _ = ε₁ := Real.sq_sqrt hε₁0.le
  have hM : 0 < 7 * K := by positivity
  have hG := hgro F hdl0 hd1 hε hε2
  have hsz : ∀ s₁, 0 < s₁ → s₁ ≤ dl → Hy ε K dl N X (1 / 1000) s₁ → ∀ m < N, ∀ r ∈ Icc 0 s₁,
      ((2 : ℝ) ^ m)⁻¹ * Real.exp (2 * ll ε K dl X m r) ≤ 1 := by
    intro s₁ hs hs' H m hm r hr
    have h1 := ((hG s₁ hs hs' H m hm.le).2 0 (Nat.zero_le _) r hr).2
    have h2 : ll ε K dl X 0 r = 0 := by simp [ll, SS]
    rw [h2, zero_add, Nat.sub_zero] at h1
    have e2 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [inv_mul_le_iff₀ (by positivity), mul_one, e2]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_right hd3 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hsize : ∀ s₁, 0 < s₁ → s₁ ≤ dl → Hy ε K dl N X (1 / 1000) s₁ → ∀ r ∈ Icc 0 s₁, ∀ b,
      xs K dl N b ≠ 0 → ‖X r b‖ ≤ 6 * K := by
    intro s₁ hs hs' H r hr b hb
    obtain ⟨m, hm, hmb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    have hm' := Finset.mem_range.1 hm
    have hR := xi_ring hK0 hmb
    have h1 := ((H r hr m hm' b hR).pos hK (by norm_num) le_rfl
      ((hG s₁ hs hs' H m hm'.le).1 r hr).2.1 hR).2.2
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (hsz s₁ hs hs' H m hm' r hr)
  have hImp : ∀ s₁, 0 < s₁ → s₁ ≤ dl → Hy ε K dl N X (1 / 1000) s₁ → Hy ε K dl N X (1 / 2000) s₁ :=
      by
    intro s₁ hs hs' H r hr n hn b hb
    have hG' := hG s₁ hs hs' H
    have hgd : ∀ r ∈ Icc 0 s₁, Gd K dl (7 * K) N X r := fun r hr b hb ↦
      (hsize s₁ hs hs' H r hr b hb).trans_lt (by linarith)
    set e : ℝ → ℝ := er (2 * CT) ε K dl N X n with he
    have hlc : ∀ n, Continuous (ll ε K dl X n) := fun n ↦
      continuous_iff_continuousAt.2 fun s ↦ (F.ll_deriv hK0 hε n s).continuousAt
    have hec : Continuous e := by
      have h1 : Continuous fun r ↦ ∑ m ∈ Finset.range N, (1 + dl) ^ m * mu ^ ((n - m) + (m - n)) *
          Real.exp (-(9 / 10) * ll ε K dl X m r + 1 / 20 * ll ε K dl X n r) := by
        refine continuous_finsetSum _ fun m _ ↦ ?_
        have h2 := hlc m
        have h3 := hlc n
        fun_prop
      exact h1.const_mul (2 * CT)
    set P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, e t with hP
    have hPd : ∀ s, HasDerivAt P (e s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hec.intervalIntegrable _ _)
        (hec.stronglyMeasurableAtFilter _ _) hec.continuousAt
    -- pointwise error bound
    have hterm : ∀ m < N, ∀ t ∈ Icc 0 s₁,
        mu ^ ((n - m) + (m - n)) * Real.exp (-(9 / 10) * ll ε K dl X m t + 1 / 20 *
            ll ε K dl X n t) ≤
        ν ^ ((n - m) + (m - n)) * Real.exp (-(17 / 20) * ll ε K dl X m t) := by
      intro m hm t ht
      rcases le_total n m with h | h
      · have h1 := ((hG' m hm.le).2 n h t ht).1
        have h2 : mu ^ ((n - m) + (m - n)) ≤ ν ^ ((n - m) + (m - n)) := by gcongr
        have h3 : Real.exp (-(9 / 10) * ll ε K dl X m t + 1 / 20 * ll ε K dl X n t) ≤
          Real.exp (-(17 / 20) * ll ε K dl X m t) := Real.exp_le_exp.2 (by linarith)
        gcongr
      · have h1 := ((hG' n hn.le).2 m h t ht).2
        have e1 : (n - m) + (m - n) = n - m := by omega
        rw [e1]
        have h2 : Real.exp (-(9 / 10) * ll ε K dl X m t + 1 / 20 * ll ε K dl X n t) ≤
            (ν / mu) ^ (n - m) * Real.exp (-(17 / 20) * ll ε K dl X m t) := by
          rw [← Real.exp_log (by positivity : 0 < ν / mu), ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h3 := mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg (n - m)
              : (0 : ℝ) ≤ (n - m : ℕ))
          nlinarith
        calc _ ≤ mu ^ (n - m) * ((ν / mu) ^ (n - m) * Real.exp (-(17 / 20) * ll ε K dl X m t)) := by
              gcongr
          _ = _ := by rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hμ.ne']
    have hPb : P r ≤ CE * dl := by
      have hr' : ∀ t ∈ Icc 0 r, t ∈ Icc 0 s₁ := fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩
      have hc1 : ∀ m, Continuous fun t ↦ (1 + dl) ^ m * Real.exp (-(17 / 20) * ll ε K dl X m t) :=
        fun m ↦ continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hlc m)))
      have h1 : P r ≤ ∫ t in (0 : ℝ)..r, 2 * CT * ∑ m ∈ Finset.range N, ν ^ ((n - m) + (m - n)) *
          ((1 + dl) ^ m * Real.exp (-(17 / 20) * ll ε K dl X m t)) := by
        refine intervalIntegral.integral_mono_on hr.1 (hec.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (continuous_const.mul (continuous_finsetSum _ fun m _ ↦
            continuous_const.mul (hc1 m))) _ _) fun t ht ↦ ?_
        rw [he, er]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_) (by positivity)
        have h2 := hterm m (Finset.mem_range.1 hm) t (hr' t ht)
        calc _ = (1 + dl) ^ m * (mu ^ ((n - m) + (m - n)) *
              Real.exp (-(9 / 10) * ll ε K dl X m t + 1 / 20 * ll ε K dl X n t)) := by ring
          _ ≤ (1 + dl) ^ m * (ν ^ ((n - m) + (m - n)) * Real.exp (-(17 / 20) * ll ε K dl X m t)) :=
              by
              gcongr
          _ = _ := by ring
      refine h1.trans ?_
      have hii : ∀ m ∈ Finset.range N, IntervalIntegrable (fun t ↦ ν ^ ((n - m) + (m - n)) *
          ((1 + dl) ^ m * Real.exp (-(17 / 20) * ll ε K dl X m t))) volume 0 r := fun m _ ↦
        (continuous_const.mul (hc1 m)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hii]
      simp only [intervalIntegral.integral_const_mul]
      have h3 : ∑ m ∈ Finset.range N, ν ^ ((n - m) + (m - n)) *
          (∫ t in (0 : ℝ)..r, (1 + dl) ^ m * Real.exp (-(17 / 20) * ll ε K dl X m t)) ≤
          ∑ m ∈ Finset.range N, ν ^ ((n - m) + (m - n)) * (CI * dl) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have h4 := ((hG' m (Finset.mem_range.1 hm).le).1 r hr).2.2.2.2
        have h6 : (0 : ℝ) ≤ ν ^ ((n - m) + (m - n)) := by positivity
        simp only [intervalIntegral.integral_const_mul] at h4 ⊢
        exact mul_le_mul_of_nonneg_left h4 h6
      simp only [intervalIntegral.integral_const_mul] at h3 ⊢
      rw [← Finset.sum_mul] at h3
      have h5 := mul_le_mul_of_nonneg_right (dist_sum ν hν0 hν1 N n) (by positivity : 0 ≤ CI * dl)
      calc _ ≤ 2 * CT * (2 / (1 - ν) * (CI * dl)) := by
            refine mul_le_mul_of_nonneg_left (h3.trans h5) (by positivity)
        _ = CE * dl := by rw [hCE]; ring
    have hP0 : P 0 = 0 := by simp [hP]
    have hPn : 0 ≤ P r := by
      refine intervalIntegral.integral_nonneg hr.1 fun t _ ↦ ?_
      have : 0 ≤ 1 + dl := by linarith
      rw [he, er]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ by positivity)
    -- velocity gradient along the trajectory
    have hDD : ∀ r' ∈ Icc 0 r, ∀ t, |t| ≤ |X r' b 2| → ∀ i j,
        |DD V r' (vs (X r' b) t) i j - SS ε K dl X n r' * Ds i j| ≤ e r' := by
      intro r' hr' t ht i j
      have hr1 : r' ∈ Icc 0 s₁ := ⟨hr'.1, hr'.2.trans hr.2⟩
      have hln := ((hG' n hn.le).1 r' hr1).2.1
      obtain ⟨p1, -, p3⟩ := (H r' hr1 n hn b hb).pos hK (by norm_num) le_rfl hln hb
      obtain ⟨n1, n2⟩ := vs_norm (X r' b) t ht
      set x := vs (X r' b) t with hx
      have hx2 := n2.trans p3
      have hx1 : ((2 : ℝ) ^ n)⁻¹ * Real.exp (-ll ε K dl X n r') / 4 ≤ ‖x‖ := by
        refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
        rw [norm_sq_rr, n1]
        have := sq_nonneg (x 2)
        linarith
      rw [F.DD_DR hK0 hM hε (hgd r' hr1), F.DR_sum hK0 hε, SS, ← sum_ite_range _ hn.le, he, er,
        Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm' := Finset.mem_range.1 hm
      have hlm := ((hG' m hm'.le).1 r' hr1).2.1
      have hdn := fun k hk ↦ hdens F hdl0.le m r' _ (1 / 1000)
          (by norm_num) le_rfl hlm (H r' hr1 m hm') k hk
      have hT := fun a c k hk ↦ hring ε hε a c m n ((1 + dl) ^ m) _ _ _ (by positivity) hlm hln
        (hdn k hk).1 (hdn k hk).2 x hx1 hx2
      set E := (1 + dl) ^ m * mu ^ ((n - m) + (m - n)) *
        Real.exp (-(9 / 10) * ll ε K dl X m r' + 1 / 20 * ll ε K dl X n r') with hE
      have hE0 : 0 ≤ CT * E := by
        have : 0 ≤ 1 + dl := by linarith
        positivity
      by_cases hmn : m < n
      · rw [ite_eq_left hmn, ← F.DR0 hK0 hε m r' i j]
        have e1 : (n - m) + (m - n) = n - m := by omega
        rw [e1] at hE
        have hT' := fun a c k hk ↦ (hT a c k hk).1 hmn
        simp only [← hE] at hT'
        have t1 := hT' 2 j 0 (by decide)
        have t2 := hT' 2 j 1 (by decide)
        have t3 := hT' 0 j 0 (by decide)
        have t4 := hT' 1 j 1 (by decide)
        rw [abs_le] at t1 t2 t3 t4 ⊢
        unfold DR
        fin_cases i <;> simp <;> constructor <;> linarith
      · rw [ite_eq_right hmn, zero_mul, sub_zero]
        have e1 : (n - m) + (m - n) = m - n := by omega
        rw [e1] at hE
        have hT' := fun a c k hk ↦ (hT a c k hk).2 (not_lt.1 hmn)
        simp only [← hE] at hT'
        have t1 := hT' 2 j 0 (by decide)
        have t2 := hT' 2 j 1 (by decide)
        have t3 := hT' 0 j 0 (by decide)
        have t4 := hT' 1 j 1 (by decide)
        rw [abs_le] at t1 t2 t3 t4 ⊢
        unfold DR
        fin_cases i <;> simp <;> constructor <;> linarith
    obtain ⟨e1, e2, e3, e4, e5⟩ := F.evo b 0 r hr.1 (SS ε K dl X n) e (ll ε K dl X n) P
      (fun r' hr' ↦ ((hG' n hn.le).1 r' ⟨hr'.1, hr'.2.trans hr.2⟩).1)
      (fun r' _ ↦ F.ll_deriv hK0 hε n r') (fun r' _ ↦ hPd r') hDD
    refine (F.Bt_zero n b).next e1 e2 e3 e4 e5 (by rw [hP0]; linarith) ?_
    rw [ll_zero, hP0]
    simp only [sub_zero, zero_add, sub_self, abs_zero, mul_zero, add_zero]
    linarith
  have hfin := F.close hK0 hε hdl0.le hImp
  refine ⟨hfin, fun n hn r hr ↦ ?_, hsize dl hdl0 le_rfl hfin⟩
  obtain ⟨-, a, b, c, -⟩ := (hG dl hdl0 le_rfl hfin n hn).1 r hr
  exact ⟨a, b, c⟩

private theorem interp {t A B θ : ℝ} (h0 : 0 ≤ t) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h1 : t ≤ A)
    (h2 : t ≤ B) :
    t ≤ A ^ (1 - θ) * B ^ θ := by
  rcases h0.eq_or_lt with h | h
  · rw [← h] at h1 h2 ⊢; positivity
  · calc t = t ^ (1 - θ) * t ^ θ := by rw [← Real.rpow_add h]; simp
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h0 h1 (by linarith)) (Real.rpow_le_rpow h0 h2 hθ)
        (by positivity) (Real.rpow_nonneg (h0.trans h1) _)

/-- uniform spatial Hölder regularity of the vorticity away from the initial time -/
private theorem space_reg (K dl κ : ℝ) (cp : ℝ) (hK : 1 ≤ K) (hdl : 0 < dl) (_hdl1 : dl ≤ 1)
    (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ s₀, 0 < s₀ → ∃ Cs, 0 ≤ Cs ∧ ∀ {M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³}
      {V : ℝ³ × ℝ → ℝ³}, FL K dl M ε N X Y V → Hy ε K dl N X (1 / 1000) dl →
      (∀ n ≤ N, ∀ r ∈ Icc 0 dl, 0 ≤ ll ε K dl X n r ∧
        ll ε K dl X n r ≤ cp * (((1 + dl) ^ n - 1) / dl) * r ∧
        Real.exp (-(17 / 20) * ll ε K dl X n r) ≤
          (1 + κ * (((1 + dl) ^ n - 1) / dl) * r) ^ (-(11 / 10) : ℝ)) →
      ∀ s ∈ Icc s₀ dl, ∀ i : Fin 3, i ≠ 2 → (∀ y, |ff (xs K dl N) Y i s y| ≤ Cs) ∧
        ∀ y y', |ff (xs K dl N) Y i s y - ff (xs K dl N) Y i s y'| ≤ Cs * ‖y - y'‖ ^ γ := by
  obtain ⟨C₁, v, hC₁, hv, hdens⟩ := ring_dens K hK
  have hK0 : 0 < K := by linarith
  have hlg : 0 < Real.log (1 + dl) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set θ : ℝ := min (3 / 20) (9 * Real.log (1 + dl) / (20 * Real.log 2)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 3 / 20 := min_le_left _ _
  have hθ2 : θ / 9 * Real.log 2 ≤ Real.log (1 + dl) / 20 := by
    have : θ ≤ _ := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set q : ℝ := Real.exp (-(Real.log (1 + dl) / 20)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨θ / 9, by positivity, by linarith, fun s₀ hs₀ ↦ ?_⟩
  set c₃ : ℝ := min 1 (κ * s₀ / dl) with hc₃
  have hc₃0 : 0 < c₃ := lt_min one_pos (by positivity)
  set Cd : ℝ := c₃ ^ (-(11 / 10) : ℝ) with hCd
  have hCd0 : 0 < Cd := by positivity
  refine ⟨2 * C₁ * Cd * (1 / (1 - q)), by have : 0 < 1 - q := by linarith
                                          positivity, ?_⟩
  intro M ε N X Y V F H hll s hs i hi
  have hs' : s ∈ Icc 0 dl := ⟨hs₀.le.trans hs.1, hs.2⟩
  have hA : ∀ n, 0 < (1 + dl) ^ n := fun n ↦ by positivity
  -- decay of the amplitudes
  have hdec : ∀ n < N, (1 + dl) ^ n * Real.exp (-(17 / 20) * ll ε K dl X n s) *
      ((2 : ℝ) ^ n) ^ (θ / 9) ≤ Cd * q ^ n := by
    intro n hn
    have h1 := (hll n hn.le s hs').2.2
    have h2 : c₃ * (1 + dl) ^ n ≤ 1 + κ * (((1 + dl) ^ n - 1) / dl) * s := by
      have h3 : (0 : ℝ) ≤ (1 + dl) ^ n - 1 := by
        have : (1 : ℝ) ≤ (1 + dl) ^ n := one_le_pow₀ (by linarith)
        linarith
      have h4 : c₃ * ((1 + dl) ^ n - 1) ≤ κ * s₀ / dl * ((1 + dl) ^ n - 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h3
      have h5 : κ * s₀ / dl * ((1 + dl) ^ n - 1) ≤ κ * (((1 + dl) ^ n - 1) / dl) * s := by
        calc _ = κ * (((1 + dl) ^ n - 1) / dl) * s₀ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hs.1 (by positivity)
      have h6 : c₃ ≤ 1 := min_le_left _ _
      linarith
    have h3 : Real.exp (-(17 / 20) * ll ε K dl X n s) ≤ Cd * ((1 + dl) ^ n) ^ (-(11 / 10) : ℝ) := by
      refine h1.trans ?_
      rw [hCd, ← Real.mul_rpow hc₃0.le (hA n).le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
    have hA' : (1 + dl) ^ n = Real.exp (n * Real.log (1 + dl)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h2' : ((2 : ℝ) ^ n) = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    calc (1 + dl) ^ n * Real.exp (-(17 / 20) * ll ε K dl X n s) * ((2 : ℝ) ^ n) ^ (θ / 9) ≤
          (1 + dl) ^ n * (Cd * ((1 + dl) ^ n) ^ (-(11 / 10) : ℝ)) * ((2 : ℝ) ^ n) ^ (θ / 9) := by
          gcongr
      _ = Cd * ((1 + dl) ^ n * ((1 + dl) ^ n) ^ (-(11 / 10) : ℝ) * ((2 : ℝ) ^ n) ^ (θ / 9)) :=
          by ring
      _ ≤ Cd * q ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ hCd0.le
          rw [hA', h2', hq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hθ2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          nlinarith
  have hsum : ∀ y, ff (xs K dl N) Y i s y = ∑ n ∈ Finset.range N,
      ff (xi K dl n) Y i s y := fun y ↦ by
    simp only [ff, xs, Finset.mul_sum]
  have hg : ∑ n ∈ Finset.range N, q ^ n ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, one_div, neg_sub, neg_sub, div_eq_mul_inv]
    have : 0 < (1 - q)⁻¹ := inv_pos.2 (by linarith)
    have := pow_pos hq0 N
    nlinarith
  have hD : ∀ n < N, _ := fun n hn ↦ (hdens F hdl.le n s _ (1 / 1000) (by norm_num) le_rfl
    (hll n hn.le s hs').1 (H s hs' n hn) i hi).1
  constructor
  · intro y
    rw [hsum]
    calc |∑ n ∈ Finset.range N, ff (xi K dl n) Y i s y| ≤
          ∑ n ∈ Finset.range N, 2 * C₁ * Cd * q ^ n := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          have hn' := Finset.mem_range.1 hn
          refine ((hD n hn').bdd y).trans ?_
          have h1 := hdec n hn'
          have h2 := (hll n hn'.le s hs').1
          have h3 : Real.exp (-ll ε K dl X n s) ≤ Real.exp (-(17 / 20) * ll ε K dl X n s) :=
            Real.exp_le_exp.2 (by linarith)
          have h4 : 1 ≤ ((2 : ℝ) ^ n) ^ (θ / 9) :=
            Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
          have h5 := hA n
          calc C₁ * (1 + dl) ^ n * Real.exp (-ll ε K dl X n s) ≤
                C₁ * ((1 + dl) ^ n * Real.exp (-(17 / 20) * ll ε K dl X n s) *
                  ((2 : ℝ) ^ n) ^ (θ / 9)) := by
                rw [mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ hC₁.le
                exact (mul_le_mul_of_nonneg_left h3 h5.le).trans
                  (le_mul_of_one_le_right (by positivity) h4)
            _ ≤ C₁ * (Cd * q ^ n) := by gcongr
            _ ≤ _ := by
                have : 0 ≤ C₁ * (Cd * q ^ n) := by positivity
                linarith
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  · intro y y'
    rw [hsum, hsum, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.range N, (ff (xi K dl n) Y i s y - ff (xi K dl n) Y i s y')| ≤
          ∑ n ∈ Finset.range N, 2 * C₁ * Cd * q ^ n * ‖y - y'‖ ^ (θ / 9) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          have hn' := Finset.mem_range.1 hn
          have h1 := hdec n hn'
          have h2 := (hll n hn'.le s hs').1
          have h5 := hA n
          set l := ll ε K dl X n s with hl
          have b1 : |ff (xi K dl n) Y i s y - ff (xi K dl n) Y i s y'| ≤
              2 * (C₁ * (1 + dl) ^ n) * Real.exp (-l) := by
            refine (abs_sub _ _).trans ((add_le_add ((hD n hn').bdd y) ((hD n hn').bdd y')).trans
              (le_of_eq ?_))
            ring
          have b2 := (hD n hn').hol y y'
          have hd0 : 0 ≤ ‖y - y'‖ := norm_nonneg _
          have b3 : |ff (xi K dl n) Y i s y - ff (xi K dl n) Y i s y'| ≤
              2 * (C₁ * (1 + dl) ^ n) * (((2 : ℝ) ^ n) ^ (1 / 9 : ℝ) * ‖y - y'‖ ^ (1 / 9 : ℝ)) := by
            refine b2.trans ?_
            have : 0 ≤ C₁ * (1 + dl) ^ n * (((2 : ℝ) ^ n) ^ (1 / 9 : ℝ) * ‖y - y'‖ ^ (1 / 9 : ℝ)) :=
                by
              positivity
            linarith
          refine (interp (abs_nonneg _) hθ0.le (by linarith) b1 b3).trans ?_
          have ha : 0 ≤ 2 * (C₁ * (1 + dl) ^ n) := by positivity
          have e3 : (2 * (C₁ * (1 + dl) ^ n) * Real.exp (-l)) ^ (1 - θ) =
              (2 * (C₁ * (1 + dl) ^ n)) ^ (1 - θ) * Real.exp (-l * (1 - θ)) := by
            rw [Real.mul_rpow ha (Real.exp_pos _).le, ← Real.exp_mul]
          have e4 : (2 * (C₁ * (1 + dl) ^ n) *
              (((2 : ℝ) ^ n) ^ (1 / 9 : ℝ) * ‖y - y'‖ ^ (1 / 9 : ℝ))) ^ θ =
              (2 * (C₁ * (1 + dl) ^ n)) ^ θ * (((2 : ℝ) ^ n) ^ (θ / 9) * ‖y - y'‖ ^ (θ / 9)) := by
            rw [Real.mul_rpow ha (by positivity),
              Real.mul_rpow (x := ((2 : ℝ) ^ n) ^ (1 / 9 : ℝ)) (y := ‖y - y'‖ ^ (1 / 9 : ℝ))
                (by positivity) (by positivity),
              ← Real.rpow_mul (x := (2 : ℝ) ^ n) (by positivity), ← Real.rpow_mul hd0,
              show 1 / 9 * θ = θ / 9 by ring]
          rw [e3, e4]
          have e1 : (2 * (C₁ * (1 + dl) ^ n)) ^ (1 - θ) * (2 * (C₁ * (1 + dl) ^ n)) ^ θ =
              2 * (C₁ * (1 + dl) ^ n) := by
            rw [← Real.rpow_add (by positivity)]; simp
          have e2 : Real.exp (-l * (1 - θ)) ≤ Real.exp (-(17 / 20) * l) :=
            Real.exp_le_exp.2 (by nlinarith)
          calc _ = ((2 * (C₁ * (1 + dl) ^ n)) ^ (1 - θ) * (2 * (C₁ * (1 + dl) ^ n)) ^ θ) *
                Real.exp (-l * (1 - θ)) * (((2 : ℝ) ^ n) ^ (θ / 9) * ‖y - y'‖ ^ (θ / 9)) := by ring
            _ ≤ (2 * (C₁ * (1 + dl) ^ n)) * Real.exp (-(17 / 20) * l) *
                (((2 : ℝ) ^ n) ^ (θ / 9) * ‖y - y'‖ ^ (θ / 9)) := by rw [e1]; gcongr
            _ = 2 * C₁ * ((1 + dl) ^ n * Real.exp (-(17 / 20) * l) * ((2 : ℝ) ^ n) ^ (θ / 9)) *
                ‖y - y'‖ ^ (θ / 9) := by ring
            _ ≤ 2 * C₁ * (Cd * q ^ n) * ‖y - y'‖ ^ (θ / 9) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; gcongr

private theorem Tp_sup {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (W : ℝ) (hW : 0 ≤ W) : ∃ C,
    0 < C ∧ ∀ ε > 0,
    ∀ i j : Fin 3, ∀ (g : ℝ³ → ℝ) (M : ℝ), Dens γ M M W g → ∀ x, |Tp ε i j g x| ≤ C * M := by
  obtain ⟨C, hC, h⟩ := T_main γ 1 W hγ hγ1 one_pos le_rfl hW
  refine ⟨C, hC, fun ε hε i j g M hg x ↦ ?_⟩
  have h1 := (h ε hε i j g M M 1 1 one_pos le_rfl (by simp) (by simpa using hg)).1 x
  simp only [Real.one_rpow, mul_one] at h1
  exact h1

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.ff_supp (F : FL K dl M ε N X Y V) {s ρ : ℝ} (h : ∀ b,
    xs K dl N b ≠ 0 → ‖X s b‖ ≤ ρ)
    (i : Fin 3) (y : ℝ³) (hy : ρ < ‖y‖) : ff (xs K dl N) Y i s y = 0 := by
  by_contra h1
  have h2 := h _ (right_ne_zero_of_mul h1)
  rw [F.XY] at h2
  linarith

/-- the velocity times the density, by rotational symmetry -/
private theorem FL.Vxi (F : FL K dl M ε N X Y V) (s : ℝ) (y : ℝ³) :
    V (y, s) 0 * xs K dl N (Y s y) = DD V s y 1 1 * ff (xs K dl N) Y 0 s y -
      DD V s y 1 0 * ff (xs K dl N) Y 1 s y ∧
    V (y, s) 1 * xs K dl N (Y s y) = DD V s y 0 0 * ff (xs K dl N) Y 1 s y -
      DD V s y 0 1 * ff (xs K dl N) Y 0 s y := by
  have h1 := F.VJ s y
  have a0 := congrArg (fun y : ℝ³ ↦ y 0) h1
  have a1 := congrArg (fun y : ℝ³ ↦ y 1) h1
  simp only [DD_apply, Fin.sum_univ_three] at a0 a1
  simp [Jr] at a0 a1
  unfold ff
  constructor
  · linear_combination (-xs K dl N (Y s y)) * a1
  · linear_combination (xs K dl N (Y s y)) * a0

/-- uniform sup bounds for the velocity and its gradient -/
private theorem FL.sup (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε)
    {s γ Cs W CT : ℝ}
    (_hγ : 0 < γ) (_hγ1 : γ ≤ 1) (hW : W = (volume (closedBall (0 : ℝ³) (6 * K))).toReal)
    (hCT : ∀ ε > 0, ∀ i j : Fin 3, ∀ (g : ℝ³ → ℝ) (M : ℝ), Dens γ M M W g → ∀ x,
      |Tp ε i j g x| ≤ CT * M)
    (hg : Gd K dl M N X s) (h : ∀ b, xs K dl N b ≠ 0 → ‖X s b‖ ≤ 6 * K)
    (h1 : ∀ i : Fin 3, i ≠ 2 → (∀ y, |ff (xs K dl N) Y i s y| ≤ Cs) ∧
        ∀ y y', |ff (xs K dl N) Y i s y - ff (xs K dl N) Y i s y'| ≤ Cs * ‖y - y'‖ ^ γ) :
    (∀ x i, |V (x, s) i| ≤ 2 * (Cs * (kap + W))) ∧ ∀ x i j, |DD V s x i j| ≤ 2 * (CT * Cs) := by
  have hW0 : 0 ≤ W := by rw [hW]; exact ENNReal.toReal_nonneg
  have hC0 : 0 ≤ Cs := (abs_nonneg _).trans ((h1 0 (by decide)).1 0)
  have hd : ∀ i : Fin 3, i ≠ 2 → Dens γ Cs Cs W (ff (xs K dl N) Y i s) := fun i hi ↦
    ⟨(F.CCf (xs_CC dl hK N) i s).1.measurable, (h1 i hi).1, (h1 i hi).2,
      closedBall 0 (6 * K), measurableSet_closedBall, by
        rw [hW, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne], fun y hy ↦
        F.ff_supp h i y (by simpa using hy)⟩
  have hw : ∀ a (i : Fin 3), i ≠ 2 → ∀ x, |Wp ε a (ff (xs K dl N) Y i s) x| ≤ Cs * (kap + W) :=
    fun a i hi x ↦ Wp_sup hε a (hd i hi) hW0 x
  have ht : ∀ a b (i : Fin 3), i ≠ 2 → ∀ x, |Tp ε a b (ff (xs K dl N) Y i s) x| ≤ CT * Cs :=
    fun a b i hi x ↦ hCT ε hε a b _ _ (hd i hi) x
  constructor
  · intro x i
    obtain ⟨a, b, c⟩ := F.V_eul hK hM hε hg x
    have w0 := hw 2 0 (by decide) x
    have w1 := hw 2 1 (by decide) x
    have w2 := hw 0 0 (by decide) x
    have w3 := hw 1 1 (by decide) x
    have : 0 ≤ Cs * (kap + W) := (abs_nonneg _).trans w0
    rw [abs_le] at w0 w1 w2 w3 ⊢
    fin_cases i
    · change _ ≤ V (x, s) 0 ∧ V (x, s) 0 ≤ _; rw [a]; constructor <;> linarith
    · change _ ≤ V (x, s) 1 ∧ V (x, s) 1 ≤ _; rw [b]; constructor <;> linarith
    · change _ ≤ V (x, s) 2 ∧ V (x, s) 2 ≤ _; rw [c]; constructor <;> linarith
  · intro x i j
    rw [F.DD_DR hK hM hε hg]
    have w0 := ht 2 j 0 (by decide) x
    have w1 := ht 2 j 1 (by decide) x
    have w2 := ht 0 j 0 (by decide) x
    have w3 := ht 1 j 1 (by decide) x
    have : 0 ≤ CT * Cs := (abs_nonneg _).trans w0
    rw [abs_le] at w0 w1 w2 w3 ⊢
    unfold DR
    fin_cases i <;> simp <;> constructor <;> linarith

/-- time regularity of the vorticity -/
private theorem FL.time (F : FL K dl M ε N X Y V) (hdl1 : dl ≤ 1) {s₀ γ Cs CV CD : ℝ} (h0 : 0 < s₀)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hCs : 0 ≤ Cs) (hCV : 0 ≤ CV)
    (h1 : ∀ s ∈ Icc s₀ dl, ∀ i : Fin 3, i ≠ 2 → (∀ y, |ff (xs K dl N) Y i s y| ≤ Cs) ∧
        ∀ y y', |ff (xs K dl N) Y i s y - ff (xs K dl N) Y i s y'| ≤ Cs * ‖y - y'‖ ^ γ)
    (h2 : ∀ s ∈ Icc s₀ dl, (∀ x i, |V (x, s) i| ≤ CV) ∧ ∀ x i j, |DD V s x i j| ≤ CD)
    (s : ℝ) (hs : s ∈ Icc s₀ dl) (s' : ℝ) (hs' : s' ∈ Icc s₀ dl) (i : Fin 3) (hi : i ≠ 2) (y : ℝ³) :
    |ff (xs K dl N) Y i s y - ff (xs K dl N) Y i s' y| ≤
      (2 * (CD * Cs) + Cs * (3 * CV + 1)) * |s - s'| ^ γ := by
  have hCD : 0 ≤ CD := (abs_nonneg _).trans ((h2 s hs).2 0 0 0)
  set b := Y s y with hb
  have hy : X s b = y := F.XY s y
  have hc : ∀ i r, HasDerivAt (fun r ↦ X r b i) (V (X r b, r) i) r := fun i r ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r (F.Xd r b)
  have e1 : ∀ i, |X s b i - X s' b i| ≤ CV * |s - s'| := by
    intro i
    have := (convex_Icc s₀ dl).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hc i t).hasDerivWithinAt) (fun t ht ↦ (h2 t ht).1 (X t b) i) hs' hs
    simpa only [Real.norm_eq_abs] using this
  have e2 : ‖X s' b - y‖ ≤ 3 * (CV * |s - s'|) := by
    refine norm_le_three _ _ fun i ↦ ?_
    have := e1 i
    rw [abs_sub_comm, hy] at this
    simpa using this
  have hd0 : 0 ≤ |s - s'| := abs_nonneg _
  have hd1 : |s - s'| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have hd2 : |s - s'| ≤ |s - s'| ^ γ := by
    calc |s - s'| = |s - s'| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hγ.le hγ1
  have e3 : |X s b i * xs K dl N b - X s' b i * xs K dl N b| ≤ 2 * (CD * Cs) * |s - s'| := by
    have := (convex_Icc s₀ dl).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * (CD * Cs))
      (fun t _ ↦ ((hc i t).mul_const (xs K dl N b)).hasDerivWithinAt) (fun t ht ↦ ?_) hs' hs
    · simpa only [Real.norm_eq_abs] using this
    · obtain ⟨v0, v1⟩ := F.Vxi t (X t b)
      rw [F.YX] at v0 v1
      have p : ∀ a c (k : Fin 3), k ≠ 2 → |DD V t (X t b) a c * ff (xs K dl N) Y k t (X t b)| ≤
          CD * Cs := fun a c k hk ↦ by
        rw [abs_mul]
        exact mul_le_mul ((h2 t ht).2 _ _ _) ((h1 t ht k hk).1 _) (abs_nonneg _) hCD
      rw [Real.norm_eq_abs]
      fin_cases i
      · change |V (X t b, t) 0 * _| ≤ _
        rw [v0]
        have := p 1 1 0 (by decide)
        have := p 1 0 1 (by decide)
        exact (abs_sub _ _).trans (by linarith)
      · change |V (X t b, t) 1 * _| ≤ _
        rw [v1]
        have := p 0 0 1 (by decide)
        have := p 0 1 0 (by decide)
        exact (abs_sub _ _).trans (by linarith)
      · exact absurd rfl hi
  have e4 := (h1 s' hs' i hi).2 (X s' b) y
  have e5 : ff (xs K dl N) Y i s y = X s b i * xs K dl N b := by rw [ff, hy]
  have e6 : ff (xs K dl N) Y i s' (X s' b) = X s' b i * xs K dl N b := by rw [ff, F.YX]
  have e7 : ‖X s' b - y‖ ^ γ ≤ (3 * CV + 1) * |s - s'| ^ γ := by
    calc ‖X s' b - y‖ ^ γ ≤ ((3 * CV + 1) * |s - s'|) ^ γ := by
          refine Real.rpow_le_rpow (norm_nonneg _) (e2.trans ?_) hγ.le
          nlinarith
      _ = (3 * CV + 1) ^ γ * |s - s'| ^ γ := Real.mul_rpow (by positivity) hd0
      _ ≤ (3 * CV + 1) ^ (1 : ℝ) * |s - s'| ^ γ := by
          gcongr
          linarith
      _ = _ := by rw [Real.rpow_one]
  have e8 : ff (xs K dl N) Y i s y - ff (xs K dl N) Y i s' y =
      (X s b i * xs K dl N b - X s' b i * xs K dl N b) +
      (ff (xs K dl N) Y i s' (X s' b) - ff (xs K dl N) Y i s' y) := by rw [e5, e6]; ring
  rw [e8]
  refine (abs_add_le _ _).trans ?_
  have e9 := mul_le_mul_of_nonneg_left e7 hCs
  have e10 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 2 * (CD * Cs))
  calc _ ≤ 2 * (CD * Cs) * |s - s'| + Cs * ‖X s' b - y‖ ^ γ := add_le_add e3 e4
    _ ≤ _ := by linarith
end

private theorem param_deriv (q : ℝ³ → ℝ) (hq : CC q) (Φ : ℝ³ × ℝ → ℝ³ → ℝ)
    (Φ' : ℝ³ × ℝ → ℝ³ → (ℝ³ × ℝ) →L[ℝ] ℝ) (hc : Continuous fun p : (ℝ³ × ℝ) × ℝ³ ↦ Φ' p.1 p.2)
    (hd : ∀ z b, HasFDerivAt (fun z ↦ Φ z b) (Φ' z b) z) (hcb : ∀ z,
        Continuous (Φ z)) (z : ℝ³ × ℝ) :
    HasFDerivAt (fun z ↦ ∫ b, q b * Φ z b) (∫ b, q b • Φ' z b) z ∧
      Integrable fun b ↦ q b • Φ' z b := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod hq.2).exists_bound_of_continuousOn
    hc.continuousOn
  have hcz : ∀ z, Continuous (Φ' z) := fun z ↦ hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable fun b ↦ q b • Φ' z b :=
    (hq.1.smul (hcz z)).integrable_of_hasCompactSupport hq.2.smul_right
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun z b ↦ q b * Φ z b) (F' := fun z b ↦ q b • Φ' z b) (bound := fun b ↦ |q b| * C)
    (s := closedBall z 1) (closedBall_mem_nhds z one_pos)
    (Eventually.of_forall fun z ↦ (hq.1.mul (hcb z)).aestronglyMeasurable)
    ((hq.1.mul (hcb z)).integrable_of_hasCompactSupport hq.2.mul_right) hi.aestronglyMeasurable
    (Eventually.of_forall fun b z' hz' ↦ ?_) (hq.int.abs.mul_const C)
    (Eventually.of_forall fun b z' _ ↦ (hd z' b).const_mul (q b)), hi⟩
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h0 : q b = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (hC (z', b) ⟨hz', subset_tsupport q h0⟩) (abs_nonneg _)

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem FL.Xjoint (F : FL K dl M ε N X Y V) : Continuous fun p : ℝ × ℝ³ ↦ X p.1 p.2 := by
  obtain ⟨L, hL, -, hL2⟩ := F.Vbd
  refine continuous_prod_of_continuous_lipschitzWith (fun p : ℝ × ℝ³ ↦ X p.1 p.2) ⟨L, hL⟩
    (fun s ↦ F.Xc s) fun b ↦ ?_
  refine LipschitzWith.of_dist_le_mul fun s s' ↦ ?_
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (F.Xd t b).hasDerivWithinAt) (fun t _ ↦ hL2 _) (mem_univ s') (mem_univ s)
  rw [dist_eq_norm, dist_eq_norm]
  exact this

private theorem FL.lb_contDiff (F : FL K dl M ε N X Y V) (j : Fin 3) : ContDiff ℝ 1 (lb V j) := by
  have h1 : ∀ i : Fin 3, ContDiff ℝ 1 fun z ↦ V z i := fun i ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp F.Vcd
  have h2 : ∀ i : Fin 3, ContDiff ℝ 1 fun z : ℝ³ × ℝ ↦ z.1 i := fun i ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp contDiff_fst
  unfold lb
  fin_cases j
  · exact ((h1 2).mul (h2 0)).neg
  · exact ((h1 2).mul (h2 1)).neg
  · exact ((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1))

/-- the scalar potential of the regularised system -/
private noncomputable def QQ (ε : ℝ) (q : ℝ³ → ℝ) (Y : ℝ → ℝ³ → ℝ³) (V : ℝ³ × ℝ → ℝ³) (z : ℝ³ × ℝ)
    : ℝ :=
  ∑ j, Wp ε j (FF q Y V j z.2) z.1

/-- transport derivative of the Lamb vector -/
private noncomputable def GG (q : ℝ³ → ℝ) (Y : ℝ → ℝ³ → ℝ³) (V : ℝ³ × ℝ → ℝ³) (j : Fin 3) (s : ℝ)
    (y : ℝ³) : ℝ := fderiv ℝ (lb V j) (y, s) (V (y, s), 1) * q (Y s y)

set_option linter.flexible false in
private theorem FL.Q_deriv (F : FL K dl M ε N X Y V) (hK : 0 < K) (hε : 0 < ε) (z : ℝ³ × ℝ) :
    DifferentiableAt ℝ (QQ ε (xs K dl N) Y V) z ∧
    (∀ h, fderiv ℝ (QQ ε (xs K dl N) Y V) z (h, 0) =
      ∑ j, ∑ l, Tp ε j l (FF (xs K dl N) Y V j z.2) z.1 * h l) ∧
    fderiv ℝ (QQ ε (xs K dl N) Y V) z (0, 1) =
      ∑ j, (-(∑ l, Tp ε j l (fun y ↦ V (y, z.2) l * FF (xs K dl N) Y V j z.2 y) z.1) +
        Wp ε j (GG (xs K dl N) Y V j z.2) z.1) := by
  have hq := xs_CC dl hK N
  have hlc : ∀ j, Continuous (lb V j) := fun j ↦ (F.lb_contDiff j).continuous
  -- one component
  have key : ∀ j, ∃ A : (ℝ³ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : ℝ³ × ℝ ↦ Wp ε j (FF (xs K dl N) Y V j z.2) z.1) A z ∧
      (∀ h, A (h, 0) = ∑ l, Tp ε j l (FF (xs K dl N) Y V j z.2) z.1 * h l) ∧
      A (0, 1) = -(∑ l, Tp ε j l (fun y ↦ V (y, z.2) l * FF (xs K dl N) Y V j z.2 y) z.1) +
        Wp ε j (GG (xs K dl N) Y V j z.2) z.1 := by
    intro j
    let sR : ℝ³ → (ℝ³ × ℝ) →L[ℝ] ℝ³ := fun v ↦ (ContinuousLinearMap.snd ℝ ℝ³ ℝ).smulRight v
    have hsR : Continuous sR :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ³ × ℝ) ℝ³ (ContinuousLinearMap.snd ℝ ℝ³ ℝ)).continuous
    let hk : ℝ³ → ℝ³ →L[ℝ] ℝ := fun w ↦ ∑ l, HK ε j l w • (EuclideanSpace.proj l : ℝ³ →L[ℝ] ℝ)
    have hhk : Continuous hk :=
      continuous_finsetSum _ fun l _ ↦ (HK_continuous hε j l).smul continuous_const
    let pt : (ℝ³ × ℝ) × ℝ³ → ℝ³ × ℝ := fun p ↦ (X p.1.2 p.2, p.1.2)
    have hpt : Continuous pt := (F.Xjoint.comp ((continuous_snd.comp continuous_fst).prodMk
      continuous_snd)).prodMk (continuous_snd.comp continuous_fst)
    let Φ : ℝ³ × ℝ → ℝ³ → ℝ := fun z b ↦ NJ ε j (z.1 - X z.2 b) * lb V j (X z.2 b, z.2)
    let Φ' : ℝ³ × ℝ → ℝ³ → (ℝ³ × ℝ) →L[ℝ] ℝ := fun z b ↦
      NJ ε j (z.1 - X z.2 b) • ((fderiv ℝ (lb V j) (X z.2 b, z.2)).comp
        ((ContinuousLinearMap.inl ℝ ℝ³ ℝ).comp (sR (V (X z.2 b, z.2))) +
          (ContinuousLinearMap.inr ℝ ℝ³ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ))) +
      lb V j (X z.2 b, z.2) • ((hk (z.1 - X z.2 b)).comp
        (ContinuousLinearMap.fst ℝ ℝ³ ℝ - sR (V (X z.2 b, z.2))))
    have hX : Continuous fun p : (ℝ³ × ℝ) × ℝ³ ↦ X p.1.2 p.2 := continuous_fst.comp hpt
    have hw : Continuous fun p : (ℝ³ × ℝ) × ℝ³ ↦ p.1.1 - X p.1.2 p.2 :=
      (continuous_fst.comp continuous_fst).sub hX
    have hVp : Continuous fun p : (ℝ³ × ℝ) × ℝ³ ↦ sR (V (pt p)) :=
      hsR.comp (F.Vcd.continuous.comp hpt)
    have hc : Continuous fun p : (ℝ³ × ℝ) × ℝ³ ↦ Φ' p.1 p.2 := by
      refine Continuous.add ?_ ?_
      · refine ((NJ_continuous hε j).comp hw).smul ?_
        refine (((F.lb_contDiff j).continuous_fderiv one_ne_zero).comp hpt).clm_comp ?_
        exact (continuous_const.clm_comp hVp).add continuous_const
      · refine ((hlc j).comp hpt).smul ?_
        exact (hhk.comp hw).clm_comp (continuous_const.sub hVp)
    have hd : ∀ z b, HasFDerivAt (fun z ↦ Φ z b) (Φ' z b) z := by
      intro z b
      have h1 : HasFDerivAt (fun z : ℝ³ × ℝ ↦ X z.2 b) (sR (V (X z.2 b, z.2))) z := by
        have h2 := (F.Xd z.2 b).hasFDerivAt.comp z
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ³) (F := ℝ) (p := z))
        refine h2.congr_fderiv ?_
        ext w <;> simp [sR]
      have h3 : HasFDerivAt (fun z : ℝ³ × ℝ ↦ (X z.2 b, z.2))
          ((ContinuousLinearMap.inl ℝ ℝ³ ℝ).comp (sR (V (X z.2 b, z.2))) +
          (ContinuousLinearMap.inr ℝ ℝ³ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ)) z := by
        refine (h1.prodMk hasFDerivAt_snd).congr_fderiv ?_
        ext w <;> simp
      have h4 := HasFDerivAt.comp (g := NJ ε j) (f := fun z : ℝ³ × ℝ ↦ z.1 - X z.2 b) z
        (NJ_hasFDerivAt hε j _) (hasFDerivAt_fst.sub h1)
      have h5 := HasFDerivAt.comp (g := lb V j) (f := fun z : ℝ³ × ℝ ↦ (X z.2 b, z.2)) z
        ((F.lb_contDiff j).differentiable one_ne_zero _).hasFDerivAt h3
      exact h4.mul h5
    have hcb : ∀ z, Continuous (Φ z) := fun z ↦
      ((NJ_continuous hε j).comp (continuous_const.sub (F.Xc z.2))).mul
        ((hlc j).comp ((F.Xc z.2).prodMk continuous_const))
    obtain ⟨g1, g2⟩ := param_deriv (xs K dl N) hq Φ Φ' hc hd hcb z
    have hFj : ∀ s, CC (FF (xs K dl N) Y V j s) := by
      intro s
      have h1 := (F.CCY hq s).mul (u := fun y ↦ lb V j (y, s))
        ((hlc j).comp (continuous_id.prodMk continuous_const))
      have h2 : FF (xs K dl N) Y V j s = fun y ↦ lb V j (y, s) * xs K dl N (Y s y) :=
        funext fun y ↦ FF_lb _ j s y
      rw [h2]; exact h1
    have hGj : CC (GG (xs K dl N) Y V j z.2) :=
      (F.CCY hq z.2).mul (u := fun y ↦ fderiv ℝ (lb V j) (y, z.2) (V (y, z.2), 1))
        ((((F.lb_contDiff j).continuous_fderiv one_ne_zero).comp
          (continuous_id.prodMk continuous_const)).clm_apply
          ((F.Vcd.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const))
    refine ⟨_, g1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_), fun h ↦ ?_, ?_⟩
    · have h4 := F.push z.2 (xs K dl N) fun y ↦ NJ ε j (z.1 - y) * lb V j (y, z.2)
      refine Eq.trans ?_ h4.symm
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [FF_lb]; ring
    · rw [ContinuousLinearMap.integral_apply g2]
      have h4 := F.push z.2 (xs K dl N) fun y ↦ lb V j (y, z.2) * ∑ l, HK ε j l (z.1 - y) * h l
      have h5 : ∀ b, (xs K dl N b • Φ' z b) (h, 0) =
          xs K dl N b * (lb V j (X z.2 b, z.2) * ∑ l, HK ε j l (z.1 - X z.2 b) * h l) := by
        intro b
        simp [Φ', sR, hk, Fin.sum_univ_three]
        exact Or.inr (Or.inr (by rw [show ((0 : ℝ³), (0 : ℝ)) = 0 from rfl, map_zero]))
      simp only [h5]
      refine h4.trans ?_
      have hi := fun l ↦ (Tp_int hε j l (hFj z.2).int z.1).mul_const (h l)
      simp only [Fin.sum_univ_three, Tp, ← integral_mul_const]
      rw [(int_add3 (hi 0) (hi 1) (hi 2)).2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [FF_lb]; ring
    · rw [ContinuousLinearMap.integral_apply g2]
      have h4 := F.push z.2 (xs K dl N) fun y ↦
        NJ ε j (z.1 - y) * fderiv ℝ (lb V j) (y, z.2) (V (y, z.2), 1) -
          lb V j (y, z.2) * ∑ l, HK ε j l (z.1 - y) * V (y, z.2) l
      have h5 : ∀ b, (xs K dl N b • Φ' z b) (0, 1) = xs K dl N b *
          (NJ ε j (z.1 - X z.2 b) * fderiv ℝ (lb V j) (X z.2 b, z.2) (V (X z.2 b, z.2), 1) -
          lb V j (X z.2 b, z.2) * ∑ l, HK ε j l (z.1 - X z.2 b) * V (X z.2 b, z.2) l) := by
        intro b
        have h6 : ((ContinuousLinearMap.inl ℝ ℝ³ ℝ).comp (sR (V (X z.2 b, z.2))) +
          (ContinuousLinearMap.inr ℝ ℝ³ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ)) (0, 1) =
          (V (X z.2 b, z.2), 1) := by simp [sR]
        have h7 : (ContinuousLinearMap.fst ℝ ℝ³ ℝ - sR (V (X z.2 b, z.2))) (0, 1) =
          -V (X z.2 b, z.2) := by simp [sR]
        simp only [Φ', smul_apply, add_apply, ContinuousLinearMap.comp_apply, h6, h7, smul_eq_mul]
        rw [ContinuousLinearMap.map_neg]
        simp [hk, Fin.sum_univ_three]
        left; ring
      simp only [h5]
      refine h4.trans ?_
      have hi := fun l ↦ Tp_int hε j l ((hFj z.2).mul (F.Vc z.2 l)).int z.1
      have hj := Wp_int hε j hGj.int z.1
      simp only [Fin.sum_univ_three, Tp, Wp]
      obtain ⟨i1, i2⟩ := int_add3 (hi 0) (hi 1) (hi 2)
      rw [i2, ← integral_neg]
      refine Eq.trans ?_ (integral_add i1.neg hj)
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [FF_lb, GG]; ring
  choose A a1 a2 a3 using key
  have h1 : HasFDerivAt (QQ ε (xs K dl N) Y V) (∑ j, A j) z :=
    HasFDerivAt.fun_sum fun j _ ↦ a1 j
  refine ⟨h1.differentiableAt, fun h ↦ ?_, ?_⟩
  · rw [h1.fderiv]; simp only [FunLike.coe_sum, Finset.sum_apply, a2]
  · rw [h1.fderiv]; simp only [FunLike.coe_sum, Finset.sum_apply, a3]
end

private theorem UH.congr {S : Set ℝ} {γ : ℝ} {f g : ℕ → ℝ³ → ℝ → ℝ} (hg : UH S γ g)
    (h : ∀ k, ∀ s ∈ S, ∀ x, f k x s = g k x s) : UH S γ f := by
  obtain ⟨M, hM, H⟩ := hg
  refine ⟨M, hM, fun k s hs ↦ ⟨fun x ↦ ?_, fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
  · rw [h k s hs]; exact (H k s hs).1 x
  · rw [h k s hs, h k s hs]; exact (H k s hs).2.1 x x'
  · rw [h k s hs, h k s' hs']; exact (H k s hs).2.2 s' hs' x

/-- joint space-time regularity -/
private theorem UH.joint {S : Set ℝ} {γ : ℝ} {g : ℕ → ℝ³ → ℝ → ℝ} (hg : UH S γ g) (hγ : 0 ≤ γ) :
    ∃ M, 0 ≤ M ∧ ∀ k, ∀ z w : ℝ³ × ℝ, z.2 ∈ S → w.2 ∈ S → |g k z.1 z.2| ≤ M ∧
      |g k z.1 z.2 - g k w.1 w.2| ≤ M * ‖z - w‖ ^ γ := by
  obtain ⟨M, hM, H⟩ := hg
  refine ⟨2 * M, by positivity, fun k z w hz hw ↦ ⟨?_, ?_⟩⟩
  · have := (H k z.2 hz).1 z.1; linarith
  · have h1 := (H k z.2 hz).2.1 z.1 w.1
    have h2 := (H k z.2 hz).2.2 w.2 hw w.1
    have h3 : ‖z.1 - w.1‖ ^ γ ≤ ‖z - w‖ ^ γ :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le (z - w)) hγ
    have h4 : |z.2 - w.2| ^ γ ≤ ‖z - w‖ ^ γ :=
      Real.rpow_le_rpow (abs_nonneg _) (norm_snd_le (z - w)) hγ
    have h5 := mul_le_mul_of_nonneg_left h3 hM
    have h6 := mul_le_mul_of_nonneg_left h4 hM
    have h7 := abs_sub_le (g k z.1 z.2) (g k w.1 z.2) (g k w.1 w.2)
    linarith

private theorem st_decomp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : (ℝ³ × ℝ) →L[ℝ] G) (h : ℝ³) (r : ℝ) :
    A (h, r) = ∑ j, h j • A (EuclideanSpace.single j 1, 0) + r • A (0, 1) := by
  have h1 : ((h, r) : ℝ³ × ℝ) =
      ∑ j, h j • ((EuclideanSpace.single j (1 : ℝ) : ℝ³), (0 : ℝ)) + r • ((0 : ℝ³), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
  rw [h1, map_add, map_sum]
  simp only [map_smul]

private theorem op_real (A : (ℝ³ × ℝ) →L[ℝ] ℝ) (M : ℝ) (h1 : ∀ j, |A (EuclideanSpace.single j 1,
    0)| ≤ M)
    (h2 : |A (0, 1)| ≤ M) : ‖A‖ ≤ 4 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h2
  refine A.opNorm_le_bound (by positivity) fun z ↦ ?_
  obtain ⟨h, r⟩ := z
  rw [st_decomp A h r]
  have hh : ∀ j, |h j| ≤ ‖(h, r)‖ := fun j ↦ (coord_le h j).trans (norm_fst_le (h, r))
  have hr : |r| ≤ ‖(h, r)‖ := norm_snd_le (h, r)
  have t : ∀ a b : ℝ, |a| ≤ ‖(h, r)‖ → |b| ≤ M → |a * b| ≤ ‖(h, r)‖ * M := fun a b ha hb ↦ by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  simp only [Fin.sum_univ_three, smul_eq_mul, Real.norm_eq_abs]
  have t0 := abs_le.1 (t _ _ (hh 0) (h1 0))
  have t1 := abs_le.1 (t _ _ (hh 1) (h1 1))
  have t2 := abs_le.1 (t _ _ (hh 2) (h1 2))
  have t3 := abs_le.1 (t _ _ hr h2)
  rw [abs_le]
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

private theorem op_vec (A : (ℝ³ × ℝ) →L[ℝ] ℝ³) (M : ℝ)
    (h1 : ∀ i j, |A (EuclideanSpace.single j 1, 0) i| ≤ M)
    (h2 : ∀ i, |A (0, 1) i| ≤ M) : ‖A‖ ≤ 12 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h2 0)
  refine A.opNorm_le_bound (by positivity) fun z ↦ ?_
  have h3 : ∀ i, |A z i| ≤ 4 * M * ‖z‖ := fun i ↦
    (((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp A).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (op_real _ M (h1 i) (h2 i)) (norm_nonneg _))
  exact (norm_le_three _ _ h3).trans (le_of_eq (by ring))

private theorem UH.all {S : Set ℝ} {γ : ℝ} {ι : Type} [Finite ι] {g : ι → ℕ → ℝ³ → ℝ → ℝ}
    (hg : ∀ i, UH S γ (g i)) (hγ : 0 ≤ γ) :
    ∃ M, 0 ≤ M ∧ ∀ i k, ∀ z w : ℝ³ × ℝ, z.2 ∈ S → w.2 ∈ S → |g i k z.1 z.2| ≤ M ∧
      |g i k z.1 z.2 - g i k w.1 w.2| ≤ M * ‖z - w‖ ^ γ := by
  cases nonempty_fintype ι
  choose M hM H using fun i ↦ (hg i).joint hγ
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ ↦ hM i, fun i k z w hz hw ↦ ?_⟩
  have h1 : M i ≤ ∑ i, M i := Finset.single_le_sum (fun i _ ↦ hM i) (Finset.mem_univ i)
  obtain ⟨a, b⟩ := H i k z w hz hw
  exact ⟨a.trans h1, b.trans (mul_le_mul_of_nonneg_right h1 (by positivity))⟩

private theorem fam_vec {S : Set ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {V : ℕ → ℝ³ × ℝ → ℝ³}
    (h1 : ∀ i j, UH S γ fun k x s ↦ fderiv ℝ (V k) (x, s) (EuclideanSpace.single j 1, 0) i)
    (h2 : ∀ i, UH S γ fun k x s ↦ fderiv ℝ (V k) (x, s) (0, 1) i) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ z w : ℝ³ × ℝ, z.2 ∈ S → w.2 ∈ S → ‖fderiv ℝ (V k) z‖ ≤ C ∧
      ‖fderiv ℝ (V k) z - fderiv ℝ (V k) w‖ ≤ C * ‖z - w‖ ^ γ := by
  obtain ⟨M, hM, H⟩ := UH.all (fun p : Fin 3 × Fin 3 ↦ h1 p.1 p.2) hγ
  obtain ⟨M', hM', H'⟩ := UH.all h2 hγ
  refine ⟨12 * (M + M'), by positivity, fun k z w hz hw ↦ ⟨?_, ?_⟩⟩
  · refine op_vec _ _ (fun i j ↦ ?_) fun i ↦ ?_
    · have := (H (i, j) k z w hz hw).1; simp only at this; linarith
    · have := (H' i k z w hz hw).1; linarith
  · have hp : 0 ≤ ‖z - w‖ ^ γ := by positivity
    refine (op_vec _ ((M + M') * ‖z - w‖ ^ γ) (fun i j ↦ ?_) fun i ↦ ?_).trans (le_of_eq (by ring))
    · have := (H (i, j) k z w hz hw).2
      have h3 := mul_nonneg hM' hp
      simp only [sub_apply, PiLp.sub_apply] at this ⊢
      linarith
    · have := (H' i k z w hz hw).2
      have h3 := mul_nonneg hM hp
      simp only [sub_apply, PiLp.sub_apply] at this ⊢
      linarith

private theorem fam_real {S : Set ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {Q : ℕ → ℝ³ × ℝ → ℝ}
    (h1 : ∀ j, UH S γ fun k x s ↦ fderiv ℝ (Q k) (x, s) (EuclideanSpace.single j 1, 0))
    (h2 : UH S γ fun k x s ↦ fderiv ℝ (Q k) (x, s) (0, 1)) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ z w : ℝ³ × ℝ, z.2 ∈ S → w.2 ∈ S → ‖fderiv ℝ (Q k) z‖ ≤ C ∧
      ‖fderiv ℝ (Q k) z - fderiv ℝ (Q k) w‖ ≤ C * ‖z - w‖ ^ γ := by
  obtain ⟨M, hM, H⟩ := UH.all h1 hγ
  obtain ⟨M', hM', H'⟩ := h2.joint hγ
  refine ⟨4 * (M + M'), by positivity, fun k z w hz hw ↦ ⟨?_, ?_⟩⟩
  · refine op_real _ _ (fun j ↦ ?_) ?_
    · have := (H j k z w hz hw).1; linarith
    · have := (H' k z w hz hw).1; linarith
  · have hp : 0 ≤ ‖z - w‖ ^ γ := by positivity
    refine (op_real _ ((M + M') * ‖z - w‖ ^ γ) (fun j ↦ ?_) ?_).trans (le_of_eq (by ring))
    · have := (H j k z w hz hw).2
      have h3 := mul_nonneg hM' hp
      simp only [sub_apply] at this ⊢
      linarith
    · have := (H' k z w hz hw).2
      have h3 := mul_nonneg hM hp
      simp only [sub_apply] at this ⊢
      linarith

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

private theorem proj_ap (i : Fin 3) (v : ℝ³) : (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) v = v i := rfl

/-- the material acceleration -/
private noncomputable def ac (V : ℝ³ × ℝ → ℝ³) (s : ℝ) (y : ℝ³) (i : Fin 3) : ℝ :=
  DD V s y i 0 * V (y, s) 0 + DD V s y i 1 * V (y, s) 1 + DD V s y i 2 * V (y, s) 2 +
    fderiv ℝ V (y, s) (0, 1) i

private theorem ac_eq (s : ℝ) (y : ℝ³) (i : Fin 3) : fderiv ℝ V (y, s) (V (y, s),
    1) i = ac V s y i := by
  rw [st_decomp]
  simp only [Fin.sum_univ_three, ac, DD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem FL.GG_eq (F : FL K dl M ε N X Y V) (q : ℝ³ → ℝ) (s : ℝ) (y : ℝ³) :
    GG q Y V 0 s y = -(ac V s y 2 * ff q Y 0 s y + V (y, s) 2 * (V (y, s) 0 * q (Y s y))) ∧
    GG q Y V 1 s y = -(ac V s y 2 * ff q Y 1 s y + V (y, s) 2 * (V (y, s) 1 * q (Y s y))) ∧
    GG q Y V 2 s y = (ac V s y 0 * ff q Y 0 s y + V (y, s) 0 * (V (y, s) 0 * q (Y s y))) +
      (ac V s y 1 * ff q Y 1 s y + V (y, s) 1 * (V (y, s) 1 * q (Y s y))) := by
  have hV : ∀ i : Fin 3, HasFDerivAt (fun z ↦ V z i)
      ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp (fderiv ℝ V (y, s))) (y, s) := fun i ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp (y, s)
      (F.Vcd.differentiable one_ne_zero _).hasFDerivAt
  have hc : ∀ i : Fin 3, HasFDerivAt (fun z : ℝ³ × ℝ ↦ z.1 i)
      ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ ℝ³ ℝ)) (y, s) := fun i ↦
    ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ ℝ³ ℝ)).hasFDerivAt
  have hm : ∀ i j : Fin 3, HasFDerivAt (fun z : ℝ³ × ℝ ↦ V z i * z.1 j) _ (y, s) := fun i j ↦
    (hV i).mul (hc j)
  have h0 : HasFDerivAt (lb V 0) _ (y, s) := (hm 2 0).neg
  have h1 : HasFDerivAt (lb V 1) _ (y, s) := (hm 2 1).neg
  have h2 : HasFDerivAt (lb V 2) _ (y, s) := (hm 0 0).add (hm 1 1)
  have ha := fun i ↦ ac_eq (V := V) s y i
  refine ⟨?_, ?_, ?_⟩
  · rw [GG, h0.fderiv]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      proj_ap, ContinuousLinearMap.coe_fst', ha, ff]
    ring
  · rw [GG, h1.fderiv]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      proj_ap, ContinuousLinearMap.coe_fst', ha, ff]
    ring
  · rw [GG, h2.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      proj_ap, ContinuousLinearMap.coe_fst', ha, ff]
    ring
end

/-- the approximating family -/
private structure Fam (K dl : ℝ) (ε : ℕ → ℝ) (X Y : ℕ → ℝ → ℝ³ → ℝ³) (V : ℕ → ℝ³ × ℝ → ℝ³)
    : Prop where
  F : ∀ k, FL K dl (7 * K) (ε k) k (X k) (Y k) (V k)
  B : ∀ k, ∀ r ∈ Icc 0 dl, ∀ b, xs K dl k b ≠ 0 → ‖X k r b‖ ≤ 6 * K

private theorem fam_UH {K dl : ℝ} {ε : ℕ → ℝ} {X Y : ℕ → ℝ → ℝ³ → ℝ³} {V : ℕ → ℝ³ × ℝ → ℝ³}
    (A : Fam K dl ε X Y V) (hK : 1 ≤ K) (hdl1 : dl ≤ 1) (hε : ∀ k, 0 < ε k) {s₀ γ Cs : ℝ}
    (h0 : 0 < s₀) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hCs : 0 ≤ Cs)
    (h1 : ∀ k, ∀ s ∈ Icc s₀ dl, ∀ i : Fin 3, i ≠ 2 → (∀ y, |ff (xs K dl k) (Y k) i s y| ≤ Cs) ∧
      ∀ y y', |ff (xs K dl k) (Y k) i s y - ff (xs K dl k) (Y k) i s y'| ≤ Cs * ‖y - y'‖ ^ γ) :
    (∀ i : Fin 3, i ≠ 2 → UH (Icc s₀ dl) γ fun k x s ↦ ff (xs K dl k) (Y k) i s x) ∧
    (∀ i, UH (Icc s₀ dl) γ fun k x s ↦ V k (x, s) i) ∧
    (∀ i, UH (Icc s₀ dl) γ fun k x s ↦ FF (xs K dl k) (Y k) (V k) i s x) ∧
    (∀ i j, UH (Icc s₀ dl) (γ / 64) fun k x s ↦
      fderiv ℝ (V k) (x, s) (EuclideanSpace.single j 1, 0) i) ∧
    (∀ i, UH (Icc s₀ dl) (γ / 64) fun k x s ↦ fderiv ℝ (V k) (x, s) (0, 1) i) ∧
    (UH (Icc s₀ dl) γ fun k x s ↦ QQ (ε k) (xs K dl k) (Y k) (V k) (x, s)) ∧
    (∀ j, UH (Icc s₀ dl) (γ / 64) fun k x s ↦
      fderiv ℝ (QQ (ε k) (xs K dl k) (Y k) (V k)) (x, s) (EuclideanSpace.single j 1, 0)) ∧
    UH (Icc s₀ dl) (γ / 64) fun k x s ↦
      fderiv ℝ (QQ (ε k) (xs K dl k) (Y k) (V k)) (x, s) (0, 1) := by
  have hK0 : 0 < K := by linarith
  have hM : 0 < 7 * K := by linarith
  have hsub : ∀ s ∈ Icc s₀ dl, s ∈ Icc 0 dl := fun s hs ↦ ⟨h0.le.trans hs.1, hs.2⟩
  have hg : ∀ k, ∀ s ∈ Icc s₀ dl, Gd K dl (7 * K) k (X k) s := fun k s hs b hb ↦
    (A.B k s (hsub s hs) b hb).trans_lt (by linarith)
  have hsp : ∀ (i : Fin 3) k, ∀ s ∈ Icc s₀ dl, ∀ x, 6 * K < ‖x‖ → ff (xs K dl k) (Y k) i s x = 0 :=
    fun i k s hs x hx ↦ (A.F k).ff_supp (A.B k s (hsub s hs)) i x hx
  have hqp : ∀ k, ∀ s ∈ Icc s₀ dl, ∀ x, 6 * K < ‖x‖ → xs K dl k (Y k s x) = 0 := by
    intro k s hs x hx
    by_contra h
    have h2 := A.B k s (hsub s hs) _ h
    rw [(A.F k).XY] at h2
    linarith
  have hW0 : 0 ≤ (volume (closedBall (0 : ℝ³) (6 * K))).toReal := ENNReal.toReal_nonneg
  obtain ⟨CT, hCT, hT⟩ := Tp_sup hγ hγ1 _ hW0
  have hsup := fun k s hs ↦ (A.F k).sup hK0 hM (hε k) hγ hγ1 rfl hT (hg k s hs)
    (A.B k s (hsub s hs)) (h1 k s hs)
  have hkap := kap_nonneg
  have uf : ∀ i : Fin 3, i ≠ 2 → UH (Icc s₀ dl) γ fun k x s ↦ ff (xs K dl k) (Y k) i s x := by
    intro i hi
    set CV := 2 * (Cs * (kap + (volume (closedBall (0 : ℝ³) (6 * K))).toReal)) with hCV
    have hCV0 : 0 ≤ CV := by positivity
    refine ⟨Cs + (2 * (2 * (CT * Cs) * Cs) + Cs * (3 * CV + 1)), by positivity, fun k s hs ↦
      ⟨fun x ↦ ?_, fun x x' ↦ ?_, fun s' hs' x ↦ ?_⟩⟩
    · refine ((h1 k s hs i hi).1 x).trans (le_add_of_nonneg_right (by positivity))
    · refine ((h1 k s hs i hi).2 x x').trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · refine ((A.F k).time hdl1 h0 hγ hγ1 hCs hCV0 (h1 k) (hsup k) s hs s' hs' i hi x).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs) (by positivity)
  have f0 := uf 0 (by decide)
  have f1 := uf 1 (by decide)
  have w := fun a (i : Fin 3) (hi : i ≠ 2) ↦ (uf i hi).W hε hγ hγ1 (hsp i) a
  have t := fun a b (i : Fin 3) (hi : i ≠ 2) ↦ (uf i hi).T hε hγ hγ1 (hsp i) a b
  have uV : ∀ i, UH (Icc s₀ dl) γ fun k x s ↦ V k (x, s) i := by
    intro i
    fin_cases i
    · exact (w 2 0 (by decide)).neg.congr fun k s hs x ↦
        ((A.F k).V_eul hK0 hM (hε k) (hg k s hs) x).1
    · exact (w 2 1 (by decide)).neg.congr fun k s hs x ↦
        ((A.F k).V_eul hK0 hM (hε k) (hg k s hs) x).2.1
    · exact ((w 0 0 (by decide)).add (w 1 1 (by decide))).congr fun k s hs x ↦
        ((A.F k).V_eul hK0 hM (hε k) (hg k s hs) x).2.2
  have g8 : 0 < γ / 8 := by positivity
  have g81 : γ / 8 ≤ 1 := by linarith
  have uD : ∀ i j, UH (Icc s₀ dl) (γ / 8) fun k x s ↦ DD (V k) s x i j := by
    intro i j
    fin_cases i
    · exact (t 2 j 0 (by decide)).neg.congr fun k s hs x ↦
        (A.F k).DD_DR hK0 hM (hε k) (hg k s hs) x 0 j
    · exact (t 2 j 1 (by decide)).neg.congr fun k s hs x ↦
        (A.F k).DD_DR hK0 hM (hε k) (hg k s hs) x 1 j
    · exact ((t 0 j 0 (by decide)).add (t 1 j 1 (by decide))).congr fun k s hs x ↦
        (A.F k).DD_DR hK0 hM (hε k) (hg k s hs) x 2 j
  have uF : ∀ i, UH (Icc s₀ dl) γ fun k x s ↦ FF (xs K dl k) (Y k) (V k) i s x := by
    intro i
    fin_cases i
    · exact ((uV 2).mul f0).neg.congr fun k s hs x ↦ rfl
    · exact ((uV 2).mul f1).neg.congr fun k s hs x ↦ rfl
    · exact (((uV 0).mul f0).add ((uV 1).mul f1)).congr fun k s hs x ↦ rfl
  have sF : ∀ (i : Fin 3) k, ∀ s ∈ Icc s₀ dl, ∀ x, 6 * K < ‖x‖ →
      FF (xs K dl k) (Y k) (V k) i s x = 0 := fun i k s hs x hx ↦ by
    rw [FF_lb, hqp k s hs x hx, mul_zero]
  have m8 : ∀ {g : ℕ → ℝ³ → ℝ → ℝ}, UH (Icc s₀ dl) γ g → UH (Icc s₀ dl) (γ / 8) g := fun h ↦
    h.mono g8.le (by linarith)
  have m64 : ∀ {g : ℕ → ℝ³ → ℝ → ℝ}, UH (Icc s₀ dl) (γ / 8) g → UH (Icc s₀ dl) (γ / 64) g :=
    fun h ↦ h.mono (by positivity) (by linarith)
  have uq : ∀ i : Fin 3, i ≠ 2 →
      UH (Icc s₀ dl) (γ / 8) fun k x s ↦ V k (x, s) i * xs K dl k (Y k s x) := by
    intro i hi
    fin_cases i
    · exact (((uD 1 1).mul (m8 f0)).sub ((uD 1 0).mul (m8 f1))).congr fun k s hs x ↦
        ((A.F k).Vxi s x).1
    · exact (((uD 0 0).mul (m8 f1)).sub ((uD 0 1).mul (m8 f0))).congr fun k s hs x ↦
        ((A.F k).Vxi s x).2
    · exact absurd rfl hi
  have wq := fun a (i : Fin 3) (hi : i ≠ 2) ↦ (uq i hi).W hε g8 g81
    (fun k s hs x hx ↦ by rw [hqp k s hs x hx, mul_zero]) a
  have e64 : γ / 8 / 8 = γ / 64 := by ring
  have tV : ∀ a b (i : Fin 3), i ≠ 2 → UH (Icc s₀ dl) (γ / 64) fun k x s ↦
      Tp (ε k) a b (fun y ↦ V k (y, s) b * ff (xs K dl k) (Y k) i s y) x := by
    intro a b i hi
    have := (m8 ((uV b).mul (uf i hi))).T hε g8 g81
      (fun k s hs x hx ↦ by rw [hsp i k s hs x hx, mul_zero]) a b
    rwa [e64] at this
  have tF : ∀ a b (i : Fin 3), UH (Icc s₀ dl) (γ / 64) fun k x s ↦
      Tp (ε k) a b (fun y ↦ V k (y, s) b * FF (xs K dl k) (Y k) (V k) i s y) x := by
    intro a b i
    have := (m8 ((uV b).mul (uF i))).T hε g8 g81
      (fun k s hs x hx ↦ by rw [sF i k s hs x hx, mul_zero]) a b
    rwa [e64] at this
  have s3 : ∀ {G : Fin 3 → ℕ → ℝ³ → ℝ → ℝ}, (∀ i, UH (Icc s₀ dl) (γ / 64) (G i)) →
      UH (Icc s₀ dl) (γ / 64) fun k x s ↦ ∑ i, G i k x s := fun h ↦
    (((h 0).add (h 1)).add (h 2)).congr fun k s hs x ↦ Fin.sum_univ_three _
  have uT : ∀ i, UH (Icc s₀ dl) (γ / 64) fun k x s ↦ fderiv ℝ (V k) (x, s) (0, 1) i := by
    intro i
    fin_cases i
    · exact ((s3 fun j ↦ tV 2 j 0 (by decide)).sub (m64 (wq 2 0 (by decide)))).congr
        fun k s hs x ↦ ((A.F k).DT hK0 hM (hε k) (hg k s hs) x).1
    · exact ((s3 fun j ↦ tV 2 j 1 (by decide)).sub (m64 (wq 2 1 (by decide)))).congr
        fun k s hs x ↦ ((A.F k).DT hK0 hM (hε k) (hg k s hs) x).2.1
    · exact ((((s3 fun j ↦ tV 0 j 0 (by decide)).neg.add (m64 (wq 0 0 (by decide)))).sub
        (s3 fun j ↦ tV 1 j 1 (by decide))).add (m64 (wq 1 1 (by decide)))).congr
        fun k s hs x ↦ ((A.F k).DT hK0 hM (hε k) (hg k s hs) x).2.2
  have g64 : 0 < γ / 64 := by positivity
  have uA : ∀ i, UH (Icc s₀ dl) (γ / 64) fun k x s ↦ ac (V k) s x i := fun i ↦
    ((((m64 ((uD i 0).mul (m8 (uV 0)))).add (m64 ((uD i 1).mul (m8 (uV 1))))).add
      (m64 ((uD i 2).mul (m8 (uV 2))))).add (uT i)).congr fun k s hs x ↦ rfl
  have uG : ∀ i, UH (Icc s₀ dl) (γ / 64) fun k x s ↦ GG (xs K dl k) (Y k) (V k) i s x := by
    intro i
    have p := fun a b (i : Fin 3) (hi : i ≠ 2) ↦ ((uA a).mul (m64 (m8 (uf i hi)))).add
      (m64 ((m8 (uV b)).mul (uq i hi)))
    fin_cases i
    · exact (p 2 2 0 (by decide)).neg.congr fun k s hs x ↦ ((A.F k).GG_eq (xs K dl k) s x).1
    · exact (p 2 2 1 (by decide)).neg.congr fun k s hs x ↦ ((A.F k).GG_eq (xs K dl k) s x).2.1
    · exact ((p 0 0 0 (by decide)).add (p 1 1 1 (by decide))).congr fun k s hs x ↦
        ((A.F k).GG_eq (xs K dl k) s x).2.2
  have wG := fun a ↦ (uG a).W hε g64 (by linarith)
    (fun k s hs x hx ↦ by rw [GG, hqp k s hs x hx, mul_zero]) a
  have wF := fun a ↦ (uF a).W hε hγ hγ1 (sF a) a
  have dF := fun a b ↦ m64 ((uF a).T hε hγ hγ1 (sF a) a b)
  refine ⟨uf, uV, uF, fun i j ↦ m64 (uD i j), uT, ?_, fun j ↦ ?_, ?_⟩
  · exact (((wF 0).add (wF 1)).add (wF 2)).congr fun k s hs x ↦ Fin.sum_univ_three _
  · refine (s3 fun a ↦ dF a j).congr fun k s hs x ↦ ?_
    rw [((A.F k).Q_deriv hK0 (hε k) (x, s)).2.1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp
  · refine (s3 fun a ↦ (s3 fun b ↦ tF a b a).neg.add (wG a)).congr fun k s hs x ↦ ?_
    exact ((A.F k).Q_deriv hK0 (hε k) (x, s)).2.2

private theorem exists_ulim {G : Type*} [NormedAddCommGroup G] [ProperSpace G] (U : Ultrafilter ℕ)
    (a : ℕ → G) (C : ℝ) (h : ∀ k, ‖a k‖ ≤ C) : ∃ b, Tendsto a U (𝓝 b) := by
  obtain ⟨b, -, hb⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_closedBall (0 : G) C)
    (U.map a) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun k ↦ by simpa using h k)
  exact ⟨b, hb⟩

/-- ultralimits of functions with equi-Hölder derivatives are differentiable -/
private theorem ulim_diff {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (U : Ultrafilter ℕ)
    (O : Set X) (hO : IsOpen O) (f : ℕ → X → G) (F : X → G) (α C : ℝ) (hα : 0 < α)
    (hd : ∀ k, ∀ z ∈ O, DifferentiableAt ℝ (f k) z)
    (hF : ∀ z ∈ O, Tendsto (fun k ↦ f k z) U (𝓝 (F z)))
    (hb : ∀ k, ∀ z ∈ O, ‖fderiv ℝ (f k) z‖ ≤ C)
    (hh : ∀ k, ∀ z ∈ O, ∀ w ∈ O,
      ‖fderiv ℝ (f k) z - fderiv ℝ (f k) w‖ ≤ C * ‖z - w‖ ^ α) :
    (∀ z ∈ O, DifferentiableAt ℝ F z ∧ Tendsto (fun k ↦ fderiv ℝ (f k) z) U (𝓝 (fderiv ℝ F z))) ∧
    (∀ z ∈ O, ‖fderiv ℝ F z‖ ≤ C) ∧
    (∀ z ∈ O, ∀ w ∈ O, ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ C * ‖z - w‖ ^ α) ∧
    ContDiffOn ℝ 1 F O := by
  have : ProperSpace (X →L[ℝ] G) := FiniteDimensional.proper ℝ _
  have key : ∀ z ∈ O, DifferentiableAt ℝ F z ∧
      Tendsto (fun k ↦ fderiv ℝ (f k) z) U (𝓝 (fderiv ℝ F z)) := by
    intro z hz
    obtain ⟨A, hA⟩ := exists_ulim U (fun k ↦ fderiv ℝ (f k) z) C (fun k ↦ hb k z hz)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 z hz)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z hz
    have hest : ∀ w ∈ Metric.ball z r, ‖F w - F z - A (w - z)‖ ≤ C * ‖w - z‖ ^ α * ‖w - z‖ := by
      intro w hw
      have hk : ∀ k, ‖f k w - f k z - fderiv ℝ (f k) z (w - z)‖ ≤ C * ‖w - z‖ ^ α * ‖w - z‖ := by
        intro k
        have hsub : Metric.closedBall z ‖w - z‖ ⊆ O :=
          (Metric.closedBall_subset_ball (by simpa [dist_eq_norm] using hw)).trans hball
        refine (convex_closedBall z ‖w - z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (f' := fderiv ℝ (f k)) (fun y hy ↦ ((hd k y (hsub hy)).hasFDerivAt).hasFDerivWithinAt)
          (fun y hy ↦ ?_) (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
        refine (hh k y (hsub hy) z hz).trans ?_
        have : ‖y - z‖ ≤ ‖w - z‖ := by simpa [dist_eq_norm] using hy
        gcongr
      have hlim : Tendsto (fun k ↦ f k w - f k z - fderiv ℝ (f k) z (w - z)) U
          (𝓝 (F w - F z - A (w - z))) :=
        ((hF w (hball hw)).sub (hF z hz)).sub
          (((ContinuousLinearMap.apply ℝ G (w - z)).continuous.tendsto A).comp hA)
      exact le_of_tendsto hlim.norm (Eventually.of_forall hk)
    have hder : HasFDerivAt F A z := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have ht : Tendsto (fun w ↦ C * ‖w - z‖ ^ α) (𝓝 z) (𝓝 0) := by
        have h1 : Continuous fun w : X ↦ C * ‖w - z‖ ^ α := by
          refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le)
        have h2 := h1.tendsto z
        simpa [Real.zero_rpow hα.ne'] using h2
      filter_upwards [ht.eventually (gt_mem_nhds hc), Metric.ball_mem_nhds z hr] with w h1 h2
      exact (hest w h2).trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
    exact ⟨hder.differentiableAt, by rw [hder.fderiv]; exact hA⟩
  have hbF : ∀ z ∈ O, ‖fderiv ℝ F z‖ ≤ C := fun z hz ↦
    le_of_tendsto (key z hz).2.norm (Eventually.of_forall fun k ↦ hb k z hz)
  have hhF : ∀ z ∈ O, ∀ w ∈ O, ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ C * ‖z - w‖ ^ α := fun z hz w hw ↦
    le_of_tendsto ((key z hz).2.sub (key w hw).2).norm (Eventually.of_forall fun k ↦ hh k z hz w hw)
  refine ⟨key, hbF, hhF, ?_⟩
  have hcont : ContinuousOn (fderiv ℝ F) O := by
    intro z hz
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have ht : Tendsto (fun w ↦ C * ‖w - z‖ ^ α) (𝓝[O] z) (𝓝 0) := by
      have h1 : Continuous fun w : X ↦ C * ‖w - z‖ ^ α := by
        refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα.le)
      have h2 := h1.tendsto z
      simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
    filter_upwards [self_mem_nhdsWithin] with w hw using hhF w hw z hz
  have h1 : ContDiffOn ℝ (0 + 1) F O := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hO]
    exact ⟨fun z hz ↦ (key z hz).1.differentiableWithinAt, by simp, contDiffOn_zero.2 hcont⟩
  simpa using h1

private theorem phi_one_pos : 0 < ∫ w : ℝ³, phi 1 w := by
  have hp : ∀ w : ℝ³, 0 < phi 1 w := fun w ↦ by
    have := nn_pos one_pos w
    unfold phi; positivity
  rw [integral_pos_iff_support_of_nonneg (fun w ↦ (hp w).le) phi_one_integrable]
  have : Function.support (phi 1 : ℝ³ → ℝ) = univ := eq_univ_of_forall fun w ↦ (hp w).ne'
  rw [this]
  exact NeZero.pos _

section
variable {K dl M ε : ℝ} {N : ℕ} {X Y : ℝ → ℝ³ → ℝ³} {V : ℝ³ × ℝ → ℝ³}

/-- the defect of the regularised momentum equation -/
private theorem FL.eul (F : FL K dl M ε N X Y V) (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) {s : ℝ}
    (hg : Gd K dl M N X s) (x : ℝ³) (c : ℝ) (E : Fin 3 → ℝ) (p0 p1 : ℝ)
    (hE : ∀ i, E i = fderiv ℝ V (x, s) (0, 1) i +
      ∑ j, V (x, s) j * (DD V s x i j - DD V s x j i) -
      fderiv ℝ (QQ ε (xs K dl N) Y V) (x, s) (EuclideanSpace.single i 1, 0))
    (h0 : p0 = Pp ε (ff (xs K dl N) Y 0 s) x - c * ff (xs K dl N) Y 0 s x)
    (h1 : p1 = Pp ε (ff (xs K dl N) Y 1 s) x - c * ff (xs K dl N) Y 1 s x) :
    E 0 = (Pp ε (FF (xs K dl N) Y V 0 s) x - c * FF (xs K dl N) Y V 0 s x) + V (x, s) 2 * p0 ∧
    E 1 = (Pp ε (FF (xs K dl N) Y V 1 s) x - c * FF (xs K dl N) Y V 1 s x) + V (x, s) 2 * p1 ∧
    E 2 = (Pp ε (FF (xs K dl N) Y V 2 s) x - c * FF (xs K dl N) Y V 2 s x) -
      V (x, s) 0 * p0 - V (x, s) 1 * p1 := by
  obtain ⟨c1, c2, c3, -⟩ := F.curl hK hM hε hg x (DD V s x) fun _ _ ↦ rfl
  have hs : ∀ i, E i = Pp ε (FF (xs K dl N) Y V i s) x +
      (V (x, s) 0 * (DD V s x i 0 - DD V s x 0 i) + V (x, s) 1 * (DD V s x i 1 - DD V s x 1 i) +
        V (x, s) 2 * (DD V s x i 2 - DD V s x 2 i)) := by
    intro i
    have h2 : fderiv ℝ (QQ ε (xs K dl N) Y V) (x, s) (EuclideanSpace.single i 1, 0) =
        ∑ j, Tp ε j i (FF (xs K dl N) Y V j s) x := by
      rw [(F.Q_deriv hK hε (x, s)).2.1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hE i, F.mom hK hM hε hg x i, h2, Fin.sum_univ_three (fun j ↦ V (x, s) j * _)]
    ring
  have f0 : FF (xs K dl N) Y V 0 s x = -(V (x, s) 2 * ff (xs K dl N) Y 0 s x) := rfl
  have f1 : FF (xs K dl N) Y V 1 s x = -(V (x, s) 2 * ff (xs K dl N) Y 1 s x) := rfl
  have f2 : FF (xs K dl N) Y V 2 s x = V (x, s) 0 * ff (xs K dl N) Y 0 s x +
    V (x, s) 1 * ff (xs K dl N) Y 1 s x := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, f0, h0]; linear_combination (-V (x, s) 1) * c3 + V (x, s) 2 * c2
  · rw [hs, f1, h1]; linear_combination V (x, s) 0 * c3 - V (x, s) 2 * c1
  · rw [hs, f2, h0, h1]; linear_combination (-V (x, s) 0) * c2 + V (x, s) 1 * c1

/-- a point of the `n`-th ring that carries much vorticity -/
private theorem FL.big (F : FL K dl M ε N X Y V) (hK : 1 ≤ K) (hdl : 0 < dl) (hdl1 : dl ≤ 1)
    {cp s : ℝ}
    (hcp : 0 < cp) (hs : s ∈ Ioo 0 dl) (hy : Hy ε K dl N X (1 / 1000) dl)
    (hl : ∀ n ≤ N, ∀ r ∈ Icc 0 dl, ll ε K dl X n r ≤ cp * (((1 + dl) ^ n - 1) / dl) * r)
    {n : ℕ} (hn : n < N) (h1 : (1 + dl) ^ n ≤ 1 / s) (h2 : 1 / s < (1 + dl) ^ (n + 1)) :
    ∃ b, xs K dl N b ≠ 0 ∧ Real.exp (-(cp / dl) - 1) / 2 / s ≤
      |ff (xs K dl N) Y 0 s (X s b)| + |ff (xs K dl N) Y 1 s (X s b)| := by
  have hs0 := hs.1
  set b : ℝ³ := ((2 : ℝ) ^ n)⁻¹ • !₂[1, 0, 1] with hb
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hb1 : (2 : ℝ) ^ n • b = !₂[1, 0, 1] := by
    rw [hb, smul_smul, mul_inv_cancel₀ h2n.ne', one_smul]
  have hr1 : rr (!₂[1, 0, 1] : ℝ³) = 1 := by simp [rr]
  have hR : Rg K ((2 : ℝ) ^ n • b) := by
    rw [hb1]
    refine ⟨by rw [hr1]; norm_num, by rw [hr1]; norm_num, ?_⟩
    simp; linarith
  have hG : GK K ((2 : ℝ) ^ n • b) = 1 := by
    rw [hb1, GK, hr1, tht_eq_one (by norm_num) (by norm_num)]
    have h3 : (1 : ℝ) ≤ 2 - 1 / K ^ 2 := by
      have : 1 / K ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    simpa using Real.smoothTransition.one_of_one_le h3
  have hx1 : xi K dl n b = (1 + dl) ^ n * 2 ^ n := by
    rw [xi, hG]; simp [psi]
  have hb2 : 0 < b 2 := by simp [hb]
  have hx2 : ∀ m, 0 ≤ xi K dl m b := fun m ↦ by
    have := xi_sign (K := K) hdl.le m b
    exact nonneg_of_mul_nonneg_left this hb2
  have hx3 : (1 + dl) ^ n * 2 ^ n ≤ xs K dl N b := by
    rw [← hx1, xs]
    exact Finset.single_le_sum (f := fun m ↦ xi K dl m b) (fun m _ ↦ hx2 m) (Finset.mem_range.2 hn)
  have hA : (0 : ℝ) < (1 + dl) ^ n := by positivity
  have hx0 : 0 < xs K dl N b := lt_of_lt_of_le (by positivity) hx3
  refine ⟨b, hx0.ne', ?_⟩
  have hsI : s ∈ Icc 0 dl := ⟨hs.1.le, hs.2.le⟩
  have hB := (hy s hsI n hn b hR).r1
  have hrb : rr b = (((2 : ℝ) ^ n)⁻¹) ^ 2 := by simp [rr, hb]
  have hlb : ll ε K dl X n s ≤ cp / dl := by
    refine (hl n hn.le s hsI).trans ?_
    have h3 : (1 + dl) ^ n * s ≤ 1 := by rwa [le_div_iff₀ hs0] at h1
    calc cp * (((1 + dl) ^ n - 1) / dl) * s = cp / dl * ((1 + dl) ^ n * s - s) := by ring
      _ ≤ cp / dl * 1 := by gcongr; linarith
      _ = _ := mul_one _
  set t := Real.exp (-(cp / dl) - 1) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have h4 : t ^ 2 ≤ Real.exp (-2 * ll ε K dl X n s - 1 / 1000) := by
    rw [ht, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  have h5 : (((2 : ℝ) ^ n)⁻¹ * t) ^ 2 ≤ rr (X s b) := by
    refine le_trans ?_ hB
    rw [hrb, mul_pow]
    gcongr
  have e0 : ∀ i, ff (xs K dl N) Y i s (X s b) = X s b i * xs K dl N b := fun i ↦ by rw [ff, F.YX]
  have h6 : (1 + dl) ^ n * t ≤ |X s b 0 * xs K dl N b| + |X s b 1 * xs K dl N b| := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have h7 : ((1 + dl) ^ n * t) ^ 2 ≤ rr (X s b) * xs K dl N b ^ 2 := by
      calc ((1 + dl) ^ n * t) ^ 2 = (((2 : ℝ) ^ n)⁻¹ * t) ^ 2 * ((1 + dl) ^ n * 2 ^ n) ^ 2 := by
            field_simp
        _ ≤ _ := by gcongr; exact rr_nonneg _
    refine h7.trans ?_
    have h8 := abs_nonneg (X s b 0 * xs K dl N b)
    have h9 := abs_nonneg (X s b 1 * xs K dl N b)
    have h10 := sq_abs (X s b 0 * xs K dl N b)
    have h11 := sq_abs (X s b 1 * xs K dl N b)
    unfold rr
    nlinarith [mul_nonneg h8 h9]
  rw [e0, e0]
  refine le_trans ?_ h6
  have h12 : 1 / (2 * s) ≤ (1 + dl) ^ n := by
    rw [pow_succ] at h2
    have h13 : 1 / s ≤ (1 + dl) ^ n * 2 := h2.le.trans (by gcongr; linarith)
    calc 1 / (2 * s) = 1 / s / 2 := by field_simp
      _ ≤ _ := by linarith
  calc t / 2 / s = 1 / (2 * s) * t := by field_simp
    _ ≤ _ := by gcongr
end

private theorem forward : ∃ (T₀ α : ℝ) (V : ℝ³ × ℝ → ℝ³) (Q : ℝ³ × ℝ → ℝ), 0 < T₀ ∧ 0 < α ∧
    ContDiffOn ℝ 1 V (univ ×ˢ Ioo 0 T₀) ∧ ContDiffOn ℝ 1 Q (univ ×ˢ Ioo 0 T₀) ∧
    (∀ s₀ > 0, ∃ C, 0 ≤ C ∧ ∀ z w : ℝ³ × ℝ, z.2 ∈ Ioo s₀ T₀ → w.2 ∈ Ioo s₀ T₀ →
      ‖fderiv ℝ V z‖ ≤ C ∧ ‖fderiv ℝ V z - fderiv ℝ V w‖ ≤ C * ‖z - w‖ ^ α) ∧
    (∀ x, ∀ s ∈ Ioo 0 T₀, ∀ i, fderiv ℝ V (x, s) (0, 1) i +
      ∑ j, V (x, s) j * (DD V s x i j - DD V s x j i) -
      fderiv ℝ Q (x, s) (EuclideanSpace.single i 1, 0) = 0) ∧
    (∀ x, ∀ s ∈ Ioo 0 T₀, DD V s x 0 0 + DD V s x 1 1 + DD V s x 2 2 = 0) ∧
    (∀ a b t c h y, ∀ s ∈ Ioo 0 T₀, V (Ug a b t c h y, s) = Ug a b t c h (V (y, s))) ∧
    (∀ x, ∀ s ∈ Ioo 0 T₀, DD V s x 1 0 - DD V s x 0 1 = 0) ∧
    (∃ R, 0 < R ∧ ∀ x, ∀ s ∈ Ioo 0 T₀, R < ‖x‖ →
      DD V s x 2 1 - DD V s x 1 2 = 0 ∧ DD V s x 0 2 - DD V s x 2 0 = 0) ∧
    ∃ c > 0, ∀ s ∈ Ioo 0 T₀, ∃ x,
      c / s ≤ |DD V s x 2 1 - DD V s x 1 2| + |DD V s x 0 2 - DD V s x 2 0| := by
  obtain ⟨K, dl, cp, κ, hK, hdl, hdl1, hcp, hκ, hboot⟩ := boot
  have hK0 : 0 < K := by linarith
  have hM : 0 < 7 * K := by linarith
  choose ε₀ hε₀ hb using hboot
  set ε : ℕ → ℝ := fun k ↦ min (ε₀ k) (1 / ((k : ℝ) + 1)) with hεd
  have hε : ∀ k, 0 < ε k := fun k ↦ lt_min (hε₀ k) (by positivity)
  have hεt : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun k ↦ (hε k).le) (fun k ↦ min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose X Y V F using fun k ↦ FL_exists (dl := dl) hK0 hM (hε k) k
  have hB := fun k ↦ hb k (ε k) (hε k) (min_le_left _ _) (F k)
  have A : Fam K dl ε X Y V := ⟨F, fun k ↦ (hB k).2.2⟩
  obtain ⟨γ, hγ, hγ1, hreg⟩ := space_reg K dl κ cp hK hdl hdl1 hκ
  have R : ∀ s₀ > 0, ∃ Cs, 0 ≤ Cs ∧ ∀ k, ∀ s ∈ Icc s₀ dl, ∀ i : Fin 3, i ≠ 2 →
      (∀ y, |ff (xs K dl k) (Y k) i s y| ≤ Cs) ∧
      ∀ y y', |ff (xs K dl k) (Y k) i s y - ff (xs K dl k) (Y k) i s y'| ≤ Cs * ‖y - y'‖ ^ γ := by
    intro s₀ hs₀
    obtain ⟨Cs, hCs, h⟩ := hreg s₀ hs₀
    exact ⟨Cs, hCs, fun k ↦ h (F k) (hB k).1 (hB k).2.1⟩
  have hα : 0 < γ / 64 := by positivity
  have hUH := fun s₀ (h0 : 0 < s₀) ↦ fam_UH A hK hdl1 hε h0 hγ hγ1 (R s₀ h0).choose_spec.1
    (R s₀ h0).choose_spec.2
  set Q : ℕ → ℝ³ × ℝ → ℝ := fun k ↦ QQ (ε k) (xs K dl k) (Y k) (V k) with hQ
  set U : Ultrafilter ℕ := hyperfilter ℕ with hUd
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hgd : ∀ k, ∀ s ∈ Icc 0 dl, Gd K dl (7 * K) k (X k) s := fun k s hs b hb ↦
    (A.B k s hs b hb).trans_lt (by linarith)
  -- pointwise limits
  have l1 : ∀ z : ℝ³ × ℝ, ∃ v, z.2 ∈ Ioo 0 dl → Tendsto (fun k ↦ V k z) U (𝓝 v) := by
    intro z
    by_cases hz : z.2 ∈ Ioo 0 dl
    · obtain ⟨M, hM', H⟩ := UH.all (hUH z.2 hz.1).2.1 hγ.le
      have hz' : z.2 ∈ Icc z.2 dl := ⟨le_rfl, hz.2.le⟩
      obtain ⟨v, hv⟩ := exists_ulim U (fun k ↦ V k z) (3 * M) fun k ↦
        norm_le_three _ _ fun i ↦ (H i k z z hz' hz').1
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  have l2 : ∀ z : ℝ³ × ℝ, ∃ v, z.2 ∈ Ioo 0 dl → Tendsto (fun k ↦ Q k z) U (𝓝 v) := by
    intro z
    by_cases hz : z.2 ∈ Ioo 0 dl
    · obtain ⟨M, hM', H⟩ := (hUH z.2 hz.1).2.2.2.2.2.1.joint hγ.le
      have hz' : z.2 ∈ Icc z.2 dl := ⟨le_rfl, hz.2.le⟩
      obtain ⟨v, hv⟩ := exists_ulim U (fun k ↦ Q k z) M fun k ↦ (H k z z hz' hz').1
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose W hW using l1
  choose P hP using l2
  have hO : ∀ s₀, IsOpen ((univ : Set ℝ³) ×ˢ Ioo s₀ dl) := fun s₀ ↦ isOpen_univ.prod isOpen_Ioo
  have k1 := fun s₀ (h0 : 0 < s₀) ↦ fam_vec hα.le (hUH s₀ h0).2.2.2.1 (hUH s₀ h0).2.2.2.2.1
  have k2 := fun s₀ (h0 : 0 < s₀) ↦ fam_real (Q := Q) hα.le (hUH s₀ h0).2.2.2.2.2.2.1
    (hUH s₀ h0).2.2.2.2.2.2.2
  have m1 := fun s₀ (h0 : 0 < s₀) ↦ ulim_diff U _ (hO s₀) V W (γ / 64) (k1 s₀ h0).choose hα
    (fun k z _ ↦ (F k).Vcd.differentiable one_ne_zero z)
    (fun z hz ↦ hW z ⟨h0.trans hz.2.1, hz.2.2⟩)
    (fun k z hz ↦ ((k1 s₀ h0).choose_spec.2 k z z (Ioo_subset_Icc_self hz.2)
      (Ioo_subset_Icc_self hz.2)).1)
    (fun k z hz w hw ↦ ((k1 s₀ h0).choose_spec.2 k z w (Ioo_subset_Icc_self hz.2)
      (Ioo_subset_Icc_self hw.2)).2)
  have m2 := fun s₀ (h0 : 0 < s₀) ↦ ulim_diff U _ (hO s₀) Q P (γ / 64) (k2 s₀ h0).choose hα
    (fun k z _ ↦ ((F k).Q_deriv hK0 (hε k) z).1)
    (fun z hz ↦ hP z ⟨h0.trans hz.2.1, hz.2.2⟩)
    (fun k z hz ↦ ((k2 s₀ h0).choose_spec.2 k z z (Ioo_subset_Icc_self hz.2)
      (Ioo_subset_Icc_self hz.2)).1)
    (fun k z hz w hw ↦ ((k2 s₀ h0).choose_spec.2 k z w (Ioo_subset_Icc_self hz.2)
      (Ioo_subset_Icc_self hw.2)).2)
  have dW : ∀ x, ∀ s ∈ Ioo 0 dl, Tendsto (fun k ↦ fderiv ℝ (V k) (x, s)) U
      (𝓝 (fderiv ℝ W (x, s))) := fun x s hs ↦
    ((m1 (s / 2) (half_pos hs.1)).1 (x, s) ⟨mem_univ _, half_lt_self hs.1, hs.2⟩).2
  have dP : ∀ x, ∀ s ∈ Ioo 0 dl, Tendsto (fun k ↦ fderiv ℝ (Q k) (x, s)) U
      (𝓝 (fderiv ℝ P (x, s))) := fun x s hs ↦
    ((m2 (s / 2) (half_pos hs.1)).1 (x, s) ⟨mem_univ _, half_lt_self hs.1, hs.2⟩).2
  have cW : ∀ x, ∀ s ∈ Ioo 0 dl, ∀ (v : ℝ³ × ℝ) (i : Fin 3),
      Tendsto (fun k ↦ fderiv ℝ (V k) (x, s) v i) U (𝓝 (fderiv ℝ W (x, s) v i)) := fun x s hs v i ↦
    ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ ℝ³ v).continuous.tendsto _).comp (dW x s hs))
  have cD : ∀ x, ∀ s ∈ Ioo 0 dl, ∀ i j, Tendsto (fun k ↦ DD (V k) s x i j) U
      (𝓝 (DD W s x i j)) := fun x s hs i j ↦ cW x s hs _ i
  have cV : ∀ x, ∀ s ∈ Ioo 0 dl, ∀ i : Fin 3, Tendsto (fun k ↦ V k (x, s) i) U
      (𝓝 (W (x, s) i)) := fun x s hs i ↦
    ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous.tendsto _).comp (hW (x, s) hs)
  -- the regularised delta function
  set c0 : ℝ := ∫ w : ℝ³, phi 1 w with hc0
  have hc0p : 0 < c0 := phi_one_pos
  obtain ⟨CP, hCP⟩ := Pp_approx hγ hγ1
  have hη : ∀ M : ℝ, Tendsto (fun k ↦ CP * M * ε k ^ γ) U (𝓝 0) := by
    intro M
    have h1 : Tendsto (fun k ↦ ε k ^ γ) atTop (𝓝 0) := by
      have := hεt.rpow_const (Or.inr hγ.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ γ)
      rwa [Real.zero_rpow hγ.ne'] at this
    have h2 := (h1.const_mul (CP * M)).mono_left hU
    rwa [mul_zero] at h2
  have ap : ∀ {g : ℕ → ℝ³ → ℝ → ℝ} {s : ℝ}, UH (Icc s dl) γ g → s ∈ Ioo 0 dl →
      ∃ M, 0 ≤ M ∧ ∀ k x, |Pp (ε k) (g k · s) x - c0 * g k x s| ≤ CP * M * ε k ^ γ := by
    intro g s hg hs
    obtain ⟨M, hM', H⟩ := hg
    have hs' : s ∈ Icc s dl := ⟨le_rfl, hs.2.le⟩
    exact ⟨M, hM', fun k x ↦ hCP (ε k) (hε k) _ M hM' (H k s hs').1 (H k s hs').2.1 x⟩
  have ap0 : ∀ {g : ℕ → ℝ³ → ℝ → ℝ} {s : ℝ}, UH (Icc s dl) γ g → s ∈ Ioo 0 dl → ∀ x,
      Tendsto (fun k ↦ Pp (ε k) (g k · s) x - c0 * g k x s) U (𝓝 0) := by
    intro g s hg hs x
    obtain ⟨M, hM', H⟩ := ap hg hs
    exact squeeze_zero_norm (fun k ↦ H k x) (hη M)
  have hcu : ∀ k x, ∀ s ∈ Ioo 0 dl, _ := fun k x s hs ↦
    (F k).curl hK0 hM (hε k) (hgd k s (Ioo_subset_Icc_self hs)) x (DD (V k) s x) fun _ _ ↦ rfl
  refine ⟨dl, γ / 64, W, P, hdl, hα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨6 * K, by positivity, ?_⟩,
    c0 * (Real.exp (-(cp / dl) - 1) / 2), by positivity, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun z hz ↦ ⟨_, hO (z.2 / 2),
      ⟨mem_univ _, half_lt_self hz.2.1, hz.2.2⟩, ?_⟩
    exact (m1 (z.2 / 2) (half_pos hz.2.1)).2.2.2.mono inter_subset_right
  · refine contDiffOn_of_locally_contDiffOn fun z hz ↦ ⟨_, hO (z.2 / 2),
      ⟨mem_univ _, half_lt_self hz.2.1, hz.2.2⟩, ?_⟩
    exact (m2 (z.2 / 2) (half_pos hz.2.1)).2.2.2.mono inter_subset_right
  · intro s₀ h0
    exact ⟨_, (k1 s₀ h0).choose_spec.1, fun z w hz hw ↦
      ⟨(m1 s₀ h0).2.1 z ⟨mem_univ _, hz⟩, (m1 s₀ h0).2.2.1 z ⟨mem_univ _, hz⟩ w ⟨mem_univ _, hw⟩⟩⟩
  · intro x s hs i
    obtain ⟨uf, -, uF, -⟩ := hUH s hs.1
    have q0 := ap0 (uf 0 (by decide)) hs x
    have q1 := ap0 (uf 1 (by decide)) hs x
    have r := fun i ↦ ap0 (uF i) hs x
    have e := fun k ↦ (F k).eul hK0 hM (hε k) (hgd k s (Ioo_subset_Icc_self hs)) x c0 _ _ _
      (fun _ ↦ rfl) rfl rfl
    have lim : Tendsto (fun k ↦ fderiv ℝ (V k) (x, s) (0, 1) i +
        ∑ j, V k (x, s) j * (DD (V k) s x i j - DD (V k) s x j i) -
        fderiv ℝ (Q k) (x, s) (EuclideanSpace.single i 1, 0)) U (𝓝 (fderiv ℝ W (x, s) (0, 1) i +
        ∑ j, W (x, s) j * (DD W s x i j - DD W s x j i) -
        fderiv ℝ P (x, s) (EuclideanSpace.single i 1, 0))) :=
      ((cW x s hs _ i).add (tendsto_finsetSum _ fun j _ ↦
        (cV x s hs j).mul ((cD x s hs i j).sub (cD x s hs j i)))).sub
        (((ContinuousLinearMap.apply ℝ ℝ _).continuous.tendsto _).comp (dP x s hs))
    refine tendsto_nhds_unique lim ?_
    fin_cases i
    · refine Tendsto.congr (fun k ↦ (e k).1.symm) ?_
      simpa using (r 0).add ((cV x s hs 2).mul q0)
    · refine Tendsto.congr (fun k ↦ (e k).2.1.symm) ?_
      simpa using (r 1).add ((cV x s hs 2).mul q1)
    · refine Tendsto.congr (fun k ↦ (e k).2.2.symm) ?_
      simpa using ((r 2).sub ((cV x s hs 0).mul q0)).sub ((cV x s hs 1).mul q1)
  · intro x s hs
    refine tendsto_nhds_unique (((cD x s hs 0 0).add (cD x s hs 1 1)).add (cD x s hs 2 2)) ?_
    exact tendsto_const_nhds.congr fun k ↦ (hcu k x s hs).2.2.2.symm
  · intro a b t c h y s hs
    refine tendsto_nhds_unique (hW (_, s) hs) ?_
    refine Tendsto.congr (fun k ↦ ((F k).Veqv a b t c h s y).symm) ?_
    exact ((Ug a b t c h).continuous.tendsto _).comp (hW (y, s) hs)
  · intro x s hs
    refine tendsto_nhds_unique ((cD x s hs 1 0).sub (cD x s hs 0 1)) ?_
    exact tendsto_const_nhds.congr fun k ↦ (hcu k x s hs).2.2.1.symm
  · intro x s hs hx
    obtain ⟨uf, -⟩ := hUH s hs.1
    have z := fun k (i : Fin 3) ↦ (F k).ff_supp (A.B k s (Ioo_subset_Icc_self hs)) i x hx
    have q0 := ap0 (uf 0 (by decide)) hs x
    have q1 := ap0 (uf 1 (by decide)) hs x
    simp only [z, mul_zero, sub_zero] at q0 q1
    constructor
    · refine tendsto_nhds_unique ((cD x s hs 2 1).sub (cD x s hs 1 2)) ?_
      have := q1.neg
      rw [neg_zero] at this
      exact this.congr fun k ↦ (hcu k x s hs).1.symm
    · refine tendsto_nhds_unique ((cD x s hs 0 2).sub (cD x s hs 2 0)) ?_
      exact q0.congr fun k ↦ (hcu k x s hs).2.1.symm
  · intro s hs
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / s) (y := 1 + dl)
      (by rw [le_div_iff₀ hs.1]; linarith [hs.2]) (by linarith)
    obtain ⟨uf, -, -, uD, -⟩ := hUH s hs.1
    obtain ⟨M0, hM0, a0⟩ := ap (uf 0 (by decide)) hs
    obtain ⟨M1, hM1, a1⟩ := ap (uf 1 (by decide)) hs
    have hs' : s ∈ Icc s dl := ⟨le_rfl, hs.2.le⟩
    have hx : ∀ k, ∃ x : ℝ³, ‖x‖ ≤ 6 * K ∧ (n < k → Real.exp (-(cp / dl) - 1) / 2 / s ≤
        |ff (xs K dl k) (Y k) 0 s x| + |ff (xs K dl k) (Y k) 1 s x|) := by
      intro k
      by_cases hk : n < k
      · obtain ⟨b, hb1, hb2⟩ := (F k).big hK hdl hdl1 hcp hs (hB k).1
          (fun n hn r hr ↦ ((hB k).2.1 n hn r hr).2.1) hk hn1 hn2
        exact ⟨_, A.B k s (Ioo_subset_Icc_self hs) b hb1, fun _ ↦ hb2⟩
      · exact ⟨0, by simp; linarith, fun h ↦ absurd h hk⟩
    choose x hx1 hx2 using hx
    obtain ⟨y, hy⟩ := exists_ulim U x (6 * K) hx1
    have hd : Tendsto (fun k ↦ ‖x k - y‖ ^ (γ / 64)) U (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hy).rpow_const
        (Or.inr hα.le : (0 : ℝ) ≠ 0 ∨ 0 ≤ γ / 64)
      rwa [Real.zero_rpow hα.ne'] at h1
    have cx : ∀ i j, Tendsto (fun k ↦ DD (V k) s (x k) i j) U (𝓝 (DD W s y i j)) := by
      intro i j
      obtain ⟨M, hM', H⟩ := uD i j
      have h1 : Tendsto (fun k ↦ DD (V k) s (x k) i j - DD (V k) s y i j) U (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ (H k s hs').2.1 (x k) y) ?_
        simpa using hd.const_mul M
      simpa using h1.add (cD y s hs i j)
    refine ⟨y, ?_⟩
    have L : Tendsto (fun k ↦ |DD (V k) s (x k) 2 1 - DD (V k) s (x k) 1 2| +
        |DD (V k) s (x k) 0 2 - DD (V k) s (x k) 2 0| +
        (CP * M0 * ε k ^ γ + CP * M1 * ε k ^ γ)) U
        (𝓝 (|DD W s y 2 1 - DD W s y 1 2| + |DD W s y 0 2 - DD W s y 2 0| + (0 + 0))) :=
      (((cx 2 1).sub (cx 1 2)).abs.add ((cx 0 2).sub (cx 2 0)).abs).add ((hη M0).add (hη M1))
    rw [add_zero, add_zero] at L
    refine ge_of_tendsto L ?_
    filter_upwards [hU (Ioi_mem_atTop n)] with k hk
    obtain ⟨c1, c2, -⟩ := hcu k (x k) s hs
    have b0 := a0 k (x k)
    have b1 := a1 k (x k)
    rw [c1, c2, abs_neg]
    have h3 := mul_le_mul_of_nonneg_left (hx2 k hk) hc0p.le
    have h4 : ∀ p f η : ℝ, |p - c0 * f| ≤ η → c0 * |f| ≤ |p| + η := by
      intro p f η h
      have h5 : |c0 * f| ≤ |p| + |p - c0 * f| := by
        have := abs_sub_abs_le_abs_sub (c0 * f) p
        rw [abs_sub_comm (c0 * f) p] at this
        linarith
      rw [abs_mul, abs_of_pos hc0p] at h5
      linarith
    have h6 := h4 _ _ _ b0
    have h7 := h4 _ _ _ b1
    calc c0 * (Real.exp (-(cp / dl) - 1) / 2) / s = c0 * (Real.exp (-(cp / dl) - 1) / 2 / s) := by
          ring
      _ ≤ _ := h3
      _ ≤ _ := by linarith

end Construction

section

open NNReal Bornology

variable {α β : Type*} [Bornology α]

/-- **Functions bounded on a set.** A function $f : \beta \to \alpha$ into a space $\alpha$ with a
bornology is bounded on a set $s \subseteq \beta$ if the image $f(s)$ is a bounded subset of
$\alpha$. -/
abbrev IsBoundedFunOn (f : β → α) (s : Set β) : Prop := IsBounded (f '' s)

/-- **Bounded functions.** A function $f : \beta \to \alpha$ into a space $\alpha$ with a
bornology is bounded if its range $f(\beta)$ is a bounded subset of $\alpha$. -/
abbrev IsBoundedFun (f : β → α) : Prop := IsBoundedFunOn f Set.univ

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- **Hölder continuity.** Let $X$ and $Y$ be pseudo-extended metric spaces (distances take
values in $[0, \infty]$), let $r \ge 0$ be a real number and $f : X \to Y$. Then $f$ is
$r$-Hölder if there is a constant $C \ge 0$ such that
$d_Y(f(x_1), f(x_2)) \le C \, d_X(x_1, x_2)^r$ for all $x_1, x_2 \in X$. -/
abbrev Holder (r : ℝ≥0) (f : X → Y) : Prop := ∃ C : ℝ≥0, HolderWith C r f

/-- **Hölder continuity on a set.** Let $X$ and $Y$ be pseudo-extended metric spaces (distances
take values in $[0, \infty]$), let $r \ge 0$ be a real number, $s \subseteq X$ and $f : X \to Y$.
Then $f$ is $r$-Hölder on $s$ if there is a constant $C \ge 0$ such that
$d_Y(f(x_1), f(x_2)) \le C \, d_X(x_1, x_2)^r$ for all $x_1, x_2 \in s$. -/
abbrev HolderOn (r : ℝ≥0) (f : X → Y) (s : Set X) : Prop := ∃ C : ℝ≥0, HolderOnWith C r f s

variable (𝕜 : Type*) {E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Continuously differentiable functions with Hölder derivative.** Let $\mathbb{k}$ be a
nontrivially normed field, $E$ and $F$ normed spaces over $\mathbb{k}$ and $\alpha \ge 0$ a real
number. A function $f : E \to F$ is in $C^{1,\alpha}(E)$ if $f$ is continuously differentiable
over $\mathbb{k}$ and its derivative $Df$, a map from $E$ to the space $L(E, F)$ of continuous
$\mathbb{k}$-linear maps with the operator norm, is bounded and $\alpha$-Hölder. -/
def IsContDiffHolder (α : ℝ≥0) (f : E → F) : Prop :=
  ContDiff 𝕜 1 f ∧ IsBoundedFun (fderiv 𝕜 f) ∧ Holder α (fderiv 𝕜 f)

/-- **Continuously differentiable functions with Hölder derivative on a set.** Let $\mathbb{k}$
be a nontrivially normed field, $E$ and $F$ normed spaces over $\mathbb{k}$, $s \subseteq E$ and
$\alpha \ge 0$ a real number. A function $f : E \to F$ is in $C^{1,\alpha}(s)$ if $f$ is
continuously differentiable on $s$ over $\mathbb{k}$ and its derivative within $s$, a map from
$E$ to the space $L(E, F)$ of continuous $\mathbb{k}$-linear maps with the operator norm, is
bounded on $s$ and $\alpha$-Hölder on $s$. -/
def IsContDiffHolderOn (α : ℝ≥0) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn 𝕜 1 f s ∧ IsBoundedFunOn (fderivWithin 𝕜 f s) s ∧ HolderOn α (fderivWithin 𝕜 f s) s

end

namespace FiniteTimeSingularity

open Set Gradient Matrix Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Spatial directional derivative of a time-dependent vector field.** Given
$u, v : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$, the spatial directional derivative
$(u \cdot \nabla_x) v$ of $v$ in the direction of $u$ is the function
$(x, t) \mapsto D_x v(x, t)\,[u(x, t)]$, where $D_x v(x, t)$ is the Fréchet derivative of
$y \mapsto v(y, t)$ at $x$ (taken to be $0$ if this map is not differentiable at $x$). -/
noncomputable def directionalDeriv (v : ℝ³ → ℝ → ℝ³) (u : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  fderiv ℝ (v · t) x (u x t)

local notation u "·∇ₓ" v => directionalDeriv v u

/-- **Time derivative.** For a function $u(x, t) \in \mathbb{R}^3$ of a point $x \in \mathbb{R}^3$
and a time $t \in \mathbb{R}$, the time derivative $\partial_t u(x, t) \in \mathbb{R}^3$ is the
derivative at $t$ of the function $s \mapsto u(x, s)$, taken to be $0$ when that function is not
differentiable at $t$. -/
noncomputable def timeDeriv (u : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  deriv (u x) t

local notation "∂ₜ" u => timeDeriv u

/-- **Spatial gradient.** For a function $p(x, t)$ of a point $x \in \mathbb{R}^3$ and a time
$t \in \mathbb{R}$, the spatial gradient $\nabla_x p(x, t) \in \mathbb{R}^3$ is the gradient at $x$
of the function $y \mapsto p(y, t)$, taken to be $0$ when that function is not differentiable
at $x$. -/
noncomputable def spaceGrad (p : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℝ³ :=
  ∇ (p · t) x

local notation "∇ₓ" p => spaceGrad p

/-- **Divergence.** The divergence of a vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$ at a point
$x \in \mathbb{R}^3$ is the trace of the Fréchet derivative $Du(x)$, a linear map from
$\mathbb{R}^3$ to $\mathbb{R}^3$ (taken to be $0$ if $u$ is not differentiable at $x$). -/
noncomputable def div (u : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  (fderiv ℝ u x).trace ℝ ℝ³

/-- **Standard basis vectors of ℝ³.** For $i \in \{0, 1, 2\}$, $e_i \in \mathbb{R}^3$ is the
$i$-th standard basis vector: its $i$-th coordinate is $1$ and its other coordinates are $0$. -/
def e (i : Fin 3) : ℝ³ := WithLp.toLp 2 (Pi.single i 1)

/-- **Vorticity.** The vorticity of a vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$ is its curl
$(\nabla \times u)(x) = \sum_{i=1}^{3} e_i \times Du(x)\,e_i$, where $e_1, e_2, e_3$ is the
standard basis of $\mathbb{R}^3$, $\times$ is the cross product and $Du(x)\,e_i$ is the partial
derivative of $u$ at $x$ in direction $e_i$ (all taken to be $0$ when $u$ is not differentiable
at $x$). -/
noncomputable def vorticity (u : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (∑ i, e i ⨯₃ (fderiv ℝ u x (e i)))

local notation "∇×" u => vorticity u

/-- **Local solutions of the incompressible Euler equations.** Let $T \in \mathbb{R}$, let
$u_0 : \mathbb{R}^3 \to \mathbb{R}^3$, and let $p : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$
and $u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$. Write $\partial_t u$ for the time
derivative of $u$, $(u \cdot \nabla_x) u$ for the spatial directional derivative of $u$ in the
direction of $u$, and $\nabla_x p$ for the spatial gradient of $p$. Then $u$ is a local solution
of the incompressible Euler equations up to time $T$, with pressure $p$ and initial data $u_0$,
if $u$ and $p$ are continuously differentiable, as functions of $(x, t)$, on
$\mathbb{R}^3 \times [0, T)$, if for all $x \in \mathbb{R}^3$ and $t \in (0, T)$

$$\partial_t u(x, t) + (u \cdot \nabla_x) u(x, t) + \nabla_x p(x, t) = 0,$$

if for every $t \in (0, T)$ the divergence of $u(\cdot, t)$ is $0$ at every point of
$\mathbb{R}^3$, and if $u(\cdot, 0) = u_0$. -/
structure IsLocalEulerEquationSolution
    (p : ℝ³ → ℝ → ℝ) (u₀ : ℝ³ → ℝ³) (T : ℝ) (u : ℝ³ → ℝ → ℝ³) where
  solContDiff : ContDiffOn ℝ 1 u.uncurry (univ ×ˢ Ico 0 T)
  pressureContDiff : ContDiffOn ℝ 1 p.uncurry (univ ×ˢ Ico 0 T)
  eq : ∀ x, ∀ t ∈ Ioo 0 T, (∂ₜ u) x t + (u ·∇ₓ u) x t + (∇ₓ p) x t = 0
  div_free : ∀ t ∈ Ioo 0 T, div (u · t) = 0
  init : (u · 0) = u₀

/-- **Odd vector fields in three dimensions.** A vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$
with components $u_1, u_2, u_3$ is odd if, for each $i \in \{1, 2, 3\}$, the component $u_i$ is an
odd function of the $i$-th coordinate and an even function of each of the other two coordinates,
when the remaining coordinates are held fixed. -/
def IsOdd (u : ℝ³ → ℝ³) : Prop :=
  (∀ x₁ x₂, (u !₂[·, x₁, x₂] 0).Odd ∧ (u !₂[·, x₁, x₂] 1).Even ∧ (u !₂[·, x₁, x₂] 2).Even) ∧
  (∀ x₀ x₂, (u !₂[x₀, ·, x₂] 0).Even ∧ (u !₂[x₀, ·, x₂] 1).Odd ∧ (u !₂[x₀, ·, x₂] 2).Even) ∧
  (∀ x₀ x₁, (u !₂[x₀, x₁, ·] 0).Even ∧ (u !₂[x₀, x₁, ·] 1).Even ∧ (u !₂[x₀, x₁, ·] 2).Odd)

private theorem fderiv_neg_smul (T : ℝ) (f : ℝ³ → ℝ³) (x : ℝ³) :
    fderiv ℝ (fun y ↦ -(T • f y)) x = -(T • fderiv ℝ f x) := by
  have h0 : fderiv ℝ (T • f) x = T • fderiv ℝ f x := congrFun (fderiv_const_smul_field T) x
  have h1 : fderiv ℝ (-(T • f)) x = -fderiv ℝ (T • f) x := fderiv_neg
  rw [h0] at h1
  exact h1

private theorem vort_neg_smul (T : ℝ) (f : ℝ³ → ℝ³) (x : ℝ³) :
    vorticity (fun y ↦ -(T • f y)) x = -(T • vorticity f x) := by
  have h := fderiv_neg_smul T f x
  unfold vorticity
  rw [h]
  ext i
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

private theorem div_neg_smul (T : ℝ) (f : ℝ³ → ℝ³) (hf : div f = 0) :
    div (fun y ↦ -(T • f y)) = 0 := by
  funext x
  have h := fderiv_neg_smul T f x
  have h2 := congrFun hf x
  unfold div at h2 ⊢
  rw [h]
  simpa using Or.inr h2

private theorem isOdd_neg_smul (T : ℝ) (f : ℝ³ → ℝ³) (hf : IsOdd f) :
    IsOdd (fun y ↦ -(T • f y)) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨p, q, r⟩ := h1 a b
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · have := p y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]; ring
    · have := q y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
    · have := r y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
  · obtain ⟨p, q, r⟩ := h2 a b
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · have := p y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
    · have := q y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]; ring
    · have := r y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
  · obtain ⟨p, q, r⟩ := h3 a b
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · have := p y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
    · have := q y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]
    · have := r y; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      rw [this]; ring

/-- space-time reflection -/
private noncomputable def revMap (T : ℝ) (z : ℝ³ × ℝ) : ℝ³ × ℝ := (z.1, T * (1 - z.2))

private noncomputable def revLin (T : ℝ) : (ℝ³ × ℝ) →L[ℝ] (ℝ³ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ³ ℝ).prod (-(T • ContinuousLinearMap.snd ℝ ℝ³ ℝ))

private theorem revMap_hasFDerivAt (T : ℝ) (z : ℝ³ × ℝ) : HasFDerivAt (revMap T) (revLin T) z := by
  have h1 : HasFDerivAt (fun z : ℝ³ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ³ ℝ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ³ × ℝ ↦ T * (1 - z.2))
      (-(T • ContinuousLinearMap.snd ℝ ℝ³ ℝ)) z := by
    have := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ³) (F := ℝ) (p := z)).const_sub 1).const_mul T
    simpa using this
  exact h1.prodMk h2

private theorem revMap_contDiff (T : ℝ) : ContDiff ℝ 1 (revMap T) := by
  unfold revMap
  fun_prop

private theorem revMap_lipschitz (T : ℝ) : ∃ K : NNReal, LipschitzWith K (revMap T) := by
  refine ⟨‖revLin T‖₊, ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun z ↦ (revMap_hasFDerivAt T z).differentiableAt) (fun z ↦ ?_)
  rw [(revMap_hasFDerivAt T z).fderiv]

/-- the vorticity as a continuous linear function of the space-time derivative -/
private noncomputable def curlL : ((ℝ³ × ℝ) →L[ℝ] ℝ³) →ₗ[ℝ] ℝ³ where
  toFun B := WithLp.toLp 2 (∑ i, e i ⨯₃ (B (e i, 0)))
  map_add' A B := by
    ext i
    fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring
  map_smul' c B := by
    ext i
    fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

private theorem vorticity_eq_curlL (U : ℝ³ → ℝ → ℝ³) (x : ℝ³) (s : ℝ)
    (h : DifferentiableAt ℝ U.uncurry (x, s)) :
    vorticity (U · s) x = curlL (fderiv ℝ U.uncurry (x, s)) := by
  have h1 : HasFDerivAt (fun y : ℝ³ ↦ (y, s)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) x :=
    hasFDerivAt_prodMk_left x s
  have h2 : HasFDerivAt (U · s) ((fderiv ℝ U.uncurry (x, s)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ))
      x :=
    HasFDerivAt.comp (g := U.uncurry) (f := fun y : ℝ³ ↦ (y, s)) x h.hasFDerivAt h1
  unfold vorticity
  rw [h2.fderiv]
  rfl

private theorem abs_iSup_sub_le {X : Type*} [Nonempty X] (f g : X → ℝ) (hf : BddAbove (range f))
    (hg : BddAbove (range g)) (c : ℝ) (h : ∀ x, |f x - g x| ≤ c) :
    |(⨆ x, f x) - ⨆ x, g x| ≤ c := by
  rw [abs_le]
  constructor
  · have : (⨆ x, g x) ≤ (⨆ x, f x) + c :=
      ciSup_le fun x ↦ by have := le_ciSup hf x; have := abs_le.1 (h x); linarith
    linarith
  · have : (⨆ x, f x) ≤ (⨆ x, g x) + c :=
      ciSup_le fun x ↦ by have := le_ciSup hg x; have := abs_le.1 (h x); linarith
    linarith

private theorem holderOnWith_of_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {C α : NNReal}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ)) : HolderOnWith C α f s := by
  intro z hz w hw
  have := h z hz w hw
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg α),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal this

private theorem bkm_diverges (g : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hgc : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousOn g (Icc 0 t))
    (hlow : ∀ s ∈ Ico (0 : ℝ) 1, c / (1 - s) ≤ g s) :
    Tendsto (fun t ↦ ∫ s in 0..t, g s) (𝓝[<] 1) atTop := by
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, -c * Real.log (1 - t) ≤ ∫ s in 0..t, g s := by
    intro t ht
    have hne : ∀ s ∈ Icc 0 t, 1 - s ≠ 0 := fun s hs ↦ by linarith [hs.2, ht.2]
    have hci : IntervalIntegrable (fun s ↦ c / (1 - s)) MeasureTheory.volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1.le]
      exact continuousOn_const.div (continuous_const.sub continuous_id).continuousOn hne
    have hgi : IntervalIntegrable g MeasureTheory.volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1.le]
      exact hgc t ht
    have h1 : ∫ s in 0..t, c / (1 - s) = -c * Real.log (1 - t) - -c * Real.log (1 - 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -c * Real.log (1 - s))
        (fun s hs ↦ ?_) hci
      rw [uIcc_of_le ht.1.le] at hs
      refine ((((hasDerivAt_id s).const_sub 1).log (hne s hs)).const_mul (-c)).congr_deriv ?_
      have := hne s hs
      simp only [id]
      field_simp
    rw [sub_zero, Real.log_one, mul_zero, sub_zero] at h1
    rw [← h1]
    exact intervalIntegral.integral_mono_on ht.1.le hci hgi fun s hs ↦
      hlow s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hlim : Tendsto (fun t : ℝ ↦ -c * Real.log (1 - t)) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) := by
          exact (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 1 := ht
        simpa using this
    exact (Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot_of_neg (by linarith)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht using hint t ht

private theorem reduction (T₀ T : ℝ) (hT : 0 < T) (hT₀ : T < T₀) (α : NNReal) (hα : 0 < α)
    (V : ℝ³ → ℝ → ℝ³) (P : ℝ³ → ℝ → ℝ)
    (hV : ContDiffOn ℝ 1 V.uncurry (univ ×ˢ Ioo 0 T₀))
    (hP : ContDiffOn ℝ 1 P.uncurry (univ ×ˢ Ioo 0 T₀))
    (hbd : ∀ s₀ ∈ Ioc 0 T, ∃ C : NNReal,
      (∀ z ∈ (univ : Set ℝ³) ×ˢ Icc s₀ T, ‖fderiv ℝ V.uncurry z‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ V.uncurry) (univ ×ˢ Icc s₀ T))
    (heq : ∀ x, ∀ s ∈ Ioo 0 T₀,
      timeDeriv V x s + directionalDeriv V V x s + spaceGrad P x s = 0)
    (hdiv : ∀ s ∈ Ioo 0 T₀, div (V · s) = 0) (hodd : ∀ s ∈ Ioo 0 T₀, IsOdd (V · s))
    (hdec : ∃ C > 0, ∀ x, ‖vorticity (V · T) x‖ ≤ C / (‖x‖ ^ (α : ℝ) + 1))
    (hbkm : ∃ c > 0, ∀ s ∈ Ioc 0 T, ∃ x, c / s ≤ ‖vorticity (V · s) x‖) :
    ∃ α > 0, ∃ u₀, div u₀ = 0 ∧ IsOdd u₀ ∧ IsContDiffHolder ℝ α u₀ ∧
      (∃ C > 0, ∀ x, ‖(∇×u₀) x‖ ≤ C / (‖x‖ ^ (α : ℝ) + 1)) ∧
        ∃ p, ∃ u, (∀ t ∈ Ico 0 1, IsOdd (u · t)) ∧
            IsLocalEulerEquationSolution p u₀ 1 u ∧
              (∀ T ∈ Ioo 0 1, IsContDiffHolderOn ℝ α u.uncurry (univ ×ˢ Icc 0 T)) ∧
                Tendsto (fun t ↦ ∫ s in 0..t, ⨆ x, ‖(∇×(u · s)) x‖) (𝓝[<] 1) atTop := by
  have hopen : IsOpen ((univ : Set ℝ³) ×ˢ Ioo 0 T₀) := isOpen_univ.prod isOpen_Ioo
  have hVd : ∀ x, ∀ s ∈ Ioo 0 T₀, DifferentiableAt ℝ V.uncurry (x, s) := fun x s hs ↦
    (hV.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hs⟩)
  have hPd : ∀ x, ∀ s ∈ Ioo 0 T₀, DifferentiableAt ℝ P.uncurry (x, s) := fun x s hs ↦
    (hP.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hs⟩)
  set u : ℝ³ → ℝ → ℝ³ := fun x t ↦ -(T • V x (T * (1 - t))) with hu
  set p : ℝ³ → ℝ → ℝ := fun x t ↦ T ^ 2 * P x (T * (1 - t)) with hp
  -- time bookkeeping
  have htm : ∀ t ∈ Ico (0 : ℝ) 1, T * (1 - t) ∈ Ioo 0 T₀ := fun t ht ↦
    ⟨mul_pos hT (by linarith [ht.2]), by nlinarith [ht.1, ht.2]⟩
  have hmaps : MapsTo (revMap T) ((univ : Set ℝ³) ×ˢ Ico 0 1) (univ ×ˢ Ioo 0 T₀) :=
    fun z hz ↦ ⟨mem_univ _, htm z.2 hz.2⟩
  have huc : ContDiffOn ℝ 1 u.uncurry (univ ×ˢ Ico 0 1) := by
    have := ((hV.comp (revMap_contDiff T).contDiffOn hmaps).const_smul T).neg
    exact this
  have hpc : ContDiffOn ℝ 1 p.uncurry (univ ×ˢ Ico 0 1) := by
    have := (hP.comp (revMap_contDiff T).contDiffOn hmaps).const_smul (T ^ 2)
    exact this
  have hfd : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ico (0 : ℝ) 1, HasFDerivAt u.uncurry
      (-(T • (fderiv ℝ V.uncurry (revMap T z)).comp (revLin T))) z := by
    intro z hz
    have h1 : HasFDerivAt V.uncurry (fderiv ℝ V.uncurry (revMap T z)) (revMap T z) :=
      (hVd z.1 _ (htm z.2 hz.2)).hasFDerivAt
    exact ((h1.comp z (revMap_hasFDerivAt T z)).const_smul T).neg
  -- the Hölder bound for the space-time derivative on compact time intervals
  have hhol : ∀ T' ∈ Ioo (0 : ℝ) 1, ∃ C : NNReal,
      (∀ z ∈ (univ : Set ℝ³) ×ˢ Icc 0 T', ‖fderiv ℝ u.uncurry z‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ u.uncurry) (univ ×ˢ Icc 0 T') := by
    intro T' hT'
    obtain ⟨C, hC1, hC2⟩ := hbd (T * (1 - T'))
      ⟨mul_pos hT (by linarith [hT'.2]), by nlinarith [hT'.1, hT'.2]⟩
    obtain ⟨K, hK⟩ := revMap_lipschitz T
    have hm : MapsTo (revMap T) ((univ : Set ℝ³) ×ˢ Icc 0 T') (univ ×ˢ Icc (T * (1 - T')) T) :=
      fun z hz ↦ ⟨mem_univ _, by
        have := hz.2.1; have := hz.2.2
        constructor <;> simp only [revMap] <;> nlinarith⟩
    have hsub : (univ : Set ℝ³) ×ˢ Icc 0 T' ⊆ univ ×ˢ Ico 0 1 :=
      fun z hz ↦ ⟨mem_univ _, hz.2.1, hz.2.2.trans_lt hT'.2⟩
    have hform : ∀ z ∈ (univ : Set ℝ³) ×ˢ Icc 0 T', fderiv ℝ u.uncurry z =
        -(T • (fderiv ℝ V.uncurry (revMap T z)).comp (revLin T)) := fun z hz ↦
      (hfd z (hsub hz)).fderiv
    obtain ⟨M, hM⟩ : ∃ M : NNReal, (M : ℝ) = T * ‖revLin T‖ := ⟨⟨_, by positivity⟩, rfl⟩
    refine ⟨max (M * C) (M * (C * K ^ (α : ℝ))), ?_, ?_⟩
    · intro z hz
      rw [hform z hz, norm_neg, norm_smul, Real.norm_of_nonneg hT.le]
      refine le_trans ?_ (NNReal.coe_le_coe.2 (le_max_left _ _))
      have h1 := (fderiv ℝ V.uncurry (revMap T z)).opNorm_comp_le (revLin T)
      have h2 := hC1 _ (hm hz)
      push_cast
      calc T * ‖(fderiv ℝ V.uncurry (revMap T z)).comp (revLin T)‖
          ≤ T * (C * ‖revLin T‖) := by gcongr; exact h1.trans (by gcongr)
        _ = (M : ℝ) * C := by rw [hM]; ring
    · have hdist : ∀ z ∈ (univ : Set ℝ³) ×ˢ Icc 0 T', ∀ w ∈ (univ : Set ℝ³) ×ˢ Icc 0 T',
          dist (fderiv ℝ u.uncurry z) (fderiv ℝ u.uncurry w) ≤
            (M * (C * K ^ (α : ℝ)) : NNReal) * dist z w ^ (α : ℝ) := by
        intro z hz w hw
        have h1 := hC2.dist_le (hm hz) (hm hw)
        have h2 : dist (revMap T z) (revMap T w) ≤ K * dist z w := hK.dist_le_mul z w
        have h3 : dist (revMap T z) (revMap T w) ^ (α : ℝ) ≤
            (K : ℝ) ^ (α : ℝ) * dist z w ^ (α : ℝ) := by
          rw [← Real.mul_rpow (NNReal.coe_nonneg K) dist_nonneg]
          exact Real.rpow_le_rpow dist_nonneg h2 α.2
        rw [dist_eq_norm] at h1 ⊢
        rw [hform z hz, hform w hw]
        have h4 : -(T • (fderiv ℝ V.uncurry (revMap T z)).comp (revLin T)) -
            -(T • (fderiv ℝ V.uncurry (revMap T w)).comp (revLin T)) =
            -(T • (fderiv ℝ V.uncurry (revMap T z) - fderiv ℝ V.uncurry (revMap T w)).comp
              (revLin T)) := by
          rw [ContinuousLinearMap.sub_comp, smul_sub]; abel
        rw [h4, norm_neg, norm_smul, Real.norm_of_nonneg hT.le]
        have h5 := (fderiv ℝ V.uncurry (revMap T z) -
            fderiv ℝ V.uncurry (revMap T w)).opNorm_comp_le
          (revLin T)
        calc T * ‖(fderiv ℝ V.uncurry (revMap T z) - fderiv ℝ V.uncurry (revMap T w)).comp
              (revLin T)‖
            ≤ T * ((C * ((K : ℝ) ^ (α : ℝ) * dist z w ^ (α : ℝ))) * ‖revLin T‖) := by
              gcongr
              refine h5.trans ?_
              gcongr
              exact h1.trans (by gcongr)
          _ = _ := by push_cast; rw [hM]; ring
      exact HolderOnWith.mono_const (holderOnWith_of_dist hdist) (le_max_right _ _)
  have hdu : ∀ x, ∀ t ∈ Ico (0 : ℝ) 1, DifferentiableAt ℝ u.uncurry (x, t) := fun x t ht ↦
    (hfd (x, t) ⟨mem_univ _, ht⟩).differentiableAt
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hinl : ∀ x, ∀ t ∈ Ico (0 : ℝ) 1, HasFDerivAt (u · t)
      ((fderiv ℝ u.uncurry (x, t)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x := fun x t ht ↦
    HasFDerivAt.comp (g := u.uncurry) (f := fun y : ℝ³ ↦ (y, t)) x (hdu x t ht).hasFDerivAt
      (hasFDerivAt_prodMk_left x t)
  refine ⟨α, hα, (u · 0), ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, p, u, ?_, ⟨huc, hpc, ?_, ?_, rfl⟩, ?_, ?_⟩
  · exact div_neg_smul T (V · (T * (1 - 0))) (hdiv _ (htm 0 h01))
  · exact isOdd_neg_smul T (V · (T * (1 - 0))) (hodd _ (htm 0 h01))
  · have h1 : ContDiff ℝ 1 (fun y : ℝ³ ↦ (y, (0 : ℝ))) := by fun_prop
    exact contDiffOn_univ.1 (huc.comp h1.contDiffOn fun y _ ↦ ⟨mem_univ _, h01⟩)
  · obtain ⟨C, hC, -⟩ := hhol (1 / 2) ⟨by norm_num, by norm_num⟩
    refine isBounded_iff_forall_norm_le.2 ⟨C * ‖ContinuousLinearMap.inl ℝ ℝ³ ℝ‖, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    rw [(hinl x 0 h01).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    exact hC (x, 0) ⟨mem_univ _, by norm_num, by norm_num⟩
  · obtain ⟨C, -, hC⟩ := hhol (1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨C * ‖ContinuousLinearMap.inl ℝ ℝ³ ℝ‖₊, holderOnWith_univ.1
      (holderOnWith_of_dist fun x _ y _ ↦ ?_)⟩
    have h1 := hC.dist_le (x := (x, 0)) (y := (y, 0)) ⟨mem_univ _, by norm_num, by norm_num⟩
      ⟨mem_univ _, by norm_num, by norm_num⟩
    have h2 : dist ((x, (0 : ℝ)) : ℝ³ × ℝ) (y, 0) = dist x y := by simp [Prod.dist_eq]
    rw [h2] at h1
    rw [(hinl x 0 h01).fderiv, (hinl y 0 h01).fderiv, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [dist_eq_norm] at h1
    push_cast
    calc _ ≤ (C * dist x y ^ (α : ℝ)) * ‖ContinuousLinearMap.inl ℝ ℝ³ ℝ‖ := by gcongr
      _ = _ := by ring
  · obtain ⟨C, hC, h⟩ := hdec
    refine ⟨T * C, by positivity, fun x ↦ ?_⟩
    have h1 : vorticity (u · 0) x = -(T • vorticity (V · (T * (1 - 0))) x) :=
      vort_neg_smul T (V · (T * (1 - 0))) x
    rw [h1, show T * (1 - (0 : ℝ)) = T by ring, norm_neg, norm_smul, Real.norm_of_nonneg hT.le,
        mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h x) hT.le
  · exact fun t ht ↦ isOdd_neg_smul T (V · (T * (1 - t))) (hodd _ (htm t ht))
  · intro x t ht
    have hs := htm t (Ioo_subset_Ico_self ht)
    set s := T * (1 - t) with hsdef
    have hVx : HasDerivAt (V x) (deriv (V x) s) s := by
      have h1 : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ³ ℝ) s :=
        hasFDerivAt_prodMk_right x s
      have h2 := HasFDerivAt.comp (g := V.uncurry) (f := fun r : ℝ ↦ (x, r)) s
        (hVd x s hs).hasFDerivAt h1
      exact h2.differentiableAt.hasDerivAt
    have h1 : timeDeriv u x t = T ^ 2 • timeDeriv V x s := by
      have h3 : HasDerivAt (fun r : ℝ ↦ T * (1 - r)) (T * -1) t :=
        ((hasDerivAt_id t).const_sub 1).const_mul T
      have h4 : HasDerivAt (u x) (-(T • ((T * -1) • deriv (V x) s))) t :=
        ((HasDerivAt.scomp t hVx h3).const_smul T).neg
      unfold timeDeriv
      rw [h4.deriv]
      module
    have h2 : directionalDeriv u u x t = T ^ 2 • directionalDeriv V V x s := by
      unfold directionalDeriv
      have h3 : fderiv ℝ (fun y ↦ u y t) x = -(T • fderiv ℝ (V · s) x) :=
        fderiv_neg_smul T (V · s) x
      have h4 : u x t = -(T • V x s) := rfl
      rw [h3, h4]
      simp only [map_neg, map_smul, neg_apply, smul_apply]
      module
    have h3 : spaceGrad p x t = T ^ 2 • spaceGrad P x s := by
      unfold spaceGrad gradient
      have h4 : fderiv ℝ ((T ^ 2) • (P · s)) x = T ^ 2 • fderiv ℝ (P · s) x :=
        congrFun (fderiv_const_smul_field (T ^ 2)) x
      have h5 : (fun y ↦ p y t) = (T ^ 2) • (P · s) := rfl
      rw [h5, h4, map_smul]
    rw [h1, h2, h3, ← smul_add, ← smul_add, heq x s hs, smul_zero]
  · exact fun t ht ↦ div_neg_smul T (V · (T * (1 - t))) (hdiv _ (htm t (Ioo_subset_Ico_self ht)))
  · intro T' hT'
    obtain ⟨C, hC1, hC2⟩ := hhol T' hT'
    have hsub : (univ : Set ℝ³) ×ˢ Icc 0 T' ⊆ univ ×ˢ Ico 0 1 :=
      fun z hz ↦ ⟨mem_univ _, hz.2.1, hz.2.2.trans_lt hT'.2⟩
    have hw : ∀ z ∈ (univ : Set ℝ³) ×ˢ Icc 0 T',
        fderivWithin ℝ u.uncurry (univ ×ˢ Icc 0 T') z = fderiv ℝ u.uncurry z := fun z hz ↦
      (hfd z (hsub hz)).differentiableAt.fderivWithin
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT'.1)) z hz)
    refine ⟨huc.mono hsub, isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩, C, fun z hz w hw' ↦ ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hw z hz]; exact hC1 z hz
    · rw [hw z hz, hw w hw']; exact hC2 z hz w hw'
  · obtain ⟨c, hc, hbk⟩ := hbkm
    set g : ℝ → ℝ := fun s ↦ ⨆ x, ‖vorticity (u · s) x‖ with hg
    set K : ℝ := ‖LinearMap.toContinuousLinearMap curlL‖ with hK
    have hKb : ∀ B, ‖curlL B‖ ≤ K * ‖B‖ := fun B ↦
      (LinearMap.toContinuousLinearMap curlL).le_opNorm B
    have hK0 : 0 ≤ K := (LinearMap.toContinuousLinearMap curlL).opNorm_nonneg
    have hcurl : ∀ x, ∀ t ∈ Ico (0 : ℝ) 1,
        vorticity (u · t) x = curlL (fderiv ℝ u.uncurry (x, t)) := fun x t ht ↦
      vorticity_eq_curlL u x t (hdu x t ht)
    have hbdd : ∀ t ∈ Ico (0 : ℝ) 1, BddAbove (range fun x ↦ ‖vorticity (u · t) x‖) := by
      intro t ht
      obtain ⟨C, hC, -⟩ := hhol ((1 + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨K * C, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp only [hcurl x t ht]
      exact (hKb _).trans (mul_le_mul_of_nonneg_left
        (hC (x, t) ⟨mem_univ _, ht.1, by linarith [ht.2]⟩) hK0)
    have hgc : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousOn g (Icc 0 t) := by
      intro t ht
      obtain ⟨C, -, hC⟩ := hhol t ht
      obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = K := ⟨⟨K, hK0⟩, rfl⟩
      have hH : HolderOnWith (K' * C) α g (Icc 0 t) := by
        refine holderOnWith_of_dist fun a ha b hb ↦ ?_
        have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.trans_lt ht.2⟩
        have hb' : b ∈ Ico (0 : ℝ) 1 := ⟨hb.1, hb.2.trans_lt ht.2⟩
        rw [Real.dist_eq]
        refine abs_iSup_sub_le _ _ (hbdd a ha') (hbdd b hb') _ fun x ↦ ?_
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [hcurl x a ha', hcurl x b hb', ← map_sub]
        have h1 := hC.dist_le (x := (x, a)) (y := (x, b)) ⟨mem_univ _, ha⟩ ⟨mem_univ _, hb⟩
        have h2 : dist ((x, a) : ℝ³ × ℝ) (x, b) = dist a b := by simp [Prod.dist_eq]
        rw [h2, dist_eq_norm] at h1
        refine (hKb _).trans ((mul_le_mul_of_nonneg_left h1 hK0).trans (le_of_eq ?_))
        push_cast
        rw [hK']
        ring
      exact hH.continuousOn hα
    have hlow : ∀ s ∈ Ico (0 : ℝ) 1, c / (1 - s) ≤ g s := by
      intro s hs
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      obtain ⟨x, hx⟩ := hbk (T * (1 - s)) ⟨mul_pos hT hs1, by nlinarith [hs.1]⟩
      refine le_trans ?_ (le_ciSup (hbdd s hs) x)
      have h1 : vorticity (u · s) x = -(T • vorticity (V · (T * (1 - s))) x) :=
        vort_neg_smul T (V · (T * (1 - s))) x
      simp only [h1, norm_neg, norm_smul, Real.norm_of_nonneg hT.le]
      calc c / (1 - s) = T * (c / (T * (1 - s))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hx hT.le
    exact bkm_diverges g c hc hgc hlow

private theorem dd_fst {V : ℝ³ × ℝ → ℝ³} {x : ℝ³} {s : ℝ} (h : DifferentiableAt ℝ V (x,
    s)) (w : ℝ³) :
    fderiv ℝ (fun y ↦ V (y, s)) x w = fderiv ℝ V (x, s) (w, 0) := by
  have h2 : HasFDerivAt (fun y ↦ V (y, s))
      ((fderiv ℝ V (x, s)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x :=
    HasFDerivAt.comp (g := V) (f := fun y : ℝ³ ↦ (y, s))
        x h.hasFDerivAt (hasFDerivAt_prodMk_left x s)
  rw [h2.fderiv]; rfl

private theorem vort_comp {V : ℝ³ × ℝ → ℝ³} {x : ℝ³} {s : ℝ} (h : DifferentiableAt ℝ V (x, s)) :
    vorticity (fun y ↦ V (y, s)) x = !₂[DD V s x 2 1 - DD V s x 1 2, DD V s x 0 2 - DD V s x 2 0,
      DD V s x 1 0 - DD V s x 0 1] := by
  have h1 : ∀ i j, fderiv ℝ (fun y ↦ V (y, s)) x (e j) i = DD V s x i j := fun i j ↦ by
    rw [dd_fst h]; rfl
  unfold vorticity
  ext i
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three, h1] <;> simp [e]

private theorem grad_coord (f : ℝ³ → ℝ) (x : ℝ³) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single i (1 : ℝ))
    (y := fderiv ℝ f x)
  rw [← h, gradient, EuclideanSpace.inner_single_right]
  simp

private theorem odd_of_eqv {f : ℝ³ → ℝ³} (h : ∀ a b t c h y,
    f (Ug a b t c h y) = Ug a b t c h (f y)) :
    IsOdd f := by
  have r0 : ∀ y0 y1 y2 : ℝ, f !₂[-y0, y1, y2] =
      !₂[-(f !₂[y0, y1, y2] 0), f !₂[y0, y1, y2] 1, f !₂[y0, y1, y2] 2] := by
    intro y0 y1 y2
    have := h (-1) 0 (-1) 1 (by norm_num) !₂[y0, y1, y2]
    rw [Ug_apply, Ug_apply] at this
    simpa using this
  have r1 : ∀ y0 y1 y2 : ℝ, f !₂[y0, -y1, y2] =
      !₂[f !₂[y0, y1, y2] 0, -(f !₂[y0, y1, y2] 1), f !₂[y0, y1, y2] 2] := by
    intro y0 y1 y2
    have := h 1 0 (-1) 1 (by norm_num) !₂[y0, y1, y2]
    rw [Ug_apply, Ug_apply] at this
    simpa using this
  have r2 : ∀ y0 y1 y2 : ℝ, f !₂[y0, y1, -y2] =
      !₂[f !₂[y0, y1, y2] 0, f !₂[y0, y1, y2] 1, -(f !₂[y0, y1, y2] 2)] := by
    intro y0 y1 y2
    have := h 1 0 1 (-1) (by norm_num) !₂[y0, y1, y2]
    rw [Ug_apply, Ug_apply] at this
    simpa using this
  refine ⟨fun a b ↦ ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩, fun a b ↦ ⟨fun y ↦ ?_, fun y ↦ ?_,
      fun y ↦ ?_⟩,
    fun a b ↦ ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · simp only [r0]; rfl
  · simp only [r0]; rfl
  · simp only [r0]; rfl
  · simp only [r1]; rfl
  · simp only [r1]; rfl
  · simp only [r1]; rfl
  · simp only [r2]; rfl
  · simp only [r2]; rfl
  · simp only [r2]; rfl

/-- **Elgindi's theorem: finite-time singularity of $C^{1,\alpha}$ Euler flows.** There exist a
real number $\alpha > 0$ and a vector field $u_0 : \mathbb{R}^3 \to \mathbb{R}^3$ that is odd,
has divergence $0$ at every point and lies in $C^{1,\alpha}(\mathbb{R}^3)$, together with a
constant $C > 0$ such that its vorticity satisfies
$|(\nabla \times u_0)(x)| \le C / (|x|^\alpha + 1)$ for every $x \in \mathbb{R}^3$, and there
exist functions $p : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$ and
$u : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^3$ such that $u(\cdot, t)$ is odd for every
$t \in [0, 1)$, $u$ is a local solution of the incompressible Euler equations up to time $1$
with pressure $p$ and initial data $u_0$, $u$ lies in $C^{1,\alpha}(\mathbb{R}^3 \times [0, T])$
as a function of $(x, t)$ for every $T \in (0, 1)$, and
$$\int_0^t \sup_{x \in \mathbb{R}^3} |(\nabla \times u(\cdot, s))(x)| \, ds \to +\infty$$
as $t \to 1^-$. Here $|\cdot|$ is the Euclidean norm, differentiability is over $\mathbb{R}$, and
$\mathbb{R}^3 \times \mathbb{R}$ carries the norm $\max(|x|, |t|)$.

Elgindi states the conclusion for the unique local odd solution in this class. Uniqueness of
solutions up to any time $T$ at which they exist was already known, so only existence is
asserted here.

Source: T. M. Elgindi, `Finite-time singularity formation for C^{1,α} solutions to the incompressible Euler equations on ℝ³`, Annals of Math, 194 (3) 2021. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2021-194-3-FiniteTimeSingularity.lean Via leanprover/lean-eval@38361be, problem `annals_finite_time_singularity`.
-/
public theorem theorem_1 :
    ∃ α > 0, ∃ u₀, div u₀ = 0 ∧ IsOdd u₀ ∧ IsContDiffHolder ℝ α u₀ ∧
      (∃ C > 0, ∀ x, ‖(∇×u₀) x‖ ≤ C / (‖x‖ ^ (α : ℝ) + 1)) ∧
        ∃ p, ∃ u, (∀ t ∈ Ico 0 1, IsOdd (u · t)) ∧
            IsLocalEulerEquationSolution p u₀ 1 u ∧
              (∀ T ∈ Ioo 0 1, IsContDiffHolderOn ℝ α u.uncurry (univ ×ˢ Icc 0 T)) ∧
                Tendsto (fun t ↦ ∫ s in 0..t, ⨆ x, ‖(∇×(u · s)) x‖) (𝓝[<] 1) atTop := by
  obtain ⟨T₀, α, V, Q, hT, hα, hV, hQ, hbd, hmom, hdiv, heq, hc3, ⟨R, hR, hsupp⟩, c, hc, hbig⟩ :=
    forward
  have hopen : IsOpen ((univ : Set ℝ³) ×ˢ Ioo 0 T₀) := isOpen_univ.prod isOpen_Ioo
  have hVd : ∀ x, ∀ s ∈ Ioo 0 T₀, DifferentiableAt ℝ V (x, s) := fun x s hs ↦
    (hV.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hs⟩)
  have hQd : ∀ x, ∀ s ∈ Ioo 0 T₀, DifferentiableAt ℝ Q (x, s) := fun x s hs ↦
    (hQ.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hs⟩)
  have hVi : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun z ↦ V z i) (univ ×ˢ Ioo 0 T₀) := fun i ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have hent : ∀ x s i j, |DD V s x i j| ≤ ‖fderiv ℝ V (x, s)‖ := by
    intro x s i j
    refine (coord_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    simp
  refine reduction T₀ (T₀ / 2) (half_pos hT) (half_lt_self hT) ⟨α, hα.le⟩ hα (fun x s ↦ V (x, s))
    (fun x s ↦ -(Q (x, s) + (V (x, s) 0 ^ 2 + V (x, s) 1 ^ 2 + V (x, s) 2 ^ 2) / 2)) hV ?_ ?_ ?_ ?_
    ?_ ?_ ⟨c / 2, half_pos hc, ?_⟩
  · exact (hQ.add ((((hVi 0).pow 2).add ((hVi 1).pow 2)).add ((hVi 2).pow 2) |>.div_const 2)).neg
  · intro s₀ hs₀
    obtain ⟨C, hC, h⟩ := hbd (s₀ / 2) (half_pos hs₀.1)
    have hm : ∀ z ∈ (univ : Set ℝ³) ×ˢ Icc s₀ (T₀ / 2), z.2 ∈ Ioo (s₀ / 2) T₀ := fun z hz ↦
      ⟨(half_lt_self hs₀.1).trans_le hz.2.1, hz.2.2.trans_lt (half_lt_self hT)⟩
    refine ⟨⟨C, hC⟩, fun z hz ↦ (h z z (hm z hz) (hm z hz)).1,
        holderOnWith_of_dist fun z hz w hw ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (h z w (hm z hz) (hm w hw)).2
  · intro x s hs
    ext i
    have t1 : timeDeriv (fun x s ↦ V (x, s)) x s = fderiv ℝ V (x, s) (0, 1) := by
      have h1 : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ³ ℝ) s :=
        hasFDerivAt_prodMk_right x s
      have h2 := (HasFDerivAt.comp (g := V) (f := fun r : ℝ ↦ (x, r)) s
        (hVd x s hs).hasFDerivAt h1).hasDerivAt
      change deriv (V ∘ fun r : ℝ ↦ (x, r)) s = _
      rw [h2.deriv]; rfl
    have t2 : directionalDeriv (fun x s ↦ V (x, s)) (fun x s ↦ V (x, s)) x s =
        fderiv ℝ V (x, s) (V (x, s), 0) := dd_fst (hVd x s hs) _
    have hl : HasFDerivAt (fun y : ℝ³ ↦ (y, s)) (ContinuousLinearMap.inl ℝ ℝ³ ℝ) x :=
      hasFDerivAt_prodMk_left x s
    have hq := HasFDerivAt.comp (g := Q) (f := fun y : ℝ³ ↦ (y, s)) x (hQd x s hs).hasFDerivAt hl
    have hv := fun j : Fin 3 ↦ HasFDerivAt.comp (g := fun z ↦ V z j) (f := fun y : ℝ³ ↦ (y, s)) x
      ((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp (x, s) (hVd x s hs).hasFDerivAt) hl
    have hp : HasFDerivAt (fun y : ℝ³ ↦
        -(Q (y, s) + (V (y, s) 0 ^ 2 + V (y, s) 1 ^ 2 + V (y, s) 2 ^ 2) / 2)) _ x :=
      (hq.add (((((hv 0).pow 2).add ((hv 1).pow 2)).add ((hv 2).pow 2)).mul_const (1 / 2))).neg
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simp only [Function.comp_def, Pi.neg_apply, Pi.add_apply]; ring)
    have t3 : spaceGrad (fun x s ↦ -(Q (x, s) + (V (x, s) 0 ^ 2 + V (x, s) 1 ^ 2 +
        V (x, s) 2 ^ 2) / 2)) x s i = -(fderiv ℝ Q (x, s) (EuclideanSpace.single i 1, 0) +
        (V (x, s) 0 * DD V s x 0 i + V (x, s) 1 * DD V s x 1 i + V (x, s) 2 * DD V s x 2 i)) := by
      unfold spaceGrad
      rw [grad_coord, hp.fderiv]
      simp [DD]
      ring
    have h4 := hmom x s hs i
    rw [Fin.sum_univ_three] at h4
    simp only [PiLp.add_apply, PiLp.zero_apply]
    rw [t1, t2, t3, DD_apply, Fin.sum_univ_three]
    linarith
  · intro s hs
    funext x
    have h1 := LinearMap.trace_eq_sum_inner
      ((fderiv ℝ (fun y ↦ V (y, s)) x : ℝ³ →L[ℝ] ℝ³) : ℝ³ →ₗ[ℝ] ℝ³)
          (EuclideanSpace.basisFun (Fin 3) ℝ)
    have h2 : ∀ i, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fderiv ℝ (fun y ↦ V (y, s)) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = DD V s x i i := by
      intro i
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, dd_fst (hVd x s hs)]
      simp [DD]
    refine h1.trans ?_
    rw [Fin.sum_univ_three]
    have h3 := hdiv x s hs
    rw [← h2 0, ← h2 1, ← h2 2] at h3
    exact h3
  · intro s hs
    exact odd_of_eqv fun a b t c h y ↦ heq a b t c h y s hs
  · obtain ⟨C, hC, h⟩ := hbd (T₀ / 4) (by positivity)
    have hs : T₀ / 2 ∈ Ioo 0 T₀ := ⟨by positivity, half_lt_self hT⟩
    refine ⟨(6 * C + 1) * (R ^ α + 1), by positivity, fun x ↦ ?_⟩
    have hz : (0 : ℝ) < ‖x‖ ^ α + 1 := by positivity
    change ‖vorticity (fun y ↦ V (y, T₀ / 2)) x‖ ≤ _ / (‖x‖ ^ α + 1)
    rw [vort_comp (hVd x _ hs)]
    by_cases hx : R < ‖x‖
    · obtain ⟨a, b⟩ := hsupp x _ hs hx
      rw [a, b, hc3 x _ hs]
      have : (!₂[0, 0, 0] : ℝ³) = 0 := by ext i; fin_cases i <;> rfl
      rw [this, norm_zero]; positivity
    · rw [le_div_iff₀ hz]
      have hb := fun i j ↦ (hent x (T₀ / 2) i j).trans
        (h (x, T₀ / 2) (x, T₀ / 2) ⟨by linarith, hs.2⟩ ⟨by linarith, hs.2⟩).1
      have hb2 : ∀ i j k l, |DD V (T₀ / 2) x i j - DD V (T₀ / 2) x k l| ≤ 2 * C := fun i j k l ↦
        (abs_sub _ _).trans (by linarith [hb i j, hb k l])
      have h1 : ‖(!₂[DD V (T₀ / 2) x 2 1 - DD V (T₀ / 2) x 1 2, DD V (T₀ / 2) x 0 2 -
          DD V (T₀ / 2) x 2 0, DD V (T₀ / 2) x 1 0 - DD V (T₀ / 2) x 0 1] : ℝ³)‖ ≤ 3 * (2 * C) := by
        refine norm_le_three _ _ fun i ↦ ?_
        fin_cases i
        · exact hb2 _ _ _ _
        · exact hb2 _ _ _ _
        · exact hb2 _ _ _ _
      have h2 : ‖x‖ ^ α ≤ R ^ α := Real.rpow_le_rpow (norm_nonneg _) (not_lt.1 hx) hα.le
      exact mul_le_mul (h1.trans (by linarith)) (by linarith) hz.le (by positivity)
  · intro s hs
    have hs' : s ∈ Ioo 0 T₀ := ⟨hs.1, hs.2.trans_lt (half_lt_self hT)⟩
    obtain ⟨x, hx⟩ := hbig s hs'
    refine ⟨x, ?_⟩
    change _ ≤ ‖vorticity (fun y ↦ V (y, s)) x‖
    rw [vort_comp (hVd x _ hs')]
    set w : ℝ³ := !₂[DD V s x 2 1 - DD V s x 1 2, DD V s x 0 2 - DD V s x 2 0,
      DD V s x 1 0 - DD V s x 0 1] with hw
    have h0 : |DD V s x 2 1 - DD V s x 1 2| ≤ ‖w‖ := coord_le w 0
    have h1 : |DD V s x 0 2 - DD V s x 2 0| ≤ ‖w‖ := coord_le w 1
    calc c / 2 / s = c / s / 2 := by ring
      _ ≤ _ := by linarith

end FiniteTimeSingularity

end MathlibExt.Analysis.FiniteTimeSingularityWanted
