/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.ExponentialMagneticScreening
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for exponential magnetic screening in the London model

On the instance `μ₀ = n = m = q = 1`, `B₀ = 2` and `λ = 1`, with
`b x = 2 exp (-x)`, `B p = (0, 0, 2 exp (-(p 0)))` and `J p = (0, 2 exp (-(p 0)), 0)`,
and on the non-degenerate instance `μ₀ = n = q = 1`, `m = 4`, `B₀ = 2` and `λ = 2`, with
`b x = 2 exp (-x / 2)`, `B p = (0, 0, 2 exp (-(p 0) / 2))` and
`J p = (0, exp (-(p 0) / 2), 0)`,
all hypotheses of the screening theorem hold: each profile is smooth and bounded with
the correct surface value, and both Ampère's law and London's equation hold by direct
computation of the curls. The examples read off the field formula at the surface and
at an interior point, and the current formula on the half-space, in both cases.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, online edition, California Institute of Technology,
Sections 21-5 and 21-6: https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6.
-/

namespace PhyslibExtTest.CondensedMatter.ExponentialMagneticScreening

private noncomputable def bfun : ℝ → ℝ := fun x => 2 * Real.exp (-x)

private noncomputable def Bfun : Space → EuclideanSpace ℝ (Fin 3) :=
  fun p => WithLp.toLp 2 ![0, 0, 2 * Real.exp (-(p 0))]

private noncomputable def Jfun : Space → EuclideanSpace ℝ (Fin 3) :=
  fun p => WithLp.toLp 2 ![0, 2 * Real.exp (-(p 0)), 0]

private noncomputable def bfun2 : ℝ → ℝ := fun x => 2 * Real.exp (-x / 2)

private noncomputable def Bfun2 : Space → EuclideanSpace ℝ (Fin 3) :=
  fun p => WithLp.toLp 2 ![0, 0, 2 * Real.exp (-(p 0) / 2)]

private noncomputable def Jfun2 : Space → EuclideanSpace ℝ (Fin 3) :=
  fun p => WithLp.toLp 2 ![0, Real.exp (-(p 0) / 2), 0]

private theorem hasFDerivAt_eval0_t (p : Space) :
    HasFDerivAt (fun q : Space => q 0) (Space.coordCLM 0) p := by
  have h : (fun q : Space => q 0) = ⇑(Space.coordCLM 0) := by
    funext q
    simp [Space.coordCLM_apply, Space.coord_apply]
  rw [h]
  exact (Space.coordCLM 0).hasFDerivAt

private theorem deriv_comp_eval0_t (g : ℝ → ℝ) (g' : ℝ) (p : Space) (x0 : ℝ)
    (hg : HasDerivAt g g' x0) (hp : p 0 = x0) (μ : Fin 3) :
    Space.deriv μ (fun q : Space => g (q 0)) p = g' * (if μ = 0 then (1 : ℝ) else 0) := by
  have hg' : HasFDerivAt g ((1 : ℝ →L[ℝ] ℝ).smulRight g') (p 0) := by
    rw [hp]; exact hg.hasFDerivAt
  have hc := hg'.comp p (hasFDerivAt_eval0_t p)
  have hfd := hc.fderiv
  have hval : fderiv ℝ (fun q : Space => g (q 0)) p (Space.basis μ)
      = g' * (Space.coordCLM 0 (Space.basis μ)) := by
    have hcongr := congrArg (fun F => F (Space.basis μ)) hfd
    simpa [Function.comp_def, mul_comm] using hcongr
  rw [Space.deriv_eq, hval]
  congr 1
  rw [Space.coordCLM_apply, Space.coord_apply, Space.basis_apply]

private theorem curl_apply_t (F : Space → EuclideanSpace ℝ (Fin 3)) (p : Space) (i : Fin 3) :
    Space.curl F p i =
      Space.deriv (i + 1) (fun x => F x (i + 2)) p -
        Space.deriv (i + 2) (fun x => F x (i + 1)) p := rfl

private theorem test_hasDerivAt (x0 : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * Real.exp (-x)) (2 * (Real.exp (-x0) * -1)) x0 := by
  simpa using ((hasDerivAt_id' x0).neg.exp.const_mul 2)

private theorem test_hasDerivAt2B (x0 : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * Real.exp (-x / 2))
      (2 * (Real.exp (-x0 / 2) * (-1 / 2))) x0 := by
  simpa using (((hasDerivAt_id' x0).neg.div_const 2).exp.const_mul 2)

private theorem test_hasDerivAt2J (x0 : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (Real.exp (-x0 / 2) * (-1 / 2)) x0 := by
  simpa using (((hasDerivAt_id' x0).neg.div_const 2).exp)

private theorem screening_instance :
    (∀ x : ℝ, 0 ≤ x → bfun x = 2 * Real.exp (-x / (1:ℝ))) ∧
    ∀ p : Space, 0 < p 0 → Jfun p
      = WithLp.toLp 2 ![0, 2 / (1 * 1) * Real.exp (-(p 0) / 1), 0] := by
  have hLam : (1:ℝ) = Real.sqrt (1 / (1 * 1 * 1 ^ 2)) := by
    have h1 : (1:ℝ) / (1 * 1 * 1 ^ 2) = 1 := by norm_num
    rw [h1, Real.sqrt_one]
  have hcont : ContinuousOn bfun (Set.Ici 0) := by
    have hc : Continuous bfun := by
      change Continuous (fun x : ℝ => 2 * Real.exp (-x))
      fun_prop
    exact hc.continuousOn
  have hsmooth : ContDiffOn ℝ 2 bfun (Set.Ioi 0) := by
    have hc : ContDiff ℝ 2 bfun := by
      change ContDiff ℝ 2 (fun x : ℝ => 2 * Real.exp (-x))
      fun_prop
    exact hc.contDiffOn
  have hbound : Bornology.IsBounded (bfun '' Set.Ici 0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Real.norm_eq_abs]
    have hx0 : (0:ℝ) ≤ x := hx
    have he : Real.exp (-x) ≤ 1 := by
      have hle := Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
      simpa using hle
    have he0 : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
    simp only [bfun]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg he0]
    linarith
  have hsurf : bfun 0 = 2 := by simp [bfun]
  have hB : ∀ p : Space, 0 < p 0 → Bfun p = WithLp.toLp 2 ![0, 0, bfun (p 0)] := by
    intro p hp
    simp [Bfun, bfun]
  have hJsmooth : ContDiffOn ℝ 1 Jfun {p : Space | 0 < p 0} := by
    apply ContDiff.contDiffOn
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [WithLp.ofLp_toLp, Jfun] using (contDiff_const (c := (0:ℝ)) (E := Space) (n := 1))
    · simp [Jfun, WithLp.ofLp_toLp]
      fun_prop
    · simpa [WithLp.ofLp_toLp, Jfun] using (contDiff_const (c := (0:ℝ)) (E := Space) (n := 1))
  have hB0 : (fun q : Space => Bfun q 0) = fun _ => (0:ℝ) := by funext q; simp [Bfun]
  have hB1 : (fun q : Space => Bfun q 1) = fun _ => (0:ℝ) := by funext q; simp [Bfun]
  have hB2 : (fun q : Space => Bfun q 2) = (fun q => 2 * Real.exp (-(q 0))) := by
    funext q; simp [Bfun]
  have hJ0 : (fun q : Space => Jfun q 0) = fun _ => (0:ℝ) := by funext q; simp [Jfun]
  have hJ1 : (fun q : Space => Jfun q 1) = (fun q => 2 * Real.exp (-(q 0))) := by
    funext q; simp [Jfun]
  have hJ2 : (fun q : Space => Jfun q 2) = fun _ => (0:ℝ) := by funext q; simp [Jfun]
  have hAmp : ∀ p : Space, 0 < p 0 → Space.curl Bfun p = (1:ℝ) • Jfun p := by
    intro p hp
    have dB0 : ∀ μ : Fin 3, Space.deriv μ (fun q => Bfun q 0) p = 0 := by
      intro μ; rw [hB0]; exact Space.deriv_const 0 μ
    have dB1 : ∀ μ : Fin 3, Space.deriv μ (fun q => Bfun q 1) p = 0 := by
      intro μ; rw [hB1]; exact Space.deriv_const 0 μ
    have dB2 : ∀ μ : Fin 3, Space.deriv μ (fun q => Bfun q 2) p
        = (2 * (Real.exp (-(p 0)) * -1)) * (if μ = 0 then (1:ℝ) else 0) := by
      intro μ
      have hcomp := deriv_comp_eval0_t _ _ p (p 0) (test_hasDerivAt (p 0)) rfl μ
      rw [hB2]
      simpa using hcomp
    ext i
    fin_cases i
    · change Space.curl Bfun p 0 = ((1:ℝ) • Jfun p) 0
      have c0 : Space.curl Bfun p 0 = 0 := by
        have h0 : Space.curl Bfun p 0 =
            Space.deriv 1 (fun x => Bfun x 2) p - Space.deriv 2 (fun x => Bfun x 1) p := by
          rw [curl_apply_t]; simp
        rw [h0, dB2 1, dB1 2]
        simp
      have e0 : ((1:ℝ) • Jfun p) 0 = 0 := by
        rw [one_smul]
        exact congrFun hJ0 p
      rw [c0]
      exact e0.symm
    · change Space.curl Bfun p 1 = ((1:ℝ) • Jfun p) 1
      have c1 : Space.curl Bfun p 1 = 2 * Real.exp (-(p 0)) := by
        have h1 : Space.curl Bfun p 1 =
            Space.deriv 2 (fun x => Bfun x 0) p - Space.deriv 0 (fun x => Bfun x 2) p := by
          rw [curl_apply_t]; simp
        rw [h1, dB0 2, dB2 0]
        simp
      have e1 : ((1:ℝ) • Jfun p) 1 = 2 * Real.exp (-(p 0)) := by
        rw [one_smul]
        exact congrFun hJ1 p
      rw [c1]
      exact e1.symm
    · change Space.curl Bfun p 2 = ((1:ℝ) • Jfun p) 2
      have c2 : Space.curl Bfun p 2 = 0 := by
        have h2 : Space.curl Bfun p 2 =
            Space.deriv 0 (fun x => Bfun x 1) p - Space.deriv 1 (fun x => Bfun x 0) p := by
          rw [curl_apply_t]; simp
        rw [h2, dB1 0, dB0 1]
        simp
      have e2 : ((1:ℝ) • Jfun p) 2 = 0 := by
        rw [one_smul]
        exact congrFun hJ2 p
      rw [c2]
      exact e2.symm
  have hLon : ∀ p : Space, 0 < p 0 → Space.curl Jfun p = ((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p := by
    intro p hp
    have dJ0 : ∀ μ : Fin 3, Space.deriv μ (fun q => Jfun q 0) p = 0 := by
      intro μ; rw [hJ0]; exact Space.deriv_const 0 μ
    have dJ1 : ∀ μ : Fin 3, Space.deriv μ (fun q => Jfun q 1) p
        = (2 * (Real.exp (-(p 0)) * -1)) * (if μ = 0 then (1:ℝ) else 0) := by
      intro μ
      have hcomp := deriv_comp_eval0_t _ _ p (p 0) (test_hasDerivAt (p 0)) rfl μ
      rw [hJ1]
      simpa using hcomp
    have dJ2 : ∀ μ : Fin 3, Space.deriv μ (fun q => Jfun q 2) p = 0 := by
      intro μ; rw [hJ2]; exact Space.deriv_const 0 μ
    have cneg : (-(1 * 1 ^ 2 / (1:ℝ)) : ℝ) = -1 := by norm_num
    ext i
    fin_cases i
    · change Space.curl Jfun p 0 = ((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p 0
      have c0 : Space.curl Jfun p 0 = 0 := by
        have h0 : Space.curl Jfun p 0 =
            Space.deriv 1 (fun x => Jfun x 2) p - Space.deriv 2 (fun x => Jfun x 1) p := by
          rw [curl_apply_t]; simp
        rw [h0, dJ2 1, dJ1 2]
        simp
      have e0 : (((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p) 0 = 0 := by
        have h : (Bfun p) 0 = 0 := congrFun hB0 p
        simp [h]
      rw [c0]
      exact e0.symm
    · change Space.curl Jfun p 1 = ((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p 1
      have c1 : Space.curl Jfun p 1 = 0 := by
        have h1 : Space.curl Jfun p 1 =
            Space.deriv 2 (fun x => Jfun x 0) p - Space.deriv 0 (fun x => Jfun x 2) p := by
          rw [curl_apply_t]; simp
        rw [h1, dJ0 2, dJ2 0]
        simp
      have e1 : (((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p) 1 = 0 := by
        have h : (Bfun p) 1 = 0 := congrFun hB1 p
        simp [h]
      rw [c1]
      exact e1.symm
    · change Space.curl Jfun p 2 = ((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p 2
      have c2 : Space.curl Jfun p 2 = -(2 * Real.exp (-(p 0))) := by
        have h2 : Space.curl Jfun p 2 =
            Space.deriv 0 (fun x => Jfun x 1) p - Space.deriv 1 (fun x => Jfun x 0) p := by
          rw [curl_apply_t]; simp
        rw [h2, dJ1 0, dJ0 1]
        simp
      have e2 : (((-(1 * 1 ^ 2 / (1:ℝ)) : ℝ)) • Bfun p) 2 = -(2 * Real.exp (-(p 0))) := by
        have h2v : (Bfun p) 2 = 2 * Real.exp (-(p 0)) := congrFun hB2 p
        simp only [PiLp.smul_apply, smul_eq_mul, h2v]
        rw [cneg]
        ring
      rw [c2]
      exact e2.symm
  have h := PhyslibExt.CondensedMatter.exponential_magnetic_screening
    (μ₀ := 1) (n := 1) (m := 1) (q := 1) (B₀ := 2) (lambda := 1)
    (b := bfun) (B := Bfun) (J := Jfun)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLam
    hcont hsmooth hbound hsurf hB hJsmooth hAmp hLon
  simpa using h

private theorem screening_instance2 :
    (∀ x : ℝ, 0 ≤ x → bfun2 x = 2 * Real.exp (-x / 2)) ∧
    ∀ p : Space, 0 < p 0 → Jfun2 p
      = WithLp.toLp 2 ![0, 2 / (1 * 2) * Real.exp (-(p 0) / 2), 0] := by
  have hLam : (2:ℝ) = Real.sqrt (4 / (1 * 1 * 1 ^ 2)) := by
    have h1 : (4:ℝ) / (1 * 1 * 1 ^ 2) = 4 := by norm_num
    rw [h1]
    have h4 : (4:ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hcont : ContinuousOn bfun2 (Set.Ici 0) := by
    have hc : Continuous bfun2 := by
      change Continuous (fun x : ℝ => 2 * Real.exp (-x / 2))
      fun_prop
    exact hc.continuousOn
  have hsmooth : ContDiffOn ℝ 2 bfun2 (Set.Ioi 0) := by
    have hc : ContDiff ℝ 2 bfun2 := by
      change ContDiff ℝ 2 (fun x : ℝ => 2 * Real.exp (-x / 2))
      fun_prop
    exact hc.contDiffOn
  have hbound : Bornology.IsBounded (bfun2 '' Set.Ici 0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Real.norm_eq_abs]
    have hx0 : (0:ℝ) ≤ x := hx
    have he : Real.exp (-x / 2) ≤ 1 := by
      have hle := Real.exp_le_exp.mpr (show -x / 2 ≤ 0 by linarith)
      simpa using hle
    have he0 : 0 ≤ Real.exp (-x / 2) := Real.exp_nonneg _
    simp only [bfun2]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg he0]
    linarith
  have hsurf : bfun2 0 = 2 := by simp [bfun2]
  have hB : ∀ p : Space, 0 < p 0 → Bfun2 p = WithLp.toLp 2 ![0, 0, bfun2 (p 0)] := by
    intro p hp
    simp [Bfun2, bfun2]
  have hJsmooth : ContDiffOn ℝ 1 Jfun2 {p : Space | 0 < p 0} := by
    apply ContDiff.contDiffOn
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [WithLp.ofLp_toLp, Jfun2] using (contDiff_const (c := (0:ℝ)) (E := Space) (n := 1))
    · simp [Jfun2, WithLp.ofLp_toLp]
      fun_prop
    · simpa [WithLp.ofLp_toLp, Jfun2] using (contDiff_const (c := (0:ℝ)) (E := Space) (n := 1))
  have hB0 : (fun q : Space => Bfun2 q 0) = fun _ => (0:ℝ) := by funext q; simp [Bfun2]
  have hB1 : (fun q : Space => Bfun2 q 1) = fun _ => (0:ℝ) := by funext q; simp [Bfun2]
  have hB2 : (fun q : Space => Bfun2 q 2) = (fun q => 2 * Real.exp (-(q 0) / 2)) := by
    funext q; simp [Bfun2]
  have hJ0 : (fun q : Space => Jfun2 q 0) = fun _ => (0:ℝ) := by funext q; simp [Jfun2]
  have hJ1 : (fun q : Space => Jfun2 q 1) = (fun q => Real.exp (-(q 0) / 2)) := by
    funext q; simp [Jfun2]
  have hJ2 : (fun q : Space => Jfun2 q 2) = fun _ => (0:ℝ) := by funext q; simp [Jfun2]
  have hif0 : (if (0 : Fin 3) = 0 then (1:ℝ) else 0) = 1 := by simp
  have hAmp : ∀ p : Space, 0 < p 0 → Space.curl Bfun2 p = (1:ℝ) • Jfun2 p := by
    intro p hp
    have dB0 : ∀ μ : Fin 3, Space.deriv μ (fun q => Bfun2 q 0) p = 0 := by
      intro μ; rw [hB0]; exact Space.deriv_const 0 μ
    have dB1 : ∀ μ : Fin 3, Space.deriv μ (fun q => Bfun2 q 1) p = 0 := by
      intro μ; rw [hB1]; exact Space.deriv_const 0 μ
    have dB2 : ∀ μ : Fin 3, Space.deriv μ (fun q => Bfun2 q 2) p
        = (2 * (Real.exp (-(p 0) / 2) * (-1 / 2))) * (if μ = 0 then (1:ℝ) else 0) := by
      intro μ
      have hcomp := deriv_comp_eval0_t _ _ p (p 0) (test_hasDerivAt2B (p 0)) rfl μ
      rw [hB2]
      simpa using hcomp
    ext i
    fin_cases i
    · change Space.curl Bfun2 p 0 = ((1:ℝ) • Jfun2 p) 0
      have c0 : Space.curl Bfun2 p 0 = 0 := by
        have h0 : Space.curl Bfun2 p 0 =
            Space.deriv 1 (fun x => Bfun2 x 2) p - Space.deriv 2 (fun x => Bfun2 x 1) p := by
          rw [curl_apply_t]; simp
        rw [h0, dB2 1, dB1 2]
        simp
      have e0 : ((1:ℝ) • Jfun2 p) 0 = 0 := by
        rw [one_smul]
        exact congrFun hJ0 p
      rw [c0]
      exact e0.symm
    · change Space.curl Bfun2 p 1 = ((1:ℝ) • Jfun2 p) 1
      have c1 : Space.curl Bfun2 p 1 = Real.exp (-(p 0) / 2) := by
        have h1 : Space.curl Bfun2 p 1 =
            Space.deriv 2 (fun x => Bfun2 x 0) p - Space.deriv 0 (fun x => Bfun2 x 2) p := by
          rw [curl_apply_t]; simp
        rw [h1, dB0 2, dB2 0, hif0]
        ring
      have e1 : ((1:ℝ) • Jfun2 p) 1 = Real.exp (-(p 0) / 2) := by
        rw [one_smul]
        exact congrFun hJ1 p
      rw [c1]
      exact e1.symm
    · change Space.curl Bfun2 p 2 = ((1:ℝ) • Jfun2 p) 2
      have c2 : Space.curl Bfun2 p 2 = 0 := by
        have h2 : Space.curl Bfun2 p 2 =
            Space.deriv 0 (fun x => Bfun2 x 1) p - Space.deriv 1 (fun x => Bfun2 x 0) p := by
          rw [curl_apply_t]; simp
        rw [h2, dB1 0, dB0 1]
        simp
      have e2 : ((1:ℝ) • Jfun2 p) 2 = 0 := by
        rw [one_smul]
        exact congrFun hJ2 p
      rw [c2]
      exact e2.symm
  have hLon : ∀ p : Space, 0 < p 0 → Space.curl Jfun2 p = ((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p := by
    intro p hp
    have dJ0 : ∀ μ : Fin 3, Space.deriv μ (fun q => Jfun2 q 0) p = 0 := by
      intro μ; rw [hJ0]; exact Space.deriv_const 0 μ
    have dJ1 : ∀ μ : Fin 3, Space.deriv μ (fun q => Jfun2 q 1) p
        = (Real.exp (-(p 0) / 2) * (-1 / 2)) * (if μ = 0 then (1:ℝ) else 0) := by
      intro μ
      have hcomp := deriv_comp_eval0_t _ _ p (p 0) (test_hasDerivAt2J (p 0)) rfl μ
      rw [hJ1]
      simpa using hcomp
    have dJ2 : ∀ μ : Fin 3, Space.deriv μ (fun q => Jfun2 q 2) p = 0 := by
      intro μ; rw [hJ2]; exact Space.deriv_const 0 μ
    have cneg : (-(1 * 1 ^ 2 / 4) : ℝ) = -1 / 4 := by norm_num
    ext i
    fin_cases i
    · change Space.curl Jfun2 p 0 = ((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p 0
      have c0 : Space.curl Jfun2 p 0 = 0 := by
        have h0 : Space.curl Jfun2 p 0 =
            Space.deriv 1 (fun x => Jfun2 x 2) p - Space.deriv 2 (fun x => Jfun2 x 1) p := by
          rw [curl_apply_t]; simp
        rw [h0, dJ2 1, dJ1 2]
        simp
      have e0 : (((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p) 0 = 0 := by
        have h : (Bfun2 p) 0 = 0 := congrFun hB0 p
        simp [h]
      rw [c0]
      exact e0.symm
    · change Space.curl Jfun2 p 1 = ((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p 1
      have c1 : Space.curl Jfun2 p 1 = 0 := by
        have h1 : Space.curl Jfun2 p 1 =
            Space.deriv 2 (fun x => Jfun2 x 0) p - Space.deriv 0 (fun x => Jfun2 x 2) p := by
          rw [curl_apply_t]; simp
        rw [h1, dJ0 2, dJ2 0]
        simp
      have e1 : (((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p) 1 = 0 := by
        have h : (Bfun2 p) 1 = 0 := congrFun hB1 p
        simp [h]
      rw [c1]
      exact e1.symm
    · change Space.curl Jfun2 p 2 = ((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p 2
      have c2 : Space.curl Jfun2 p 2 = Real.exp (-(p 0) / 2) * (-1 / 2) := by
        have h2 : Space.curl Jfun2 p 2 =
            Space.deriv 0 (fun x => Jfun2 x 1) p - Space.deriv 1 (fun x => Jfun2 x 0) p := by
          rw [curl_apply_t]; simp
        rw [h2, dJ1 0, dJ0 1, hif0]
        ring
      have e2 : (((-(1 * 1 ^ 2 / 4) : ℝ)) • Bfun2 p) 2
          = Real.exp (-(p 0) / 2) * (-1 / 2) := by
        have h2v : (Bfun2 p) 2 = 2 * Real.exp (-(p 0) / 2) := congrFun hB2 p
        simp only [PiLp.smul_apply, smul_eq_mul, h2v]
        rw [cneg]
        ring
      rw [c2]
      exact e2.symm
  have h := PhyslibExt.CondensedMatter.exponential_magnetic_screening
    (μ₀ := 1) (n := 1) (m := 4) (q := 1) (B₀ := 2) (lambda := 2)
    (b := bfun2) (B := Bfun2) (J := Jfun2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLam
    hcont hsmooth hbound hsurf hB hJsmooth hAmp hLon
  simpa using h

example : bfun 0 = 2 * Real.exp (-(0:ℝ) / 1) ∧ bfun 1 = 2 * Real.exp (-(1:ℝ) / 1) :=
  ⟨screening_instance.1 0 le_rfl, screening_instance.1 1 zero_le_one⟩

example (p : Space) (hp : 0 < p 0) :
    Jfun p = WithLp.toLp 2 ![0, 2 / (1 * 1) * Real.exp (-(p 0) / 1), 0] :=
  screening_instance.2 p hp

example : bfun2 0 = 2 * Real.exp (-(0:ℝ) / 2) ∧ bfun2 2 = 2 * Real.exp (-(2:ℝ) / 2) :=
  ⟨screening_instance2.1 0 le_rfl, screening_instance2.1 2 (by norm_num)⟩

example (p : Space) (hp : 0 < p 0) :
    Jfun2 p = WithLp.toLp 2 ![0, 2 / (1 * 2) * Real.exp (-(p 0) / 2), 0] :=
  screening_instance2.2 p hp

end PhyslibExtTest.CondensedMatter.ExponentialMagneticScreening
