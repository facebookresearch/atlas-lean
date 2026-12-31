/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.PDE.AcousticPipeEnds

/-! # Tests for boundary traces in linear acoustics -/

open Set WantedExt.Physics

-- Closed-end standing wave with ρ₀ = 2, c = 3 (cSq = 9), k = 1, ω = 3 on I = (0, 2).
example :
    let v : ℝ × ℝ → ℝ := fun z => Real.sin z.1 * Real.cos (3 * z.2)
    let r : ℝ × ℝ → ℝ := fun z => -(2 / 3 : ℝ) * Real.cos z.1 * Real.sin (3 * z.2)
    v (0, 1) = 0 ∧ r (0, 1) ≠ 0 ∧
      HasDerivWithinAt (fun x => r (x, 1)) 0 (Ici 0) 0 := by
  dsimp only
  have hI : IsOpen (Ioo (0 : ℝ) 2) := isOpen_Ioo
  have hInt : (Ioo (0 : ℝ) 2).OrdConnected := ordConnected_Ioo
  have hp : HasDerivAt (fun ρ : ℝ => 9 * ρ) 9 2 := by
    simpa using (hasDerivAt_id (2 : ℝ)).const_mul (9 : ℝ)
  have hv : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Real.sin z.1 * Real.cos (3 * z.2))
      (Ici 0 ×ˢ Ioo 0 2) :=
    ((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).contDiffOn
  have hr : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ => -(2 / 3 : ℝ) * Real.cos z.1 * Real.sin (3 * z.2))
      (Ici 0 ×ˢ Ioo 0 2) :=
    ((contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).contDiffOn
  have hmom : ∀ x > 0, ∀ t ∈ Ioo (0 : ℝ) 2,
      2 * deriv (fun s => Real.sin x * Real.cos (3 * s)) t +
      9 * deriv (fun y => -(2 / 3 : ℝ) * Real.cos y * Real.sin (3 * t)) x = 0 := by
    intro x _ t _
    have hvt : HasDerivAt (fun s => Real.sin x * Real.cos (3 * s))
        (Real.sin x * (-Real.sin (3 * t) * 3)) t :=
      (((Real.hasDerivAt_cos (3 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))).const_mul (Real.sin x))
    have hrx : HasDerivAt (fun y => -(2 / 3 : ℝ) * Real.cos y * Real.sin (3 * t))
        ((-(2 / 3 : ℝ) * (-Real.sin x)) * Real.sin (3 * t)) x :=
      (((Real.hasDerivAt_cos x).const_mul (-(2 / 3 : ℝ))).mul_const (Real.sin (3 * t)))
    rw [hvt.deriv, hrx.deriv]
    ring
  have hmass : ∀ x > 0, ∀ t ∈ Ioo (0 : ℝ) 2,
      deriv (fun s => -(2 / 3 : ℝ) * Real.cos x * Real.sin (3 * s)) t +
      2 * deriv (fun y => Real.sin y * Real.cos (3 * t)) x = 0 := by
    intro x _ t _
    have hrt : HasDerivAt (fun s => -(2 / 3 : ℝ) * Real.cos x * Real.sin (3 * s))
        ((-(2 / 3 : ℝ) * Real.cos x) * (Real.cos (3 * t) * 3)) t :=
      (((Real.hasDerivAt_sin (3 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))).const_mul
          (-(2 / 3 : ℝ) * Real.cos x))
    have hvx : HasDerivAt (fun y => Real.sin y * Real.cos (3 * t))
        (Real.cos x * Real.cos (3 * t)) x :=
      (Real.hasDerivAt_sin x).mul_const (Real.cos (3 * t))
    rw [hrt.deriv, hvx.deriv]
    ring
  have h := acousticPipeEnd_traces (Ioo 0 2) hI hInt 2 9 (fun ρ => 9 * ρ)
    (by norm_num) hp (by norm_num)
    (fun z => Real.sin z.1 * Real.cos (3 * z.2))
    (fun z => -(2 / 3 : ℝ) * Real.cos z.1 * Real.sin (3 * z.2))
    hv hr hmom hmass
  have ht : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num [Set.mem_Ioo]
  have hclosed := h.1 (fun _ _ => by simp) 1 ht
  have hr_ne : -(2 / 3 : ℝ) * Real.cos 0 * Real.sin (3 * 1) ≠ 0 := by
    simp only [Real.cos_zero, mul_one]
    have hsin_pos : 0 < Real.sin 3 :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    linarith
  exact ⟨hclosed.1, hr_ne, hclosed.2⟩

-- Open-end standing wave with ρ₀ = 2, c = 3 (cSq = 9), k = 1, ω = 3 on I = (0, 2).
example :
    let v : ℝ × ℝ → ℝ := fun z => Real.cos z.1 * Real.sin (3 * z.2)
    let r : ℝ × ℝ → ℝ := fun z => -(2 / 3 : ℝ) * Real.sin z.1 * Real.cos (3 * z.2)
    r (0, 1) = 0 ∧ v (0, 1) ≠ 0 ∧
      HasDerivWithinAt (fun x => v (x, 1)) 0 (Ici 0) 0 := by
  dsimp only
  have hI : IsOpen (Ioo (0 : ℝ) 2) := isOpen_Ioo
  have hInt : (Ioo (0 : ℝ) 2).OrdConnected := ordConnected_Ioo
  have hp : HasDerivAt (fun ρ : ℝ => 9 * ρ) 9 2 := by
    simpa using (hasDerivAt_id (2 : ℝ)).const_mul (9 : ℝ)
  have hv : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => Real.cos z.1 * Real.sin (3 * z.2))
      (Ici 0 ×ˢ Ioo 0 2) :=
    ((Real.contDiff_cos.comp contDiff_fst).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).contDiffOn
  have hr : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ => -(2 / 3 : ℝ) * Real.sin z.1 * Real.cos (3 * z.2))
      (Ici 0 ×ˢ Ioo 0 2) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).contDiffOn
  have hmom : ∀ x > 0, ∀ t ∈ Ioo (0 : ℝ) 2,
      2 * deriv (fun s => Real.cos x * Real.sin (3 * s)) t +
      9 * deriv (fun y => -(2 / 3 : ℝ) * Real.sin y * Real.cos (3 * t)) x = 0 := by
    intro x _ t _
    have hvt : HasDerivAt (fun s => Real.cos x * Real.sin (3 * s))
        (Real.cos x * (Real.cos (3 * t) * 3)) t :=
      (((Real.hasDerivAt_sin (3 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))).const_mul (Real.cos x))
    have hrx : HasDerivAt (fun y => -(2 / 3 : ℝ) * Real.sin y * Real.cos (3 * t))
        ((-(2 / 3 : ℝ) * Real.cos x) * Real.cos (3 * t)) x :=
      (((Real.hasDerivAt_sin x).const_mul (-(2 / 3 : ℝ))).mul_const (Real.cos (3 * t)))
    rw [hvt.deriv, hrx.deriv]
    ring
  have hmass : ∀ x > 0, ∀ t ∈ Ioo (0 : ℝ) 2,
      deriv (fun s => -(2 / 3 : ℝ) * Real.sin x * Real.cos (3 * s)) t +
      2 * deriv (fun y => Real.cos y * Real.sin (3 * t)) x = 0 := by
    intro x _ t _
    have hrt : HasDerivAt (fun s => -(2 / 3 : ℝ) * Real.sin x * Real.cos (3 * s))
        ((-(2 / 3 : ℝ) * Real.sin x) * (-Real.sin (3 * t) * 3)) t :=
      (((Real.hasDerivAt_cos (3 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))).const_mul
          (-(2 / 3 : ℝ) * Real.sin x))
    have hvx : HasDerivAt (fun y => Real.cos y * Real.sin (3 * t))
        (-Real.sin x * Real.sin (3 * t)) x :=
      (Real.hasDerivAt_cos x).mul_const (Real.sin (3 * t))
    rw [hrt.deriv, hvx.deriv]
    ring
  have h := acousticPipeEnd_traces (Ioo 0 2) hI hInt 2 9 (fun ρ => 9 * ρ)
    (by norm_num) hp (by norm_num)
    (fun z => Real.cos z.1 * Real.sin (3 * z.2))
    (fun z => -(2 / 3 : ℝ) * Real.sin z.1 * Real.cos (3 * z.2))
    hv hr hmom hmass
  have ht : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num [Set.mem_Ioo]
  have hopen := h.2 (fun _ _ => by simp) 1 ht
  have hv_ne : Real.cos 0 * Real.sin (3 * 1) ≠ 0 := by
    simp only [Real.cos_zero, one_mul, mul_one]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  exact ⟨hopen.1, hv_ne, hopen.2⟩

-- Without a boundary condition, a traveling wave v = x + t, r = -(x + t) satisfies both PDEs
-- (ρ₀ = cSq = 1) yet has nonzero right spatial derivatives at x = 0.
example :
    let v : ℝ × ℝ → ℝ := fun z => z.1 + z.2
    let r : ℝ × ℝ → ℝ := fun z => -z.1 - z.2
    (∀ x > 0, ∀ t : ℝ,
      1 * deriv (fun s => v (x, s)) t + 1 * deriv (fun y => r (y, t)) x = 0) ∧
    (∀ x > 0, ∀ t : ℝ, deriv (fun s => r (x, s)) t + 1 * deriv (fun y => v (y, t)) x = 0) ∧
    ¬ HasDerivWithinAt (fun x => r (x, 0)) 0 (Ici 0) 0 ∧
    ¬ HasDerivWithinAt (fun x => v (x, 0)) 0 (Ici 0) 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ t
    have h1 : HasDerivAt (fun s => x + s) 1 t := (hasDerivAt_id t).const_add x
    have h2 : HasDerivAt (fun y => -y - t) (-1) x := (hasDerivAt_id x).neg.sub_const t
    rw [h1.deriv, h2.deriv]
    norm_num
  · intro x _ t
    have h1 : HasDerivAt (fun s => -x - s) (-1) t :=
      (hasDerivAt_const t (-x)).sub (hasDerivAt_id t) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => y + t) 1 x := (hasDerivAt_id x).add_const t
    rw [h1.deriv, h2.deriv]
    norm_num
  · intro h0
    have h1 : HasDerivWithinAt (fun x : ℝ => -x - 0) (-1) (Ici 0) 0 :=
      (hasDerivWithinAt_id 0 (Ici 0)).neg.sub_const 0
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 _ le_rfl
    have heq : (-1 : ℝ) = 0 := (h1.derivWithin hu).symm.trans (h0.derivWithin hu)
    norm_num at heq
  · intro h0
    have h1 : HasDerivWithinAt (fun x : ℝ => x + 0) 1 (Ici 0) 0 :=
      (hasDerivWithinAt_id 0 (Ici 0)).add_const 0
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 _ le_rfl
    have heq : (1 : ℝ) = 0 := (h1.derivWithin hu).symm.trans (h0.derivWithin hu)
    norm_num at heq

-- Sharpness of cSq > 0: when cSq = 0 and ρ₀ = 1, v = 0 and r(x, t) = x satisfy both PDEs
-- and both boundary conditions, yet rₓ(0, 0) = 1 ≠ 0.
example :
    let v : ℝ × ℝ → ℝ := fun _ => 0
    let r : ℝ × ℝ → ℝ := fun z => z.1
    (∀ t : ℝ, v (0, t) = 0 ∧ (0 : ℝ) * r (0, t) = 0) ∧
    (∀ x > 0, ∀ t : ℝ,
      1 * deriv (fun s => v (x, s)) t + 0 * deriv (fun y => r (y, t)) x = 0) ∧
    (∀ x > 0, ∀ t : ℝ, deriv (fun s => r (x, s)) t + 1 * deriv (fun y => v (y, t)) x = 0) ∧
    ¬ HasDerivWithinAt (fun x => r (x, 0)) 0 (Ici 0) 0 := by
  dsimp only
  refine ⟨fun _ => ⟨rfl, zero_mul _⟩, ?_, ?_, ?_⟩
  · intro _ _ _; simp
  · intro _ _ _; simp
  · intro h0
    have h1 : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) 0 := hasDerivWithinAt_id 0 (Ici 0)
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 _ le_rfl
    have heq : (1 : ℝ) = 0 := (h1.derivWithin hu).symm.trans (h0.derivWithin hu)
    norm_num at heq

-- Sharpness of ρ₀ > 0: when ρ₀ = 0 and cSq = 1, v(x, t) = x and r = 0 satisfy both PDEs
-- and cSq * r(0, t) = 0, yet vₓ(0, 0) = 1 ≠ 0.
example :
    let v : ℝ × ℝ → ℝ := fun z => z.1
    let r : ℝ × ℝ → ℝ := fun _ => 0
    (∀ t : ℝ, (1 : ℝ) * r (0, t) = 0) ∧
    (∀ x > 0, ∀ t : ℝ,
      0 * deriv (fun s => v (x, s)) t + 1 * deriv (fun y => r (y, t)) x = 0) ∧
    (∀ x > 0, ∀ t : ℝ, deriv (fun s => r (x, s)) t + 0 * deriv (fun y => v (y, t)) x = 0) ∧
    ¬ HasDerivWithinAt (fun x => v (x, 0)) 0 (Ici 0) 0 := by
  dsimp only
  refine ⟨fun _ => by ring, ?_, ?_, ?_⟩
  · intro _ _ _; simp
  · intro _ _ _; simp
  · intro h0
    have h1 : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) 0 := hasDerivWithinAt_id 0 (Ici 0)
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 _ le_rfl
    have heq : (1 : ℝ) = 0 := (h1.derivWithin hu).symm.trans (h0.derivWithin hu)
    norm_num at heq

-- Sharpness of IsOpen I: on the non-open singleton I = {0}, v(x, t) = t and r(x, t) = -x
-- satisfy both PDEs (ρ₀ = cSq = 1) and v(0, t) = 0 for all t ∈ {0}, yet rₓ(0, 0) = -1 ≠ 0.
example :
    let v : ℝ × ℝ → ℝ := fun z => z.2
    let r : ℝ × ℝ → ℝ := fun z => -z.1
    (∀ t ∈ ({0} : Set ℝ), v (0, t) = 0) ∧
    (∀ x > 0, ∀ t ∈ ({0} : Set ℝ),
      1 * deriv (fun s => v (x, s)) t + 1 * deriv (fun y => r (y, t)) x = 0) ∧
    (∀ x > 0, ∀ t ∈ ({0} : Set ℝ),
      deriv (fun s => r (x, s)) t + 1 * deriv (fun y => v (y, t)) x = 0) ∧
    ¬ HasDerivWithinAt (fun x => r (x, 0)) 0 (Ici 0) 0 := by
  dsimp only
  refine ⟨fun t ht => mem_singleton_iff.mp ht, ?_, ?_, ?_⟩
  · intro x _ t _
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    rw [h1.deriv, h2.deriv]
    norm_num
  · intro _ _ _ _
    simp
  · intro h0
    have h1 : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ici 0) 0 :=
      (hasDerivWithinAt_id 0 (Ici 0)).neg
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 _ le_rfl
    have heq : (-1 : ℝ) = 0 := (h1.derivWithin hu).symm.trans (h0.derivWithin hu)
    norm_num at heq
