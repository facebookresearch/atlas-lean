/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.RankOne
public import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The celestial sphere as a projective line

A nonzero spinor determines a future null vector with time equal to half its squared length.

## i. Overview

Take the direction given by the spatial entries of the Hermitian outer product divided by
its positive half-trace. This map is continuous and constant on each complex line. The
factorization of null vectors shows that the induced map is bijective. Each line meets
the unit sphere in the spinor space, hence the projective line is compact and the
bijection is a homeomorphism.

## ii. Key results

- `chart` is the homeomorphism from unit directions to complex lines.
- `chart_of_factor` and `factor_of_chart` describe the two directions of the correspondence.

## iii. Table of contents

- A. The event of a spinor
- B. The map on lines
- C. The homeomorphism

## iv. References

- [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*
  (Chapter 1, pp. 8–10, (1.2.2)–(1.2.3), (1.2.6))][penroseRindler1984spinors1]
  for the time section and stereographic coordinate.
- Mathlib, `Projectivization.continuous_iff` and
  `Continuous.homeoOfEquivCompactToT2`. The quotient argument is derived here.
-/

namespace LorentzGroup.CelestialSphere

open Matrix
open scoped LinearAlgebra.Projectivization

noncomputable section

local notation "Spinor" => Fin 2 → ℂ
local notation "Line" => ℙ ℂ (Fin 2 → ℂ)

/-! ## A. The event of a spinor -/

/-- The time coordinate of the Hermitian outer product. -/
private def spinTime (ξ : Spinor) : ℝ :=
  (Complex.normSq (ξ 0) + Complex.normSq (ξ 1)) / 2

/-- The spatial coordinates of the Hermitian outer product. -/
private def spinSpace (ξ : Spinor) : Fin 3 → ℝ :=
  ![(ξ 0 * star (ξ 1)).re, (ξ 0 * star (ξ 1)).im,
    (Complex.normSq (ξ 0) - Complex.normSq (ξ 1)) / 2]

private lemma spinTime_pos {ξ : Spinor} (hξ : ξ ≠ 0) : 0 < spinTime ξ := by
  have h₀ := Complex.normSq_nonneg (ξ 0)
  have h₁ := Complex.normSq_nonneg (ξ 1)
  unfold spinTime
  by_contra! h
  apply hξ
  funext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp (show Complex.normSq (ξ 0) = 0 by linarith)
  · exact Complex.normSq_eq_zero.mp (show Complex.normSq (ξ 1) = 0 by linarith)

private lemma spinSpace_sq (ξ : Spinor) : spinSpace ξ ⬝ᵥ spinSpace ξ = spinTime ξ ^ 2 := by
  simp [dotProduct, Fin.sum_univ_succ, spinSpace, spinTime, Complex.normSq_apply]
  ring

/-- Normalize the nonzero spinor's event to time one. -/
private def spinPoint (ξ : {v : Spinor // v ≠ 0}) : Sky :=
  ⟨(spinTime ξ.val)⁻¹ • spinSpace ξ.val, by
    rw [smul_dotProduct, dotProduct_smul, spinSpace_sq, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, ← mul_pow, inv_mul_cancel₀ (spinTime_pos ξ.property).ne',
      one_pow]⟩

private lemma spinPoint_factor (ξ : Spinor) (hξ : ξ ≠ 0) :
    X (spinTime ξ • ray (spinPoint ⟨ξ, hξ⟩).val) = vecMulVec ξ (star ξ) := by
  have he : spinTime ξ • ray (spinPoint ⟨ξ, hξ⟩).val =
      Sum.elim (fun _ => spinTime ξ) (spinSpace ξ) := by
    funext i
    rcases i with i | i
    · simp [ray]
    · exact congrFun (smul_inv_smul₀ (spinTime_pos hξ).ne' (spinSpace ξ)) i
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [X, spinSpace, spinTime, Complex.normSq_apply, vecMulVec_apply] <;> ring

private lemma spinPoint_of_factor (p : Sky) (t : ℝ) (ht : 0 < t)
    {ξ : Spinor} (hξ : ξ ≠ 0) (hx : X (t • ray p.val) = vecMulVec ξ (star ξ)) :
    spinPoint ⟨ξ, hξ⟩ = p := by
  have he := X_injective ((spinPoint_factor ξ hξ).trans hx.symm)
  have he' : spinTime ξ = t := by simpa [ray] using congrFun he (.inl 0)
  rw [he'] at he
  apply Subtype.ext
  funext i
  exact mul_left_cancel₀ ht.ne' (congrFun he (.inr i))

/-! ## B. The map on lines -/

private lemma spinPoint_smul (η : Spinor) (hη : η ≠ 0) (z : ℂ) (hzη : z • η ≠ 0) :
    spinPoint ⟨z • η, hzη⟩ = spinPoint ⟨η, hη⟩ := by
  have hz : z ≠ 0 := by
    intro h
    exact hzη (by rw [h, zero_smul])
  have ht : spinTime (z • η) = Complex.normSq z * spinTime η := by
    simp [spinTime, Complex.normSq_mul]
    ring
  have hu : z * η 0 * star (z * η 1) =
      (Complex.normSq z : ℂ) * (η 0 * star (η 1)) := by
    rw [star_mul, Complex.star_def, ← Complex.mul_conj]
    ring
  have hs : spinSpace (z • η) = Complex.normSq z • spinSpace η := by
    funext i
    fin_cases i <;>
      simp only [spinSpace, Pi.smul_apply, smul_eq_mul, hu, Complex.normSq_mul] <;>
      simp
    ring
  apply Subtype.ext
  change (spinTime (z • η))⁻¹ • spinSpace (z • η) = (spinTime η)⁻¹ • spinSpace η
  rw [ht, hs, _root_.mul_inv_rev, mul_smul,
    inv_smul_smul₀ (Complex.normSq_pos.mpr hz).ne']

/-- Recover a unit spatial vector from a line of spinors. -/
private def project : Line → Sky :=
  Projectivization.lift spinPoint (by
    rintro ⟨ξ, hξ⟩ ⟨η, hη⟩ z he
    change ξ = z • η at he
    subst ξ
    exact spinPoint_smul η hη z hξ)

private lemma project_continuous : Continuous project := by
  rw [Projectivization.continuous_iff]
  change Continuous spinPoint
  apply Continuous.subtype_mk
  have hc (i : Fin 2) : Continuous (fun ξ : {v : Spinor // v ≠ 0} => ξ.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hn (i : Fin 2) : Continuous (fun ξ : {v : Spinor // v ≠ 0} =>
      Complex.normSq (ξ.val i)) := Complex.continuous_normSq.comp (hc i)
  have ht : Continuous (fun ξ : {v : Spinor // v ≠ 0} => spinTime ξ.val) :=
    ((hn 0).add (hn 1)).div_const 2
  have hs : Continuous (fun ξ : {v : Spinor // v ≠ 0} => spinSpace ξ.val) := by
    have hxy := (hc 0).mul (hc 1).star
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp hxy
    · exact Complex.continuous_im.comp hxy
    · exact ((hn 0).sub (hn 1)).div_const 2
  exact (ht.inv₀ fun ξ => (spinTime_pos ξ.property).ne').smul hs

private lemma project_bijective : Function.Bijective project := by
  constructor
  · intro a b hab
    rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep b] at hab ⊢
    change spinPoint ⟨a.rep, a.rep_ne_zero⟩ = spinPoint ⟨b.rep, b.rep_ne_zero⟩ at hab
    have he := spinPoint_factor a.rep a.rep_ne_zero
    rw [hab] at he
    exact same_line (spinTime_pos b.rep_ne_zero) a.rep_ne_zero b.rep_ne_zero he
      (spinPoint_factor b.rep b.rep_ne_zero)
  · intro p
    obtain ⟨ξ, hξ, hx, _⟩ := factor_ray p 1 one_pos
    exact ⟨Projectivization.mk ℂ ξ hξ, spinPoint_of_factor p 1 one_pos hξ hx⟩

/-! ## C. The homeomorphism -/

private lemma line_compact : CompactSpace Line := by
  let S := Metric.sphere (0 : Spinor) 1
  have hn (ξ : S) : ξ.val ≠ 0 := by
    have h : ‖ξ.val‖ = 1 := by simp [S]
    exact norm_ne_zero_iff.mp (ne_of_eq_of_ne h one_ne_zero)
  let f : S → Line := fun ξ => Projectivization.mk ℂ ξ.val (hn ξ)
  have hc : Continuous f := Projectivization.continuous_mk continuous_subtype_val hn
  refine Function.Surjective.compactSpace hc ?_
  intro a
  let z : ℂ := (↑‖a.rep‖ : ℂ)⁻¹
  have hz : z • a.rep ∈ S := by
    simp [S, norm_smul, z, inv_mul_cancel₀ (norm_ne_zero_iff.mpr a.rep_ne_zero)]
  refine ⟨⟨z • a.rep, hz⟩, ?_⟩
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ (hn ⟨_, hz⟩) a.rep_ne_zero).mpr
    ⟨z, rfl⟩).trans (Projectivization.mk_rep a)

/-- The homeomorphism sending each future unit direction to its spinor line.
Its inverse divides the spatial coordinates of an outer product by its half-trace. -/
public def chart : Sky ≃ₜ Line :=
  letI := line_compact
  let e := Equiv.ofBijective project project_bijective
  (Continuous.homeoOfEquivCompactToT2 (f := e) project_continuous).symm

/-- A nonzero spinor factoring any positive multiple of the ray represents its chart value. -/
public lemma chart_of_factor (p : Sky) (t : ℝ) (ht : 0 < t)
    {ξ : Spinor} (hξ : ξ ≠ 0) (hx : X (t • ray p.val) = vecMulVec ξ (star ξ)) :
    chart p = Projectivization.mk ℂ ξ hξ := by
  apply chart.symm.injective
  rw [Homeomorph.symm_apply_apply]
  exact (spinPoint_of_factor p t ht hξ hx).symm

/-- Every nonzero spinor factors a positive multiple of the ray of its projective point. -/
public lemma factor_of_chart (ξ : Spinor) (hξ : ξ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      X (r • ray (chart.symm (Projectivization.mk ℂ ξ hξ)).val) = vecMulVec ξ (star ξ) :=
  ⟨spinTime ξ, spinTime_pos hξ, spinPoint_factor ξ hξ⟩

end

end LorentzGroup.CelestialSphere
