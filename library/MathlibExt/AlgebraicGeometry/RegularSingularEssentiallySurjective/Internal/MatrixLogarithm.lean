/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Logarithms of invertible complex matrices

Every invertible complex square matrix is an exponential. In a finite-dimensional commutative
algebra the exponentials form an open subgroup of the units, and a unit is joined to `1` by the
complex line through them minus finitely many points, which is connected.
-/

public section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open Filter
open scoped Topology

/-- Every unit of a finite-dimensional commutative complex algebra is an exponential. -/
private theorem exists_exp_eq_of_isUnit {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] {t : A} (ht : IsUnit t) : ∃ b : A, NormedSpace.exp b = t := by
  have : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hnear : ∀ᶠ y in 𝓝 (1 : A), ∃ b : A, NormedSpace.exp b = y := by
    have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := A)).map_nhds_eq_of_equiv
      (f' := ContinuousLinearEquiv.refl ℂ A)
    rw [NormedSpace.exp_zero] at h
    rw [← h]
    exact eventually_map.2 (Eventually.of_forall fun b => ⟨b, rfl⟩)
  let f : ℂ → A := fun z => 1 + z • (t - 1)
  have hf : Continuous f := by fun_prop
  let Z : Set ℂ := {z | ¬IsUnit (f z)}
  have hZ : Z.Finite := by
    have hs : (spectrum ℂ (1 - t)).Finite := by
      have h := Module.End.finite_spectrum (K := ℂ) (LinearMap.mulLeft ℂ (1 - t))
      refine h.subset fun z hz => ?_
      rw [spectrum.mem_iff] at hz ⊢
      refine fun hu => hz ?_
      obtain ⟨u, hu⟩ := ((Module.End.isUnit_iff _).1 hu).2 1
      refine IsUnit.of_mul_eq_one u ?_
      simpa [sub_mul, Algebra.algebraMap_eq_smul_one] using hu
    refine (hs.image fun z => z⁻¹).subset fun z hz => ⟨z⁻¹, ?_, inv_inv z⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz (by simp [f])
    rw [spectrum.mem_iff]
    intro hu
    refine hz ?_
    have e : f z = algebraMap ℂ A z * (algebraMap ℂ A z⁻¹ - (1 - t)) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ hz0, map_one, ← Algebra.smul_def, ← neg_sub t 1,
        smul_neg, sub_neg_eq_add]
    rw [e]
    exact ((isUnit_iff_ne_zero.2 hz0).map (algebraMap ℂ A)).mul hu
  have hconn : IsPreconnected Zᶜ :=
    (hZ.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
  let E : Set ℂ := {z | ∃ b : A, NormedSpace.exp b = f z}
  have hstep : ∀ z ∈ Zᶜ, ∀ᶠ w in 𝓝 z, (z ∈ E ↔ w ∈ E) := by
    intro z hz
    obtain ⟨g, hg⟩ := (not_not.1 hz : IsUnit (f z)).exists_right_inv
    have htend : Tendsto (fun w => f w * g) (𝓝 z) (𝓝 1) := by
      rw [← hg]
      exact (hf.mul continuous_const).tendsto z
    filter_upwards [htend.eventually hnear] with w hw
    obtain ⟨b, hb⟩ := hw
    have hbw : NormedSpace.exp b * f z = f w := by
      rw [hb, mul_assoc, mul_comm g, hg, mul_one]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨b + c, by rw [NormedSpace.exp_add_of_commute (Commute.all b c), hc, hbw]⟩
    · rintro ⟨c, hc⟩
      refine ⟨-b + c, ?_⟩
      rw [NormedSpace.exp_add_of_commute (Commute.all (-b) c), hc, ← hbw, ← mul_assoc,
        ← NormedSpace.exp_add_of_commute (Commute.all (-b) b), neg_add_cancel,
        NormedSpace.exp_zero, one_mul]
  have h0 : (0 : ℂ) ∈ Zᶜ := not_not.2 (by simp [f])
  have h1 : (1 : ℂ) ∈ Zᶜ := not_not.2 (by simpa [f] using ht)
  obtain ⟨b, hb⟩ := (hconn.induction₂' (fun z w => z ∈ E ↔ w ∈ E)
    (fun z hz => nhdsWithin_le_nhds ((hstep z hz).mono fun w hw => ⟨hw, hw.symm⟩))
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) h0 h1).1 ⟨0, by simp [f]⟩
  exact ⟨b, by simpa [f] using hb⟩

open scoped Matrix.Norms.Operator in
/-- Every invertible complex square matrix is an exponential. -/
theorem exists_matrix_log {r : ℕ} {T : Matrix (Fin r) (Fin r) ℂ} (hT : IsUnit T.det) :
    ∃ B : Matrix (Fin r) (Fin r) ℂ, NormedSpace.exp B = T := by
  let A : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) := Algebra.adjoin ℂ {T}
  let _ : NormedCommRing A :=
    { (inferInstance : NormedRing A) with
      mul_comm := fun a b => by
        have h1 : Commute T (a : Matrix (Fin r) (Fin r) ℂ) :=
          Algebra.commute_of_mem_adjoin_singleton_of_commute a.2 (Commute.refl T)
        exact Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2 h1.symm).eq }
  let t : A := ⟨T, Algebra.subset_adjoin rfl⟩
  have ht : IsUnit t := by
    have hinj : Function.Injective (LinearMap.mulLeft ℂ t) := fun a b hab =>
      Subtype.ext (((Matrix.isUnit_iff_isUnit_det T).2 hT).mul_left_cancel
        (congrArg Subtype.val hab))
    obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.1 hinj 1
    exact IsUnit.of_mul_eq_one g hg
  obtain ⟨b, hb⟩ := exists_exp_eq_of_isUnit ht
  have : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have : NormedAlgebra ℚ (Matrix (Fin r) (Fin r) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp A.val (continuous_subtype_val : Continuous (Subtype.val : A → _)) b
  rw [hb] at h
  exact ⟨b, h.symm⟩

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
