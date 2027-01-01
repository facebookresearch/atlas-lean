/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Forms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith

/-!
# A rank bound from two equations

The spaces of homogeneous multiples of two relatively prime forms inside
a fixed homogeneous piece intersect in the multiples of their product.
-/

namespace MathlibExt.Geometry.MotionIncidences

attribute [local instance] finite_forms

local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {a b m : ℕ} {F G : Poly}

private noncomputable def multiples (hF : F.IsHomogeneous a) (ha : a ≤ m) :
    Forms 4 (m - a) →ₗ[ℝ] Forms 4 m where
  toFun Q := ⟨Q.val * F, by
    have hQ : Q.val.IsHomogeneous (m - a) := Q.property
    simpa only [Nat.sub_add_cancel ha] using! hQ.mul hF⟩
  map_add' Q R := Subtype.ext (add_mul _ _ _)
  map_smul' t Q := Subtype.ext (smul_mul_assoc _ _ _)

private theorem mem_multiples (hF : F.IsHomogeneous a) (ha : a ≤ m) (P : Forms 4 m) :
    P ∈ LinearMap.range (multiples hF ha) ↔ F ∣ P.val := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact dvd_mul_left _ _
  · rintro ⟨Q, hQ⟩
    refine ⟨⟨MvPolynomial.homogeneousComponent (m - a) Q,
      MvPolynomial.homogeneousComponent_mem _ _⟩, Subtype.ext ?_⟩
    change MvPolynomial.homogeneousComponent (m - a) Q * F = P.val
    have e : MvPolynomial.homogeneousComponent m (Q * F) =
        MvPolynomial.homogeneousComponent (m - a) Q * F :=
      MvPolynomial.weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
        (w := fun _ => 1) hF ha
    rw [← e, mul_comm, ← hQ, MvPolynomial.homogeneousComponent_eq_self P.property]

private theorem dimension_multiples (hF : F.IsHomogeneous a) (ha : a ≤ m) (hf : F ≠ 0) :
    Module.finrank ℝ (LinearMap.range (multiples hF ha)) =
      Module.finrank ℝ (Forms 4 (m - a)) := by
  apply LinearMap.finrank_range_of_inj
  intro P Q h
  exact Subtype.ext (mul_right_cancel₀ hf (congrArg Subtype.val h))

private theorem common_multiples (hF : F.IsHomogeneous a) (hG : G.IsHomogeneous b)
    (ha : a ≤ m) (hb : b ≤ m) (hab : a + b ≤ m) (h : IsRelPrime F G) :
    LinearMap.range (multiples hF ha) ⊓ LinearMap.range (multiples hG hb) =
      LinearMap.range (multiples (hF.mul hG) hab) := by
  ext P
  rw [Submodule.mem_inf, mem_multiples, mem_multiples, mem_multiples]
  exact ⟨fun hP => h.mul_dvd hP.1 hP.2,
    fun hP => ⟨dvd_trans (dvd_mul_right _ _) hP, dvd_trans (dvd_mul_left _ _) hP⟩⟩

/-- A linear map out of the degree-`m` real quaternary forms killing all
multiples of either of two relatively prime nonzero forms of degrees `a,b`
has rank at most `ab(m+2)` when `a+b ≤ m`. -/
public theorem rank_le_of_two_forms {V : Type} [AddCommGroup V] [Module ℝ V]
    (T : Forms 4 m →ₗ[ℝ] V) (hF : F.IsHomogeneous a) (hG : G.IsHomogeneous b)
    (hf : F ≠ 0) (hg : G ≠ 0) (h : IsRelPrime F G) (hab : a + b ≤ m)
    (hT : ∀ P, F ∣ P.val ∨ G ∣ P.val → T P = 0) :
    Module.finrank ℝ (LinearMap.range T) ≤ a * b * (m + 2) := by
  have ha : a ≤ m := by omega
  have hb : b ≤ m := by omega
  have hsub : LinearMap.range (multiples hF ha) ⊔ LinearMap.range (multiples hG hb) ≤
      LinearMap.ker T := by
    apply sup_le
    · exact fun P hP => hT P (.inl ((mem_multiples hF ha P).mp hP))
    · exact fun P hP => hT P (.inr ((mem_multiples hG hb P).mp hP))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (multiples hF ha))
    (LinearMap.range (multiples hG hb))
  rw [common_multiples hF hG ha hb hab h, dimension_multiples _ _ (mul_ne_zero hf hg),
    dimension_multiples _ _ hf, dimension_multiples _ _ hg] at hs
  have hr := T.finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono hsub
  have hdim : Module.finrank ℝ (Forms 4 m) + Module.finrank ℝ (Forms 4 (m - (a + b))) ≤
      Module.finrank ℝ (Forms 4 (m - a)) + Module.finrank ℝ (Forms 4 (m - b)) +
        a * b * (m + 2) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [show a + b + c - (a + b) = c by omega, show a + b + c - a = b + c by omega,
      show a + b + c - b = a + c by omega]
    have e : 6 * Module.finrank ℝ (Forms 4 (a + b + c)) + 6 * Module.finrank ℝ (Forms 4 c) +
        3 * a * b * (a + b) = 6 * Module.finrank ℝ (Forms 4 (b + c)) +
          6 * Module.finrank ℝ (Forms 4 (a + c)) + 6 * (a * b * (a + b + c + 2)) := by
      simp only [six_finrank_forms]
      ring
    omega
  omega

end MathlibExt.Geometry.MotionIncidences
