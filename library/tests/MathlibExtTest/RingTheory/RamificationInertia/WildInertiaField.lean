/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.WildInertiaField

/-!
# Tests for the wild inertia field

Exercises for `MathlibExt.RingTheory.RamificationInertia.WildInertiaField`: a normal `p`-subgroup
lies in every subgroup of index prime to `p`, the ramification index is prime to `p` exactly below
the fixed field of `G_1`, and, with `Ideal.ramificationIdx_eq_one_iff_le_inertiaField`, the
characterizations of the inertia and wild inertia fields together.
-/

open IsLocalRing

-- A normal `p`-subgroup lies in a subgroup whose index is not divisible by `p`.
example {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {N K : Subgroup G} [N.Normal]
    (hN : IsPGroup p N) (hK : ¬ p ∣ K.index) : N ≤ K :=
  Subgroup.le_of_coprime_index_of_isPGroup hN
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hK).symm

variable {K L : Type*} {B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [MulSemiringAction Gal(L/K) B]
  [FaithfulSMul Gal(L/K) B]
  {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A B]
  [IsGalois K L] [FiniteDimensional K L]
  (p : Ideal A) [p.IsMaximal]
  (E : IntermediateField K L)
  (C_E : Type*) [CommRing C_E] [IsDedekindDomain C_E] [Algebra A C_E]
  [Algebra A ↥E] [Algebra C_E ↥E] [IsIntegralClosure C_E A ↥E]
  (P_E : Ideal C_E) [P_E.IsMaximal] [P_E.LiesOver p]
  [Algebra C_E B] [IsScalarTower A C_E B]
  [Module.Finite A B] [Module.IsTorsionFree A B]
  [Module.Finite C_E B] [Module.IsTorsionFree C_E B]
  [Module.IsTorsionFree A C_E]
  [(maximalIdeal B).LiesOver p] [(maximalIdeal B).LiesOver P_E]
  [Algebra.HasSeparableResidueFieldsAt A B p]
  [Algebra.HasSeparableResidueFieldsAt C_E B P_E]
  [IsGaloisGroup Gal(L/K) A B]
  [IsGaloisGroup (↥E.fixingSubgroup) C_E B]
  {ϖ : B} {A₀ : Type*} [CommRing A₀] [Algebra A₀ B]
  [SMulCommClass (Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) 0) A₀ B]

-- The ramification index is not divisible by `q` exactly when `E` lies in the fixed field of
-- `G_1`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A₀ {ϖ} = ⊤) (q : ℕ) [Fact q.Prime]
    [CharP (ResidueField B) q] :
    ¬ q ∣ P_E.ramificationIdx A ↔
      E ≤ IntermediateField.fixedField (Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) 1) := by
  rw [← Ideal.coprime_ramificationIdx_iff_le_fixedField_ramificationGroup_one p E C_E P_E hϖ
    hgen q, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]

-- The inertia and wild inertia fields as maximal subextensions: the ramification index is `1`
-- exactly below the fixed field of `G_0`, and prime to `q` exactly below the fixed field of `G_1`.
example (hϖ : Irreducible ϖ) (hgen : Algebra.adjoin A₀ {ϖ} = ⊤) (q : ℕ) [Fact q.Prime]
    [CharP (ResidueField B) q] :
    (P_E.ramificationIdx A = 1 ↔
        E ≤ IntermediateField.fixedField (Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) 0)) ∧
      ((P_E.ramificationIdx A).Coprime q ↔
        E ≤ IntermediateField.fixedField
          (Ideal.ramificationGroup Gal(L/K) (maximalIdeal B) 1)) := by
  refine ⟨?_, Ideal.coprime_ramificationIdx_iff_le_fixedField_ramificationGroup_one p E C_E P_E
    hϖ hgen q⟩
  rw [Ideal.ramificationGroup_zero]
  exact Ideal.ramificationIdx_eq_one_iff_le_inertiaField K L (maximalIdeal B) p E C_E P_E
