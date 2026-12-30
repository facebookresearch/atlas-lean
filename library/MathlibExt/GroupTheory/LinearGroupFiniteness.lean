/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import MathlibExt.RingTheory.Jacobson.CharZeroFiniteType

@[expose] public section

section
/-!
# Malcev residual finiteness for linear groups

Records Malcev's residual finiteness theorem for finitely generated linear groups.
-/

namespace MathlibExt.GroupTheory.LinearGroupFinitenessWanted

private theorem finite_of_finiteType_int {F : Type*} [Field F] [hF : Algebra ℤ F]
    [Algebra.FiniteType ℤ F] : Finite F := by
  obtain rfl : hF = Ring.toIntAlgebra F := Subsingleton.elim _ _
  have := finite_of_finite_type_of_isJacobsonRing ℤ F
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField
      (Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ F) Int.not_isField)
  refine Module.finite_of_fg_torsion F fun {x} => ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def, RingHom.mem_ker.mp hn, zero_mul]

/--
**Malcev's theorem on linear groups.** Let $K$ be a field and $n$ a natural number. Every finitely
generated subgroup of the general linear group $\mathrm{GL}_n(K)$ is residually finite.

Proves `Wanted` entry `malcev_residuallyFinite`.

Source: A.
I. Malcev, Mat. Sb. 8 (1940) 405–422; Wehrfritz, Infinite Linear Groups; Lean states subgroup
`G ≤ GL_n(K)` with `Group.FG G`.
-/
theorem malcev_residuallyFinite
    {K : Type*} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    (hFG : Group.FG G) : Group.ResiduallyFinite G := by
  classical
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hFG
  set E : ↥G → Matrix (Fin n) (Fin n) K :=
    fun g => ((g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) with hE
  set T : Finset K := (S.biUnion fun s => Finset.univ.biUnion fun i =>
    Finset.univ.image fun j => E s i j) ∪ S.image fun s => (E s).det⁻¹ with hT
  set R : Subalgebra ℤ K := Algebra.adjoin ℤ (↑T : Set K) with hR
  have hEmul : ∀ a b : ↥G, E (a * b) = E a * E b := by
    intro a b
    simp only [hE]
    simp
  have hEone : E (1 : ↥G) = 1 := by
    simp only [hE]
    simp
  have hEinv : ∀ a : ↥G, E (a⁻¹) = (E a)⁻¹ := by
    intro a
    simp only [hE]
    simp
  have det_mem : ∀ B : Matrix (Fin n) (Fin n) K, (∀ i j, B i j ∈ R) → B.det ∈ R := by
    intro B hB
    rw [Matrix.det_apply]
    exact AddSubmonoid.sum_mem R.toAddSubmonoid (fun σ _ =>
      Subalgebra.zsmul_mem R ((Submonoid.prod_mem R.toSubmonoid (fun i _ => hB _ _) : _ ∈ R)) _)
  have adj_mem : ∀ (A : Matrix (Fin n) (Fin n) K), (∀ i j, A i j ∈ R) →
      ∀ i j, A.adjugate i j ∈ R := by
    intro A hA i j
    rw [Matrix.adjugate_apply]
    apply det_mem
    intro i' j'
    rw [Matrix.updateRow_apply]
    split_ifs with hij
    · subst hij
      by_cases hjj : j' = i
      · subst hjj
        rw [Pi.single_eq_same]
        exact one_mem R
      · rw [Pi.single_eq_of_ne hjj]
        exact zero_mem R
    · exact hA _ _
  have key : ∀ g : ↥G, (∀ i j, E g i j ∈ R) ∧ ((E g).det⁻¹ ∈ R) := by
    intro g
    have hgmem : g ∈ Subgroup.closure (↑S : Set ↥G) := by
      rw [hS]
      exact Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun g _ => (∀ i j, E g i j ∈ R) ∧ ((E g).det⁻¹ ∈ R)) ?_
        ?_ ?_ ?_ hgmem
    · intro s hs
      constructor
      · intro i j
        apply Algebra.subset_adjoin
        rw [hT, Finset.mem_coe, Finset.mem_union]
        left
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩
      · apply Algebra.subset_adjoin
        rw [hT, Finset.mem_coe, Finset.mem_union]
        right
        exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · constructor
      · intro i j
        rw [hEone, Matrix.one_apply]
        split_ifs with hij
        · exact one_mem R
        · exact zero_mem R
      · rw [hEone, Matrix.det_one, inv_one]
        exact one_mem R
    · intro x y hx hy ihx ihy
      obtain ⟨hex, hdx⟩ := ihx
      obtain ⟨hey, hdy⟩ := ihy
      constructor
      · intro i j
        rw [hEmul, Matrix.mul_apply]
        exact AddSubmonoid.sum_mem R.toAddSubmonoid
            (fun k _ => (mul_mem (hex _ _) (hey _ _) : _ ∈ R))
      · rw [hEmul, Matrix.det_mul, mul_inv_rev]
        exact mul_mem hdy hdx
    · intro x hx ih
      obtain ⟨hex, hdx⟩ := ih
      constructor
      · intro i j
        rw [hEinv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
        exact mul_mem hdx (adj_mem _ hex _ _)
      · have h1 : ((E x)⁻¹).det = ((E x).det)⁻¹ := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        rw [hEinv, h1, inv_inv]
        exact det_mem _ hex
  -- The entries of every `E g` lie in `R`, so `E` lifts to a monoid hom into matrices over `R`.
  have hval_inj : Function.Injective
      (R.val.toRingHom.mapMatrix : Matrix (Fin n) (Fin n) ↥R →+* Matrix (Fin n) (Fin n) K) :=
    Matrix.map_injective Subtype.val_injective
  let liftToMatricesOverR : ↥G →* Matrix (Fin n) (Fin n) ↥R :=
    { toFun := fun h => Matrix.of fun i j => ⟨E h i j, (key h).1 i j⟩
      map_one' := hval_inj (by rw [map_one]; exact hEone)
      map_mul' := fun a b => hval_inj (by rw [map_mul]; exact hEmul a b) }
  have hFT : Algebra.FiniteType ℤ ↥(Algebra.adjoin ℤ (↑T : Set K)) :=
      Algebra.FiniteType.adjoin_of_finite (R := ℤ) T.finite_toSet
  have : IsJacobsonRing ↥R := isJacobsonRing_of_finiteType (A := ℤ)
  have hbot : (⊥ : Ideal ↥R).jacobson = ⊥ :=
    isJacobsonRing_iff_prime_eq.mp inferInstance _ inferInstance
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  have hne : E g ≠ 1 := by
    intro hcon
    rw [hE] at hcon
    exact hg (Subtype.ext (Units.ext hcon))
  have hex : ∃ i j, E g i j ≠ (1 : Matrix (Fin n) (Fin n) K) i j := by
    by_contra hcon
    apply hne
    apply Matrix.ext
    intro i j
    by_contra hneij
    exact hcon ⟨i, j, hneij⟩
  obtain ⟨i, j, hij⟩ := hex
  have hr0 : E g i j - (1 : Matrix (Fin n) (Fin n) K) i j ≠ 0 := sub_ne_zero.mpr hij
  have h1R : (1 : Matrix (Fin n) (Fin n) K) i j ∈ R := by
    rw [Matrix.one_apply]
    split_ifs with hij2
    · exact one_mem R
    · exact zero_mem R
  have hrR : E g i j - (1 : Matrix (Fin n) (Fin n) K) i j ∈ R :=
    sub_mem ((key g).1 i j) h1R
  have hrnbot : (⟨E g i j - (1 : Matrix (Fin n) (Fin n) K) i j, hrR⟩ : ↥R) ∈ (⊥ : Ideal ↥R) →
      False := by
    rw [Submodule.mem_bot]
    intro hcon
    apply hr0
    exact Subtype.ext_iff.mp hcon
  have hrnjac : (⟨E g i j - (1 : Matrix (Fin n) (Fin n) K) i j, hrR⟩ : ↥R) ∉
      (⊥ : Ideal ↥R).jacobson := by
    rw [hbot]
    exact hrnbot
  obtain ⟨m, ⟨hle, hmax⟩, hrm⟩ : ∃ J : Ideal ↥R, (⊥ ≤ J ∧ J.IsMaximal) ∧
      (⟨E g i j - (1 : Matrix (Fin n) (Fin n) K) i j, hrR⟩ : ↥R) ∉ J := by
    by_contra hcon
    apply hrnjac
    have hx' : (⟨E g i j - (1 : Matrix (Fin n) (Fin n) K) i j, hrR⟩ : ↥R) ∈
        sInf {J : Ideal ↥R | ⊥ ≤ J ∧ J.IsMaximal} :=
      Submodule.mem_sInf.mpr (by
        intro J hJ
        by_contra hJmem
        exact hcon ⟨J, hJ, hJmem⟩)
    exact hx'
  have := hmax
  have : Finite (↥R ⧸ m) :=
    let := Ideal.Quotient.field m
    finite_of_finiteType_int
  have : Finite (Matrix (Fin n) (Fin n) (↥R ⧸ m)) := Pi.finite
  refine ⟨Matrix.GeneralLinearGroup (Fin n) (↥R ⧸ m), inferInstance, inferInstance,
    ((Ideal.Quotient.mk m).mapMatrix.toMonoidHom.comp liftToMatricesOverR).toHomUnits, ?_⟩
  intro hcon
  have h2 : (Ideal.Quotient.mk m).mapMatrix (liftToMatricesOverR g) =
      (Ideal.Quotient.mk m).mapMatrix 1 := by
    rw [map_one]
    exact congrArg Units.val hcon
  have hsub : (⟨E g i j - (1 : Matrix (Fin n) (Fin n) K) i j, hrR⟩ : ↥R) =
      liftToMatricesOverR g i j - (1 : Matrix (Fin n) (Fin n) ↥R) i j := by
    apply Subtype.ext
    rw [Subalgebra.coe_sub]
    exact congrArg (E g i j - ·) (congr_fun₂ (map_one R.val.toRingHom.mapMatrix) i j).symm
  have h5 : (Ideal.Quotient.mk m) (⟨E g i j - (1 : Matrix (Fin n) (Fin n) K) i j, hrR⟩ : ↥R) =
      0 := by
    rw [hsub, map_sub]
    exact sub_eq_zero.mpr (congr_fun₂ h2 i j)
  exact hrm (Ideal.Quotient.eq_zero_iff_mem.mp h5)

end MathlibExt.GroupTheory.LinearGroupFinitenessWanted
end
