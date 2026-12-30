/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.CharP.Two

/-!
# Units and signed coefficient lifts in a local group algebra

An element congruent to the identity is a unit: its left multiplication matrix has
unit determinant. If conjugation of order dividing four fixes an element, one can alternate
signs around the nontrivial cycles without changing its reduction, provided all fixed
coefficients reduce to zero.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra IsLocalRing

variable {R G : Type*} [CommRing R] [IsLocalRing R] [Group G]

/-- **Lifting a unit from identity reduction.** Let $G$ be finite and $R$ a commutative local
ring. An element $u\in R[G]$ whose coefficients reduce to the coefficients of $1$ is a unit.

Source: Local-unit criterion used in [E. C. Dade, *Character Theory Pertaining to Finite
Simple Groups* (§8 and §13, Lemma 13.8)][dade1971blocknotes]. -/
public theorem isUnit_of_reduction_one [Finite G] (u : MonoidAlgebra R G)
    (hu : mapRingHom G (residue R) u = 1) : IsUnit u := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let b := MonoidAlgebra.basis G R
  let B := Algebra.leftMulMatrix b u
  have hm : (residue R).mapMatrix B = 1 := by
    ext i j
    have h := congrArg (fun v : MonoidAlgebra (ResidueField R) G ↦ v.coeff (i * j⁻¹)) hu
    rw [coeff_mapRingHom] at h
    change residue R ((Algebra.leftMulMatrix b u) i j) = _
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    change residue R ((u * single j 1).coeff i) = _
    rw [coeff_mul_single_apply, mul_one, h]
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij, one_def]
    · simp [hij, one_def, mul_inv_eq_one]
  have hd : IsUnit B.det := (residue_ne_zero_iff_isUnit _).mp <| by
    rw [RingHom.map_det, hm, Matrix.det_one]
    exact one_ne_zero
  have hb : IsUnit (Algebra.lmul R (MonoidAlgebra R G) u) :=
    (LinearMap.isUnit_toMatrix_iff b).mp ((Matrix.isUnit_iff_isUnit_det B).mpr hd)
  exact IsUnit.isUnit_iff_mulLeft_bijective.mpr ((Module.End.isUnit_iff _).mp hb)

/-- **Antisymmetric coefficient lift on cycles of length dividing four.** Suppose $G$ is
finite and the local ring $R$ has residue characteristic two. Let conjugation by $z$ with
$z^4=1$ fix $a\in R[G]$. If the coefficients of $a$ at all elements commuting with $z$
reduce to zero, there is a $b\in R[G]$ reducing to $a$ such that $zbz^{-1}=-b$. The signs
alternate around the cycles of length two or four; fixed coefficients are set to zero.

Source: Signed orbit argument for a specialization of [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§13, proof of Theorem 13.11)][dade1971blocknotes]. -/
public theorem exists_anti_lift [Finite G] [CharP (ResidueField R) 2] (z : G) (hz : z ^ 4 = 1)
    (a : MonoidAlgebra R G) (ha : ∀ g, a.coeff (MulAut.conj z g) = a.coeff g)
    (hf : ∀ g, MulAut.conj z g = g → residue R (a.coeff g) = 0) :
    ∃ b : MonoidAlgebra R G, mapRingHom G (residue R) b = mapRingHom G (residue R) a ∧
      domCongr R R (MulAut.conj z) b = -b := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let e := Fintype.equivFin G
  let τ := MulAut.conj z
  have h4 (x : G) : τ (τ (τ (τ x))) = x := by
    have he : τ ^ 4 = 1 := (map_pow MulAut.conj z 4).symm.trans ((congrArg MulAut.conj hz).trans
      (map_one _))
    simpa only [pow_succ', pow_zero, MulAut.mul_apply, MulAut.one_apply] using
      congrArg (fun p : MulAut G ↦ p x) he
  let key (x : G) := min (e x) (e (τ (τ x)))
  have hkey (x : G) : key (τ (τ x)) = key x := by simp only [key, h4, min_comm]
  have hdis (x : G) (h : τ x ≠ x) : key x ≠ key (τ x) := by
    have h3 : x ≠ τ (τ (τ x)) := fun he ↦ h ((congrArg τ he).trans (h4 x))
    intro he
    rcases min_choice (e x) (e (τ (τ x))) with h₁ | h₁ <;>
      rcases min_choice (e (τ x)) (e (τ (τ (τ x)))) with h₂ | h₂
    · exact h (e.injective (h₁.symm.trans (he.trans h₂))).symm
    · exact h3 (e.injective (h₁.symm.trans (he.trans h₂)))
    · exact h (τ.injective (e.injective (h₁.symm.trans (he.trans h₂))))
    · exact h (τ.injective (τ.injective (e.injective (h₁.symm.trans (he.trans h₂))))).symm
  let f (g : G) := if τ g = g then 0 else if key g < key (τ g) then a.coeff g else -a.coeff g
  let b : MonoidAlgebra R G := ofCoeff (Finsupp.equivFunOnFinite.symm f)
  have hb (g : G) : b.coeff g = f g := rfl
  refine ⟨b, ?_, ?_⟩
  · ext g
    simp only [coeff_mapRingHom, hb]
    by_cases h : τ g = g
    · simp [f, h, hf g h]
    · by_cases ho : key g < key (τ g) <;> simp [f, h, ho, CharTwo.neg_eq]
  · have hflip (x : G) : f (τ x) = -f x := by
      by_cases h : τ x = x
      · simp [f, h]
      · simp only [f, τ.injective.eq_iff, ite_eq_right h, hkey,
          show a.coeff (τ x) = a.coeff x from ha x]
        rcases lt_or_gt_of_ne (hdis x h) with H | H <;> simp [H, H.not_gt]
    ext g
    rw [coeff_domCongr]
    change f (τ.symm g) = -f g
    have h := hflip (τ.symm g)
    rw [τ.apply_symm_apply] at h
    rw [h, neg_neg]

end MathlibExt.GroupTheory.GlaubermanZStar
