/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-!
# Kernel of an integral matrix on the rationalized lattice quotient

## References

* J. S. Milne, *Elliptic Curves*, second edition, III Lemma 3.20.
-/

namespace Matrix
open LinearMap

/-- **The kernel on the rationalized lattice modulo the lattice.**
In a basis for a finite-rank free integral lattice, let $A$ be the matrix of an endomorphism
with nonzero determinant. On $\mathbb Q^n/\mathbb Z^n$ its kernel is additively isomorphic
to $\mathbb Z^n/A\mathbb Z^n$ and has $|\det A|$ elements. The membership and evaluation
identities below specify the lattice and the induced endomorphism on every quotient class.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf),
2021, Chapter III, Lemma 3.20 and its proof, pp. 100–101: for an endomorphism $\alpha$ with
nonzero determinant of a free lattice $\Lambda$ of finite rank, the cokernel of $\alpha$ has order
$|\det\alpha|$, the snake lemma gives an isomorphism from the kernel of $\alpha_{\mathbb Q}$ on
$(\Lambda\otimes\mathbb Q)/\Lambda$ onto that cokernel, and so the kernel has order
$|\det\alpha|$. -/
public theorem rationalized_lattice_kernel_cokernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (Λ : Submodule ℤ (Fin n → ℚ)) (D : Module.End ℤ ((Fin n → ℚ) ⧸ Λ)),
      (∀ v, v ∈ Λ ↔ ∃ z : Fin n → ℤ, ∀ i, v i = z i) ∧
      (∀ v, D (Λ.mkQ v) = Λ.mkQ ((A.map (Int.castRingHom ℚ)).mulVec v)) ∧
      Nonempty (D.ker ≃+ ((Fin n → ℤ) ⧸ A.mulVecLin.range)) ∧ Nat.card D.ker = A.det.natAbs := by
  classical
  let C : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) := {
    toFun z i := (z i:ℚ)
    map_add' := by intro x y; funext i; simp
    map_smul' := by intro c x; funext i; simp }
  have ci : Function.Injective C := by
    intro x y e; funext i; exact Int.cast_injective (α := ℚ) (congrFun e i)
  let Λ := C.range
  let B := (A.map (Int.castRingHom ℚ)).mulVecLin
  have link (z : Fin n → ℤ) : B (C z)= C (A.mulVecLin z) := by
    funext i; simp [B,C,Matrix.mulVec,dotProduct]
  have bi : Function.Injective B := by
    apply Matrix.mulVec_injective_of_det_ne_zero
    change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0; rw [←RingHom.map_det]
    change (A.det:ℚ)≠0; exact_mod_cast hA
  let U :=
    (LinearEquiv.ofBijective B ⟨bi,LinearMap.injective_iff_surjective.mp bi⟩).restrictScalars ℤ
  have stable : Λ ≤ Λ.comap (B.restrictScalars ℤ) := by
    rintro x ⟨z,rfl⟩; exact ⟨A.mulVecLin z,(link z).symm⟩
  let D := Λ.mapQ Λ (B.restrictScalars ℤ) stable
  let f := Λ.mkQ.comp (U.symm.toLinearMap.comp C)
  have fiel (z) : f z = Λ.mkQ (U.symm (C z)) := rfl
  have rangef : f.range=D.ker := by
    ext y; constructor
    · rintro ⟨z,rfl⟩; change Λ.mkQ (U (U.symm (C z)))=0
      rw [U.apply_symm_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; exact ⟨z,rfl⟩
    · induction y using Submodule.Quotient.induction_on with | _ y =>
      intro h; change Λ.mkQ (B y)=0 at h
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
      obtain ⟨z,hz⟩ := h; refine ⟨z,?_⟩; rw [fiel]; exact congrArg Λ.mkQ (U.symm_apply_eq.mpr hz)
  have kerf : f.ker=A.mulVecLin.range := by
    ext z; change Λ.mkQ (U.symm (C z))=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; constructor
    · rintro ⟨w,hw⟩; refine ⟨w,ci ?_⟩
      rw [←link]; exact (U.eq_symm_apply.mp hw)
    · rintro ⟨y,rfl⟩; refine ⟨y,U.eq_symm_apply.mpr ?_⟩; exact link y
  let e := ((Submodule.quotEquivOfEq _ _ kerf.symm).trans f.quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ rangef)
  have det := Submodule.natAbs_det_equiv A.mulVecLin.range
    (LinearEquiv.ofInjective A.mulVecLin (A.mulVec_injective_of_det_ne_zero hA))
  change A.mulVecLin.det.natAbs = _ at det
  have de : A.mulVecLin.det=A.det := by rw [←Matrix.toLin'_apply',LinearMap.det_toLin']
  refine ⟨Λ,D,?_,fun _ => rfl,⟨e.symm.toAddEquiv⟩,?_⟩
  · intro v; constructor
    · rintro ⟨z,rfl⟩; exact ⟨z,fun _ => rfl⟩
    · rintro ⟨z,hz⟩; exact ⟨z,funext fun i => (hz i).symm⟩
  · rw [← Nat.card_congr e.toEquiv,←det,de]

end Matrix
