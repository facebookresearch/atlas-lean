/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BrauerNesbittField
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The Brauer–Nesbitt theorem for matrix representations

* `Matrix.GeneralLinearGroup.exists_conj_eq_of_charpolyRev_eq`: two semisimple representations
  `φ, ψ : G → GL n k` over a field with `det(1 - φ(s) T) = det(1 - ψ(s) T)` for every `s ∈ G` are
  conjugate by an element of `GL n k`.

A homomorphism `φ : G →* GL n k` is a representation of `G` on `n → k` through the standard
representation, `(stdRep n k).comp φ`. Semisimple means that its `k[G]`-module is semisimple,
that is, every invariant subspace has an invariant complement. The proof applies
`IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq` to the elements of `G`, which span `k[G]`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Theorem 2.4.6, p. 36, and Remark 2.4.7, pp. 36–37.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, the proof of Lemme 6.13, p. 523, and Lemme 3.2, p. 513.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Matrix.GeneralLinearGroup

variable {k G n : Type*} [Field k] [Monoid G] [Fintype n] [DecidableEq n]

/- `s ∈ G` acts on `n → k` through the matrix `φ s`. -/
private theorem stdRep_comp_apply (φ : G →* GL n k) (s : G) :
    (stdRep n k).comp φ s = Matrix.toLin' (φ s : Matrix n n k) := rfl

/- The module of `(stdRep n k).comp φ` is finite-dimensional. -/
private instance (φ : G →* GL n k) :
    FiniteDimensional k (Representation.asModule ((stdRep n k).comp φ)) :=
  Module.Finite.equiv (Representation.asModuleEquiv ((stdRep n k).comp φ)).symm

/- The action of `s ∈ G` on the module of `(stdRep n k).comp φ` has the characteristic polynomial of
the matrix `φ s`. -/
private theorem charpoly_of (φ : G →* GL n k) (s : G) :
    (DistribSMul.toLinearMap k (Representation.asModule ((stdRep n k).comp φ))
      (MonoidAlgebra.of k G s)).charpoly =
      (φ s : Matrix n n k).charpoly := by
  rw [← Matrix.charpoly_toLin', ← stdRep_comp_apply,
    ← LinearEquiv.charpoly_conj (Representation.asModuleEquiv ((stdRep n k).comp φ)).symm]
  congr 1
  refine LinearMap.ext fun x => ?_
  change MonoidAlgebra.of k G s • x = _
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_symm, Representation.asModuleEquiv_symm_map_rho,
    LinearEquiv.symm_apply_apply]

/- Equal reversed characteristic polynomials of square matrices of the same size give equal
characteristic polynomials. -/
private theorem charpoly_eq_of_charpolyRev_eq {A B : Matrix n n k}
    (h : A.charpolyRev = B.charpolyRev) : A.charpoly = B.charpoly := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Polynomial.reverse,
    Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at h
  have := congrArg (Polynomial.reflect (Fintype.card n)) h
  rwa [Polynomial.reflect_reflect, Polynomial.reflect_reflect] at this

/- The elements of `G` span `k[G]`. -/
private theorem span_range_of : Submodule.span k (Set.range (MonoidAlgebra.of k G)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  exact Submodule.span_mono (Set.image_subset_range _ _) (MonoidAlgebra.mem_span_support_coeff x)

/-- **The Brauer–Nesbitt theorem.** Let `k` be a field, `G` a group (or a monoid) and
`φ, ψ : G → GL n k` two semisimple representations. Suppose that
`det(1 - φ(s) T) = det(1 - ψ(s) T)` for every `s ∈ G`. Then `φ` and `ψ` are isomorphic: there is
`g ∈ GL n k` with `ψ(s) = g φ(s) g⁻¹` for every `s ∈ G`.

Semisimple means that the `k[G]`-module of the representation,
`Representation.asModule ((stdRep n k).comp φ)`, is semisimple: every subspace of `n → k` stable
under all `φ(s)` has a stable complement. `det(1 - φ(s) T)` is `Matrix.charpolyRev (φ s)`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.4.6, p. 36, with Remark 2.4.7 (iii), p. 37; in this form
P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, the proof of Lemme 6.13, p. 523, and Lemme 3.2, p. 513. -/
theorem exists_conj_eq_of_charpolyRev_eq (φ ψ : G →* GL n k)
    [IsSemisimpleModule (MonoidAlgebra k G) (Representation.asModule ((stdRep n k).comp φ))]
    [IsSemisimpleModule (MonoidAlgebra k G) (Representation.asModule ((stdRep n k).comp ψ))]
    (h : ∀ s : G, (φ s : Matrix n n k).charpolyRev = (ψ s : Matrix n n k).charpolyRev) :
    ∃ g : GL n k, ∀ s : G, ψ s = g * φ s * g⁻¹ := by
  obtain ⟨e⟩ := IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq
    (k := k) (M := Representation.asModule ((stdRep n k).comp φ))
    (N := Representation.asModule ((stdRep n k).comp ψ))
    (X := Set.range (MonoidAlgebra.of k G)) span_range_of
    (by
      rintro _ ⟨s, rfl⟩
      rw [charpoly_of, charpoly_of, charpoly_eq_of_charpolyRev_eq (h s)])
  -- the intertwining isomorphism of `n → k`
  let e' : (n → k) ≃ₗ[k] (n → k) := (Representation.asModuleEquiv ((stdRep n k).comp φ)).symm.trans
    ((e.restrictScalars k).trans (Representation.asModuleEquiv ((stdRep n k).comp ψ)))
  have he' : ∀ s v, e' (Matrix.toLin' (φ s : Matrix n n k) v) =
      Matrix.toLin' (ψ s : Matrix n n k) (e' v) := by
    intro s v
    simp only [e', LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← stdRep_comp_apply, Representation.asModuleEquiv_symm_map_rho, map_smul,
      Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
      Representation.asAlgebraHom_single, one_smul, stdRep_comp_apply]
  let g : GL n k := Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (n → k)).symm e')
  have hg : Matrix.toLin' (g : Matrix n n k) = (e' : (n → k) →ₗ[k] (n → k)) := by
    change (g : Matrix n n k).mulVecLin = _
    rw [← Matrix.GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply]
    rfl
  refine ⟨g, fun s => ?_⟩
  apply Units.ext
  apply Matrix.toLin'.injective
  rw [Units.val_mul, Units.val_mul, Matrix.toLin'_mul, Matrix.toLin'_mul, hg]
  refine LinearMap.ext fun v => ?_
  have hginv : Matrix.toLin' ((g⁻¹ : GL n k) : Matrix n n k) v = e'.symm v := by
    apply e'.injective
    rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.coe_coe, ← hg, ← Matrix.toLin'_mul_apply,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]
  simp only [LinearMap.comp_apply, hginv, LinearEquiv.coe_coe, he', LinearEquiv.apply_symm_apply]

end Matrix.GeneralLinearGroup
