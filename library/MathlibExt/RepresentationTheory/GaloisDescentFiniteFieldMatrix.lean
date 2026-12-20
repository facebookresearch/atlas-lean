/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GaloisDescentFiniteField
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Descent of Galois-stable semisimple matrix representations over finite fields

* `Matrix.GeneralLinearGroup.exists_conj_map_of_galoisStable`: let `k ⊆ K` be finite fields and
  `φ : G →* GL n K` a semisimple representation isomorphic to `σ ∘ φ` for every automorphism `σ`
  of `K` over `k`. Then `φ` is conjugate to a representation `ρ : G →* GL n k` followed by the
  inclusion `GL n k → GL n K`.

`K^n` is a module over `K ⊗[k] k[G]`, semisimple since its submodules are those of the
`K[G]`-module of `φ`, and the characteristic polynomials of the elements `1 ⊗ a` have coefficients
in `k` since `φ ≅ σ ∘ φ`. The descent of modules
(`IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem`) gives `K^n ≅ K ⊗[k] V₀`, and a
`k`-basis of `V₀` gives `ρ`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, the proof of Lemme 6.13, p. 523.
* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Definition 2.5.8 and Remark 2.5.9, pp. 39–40, and Corollaries 2.5.13 and
  2.5.14 (a), p. 40.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange
open TensorProduct.BaseChange Polynomial

namespace Matrix.GeneralLinearGroup

variable {k K G n : Type*} [Field k] [Field K] [Algebra k K] [Group G] [Fintype n] [DecidableEq n]

/- `G` acting on `n → K` through `φ`, as a monoid homomorphism to the `k`-linear endomorphisms. -/
private noncomputable def actMonoidHom (φ : G →* GL n K) : G →* Module.End k (n → K) where
  toFun s := (Matrix.toLin' (φ s : Matrix n n K)).restrictScalars k
  map_one' := by ext; simp
  map_mul' s t := by ext; simp

/- The algebra `k[G]` acting on `n → K` through `φ`. -/
private noncomputable def actAlgHom (φ : G →* GL n K) :
    MonoidAlgebra k G →ₐ[k] Module.End k (n → K) :=
  MonoidAlgebra.lift k (Module.End k (n → K)) G (actMonoidHom φ)

/- `n → K`, with `k[G]` acting through `φ`. -/
@[nolint unusedArguments]
private abbrev Carrier (_k : Type*) (_φ : G →* GL n K) : Type _ := n → K

namespace Carrier

variable (φ : G →* GL n K)

private noncomputable instance : Module (MonoidAlgebra k G) (Carrier k φ) :=
  Module.compHom (n → K) (actAlgHom (k := k) φ).toRingHom

private theorem smul_def (a : MonoidAlgebra k G) (v : Carrier k φ) :
    a • v = (actAlgHom (k := k) φ a : (n → K) → (n → K)) v :=
  rfl

private theorem single_smul (s : G) (r : k) (v : Carrier k φ) :
    MonoidAlgebra.single s r • v = r • (φ s : Matrix n n K).mulVec v := by
  rw [smul_def, actAlgHom, MonoidAlgebra.lift_single]
  rfl

private instance : IsScalarTower k (MonoidAlgebra k G) (Carrier k φ) where
  smul_assoc r a v := by
    rw [smul_def, smul_def, map_smul]
    rfl

private instance : SMulCommClass K (MonoidAlgebra k G) (Carrier k φ) where
  smul_comm c a v := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, zero_smul, smul_zero]
    | add a b ha hb => rw [add_smul, add_smul, smul_add, ha, hb]
    | single s r =>
      rw [single_smul, single_smul]
      change c • r • (φ s : Matrix n n K).mulVec (@id (n → K) v) =
        r • (φ s : Matrix n n K).mulVec (c • @id (n → K) v)
      rw [Matrix.mulVec_smul, smul_comm]

attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left

private theorem mulVec_mem (P : Submodule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ)) (s : G)
    {x : Carrier k φ} (hx : x ∈ P) :
    ((φ s : Matrix n n K).mulVec (@id (n → K) x) : Carrier k φ) ∈ P := by
  have := P.smul_mem ((1 : K) ⊗ₜ[k] MonoidAlgebra.single s (1 : k)) hx
  rw [TensorProduct.Algebra.smul_def, single_smul, one_smul, one_smul] at this
  exact this

/- A `K ⊗[k] k[G]`-submodule of `Carrier k φ`, as a `K[G]`-submodule of the module of
`(stdRep n K).comp φ`. -/
private noncomputable def toAsModule (P : Submodule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ)) :
    Submodule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ)) :=
  { carrier := {m | ((Representation.asModuleEquiv ((stdRep n K).comp φ)) m : Carrier k φ) ∈ P}
    add_mem' := fun {a b} hx hy => by
      change Representation.asModuleEquiv ((stdRep n K).comp φ) (a + b) ∈ P
      rw [map_add]
      exact P.add_mem hx hy
    zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact P.zero_mem
    smul_mem' := fun r m hm => by
      simp only [Set.mem_ofPred_eq, Representation.asModuleEquiv_map_smul] at hm ⊢
      induction r using MonoidAlgebra.induction_linear with
      | zero => simpa only [map_zero, LinearMap.zero_apply] using P.zero_mem
      | add r r' hr hr' => simpa only [map_add, LinearMap.add_apply] using P.add_mem hr hr'
      | single s c =>
        rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
        exact P.smul_of_tower_mem c (mulVec_mem φ P s hm) }

/- A `K[G]`-submodule of the module of `(stdRep n K).comp φ`, as a `K ⊗[k] k[G]`-submodule of
`Carrier k φ`. -/
private noncomputable def ofAsModule
    (Q : Submodule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))) :
    Submodule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ) :=
  { carrier := {x | (Representation.asModuleEquiv ((stdRep n K).comp φ)).symm (@id (n → K) x) ∈ Q}
    add_mem' := fun {a b} hx hy => by
      change (Representation.asModuleEquiv ((stdRep n K).comp φ)).symm (a + b) ∈ Q
      rw [map_add]
      exact Q.add_mem hx hy
    zero_mem' := by simp only [Set.mem_ofPred_eq, id, map_zero]; exact Q.zero_mem
    smul_mem' := fun u x hx => by
      set e := Representation.asModuleEquiv ((stdRep n K).comp φ)
      change e.symm (@id (n → K) (u • x)) ∈ Q
      change e.symm (@id (n → K) x) ∈ Q at hx
      induction u using TensorProduct.inductionOn with
      | add u v hu hv => rw [add_smul, id, map_add]; exact Q.add_mem hu hv
      | tmul c a =>
        rw [TensorProduct.Algebra.smul_def]
        change e.symm (c • @id (n → K) (a • x)) ∈ Q
        rw [map_smul]
        refine Q.smul_of_tower_mem c ?_
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul, id, map_zero]; exact Q.zero_mem
        | add a b ha hb => rw [add_smul, id, map_add]; exact Q.add_mem ha hb
        | single s r =>
          have h1 : e.symm (@id (n → K) (MonoidAlgebra.single s r • x)) =
              MonoidAlgebra.single s (algebraMap k K r) • e.symm (@id (n → K) x) := by
            apply e.injective
            rw [e.apply_symm_apply, Representation.asModuleEquiv_map_smul, e.apply_symm_apply,
              Representation.asAlgebraHom_single, single_smul, LinearMap.smul_apply,
              algebraMap_smul]
            rfl
          rw [h1]
          exact Q.smul_mem _ hx }

private theorem mem_toAsModule (P : Submodule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ))
    (m : Representation.asModule ((stdRep n K).comp φ)) :
    m ∈ toAsModule φ P ↔
      (Representation.asModuleEquiv ((stdRep n K).comp φ) m : Carrier k φ) ∈ P :=
  Iff.rfl

private theorem mem_ofAsModule
    (Q : Submodule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ)))
    (x : Carrier k φ) :
    x ∈ ofAsModule φ Q ↔ (Representation.asModuleEquiv ((stdRep n K).comp φ)).symm x ∈ Q :=
  Iff.rfl

/- The `K ⊗[k] k[G]`-submodules of `Carrier k φ` are the `K[G]`-submodules of the module of
`(stdRep n K).comp φ`. -/
private noncomputable def submoduleOrderIso :
    Submodule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ) ≃o
      Submodule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ)) where
  toFun := toAsModule φ
  invFun := ofAsModule φ
  left_inv P := by
    ext x
    rw [mem_ofAsModule, mem_toAsModule, LinearEquiv.apply_symm_apply]
  right_inv Q := by
    ext m
    rw [mem_toAsModule, mem_ofAsModule, LinearEquiv.symm_apply_apply]
  map_rel_iff' := by
    intro P P'
    constructor
    · intro h x hx
      have hm := h ((mem_toAsModule φ P _).2 (by rwa [LinearEquiv.apply_symm_apply] :
        (Representation.asModuleEquiv ((stdRep n K).comp φ)
          ((Representation.asModuleEquiv ((stdRep n K).comp φ)).symm x) : Carrier k φ) ∈ P))
      have hm' := (mem_toAsModule φ P' _).1 hm
      rwa [LinearEquiv.apply_symm_apply] at hm'
    · intro h m hm
      exact h hm

/- The matrices of the elements of `k[G]`. -/
private noncomputable def matAlgHom : MonoidAlgebra k G →ₐ[k] Matrix n n K :=
  MonoidAlgebra.lift k (Matrix n n K) G ((Units.coeHom (Matrix n n K)).comp φ)

private theorem matAlgHom_single (s : G) (r : k) :
    matAlgHom (k := k) φ (MonoidAlgebra.single s r) = r • (φ s : Matrix n n K) := by
  rw [matAlgHom, MonoidAlgebra.lift_single]
  rfl

private theorem toLinearMap_one_tmul (a : MonoidAlgebra k G) :
    DistribSMul.toLinearMap K (Carrier k φ) ((1 : K) ⊗ₜ[k] a) =
      Matrix.toLin' (matAlgHom (k := k) φ a) := by
  refine LinearMap.ext fun v => ?_
  rw [DistribSMul.toLinearMap_apply, TensorProduct.Algebra.smul_def, one_smul, Matrix.toLin'_apply]
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, map_zero, Matrix.zero_mulVec]
  | add a b ha hb => rw [add_smul, ha, hb, map_add, Matrix.add_mulVec]
  | single s r =>
    rw [single_smul, matAlgHom_single, Matrix.smul_mulVec]

/- The characteristic polynomials of the matrices of `k[G]` have coefficients in `k` when `φ` is
isomorphic to its Galois conjugates. -/
private theorem charpoly_matAlgHom_mem [FiniteDimensional k K] [IsGalois k K]
    (h : ∀ σ : K ≃ₐ[k] K, ∃ g : GL n K, ∀ s : G, map (σ : K →+* K) (φ s) = g * φ s * g⁻¹)
    (a : MonoidAlgebra k G) :
    (matAlgHom (k := k) φ a).charpoly ∈ Set.range (Polynomial.map (algebraMap k K)) := by
  have hfix : ∀ σ : K ≃ₐ[k] K,
      (matAlgHom (k := k) φ a).charpoly.map (σ : K →+* K) = (matAlgHom (k := k) φ a).charpoly :=
    fun σ => by
      obtain ⟨g, hg⟩ := h σ
      have hM : (σ : K →+* K).mapMatrix (matAlgHom (k := k) φ a) =
          (g : Matrix n n K) * matAlgHom (k := k) φ a * ((g⁻¹ : GL n K) : Matrix n n K) := by
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add, add_mul]
        | single s r =>
          have hs : (σ : K →+* K).mapMatrix (φ s : Matrix n n K) =
              ((map (σ : K →+* K) (φ s) : GL n K) : Matrix n n K) := by
            ext i j
            simp [Matrix.GeneralLinearGroup.map_apply]
          have hsm : (σ : K →+* K).mapMatrix (r • (φ s : Matrix n n K)) =
              r • (σ : K →+* K).mapMatrix (φ s : Matrix n n K) := by
            ext i j
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
            exact map_smul σ r _
          rw [matAlgHom_single, hsm, hs, hg s, Units.val_mul, Units.val_mul, mul_smul_comm,
            smul_mul_assoc]
      rw [← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, hM, Matrix.coe_units_inv,
        Matrix.charpoly_units_conj]
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ?_)
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
  have := congrArg (fun p => p.coeff i) (hfix σ)
  simpa [Polynomial.coeff_map] using this

end Carrier

open Carrier in
attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left in
/-- **Descent of a Galois-stable semisimple representation over a finite field.** Let `k ⊆ K` be
finite fields, `G` a group and `φ : G → GL n K` a semisimple representation: every subspace of
`n → K` stable under all `φ s` has a stable complement, that is, the `K[G]`-module of
`(stdRep n K).comp φ` is semisimple. Suppose that `φ` is isomorphic to `σ ∘ φ` for every
automorphism `σ` of `K` over `k`: for each `σ` some `g ∈ GL n K` has `σ (φ s) = g φ(s) g⁻¹` for
every `s ∈ G`. Then `φ` is realizable over `k`: there are a representation `ρ : G → GL n k` and
`g ∈ GL n K` such that `φ(s) = g ρ(s) g⁻¹` for every `s ∈ G`, with `ρ(s)` viewed in `GL n K`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup.
(4) 7 (1974), 507–530, the proof of Lemme 6.13, p. 523; G. Wiese, *Galois Representations*,
lecture notes, Universität Duisburg-Essen, 2008, version of 13 February 2012, Definition 2.5.8,
pp. 39–40, for realizability. -/
theorem exists_conj_map_of_galoisStable [Finite k] [Finite K] (φ : G →* GL n K)
    [IsSemisimpleModule (MonoidAlgebra K G) (Representation.asModule ((stdRep n K).comp φ))]
    (h : ∀ σ : K ≃ₐ[k] K, ∃ g : GL n K, ∀ s : G, map (σ : K →+* K) (φ s) = g * φ s * g⁻¹) :
    ∃ (ρ : G →* GL n k) (g : GL n K), ∀ s : G, φ s = g * map (algebraMap k K) (ρ s) * g⁻¹ := by
  classical
  have : FiniteDimensional k K := inferInstance
  have : IsSemisimpleModule (K ⊗[k] MonoidAlgebra k G) (Carrier k φ) :=
    (isSemisimpleModule_iff _ _).2 (submoduleOrderIso φ).symm.complementedLattice
  obtain ⟨V₀, _, _, _, _, _, ⟨e⟩⟩ :=
    IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem (k := k) (K := K)
      (A := MonoidAlgebra k G) (V := Carrier k φ) ⊤
      fun a => by
        rw [← Module.End.charpoly_eq_of_linearEquiv (K := K) (Submodule.topEquiv).symm,
          toLinearMap_one_tmul, Matrix.charpoly_toLin']
        exact charpoly_matAlgHom_mem φ h a
  -- the isomorphism `K ⊗[k] V₀ ≅ K^n` and bases
  let E : K ⊗[k] V₀ ≃ₗ[K] (n → K) := (e.trans Submodule.topEquiv).restrictScalars K
  have hdim : Module.finrank k V₀ = Fintype.card n := by
    rw [← Module.finrank_baseChange (R := K), E.finrank_eq, Module.finrank_fintype_fun_eq_card]
  let b₀ : Module.Basis n k V₀ :=
    (Module.finBasisOfFinrankEq k V₀ hdim).reindex (Fintype.equivFin n).symm
  let B : Module.Basis n K (n → K) := (Algebra.TensorProduct.basis K b₀).map E
  -- the representation `ρ` on `k^n`
  let act : G →* Module.End k V₀ :=
    { toFun := fun s => DistribSMul.toLinearMap k V₀ (MonoidAlgebra.single s (1 : k))
      map_one' := by
        ext v
        change MonoidAlgebra.single (1 : G) (1 : k) • v = v
        rw [← MonoidAlgebra.one_def, one_smul]
      map_mul' := fun s t => by
        ext v
        change MonoidAlgebra.single (s * t) (1 : k) • v =
          MonoidAlgebra.single s (1 : k) • MonoidAlgebra.single t (1 : k) • v
        rw [← mul_smul, MonoidAlgebra.single_mul_single, mul_one] }
  let ρ : G →* GL n k := ((LinearMap.toMatrixAlgEquiv b₀).toMonoidHom.comp act).toHomUnits
  let g : GL n K := ⟨(Pi.basisFun K n).toMatrix B, B.toMatrix (Pi.basisFun K n),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨ρ, g, fun s => ?_⟩
  -- `φ s` acts on the basis `B` through the matrix `ρ s`
  have hE : ∀ y : K ⊗[k] V₀, (φ s : Matrix n n K) *ᵥ E y =
      E (((1 : K) ⊗ₜ[k] MonoidAlgebra.single s (1 : k)) • y) := fun y => by
    change _ = ((e (((1 : K) ⊗ₜ[k] MonoidAlgebra.single s (1 : k)) • y) : Carrier k φ) : n → K)
    rw [map_smul, Submodule.coe_smul, TensorProduct.Algebra.smul_def, single_smul, one_smul,
      one_smul]
    rfl
  have hρ : ∀ j, MonoidAlgebra.single s (1 : k) • b₀ j =
      ∑ l, (ρ s : Matrix n n k) l j • b₀ l := fun j => by
    conv_lhs => rw [← b₀.sum_repr (MonoidAlgebra.single s (1 : k) • b₀ j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = (LinearMap.toMatrixAlgEquiv b₀ (act s)) l j • b₀ l
    rw [LinearMap.toMatrixAlgEquiv_apply]
    rfl
  have hB : ∀ j, B j = E ((1 : K) ⊗ₜ[k] b₀ j) := fun j => by
    rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  have key : ∀ j, (φ s : Matrix n n K) *ᵥ B j =
      ∑ l, algebraMap k K ((ρ s : Matrix n n k) l j) • B l := fun j => by
    rw [hB, hE, TensorProduct.BaseChange.tmul_smul_tmul, one_mul, hρ, TensorProduct.tmul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hB, TensorProduct.tmul_smul, ← algebraMap_smul K, map_smul]
  -- compare the matrices column by column
  rw [eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul]
  ext i j
  have h1 := congrFun (key j) i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change ∑ l, (φ s : Matrix n n K) i l * (Pi.basisFun K n).toMatrix B l j =
    ∑ l, (Pi.basisFun K n).toMatrix B i l * (map (algebraMap k K) (ρ s) : Matrix n n K) l j
  simp only [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.GeneralLinearGroup.map_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

end Matrix.GeneralLinearGroup
