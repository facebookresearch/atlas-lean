/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import MathlibExt.LinearAlgebra.Charpoly.CompositionSeries

/-!
# Semisimplification with the same characteristic polynomials

* `MetaMathlibExt.Semisimplification.exists_semisimple_charpoly_eq`: a finite-dimensional
  representation of a group over a field has a semisimple representation of the same dimension with
  the same characteristic polynomials.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §6.12, p. 523.
-/

@[expose] public section

set_option autoImplicit false

open Module

namespace MetaMathlibExt.Semisimplification

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

universe u v w

-- A product of two semisimple modules is semisimple.
theorem isSemisimpleModule_prod {A : Type*} [Ring A] {N₁ N₂ : Type*} [AddCommGroup N₁]
    [AddCommGroup N₂] [Module A N₁] [Module A N₂] [IsSemisimpleModule A N₁]
    [IsSemisimpleModule A N₂] : IsSemisimpleModule A (N₁ × N₂) := by
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun b : Bool => if b then LinearMap.range (LinearMap.inl A N₁ N₂)
      else LinearMap.range (LinearMap.inr A N₁ N₂)) (fun b => ?_) ?_
  · cases b
    · exact IsSemisimpleModule.of_surjective (LinearMap.inr A N₁ N₂).rangeRestrict
        (LinearMap.surjective_rangeRestrict _)
    · exact IsSemisimpleModule.of_surjective (LinearMap.inl A N₁ N₂).rangeRestrict
        (LinearMap.surjective_rangeRestrict _)
  · rw [iSup_bool_eq]
    simpa using LinearMap.sup_range_inl_inr

-- The same for a module over a `k`-algebra `A`, finite-dimensional over `k`, by induction on the
-- dimension: a semisimple `A`-module with the same characteristic polynomials of the elements
-- of `A`.
theorem exists_semisimple_charpoly_eq_module (k : Type u) [Field k] (A : Type v) [Ring A]
    [Algebra k A] : ∀ (n : ℕ) (M : Type w) [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M], finrank k M = n →
    ∃ (N : Type w) (_ : AddCommGroup N) (_ : Module A N) (_ : Module k N)
      (_ : IsScalarTower k A N) (_ : FiniteDimensional k N),
      IsSemisimpleModule A N ∧ finrank k N = finrank k M ∧
        ∀ a : A, (DistribSMul.toLinearMap k N a).charpoly =
          (DistribSMul.toLinearMap k M a).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ hn
  by_cases hs : IsSemisimpleModule A M
  · exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hs, rfl,
      fun _ => rfl⟩
  -- a proper nonzero submodule
  have hnt : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hs { exists_isCompl := fun a =>
      ⟨⊤, by rw [Subsingleton.elim a ⊥]; exact isCompl_bot_top⟩ }
  have hns : ¬IsSimpleModule A M := fun h => hs inferInstance
  obtain ⟨U, hU0, hUt⟩ : ∃ U : Submodule A M, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra h
    push Not at h
    apply hns
    exact { eq_bot_or_eq_top := fun U => (em (U = ⊥)).imp id (h U) }
  set Uk := U.restrictScalars k with hUk
  have : FiniteDimensional k U := inferInstanceAs (FiniteDimensional k Uk)
  have : FiniteDimensional k (M ⧸ U) :=
    (Submodule.Quotient.restrictScalarsEquiv k U).finiteDimensional
  have hUU : finrank k U = finrank k Uk := rfl
  have hdim := Submodule.finrank_quotient_add_finrank Uk
  have hlt1 : finrank k U < n := by
    rw [← hn]
    have : finrank k Uk < finrank k M := Submodule.finrank_lt (by
      intro h
      apply hUt
      exact Submodule.restrictScalars_injective k _ _
        (h.trans (Submodule.restrictScalars_top k A M).symm))
    rw [hUU]
    exact this
  have hlt2 : finrank k (M ⧸ U) < n := by
    rw [← hn, ← (Submodule.Quotient.restrictScalarsEquiv k U).finrank_eq]
    change finrank k (M ⧸ Uk) < finrank k M
    have : 0 < finrank k Uk := Nat.pos_of_ne_zero (fun h => hU0
      (Submodule.restrictScalars_injective k _ _ ((Submodule.finrank_eq_zero.1 h).trans
        (Submodule.restrictScalars_bot k A M).symm)))
    omega
  obtain ⟨N₁, _, _, _, _, _, hs₁, hd₁, hc₁⟩ := ih _ hlt1 U rfl
  obtain ⟨N₂, _, _, _, _, _, hs₂, hd₂, hc₂⟩ := ih _ hlt2 (M ⧸ U) rfl
  refine ⟨N₁ × N₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isSemisimpleModule_prod, ?_, fun a => ?_⟩
  · rw [Module.finrank_prod, hd₁, hd₂, ← (Submodule.Quotient.restrictScalarsEquiv k U).finrank_eq,
      hUU]
    change finrank k Uk + finrank k (M ⧸ Uk) = finrank k M
    omega
  · have hprod : DistribSMul.toLinearMap k (N₁ × N₂) a =
        (DistribSMul.toLinearMap k N₁ a).prodMap (DistribSMul.toLinearMap k N₂ a) := by
      ext x <;> rfl
    rw [hprod, LinearMap.charpoly_prodMap, hc₁, hc₂]
    have hstab : Uk ≤ Uk.comap (DistribSMul.toLinearMap k M a) := fun x hx => U.smul_mem a hx
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ Uk
      (DistribSMul.toLinearMap k M a) hstab]
    congr 1

/-- **Semisimplification with the same characteristic polynomials.** Let `G` be a group, `k` a field
and `ρ` a representation of `G` on a finite-dimensional `k`-vector space `V`. Then there is a
semisimple representation `σ` of `G` (`Representation.IsSemisimpleRepresentation`) on a
finite-dimensional `k`-vector space `W` with `dim W = dim V` and
`det(X - σ(g)) = det(X - ρ(g))` (`LinearMap.charpoly`) for every `g ∈ G`.

The proof is the standard Jordan–Hölder argument, by induction on `dim V`: a `G`-stable subspace
`U` with `0 ≠ U ≠ V` gives the direct sum of semisimple representations for `U` and `V ⧸ U`, and the
characteristic polynomial of a map preserving `U` is the product of those on `U` and on `V ⧸ U`. The
statement gives only a semisimple `σ` of the same dimension with the same characteristic polynomial
at every `g`; in the classical construction `σ` is the semisimplification of `ρ`, the direct sum of
its composition factors, which is not proved here.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §6.12, p. 523 ("Soit φ la semi-simplifiée de $\tilde\rho_\lambda$"). -/
theorem exists_semisimple_charpoly_eq {k : Type u} [Field k] {G : Type v} [Group G] {V : Type w}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W)
      (σ : Representation k G W), σ.IsSemisimpleRepresentation ∧ finrank k W = finrank k V ∧
        ∀ g : G, (σ g).charpoly = (ρ g).charpoly := by
  have : FiniteDimensional k ρ.asModule := ρ.asModuleEquiv.symm.finiteDimensional
  obtain ⟨N, _, _, _, _, _, hs, hd, hc⟩ :=
    exists_semisimple_charpoly_eq_module k (MonoidAlgebra k G) _ ρ.asModule rfl
  let σ : Representation k G N :=
    { toFun := fun g => DistribSMul.toLinearMap k N (MonoidAlgebra.of k G g)
      map_one' := by
        ext x
        simp [DistribSMul.toLinearMap, ← MonoidAlgebra.one_def]
      map_mul' := fun g h => by
        ext x
        change MonoidAlgebra.single (g * h) (1 : k) • x =
          MonoidAlgebra.single g (1 : k) • MonoidAlgebra.single h (1 : k) • x
        rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul] }
  have hσ : ∀ r : MonoidAlgebra k G, σ.asAlgebraHom r = DistribSMul.toLinearMap k N r := by
    intro r
    have : σ.asAlgebraHom = Algebra.lsmul k k N := by
      refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
      rw [Representation.asAlgebraHom_single_one]
      rfl
    rw [this]
    rfl
  refine ⟨N, inferInstance, inferInstance, inferInstance, σ, ?_, ?_, fun g => ?_⟩
  · rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    let e : σ.asModule ≃ₗ[MonoidAlgebra k G] N :=
      { σ.asModuleEquiv with
        map_smul' := fun r x => by
          simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
            Representation.asModuleEquiv_map_smul, hσ, RingHom.id_apply]
          rfl }
    exact IsSemisimpleModule.congr e
  · rw [hd, ρ.asModuleEquiv.finrank_eq]
  · change (DistribSMul.toLinearMap k N (MonoidAlgebra.of k G g)).charpoly = _
    rw [hc, ← ρ.asModuleEquiv.charpoly_conj]
    congr 1
    ext x
    simp only [LinearEquiv.conj_apply_apply]
    rw [show (DistribSMul.toLinearMap k ρ.asModule (MonoidAlgebra.of k G g))
        (ρ.asModuleEquiv.symm x) = (MonoidAlgebra.of k G g) • (ρ.asModuleEquiv.symm x) from rfl,
      Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
      Representation.asAlgebraHom_of]

end MetaMathlibExt.Semisimplification
