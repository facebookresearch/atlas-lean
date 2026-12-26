/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Finite
public import MathlibExt.RingTheory.SimpleModule.GaloisDescentEmbedding
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Descent of Galois-stable semisimple modules over finite fields

Let `k` be a finite field, `K/k` a finite Galois extension and `A` a `k`-algebra. A semisimple
`K ⊗[k] A`-module of finite dimension over `K` on which every `1 ⊗ a` has a characteristic
polynomial with coefficients in `k` is the extension of scalars of an `A`-module of finite
dimension over `k` (`IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem`). This is
the descent behind Deligne–Serre's Lemme 6.13: over a finite field there is no Schur index.

The proof is by induction. A nonzero such module `P` contains `K ⊗[k] V₁` for a simple `A`-module
`V₁` (`IsSemisimpleModule.exists_injective_baseChange_of_charpoly_mem`), and a complement `P''` of
it in `P` again has characteristic polynomials over `k`, the quotients of those on `P` by those of
`V₁`.

* `TensorProduct.BaseChange.prodEquiv`: extension of scalars commutes with products;
* `TensorProduct.BaseChange.charpoly_one_tmul`: the characteristic polynomials on `K ⊗[k] V₁`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, the proof of Lemme 6.13, p. 523.
* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Corollary 2.2.12, p. 30, and Corollaries 2.5.13 and 2.5.14 (a), p. 40.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange
open TensorProduct.BaseChange Polynomial

universe u

namespace TensorProduct.BaseChange

variable {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]

-- Extension of scalars commutes with products.
noncomputable def prodEquiv (V₁ V₂ : Type*) [AddCommGroup V₁] [Module A V₁] [Module k V₁]
    [IsScalarTower k A V₁] [AddCommGroup V₂] [Module A V₂] [Module k V₂] [IsScalarTower k A V₂] :
    K ⊗[k] (V₁ × V₂) ≃ₗ[K ⊗[k] A] (K ⊗[k] V₁) × (K ⊗[k] V₂) :=
  LinearEquiv.ofLinearMap
    ((baseChangeLinearMap k K A (LinearMap.fst A V₁ V₂)).prod
      (baseChangeLinearMap k K A (LinearMap.snd A V₁ V₂)))
    ((baseChangeLinearMap k K A (LinearMap.inl A V₁ V₂)).coprod
      (baseChangeLinearMap k K A (LinearMap.inr A V₁ V₂)))
    (by
      ext x <;> induction x using TensorProduct.inductionOn <;>
        simp_all [baseChangeLinearMap_tmul])
    (by
      ext x
      induction x using TensorProduct.inductionOn with
      | tmul c v => simp [baseChangeLinearMap_tmul, ← TensorProduct.tmul_add]
      | add x y hx hy => simp only [map_add, LinearMap.comp_apply] at *; rw [hx, hy])

-- The characteristic polynomial of `1 ⊗ a` on an extension of scalars.
theorem charpoly_one_tmul (V₁ : Type*) [AddCommGroup V₁] [Module A V₁] [Module k V₁]
    [IsScalarTower k A V₁] [FiniteDimensional k V₁] (a : A) :
    (DistribSMul.toLinearMap K (K ⊗[k] V₁) ((1 : K) ⊗ₜ[k] a)).charpoly =
      (DistribSMul.toLinearMap k V₁ a).charpoly.map (algebraMap k K) := by
  have : DistribSMul.toLinearMap K (K ⊗[k] V₁) ((1 : K) ⊗ₜ[k] a) =
      LinearMap.baseChange K (DistribSMul.toLinearMap k V₁ a) := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      rw [LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply, tmul_smul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [this, LinearMap.charpoly_baseChange]

end TensorProduct.BaseChange

attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left in
/-- **Descent of a Galois-stable semisimple module over a finite field.** Let `k` be a finite
field, `K/k` a finite Galois extension, `A` a `k`-algebra, `V` an `A`-module with a commuting
`K`-vector space structure of finite dimension over `K`, the two inducing the same `k`-action,
semisimple as a `K ⊗[k] A`-module, and `P` a `K ⊗[k] A`-submodule of `V` such that for every
`a ∈ A` the characteristic polynomial over `K` of `1 ⊗ a` on `P` has coefficients in `k`. Then
`P ≅ K ⊗[k] V₀` for an `A`-module `V₀` of finite dimension over `k`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, the proof of Lemme 6.13, p. 523, which attributes the descent to the triviality
of the Brauer group of a finite field; the proof here is an induction on the dimension, with the
Brauer–Nesbitt theorem. -/
theorem IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem {k K A : Type*}
    {V : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module K V] [Module A V]
    [IsScalarTower k K V] [IsScalarTower k A V] [SMulCommClass K A V] [FiniteDimensional K V]
    [IsSemisimpleModule (K ⊗[k] A) V] (P : Submodule (K ⊗[k] A) V)
    (h : ∀ a : A, (DistribSMul.toLinearMap K P ((1 : K) ⊗ₜ[k] a)).charpoly ∈
      Set.range (Polynomial.map (algebraMap k K))) :
    ∃ (V₀ : Type u) (_ : AddCommGroup V₀) (_ : Module A V₀) (_ : Module k V₀)
      (_ : IsScalarTower k A V₀) (_ : FiniteDimensional k V₀),
      Nonempty (K ⊗[k] V₀ ≃ₗ[K ⊗[k] A] P) := by
  classical
  have : IsArtinian (K ⊗[k] A) V := isArtinian_of_tower K inferInstance
  have hfin : ∀ Q : Submodule (K ⊗[k] A) V, Module.Finite K Q := fun Q =>
    Module.Finite.of_injective (Q.subtype.restrictScalars K) Subtype.val_injective
  induction P using WellFoundedLT.induction with
  | _ P ih =>
  by_cases hP : P = ⊥
  · subst hP
    refine ⟨(⊥ : Submodule A V), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ⟨?_⟩⟩
    have : Subsingleton (K ⊗[k] (⊥ : Submodule A V)) := ⟨fun x y => by
      have h0 : ∀ z : K ⊗[k] (⊥ : Submodule A V), z = 0 := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul c v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
        | add z z' hz hz' => rw [hz, hz', add_zero]
      rw [h0 x, h0 y]⟩
    exact LinearEquiv.ofSubsingleton _ _
  obtain ⟨V₁, _, hV₁P, φ, hφ⟩ :=
    IsSemisimpleModule.exists_injective_baseChange_of_charpoly_mem P hP h
  have : Module.Finite k V := Module.Finite.trans K V
  have : FiniteDimensional k V₁ :=
    Module.Finite.of_injective (V₁.subtype.restrictScalars k) Subtype.val_injective
  set Q := (LinearMap.range φ).map P.subtype
  have hQP : Q ≤ P := Submodule.map_subtype_le _ _
  obtain ⟨C, hC⟩ := exists_isCompl Q
  set P'' := P ⊓ C
  have hdisj : Disjoint Q P'' := hC.disjoint.mono_right inf_le_right
  have hsup : Q ⊔ P'' = P :=
    calc Q ⊔ P'' = Q ⊔ C ⊓ P := by rw [inf_comm]
      _ = (Q ⊔ C) ⊓ P := (sup_inf_assoc_of_le C hQP).symm
      _ = P := by rw [hC.sup_eq_top, top_inf_eq]
  have hQne : Q ≠ ⊥ := by
    have : Nontrivial V₁ := IsSimpleModule.nontrivial A V₁
    obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    have h1 : ((1 : K) ⊗ₜ[k] v : K ⊗[k] V₁) ≠ 0 := fun h0 => hv (Subtype.ext (by
      have := congrArg ((V₁.subtype.restrictScalars k).liftBaseChange K) h0
      rwa [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at this))
    intro hQ
    have hmem : ((φ ((1 : K) ⊗ₜ[k] v) : P) : V) ∈ Q :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self φ _)
    rw [hQ, Submodule.mem_bot] at hmem
    exact h1 (hφ (Subtype.ext (by rw [hmem, map_zero]; rfl)))
  have hlt : P'' < P := lt_of_le_of_ne inf_le_left fun heq =>
    hQne (disjoint_self.1 (hdisj.mono_right (heq ▸ hQP)))
  -- `P ≅ Q × P''` and `Q ≅ K ⊗[k] V₁`
  let eQ : K ⊗[k] V₁ ≃ₗ[K ⊗[k] A] Q := (LinearEquiv.ofInjective φ hφ).trans
    (Submodule.equivMapOfInjective P.subtype Subtype.val_injective _)
  let ψ : Q × P'' →ₗ[K ⊗[k] A] P :=
    (Q.subtype ∘ₗ LinearMap.fst _ _ _ + P''.subtype ∘ₗ LinearMap.snd _ _ _).codRestrict P
      fun x => P.add_mem (hQP x.1.2) (inf_le_left (b := C) x.2.2)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have h1 : (x.1 : V) - y.1 = (y.2 : V) - x.2 := by
        have := congrArg Subtype.val hxy
        simp only [ψ, LinearMap.codRestrict_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, Submodule.subtype_apply] at this
        rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
      have h0 : (x.1 : V) - y.1 = 0 := (Submodule.disjoint_def.1 hdisj) _
        (Q.sub_mem x.1.2 y.1.2) (h1 ▸ P''.sub_mem y.2.2 x.2.2)
      have h2 : (y.2 : V) - x.2 = 0 := h1 ▸ h0
      exact Prod.ext (Subtype.ext (sub_eq_zero.1 h0)) (Subtype.ext (sub_eq_zero.1 h2).symm)
    · obtain ⟨q, hq, p, hp, hqp⟩ := Submodule.mem_sup.1 (hsup.symm ▸ z.2 : (z : V) ∈ Q ⊔ P'')
      exact ⟨(⟨q, hq⟩, ⟨p, hp⟩), Subtype.ext hqp⟩
  let eP : (Q × P'') ≃ₗ[K ⊗[k] A] P := LinearEquiv.ofBijective ψ hψ
  -- the characteristic polynomials on `P''` have coefficients in `k`
  have hP'' : ∀ a : A, (DistribSMul.toLinearMap K P'' ((1 : K) ⊗ₜ[k] a)).charpoly ∈
      Set.range (Polynomial.map (algebraMap k K)) := fun a => by
    obtain ⟨f, hf⟩ := h a
    have hprod : (DistribSMul.toLinearMap K P ((1 : K) ⊗ₜ[k] a)).charpoly =
        (DistribSMul.toLinearMap K Q ((1 : K) ⊗ₜ[k] a)).charpoly *
          (DistribSMul.toLinearMap K P'' ((1 : K) ⊗ₜ[k] a)).charpoly := by
      rw [← Module.End.charpoly_eq_of_linearEquiv (K := K) eP, ← LinearMap.charpoly_prodMap]
      rfl
    have hQc : (DistribSMul.toLinearMap K Q ((1 : K) ⊗ₜ[k] a)).charpoly =
        (DistribSMul.toLinearMap k V₁ a).charpoly.map (algebraMap k K) := by
      rw [← Module.End.charpoly_eq_of_linearEquiv (K := K) eQ,
        charpoly_one_tmul (K := K) V₁ a]
    refine ⟨f /ₘ (DistribSMul.toLinearMap k V₁ a).charpoly, ?_⟩
    rw [Polynomial.map_divByMonic _ (LinearMap.charpoly_monic _), hf, hprod, hQc,
      Polynomial.mul_divByMonic_cancel_left _ ((LinearMap.charpoly_monic _).map _)]
  obtain ⟨V₂, _, _, _, _, _, ⟨e₂⟩⟩ := ih P'' hlt hP''
  exact ⟨V₁ × V₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(prodEquiv V₁ V₂).trans ((eQ.prodCongr e₂).trans eP)⟩⟩
