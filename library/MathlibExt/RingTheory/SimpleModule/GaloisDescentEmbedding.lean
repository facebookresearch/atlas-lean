/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.GaloisStable
public import MathlibExt.RingTheory.SimpleModule.BaseChangeConjugates
public import MathlibExt.RingTheory.SimpleModule.MultiplicityOneBaseChange
public import MathlibExt.RingTheory.SimpleModule.BaseChangeQuotient

import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Embedding an extension of scalars in a Galois-stable module

Let `k` be a finite field, `K/k` a finite Galois extension, `A` a `k`-algebra and `P ≠ 0` a
semisimple `K ⊗[k] A`-module of finite dimension over `K` whose elements `1 ⊗ a` have
characteristic polynomials with coefficients in `k`. Then `P` contains the extension of scalars
`K ⊗[k] V₁` of a simple `A`-module `V₁`. The module `P` is Galois-stable
(`IsSemisimpleModule.exists_galoisSemilinearEquiv_of_charpoly_mem`), so it contains a copy of each
conjugate of a simple submodule, and `K ⊗[k] V₁` is a multiplicity-free sum of such conjugates.
The statement takes `P` inside an ambient module `V`, so that `V₁` is an `A`-submodule of `V`.

* `IsSemisimpleModule.exists_injective_of_forall_isAtom`: a multiplicity-free semisimple module
  embeds in a module that contains a copy of each of its simple submodules;
* `IsSemisimpleModule.exists_injective_baseChange_of_charpoly_mem`: the embedding.

The module structure of `V` over `K ⊗[k] A` is Mathlib's `TensorProduct.Algebra.module`, a local
instance.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Corollary 2.2.12, p. 30, and Corollaries 2.5.13 and 2.5.14 (a), p. 40.
-/

@[expose] public section

set_option autoImplicit false

/-- **A multiplicity-free semisimple module embeds when its simple submodules do.** Let `U` be a
semisimple Artinian module over a ring `R` in which isomorphic simple submodules are equal, and
`N` an `R`-module containing a copy of each simple submodule of `U`. Then `U` embeds in `N`. -/
theorem IsSemisimpleModule.exists_injective_of_forall_isAtom {R U N : Type*} [Ring R]
    [AddCommGroup U] [Module R U] [IsSemisimpleModule R U] [IsArtinian R U] [AddCommGroup N]
    [Module R N]
    (hmf : ∀ X Z : Submodule R U, IsAtom X → IsAtom Z → Nonempty (X ≃ₗ[R] Z) → X = Z)
    (hsub : ∀ X : Submodule R U, IsAtom X → ∃ Y : Submodule R N, Nonempty (X ≃ₗ[R] Y)) :
    ∃ φ : U →ₗ[R] N, Function.Injective φ := by
  suffices h : ∀ P : Submodule R U, ∃ φ : U →ₗ[R] N, Disjoint P (LinearMap.ker φ) by
    obtain ⟨φ, hφ⟩ := h ⊤
    exact ⟨φ, LinearMap.ker_eq_bot.1 (disjoint_top.1 hφ.symm |>.trans rfl)⟩
  intro P
  induction P using WellFoundedLT.induction with
  | _ P ih =>
  rcases eq_bot_or_exists_atom_le P with rfl | ⟨X, hX, hXP⟩
  · exact ⟨0, disjoint_bot_left⟩
  obtain ⟨C, hC⟩ := exists_isCompl X
  set P' := P ⊓ C
  have hXP' : Disjoint X P' := hC.disjoint.mono_right inf_le_right
  have hP : P = X ⊔ P' :=
    calc P = (X ⊔ C) ⊓ P := by rw [hC.sup_eq_top, top_inf_eq]
      _ = X ⊔ C ⊓ P := sup_inf_assoc_of_le C hXP
      _ = X ⊔ P' := by rw [inf_comm]
  have hlt : P' < P := by
    refine lt_of_le_of_ne inf_le_left fun heq => hX.1 ?_
    exact disjoint_self.1 (hXP'.mono_right (heq ▸ hXP))
  obtain ⟨φ', hφ'⟩ := ih P' hlt
  obtain ⟨Y, ⟨e⟩⟩ := hsub X hX
  obtain ⟨Cx, hP'Cx, hCx⟩ := hXP'.symm.exists_isCompl
  let ρ := X.projectionOnto Cx hCx.symm
  refine ⟨φ' ∘ₗ (LinearMap.id - X.subtype ∘ₗ ρ) + Y.subtype ∘ₗ e.toLinearMap ∘ₗ ρ, ?_⟩
  rw [Submodule.disjoint_def]
  intro u hu hφu
  rw [hP] at hu
  obtain ⟨x, hx, p, hp, rfl⟩ := Submodule.mem_sup.1 hu
  have hρ : ρ (x + p) = ⟨x, hx⟩ := by
    rw [map_add, Submodule.projectionOnto_apply_left hCx.symm ⟨x, hx⟩,
      Submodule.projectionOnto_apply_right hCx.symm ⟨p, hP'Cx hp⟩, add_zero]
  have hφ : φ' p + (e ⟨x, hx⟩ : N) = 0 := by
    rw [LinearMap.mem_ker] at hφu
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hρ, Submodule.subtype_apply, add_sub_cancel_left,
      LinearEquiv.coe_coe] using hφu
  -- the copy `Y` of `X` meets the image of `P'` trivially
  have : IsSimpleModule R X := isSimpleModule_iff_isAtom.2 hX
  have hY : Disjoint Y (P'.map φ') := by
    have : IsSimpleModule R Y := IsSimpleModule.congr e.symm
    have hYa : IsAtom Y := isSimpleModule_iff_isAtom.1 this
    refine (hYa.le_iff.1 inf_le_left).elim (fun h => disjoint_iff.2 h) fun h => ?_
    exfalso
    have hYle : Y ≤ P'.map φ' := h ▸ inf_le_right
    set Z := Y.comap φ' ⊓ P'
    let f : Z →ₗ[R] Y := (φ' ∘ₗ Z.subtype).codRestrict Y fun z => z.2.1
    have hfb : Function.Bijective f := by
      refine ⟨fun z z' hzz => ?_, fun y => ?_⟩
      · have h0 : φ' ((z : U) - z') = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hzz
        exact Subtype.ext (sub_eq_zero.1 ((Submodule.disjoint_def.1 hφ') _
          (P'.sub_mem z.2.2 z'.2.2) h0))
      · obtain ⟨q, hq, hqy⟩ := hYle y.2
        refine ⟨⟨q, ?_, hq⟩, Subtype.ext hqy⟩
        change φ' q ∈ Y
        rw [hqy]
        exact y.2
    let eZ : Z ≃ₗ[R] X := (LinearEquiv.ofBijective f hfb).trans e.symm
    have : IsSimpleModule R Z := IsSimpleModule.congr eZ
    have hXZ := hmf X Z hX (isSimpleModule_iff_isAtom.1 this) ⟨eZ.symm⟩
    exact hX.1 (disjoint_self.1 (hXP'.mono_right (hXZ ▸ (inf_le_right : Z ≤ P'))))
  have hex : (e ⟨x, hx⟩ : N) = 0 := by
    have hmem : (e ⟨x, hx⟩ : N) ∈ P'.map φ' := by
      have : (e ⟨x, hx⟩ : N) = φ' (-p) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_right hφ
      rw [this]
      exact Submodule.mem_map_of_mem (P'.neg_mem hp)
    exact (Submodule.disjoint_def.1 hY) _ (e _).2 hmem
  have hx0 : x = 0 := by
    have : (⟨x, hx⟩ : X) = 0 := e.injective (by rw [map_zero]; exact Subtype.ext hex)
    exact congrArg Subtype.val this
  have hp0 : p = 0 := (Submodule.disjoint_def.1 hφ') p hp (by rw [hex, add_zero] at hφ; exact hφ)
  rw [hx0, hp0, add_zero]

open scoped TensorProduct TensorProduct.BaseChange
open TensorProduct.BaseChange

namespace TensorProduct.Algebra

variable {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module K V] [Module A V] [IsScalarTower k K V]
  [IsScalarTower k A V] [SMulCommClass K A V]

attribute [local instance] TensorProduct.Algebra.module

-- The `K`-structure of `V` is the restriction of its `K ⊗[k] A`-structure.
theorem isScalarTower_left : IsScalarTower K (K ⊗[k] A) V where
  smul_assoc c u x := by
    induction u using TensorProduct.inductionOn with
    | tmul c' a => rw [TensorProduct.smul_tmul', smul_def, smul_def, smul_eq_mul, mul_smul]
    | add u v hu hv => rw [smul_add, add_smul, add_smul, hu, hv, smul_add]

attribute [local instance] isScalarTower_left

end TensorProduct.Algebra

attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left in
/-- **A Galois-stable semisimple module over a finite field contains an extension of scalars.**
Let `k` be a finite field, `K/k` a finite Galois extension, `A` a `k`-algebra, `V` an `A`-module
with a commuting `K`-vector space structure of finite dimension over `K`, the two inducing the same
`k`-action, semisimple as a `K ⊗[k] A`-module, and `P ≠ 0` a `K ⊗[k] A`-submodule of `V` such that
for every `a ∈ A` the characteristic polynomial over `K` of `1 ⊗ a` on `P` has coefficients in `k`.
Then there are a simple `A`-submodule `V₁` of `V`, contained in `P`, and an injective
`K ⊗[k] A`-linear map `K ⊗[k] V₁ → P`. -/
theorem IsSemisimpleModule.exists_injective_baseChange_of_charpoly_mem {k K A V : Type*}
    [Field k] [Finite k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module k V] [Module K V] [Module A V] [IsScalarTower k K V]
    [IsScalarTower k A V] [SMulCommClass K A V] [FiniteDimensional K V]
    [IsSemisimpleModule (K ⊗[k] A) V] (P : Submodule (K ⊗[k] A) V) (hP : P ≠ ⊥)
    (h : ∀ a : A, (DistribSMul.toLinearMap K P ((1 : K) ⊗ₜ[k] a)).charpoly ∈
      Set.range (Polynomial.map (algebraMap k K))) :
    ∃ (V₁ : Submodule A V) (_ : IsSimpleModule A V₁) (_ : ∀ v ∈ V₁, v ∈ P)
      (φ : K ⊗[k] V₁ →ₗ[K ⊗[k] A] P), Function.Injective φ := by
  classical
  have : Module.Finite k V := Module.Finite.trans K V
  have : IsArtinian A V := isArtinian_of_tower k inferInstance
  -- `P` as an `A`-submodule
  let PA : Submodule A V :=
    { carrier := P
      add_mem' := P.add_mem
      zero_mem' := P.zero_mem
      smul_mem' := fun a x hx => by
        have := P.smul_mem ((1 : K) ⊗ₜ[k] a) hx
        rwa [TensorProduct.Algebra.smul_def, one_smul] at this }
  have hPA : PA ≠ ⊥ := fun h0 => hP (eq_bot_iff.2 fun x hx =>
    (Submodule.mem_bot A).1 (h0 ▸ (show x ∈ PA from hx)))
  obtain ⟨V₁, hV₁, hV₁P⟩ := (eq_bot_or_exists_atom_le PA).resolve_left hPA
  have : IsSimpleModule A V₁ := isSimpleModule_iff_isAtom.2 hV₁
  have : FiniteDimensional k V₁ :=
    Module.Finite.of_injective (V₁.subtype.restrictScalars k) Subtype.val_injective
  refine ⟨V₁, inferInstance, fun v hv => hV₁P hv, ?_⟩
  have : IsSemisimpleModule (K ⊗[k] A) (K ⊗[k] V₁) := IsSemisimpleModule.baseChange k K
  have : IsArtinian (K ⊗[k] A) (K ⊗[k] V₁) := isArtinian_of_tower K inferInstance
  have : IsArtinian (K ⊗[k] A) P := isArtinian_of_tower K inferInstance
  -- the map `c ⊗ v ↦ c • v`, Mathlib's `LinearMap.liftBaseChange`, into `P`
  let g : K ⊗[k] V₁ →ₗ[K] V := (V₁.subtype.restrictScalars k).liftBaseChange K
  have hg : ∀ (c : K) (v : V₁), g (c ⊗ₜ v) = c • (v : V) := fun c v => rfl
  have hgsmul : ∀ (u : K ⊗[k] A) (x : K ⊗[k] V₁), g (u • x) = u • g x := by
    intro u x
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => rw [add_smul, map_add, hu, hu', add_smul]
    | tmul c a =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
      | tmul c' v =>
        rw [TensorProduct.BaseChange.tmul_smul_tmul, hg, hg, TensorProduct.Algebra.smul_def,
          Submodule.coe_smul, ← smul_comm c' a, smul_smul]
  have hfP : ∀ x, g x ∈ P := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      rw [hg, ← smul_one_smul (K ⊗[k] A) c (v : V)]
      exact P.smul_mem _ (hV₁P v.2)
    | add x y hx hy => rw [map_add]; exact P.add_mem hx hy
  let f : K ⊗[k] V₁ →ₗ[K ⊗[k] A] P :=
    LinearMap.codRestrict P { toFun := g, map_add' := g.map_add, map_smul' := hgsmul } hfP
  -- a simple submodule `W` of the range of `f`, and a simple submodule `W₀` of `K ⊗[k] V₁`
  -- isomorphic to it
  have hf0 : LinearMap.range f ≠ ⊥ := by
    have : Nontrivial V₁ := IsSimpleModule.nontrivial A V₁
    obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
    intro hr
    have : f ((1 : K) ⊗ₜ v) ∈ LinearMap.range f := LinearMap.mem_range_self f _
    rw [hr, Submodule.mem_bot] at this
    have := congrArg Subtype.val this
    change g ((1 : K) ⊗ₜ v) = 0 at this
    rw [hg, one_smul] at this
    exact hv (Subtype.ext this)
  obtain ⟨W, hW, hWle⟩ := (eq_bot_or_exists_atom_le (LinearMap.range f)).resolve_left hf0
  have : IsSimpleModule (K ⊗[k] A) W := isSimpleModule_iff_isAtom.2 hW
  obtain ⟨D, hD⟩ := exists_isCompl (LinearMap.ker f)
  set W₀ := W.comap f ⊓ D
  let g : W₀ →ₗ[K ⊗[k] A] W := (f ∘ₗ W₀.subtype).codRestrict W fun z => z.2.1
  have hg : Function.Bijective g := by
    refine ⟨fun z z' hzz => ?_, fun w => ?_⟩
    · have h0 : (z : K ⊗[k] V₁) - z' ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Subtype.val hzz
      exact Subtype.ext (sub_eq_zero.1 ((Submodule.disjoint_def.1 hD.disjoint) _ h0
        (D.sub_mem z.2.2 z'.2.2)))
    · obtain ⟨u, hu⟩ := hWle w.2
      obtain ⟨n, hn, d, hd, rfl⟩ := Submodule.mem_sup.1 (hD.sup_eq_top ▸ Submodule.mem_top :
        u ∈ LinearMap.ker f ⊔ D)
      have hfd : f d = w := by rw [← hu, map_add, LinearMap.mem_ker.1 hn, zero_add]
      refine ⟨⟨d, ?_, hd⟩, Subtype.ext hfd⟩
      change f d ∈ W
      rw [hfd]
      exact w.2
  let eW₀ : W₀ ≃ₗ[K ⊗[k] A] W := LinearEquiv.ofBijective g hg
  have : IsSimpleModule (K ⊗[k] A) W₀ := IsSimpleModule.congr (M := W₀) (N := W) eW₀
  refine IsSemisimpleModule.exists_injective_of_forall_isAtom (fun X Z hX hZ ⟨e⟩ => ?_)
    (fun X hX => ?_)
  · -- isomorphic simple submodules of `K ⊗[k] V₁` are equal, by multiplicity one
    by_contra hne
    have hXZ : Disjoint X Z := by
      refine disjoint_iff.2 ((hX.le_iff.1 inf_le_left).resolve_right fun h => hne ?_)
      exact ((hZ.le_iff.1 (h ▸ inf_le_right)).resolve_left hX.1)
    have := IsSimpleModule.subsingleton_of_injective_prod_baseChange k K (A := A) (V := V₁)
      (W := X)
      (X.subtype ∘ₗ LinearMap.fst _ _ _ + Z.subtype ∘ₗ e.toLinearMap ∘ₗ LinearMap.snd _ _ _)
      (by
        rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at hxy
        have h1 : (x : K ⊗[k] V₁) - x' = (e y' : K ⊗[k] V₁) - e y := by
          rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
        have hx0 : (x : K ⊗[k] V₁) - x' = 0 :=
          (Submodule.disjoint_def.1 hXZ) _ (X.sub_mem x.2 x'.2) (h1 ▸ Z.sub_mem (e y').2 (e y).2)
        have hy : e y' = e y := Subtype.ext (sub_eq_zero.1 (h1 ▸ hx0))
        rw [Prod.mk.injEq]
        exact ⟨Subtype.ext (sub_eq_zero.1 hx0), (e.injective hy).symm⟩)
    have : IsSimpleModule (K ⊗[k] A) X := isSimpleModule_iff_isAtom.2 hX
    have : Nontrivial X := IsSimpleModule.nontrivial (K ⊗[k] A) X
    exact not_subsingleton X ‹_›
  · -- each simple submodule of `K ⊗[k] V₁` is a conjugate of `W₀`, so has a copy in `V`
    have : IsSimpleModule (K ⊗[k] A) X := isSimpleModule_iff_isAtom.2 hX
    obtain ⟨σ, ⟨ψ⟩⟩ := IsSimpleModule.exists_semilinearEquiv_of_baseChange W₀ X
    obtain ⟨T⟩ := IsSemisimpleModule.exists_galoisSemilinearEquiv_of_charpoly_mem h σ
    exact ⟨W.map T.toLinearMap, ⟨ψ.symm.trans (eW₀.trans (T.submoduleMap W))⟩⟩
