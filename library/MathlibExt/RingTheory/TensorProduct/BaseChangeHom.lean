/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.TensorProduct.BaseChangeModule
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Extension of scalars of homomorphisms of modules over an algebra

For a finite field extension `K/k`, a `k`-algebra `A` and two `A`-modules `V`, `W`, the
`K ⊗[k] A`-linear maps `K ⊗[k] V → K ⊗[k] W` are the `K`-linear combinations of the base changes
of the `A`-linear maps `V → W`:

* `TensorProduct.BaseChange.baseChangeLinearMap f`: the base change `K ⊗[k] V → K ⊗[k] W` of an
  `A`-linear map `f : V → W`, as a `K ⊗[k] A`-linear map;
* `TensorProduct.BaseChange.homEquiv`: the `K`-linear isomorphism
  `K ⊗[k] (V →ₗ[A] W) ≃ (K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W)`, `c ⊗ f ↦ c • f_K`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Theorem 2.2.4, p. 28.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

namespace TensorProduct.BaseChange

variable (k K A : Type*) [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
variable {V W : Type*} [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
  [AddCommGroup W] [Module A W] [Module k W] [IsScalarTower k A W]

/-- The scalars of `K` commute with the action of `K ⊗[k] A` on `K ⊗[k] W`. -/
scoped instance instSMulCommClass : SMulCommClass (K ⊗[k] A) K (K ⊗[k] W) :=
  ⟨fun u c x => by
    rw [← algebraMap_smul (K ⊗[k] A) c x, ← algebraMap_smul (K ⊗[k] A) c (u • x), smul_smul,
      smul_smul, Algebra.commutes]⟩

/-- The scalars of `k` commute with the action of `K ⊗[k] A` on `K ⊗[k] W`. -/
scoped instance instSMulCommClass' : SMulCommClass (K ⊗[k] A) k (K ⊗[k] W) :=
  ⟨fun u r x => by
    rw [← algebraMap_smul K r x, ← algebraMap_smul K r (u • x), smul_comm u]⟩

/-- The base change `K ⊗[k] V → K ⊗[k] W` of an `A`-linear map `f : V → W`, as a
`K ⊗[k] A`-linear map. -/
noncomputable def baseChangeLinearMap (f : V →ₗ[A] W) : K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W where
  toFun := (f.restrictScalars k).baseChange K
  map_add' := map_add _
  map_smul' u x := by
    rw [RingHom.id_apply]
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => rw [add_smul, map_add, hu, hu', add_smul]
    | tmul c a =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
      | tmul c' v =>
        simp only [tmul_smul_tmul, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
          map_smul]

@[simp]
theorem baseChangeLinearMap_tmul (f : V →ₗ[A] W) (c : K) (v : V) :
    baseChangeLinearMap k K A f (c ⊗ₜ v) = c ⊗ₜ f v :=
  rfl

-- The base change of `A`-linear maps, as a `k`-linear map.
noncomputable def baseChangeLinearMapHom :
    (V →ₗ[A] W) →ₗ[k] (K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W) where
  toFun := baseChangeLinearMap k K A
  map_add' f g := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [TensorProduct.tmul_add]
    | add x y hx hy => rw [map_add, map_add, hx, hy, LinearMap.add_apply, LinearMap.add_apply]
  map_smul' r f := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      simp only [baseChangeLinearMap_tmul, LinearMap.smul_apply, RingHom.id_apply]
      rw [TensorProduct.tmul_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The `K`-linear map `K ⊗[k] (V →ₗ[A] W) → (K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W)`,
`c ⊗ f ↦ c • f_K`. -/
noncomputable def homLinearMap :
    K ⊗[k] (V →ₗ[A] W) →ₗ[K] (K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton K _ (baseChangeLinearMapHom k K A))

@[simp]
theorem homLinearMap_tmul (c : K) (f : V →ₗ[A] W) :
    homLinearMap k K A (c ⊗ₜ f) = c • baseChangeLinearMap k K A f := by
  rw [homLinearMap, TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

/- The coordinates in a basis of `K` over `k` commute with the action of `A`. -/
private theorem equivFinsuppOfBasisLeft_one_tmul_smul {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι k K) (a : A) (y : K ⊗[k] W) :
    TensorProduct.equivFinsuppOfBasisLeft b (((1 : K) ⊗ₜ[k] a) • y) =
      (TensorProduct.equivFinsuppOfBasisLeft b y).mapRange (a • ·) (smul_zero a) := by
  induction y using TensorProduct.inductionOn with
  | tmul c w =>
    rw [tmul_smul_tmul, one_mul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
    ext i
    simp only [Finsupp.mapRange_apply]
    exact (smul_comm a _ w).symm
  | add y y' hy hy' =>
    rw [smul_add, map_add, map_add, hy, hy', Finsupp.mapRange_add (smul_add a)]

variable [FiniteDimensional k K]

-- For a finite extension, `homLinearMap` is bijective: coordinates in a basis of `K` over `k`.
theorem homLinearMap_bijective :
    Function.Bijective (homLinearMap k K A (V := V) (W := W)) := by
  classical
  let b := Module.finBasis k K
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := W) b
  have hsymm : ∀ y : Fin (Module.finrank k K) →₀ W, E.symm y = ∑ i, b i ⊗ₜ[k] y i := fun y => by
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype]
    intro i
    exact TensorProduct.tmul_zero _ _
  -- the value at `1 ⊗ v` of the image of `∑ b i ⊗ φ i`
  have happly : ∀ (φ : Fin (Module.finrank k K) → (V →ₗ[A] W)) (v : V),
      homLinearMap k K A (∑ i, b i ⊗ₜ[k] φ i) (1 ⊗ₜ v) = ∑ i, b i ⊗ₜ[k] φ i v := fun φ v => by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homLinearMap_tmul, LinearMap.smul_apply, baseChangeLinearMap_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  -- a `K ⊗[k] A`-linear map is determined by its values at the `1 ⊗ v`
  have hext : ∀ g h : K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W,
      (∀ v : V, g (1 ⊗ₜ v) = h (1 ⊗ₜ v)) → g = h := fun g h H => by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hc : c ⊗ₜ[k] v = c • ((1 : K) ⊗ₜ[k] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, ← algebraMap_smul (K ⊗[k] A) c, map_smul, map_smul, H]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  -- every element of `K ⊗[k] (V →ₗ[A] W)` is a sum `∑ b i ⊗ φ i`
  have hrep : ∀ x : K ⊗[k] (V →ₗ[A] W), ∃ φ : Fin (Module.finrank k K) → (V →ₗ[A] W),
      x = ∑ i, b i ⊗ₜ[k] φ i := fun x => by
    refine ⟨fun i => TensorProduct.equivFinsuppOfBasisLeft b x i, ?_⟩
    conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply x]
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype]
    intro i
    exact TensorProduct.tmul_zero _ _
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨φ, rfl⟩ := hrep x
    have hφ : ∀ i, φ i = 0 := fun i => LinearMap.ext fun v => by
      have h := congrArg (fun g => E (g (1 ⊗ₜ v))) hx
      simp only [LinearMap.zero_apply, map_zero] at h
      rw [happly] at h
      have h' : E (∑ j, b j ⊗ₜ[k] φ j v) = Finsupp.equivFunOnFinite.symm (fun j => φ j v) := by
        have hs := hsymm (Finsupp.equivFunOnFinite.symm fun j => φ j v)
        simp only [Finsupp.coe_equivFunOnFinite_symm] at hs
        rw [← hs, LinearEquiv.apply_symm_apply]
      rw [h'] at h
      simpa using congrArg (fun y : Fin (Module.finrank k K) →₀ W => y i) h
    simp [hφ]
  · intro g
    -- the coordinates of `g (1 ⊗ v)` are `A`-linear in `v`
    let φ : Fin (Module.finrank k K) → (V →ₗ[A] W) := fun i =>
      { toFun := fun v => E (g (1 ⊗ₜ v)) i
        map_add' := fun v v' => by simp [TensorProduct.tmul_add]
        map_smul' := fun a v => by
          have : (1 : K) ⊗ₜ[k] (a • v) = ((1 : K) ⊗ₜ[k] a) • ((1 : K) ⊗ₜ[k] v) := by
            rw [tmul_smul_tmul, one_mul]
          simp only [RingHom.id_apply]
          rw [this, map_smul, equivFinsuppOfBasisLeft_one_tmul_smul]
          rfl }
    refine ⟨∑ i, b i ⊗ₜ[k] φ i, hext _ _ fun v => ?_⟩
    rw [happly]
    conv_rhs => rw [← E.symm_apply_apply (g (1 ⊗ₜ v)), hsymm]
    rfl

/-- **Extension of scalars of homomorphisms of modules.** Let `K/k` be a finite field extension,
`A` a `k`-algebra and `V`, `W` two `A`-modules. Then `c ⊗ f ↦ c • f_K` is an isomorphism of
`K`-vector spaces from `K ⊗[k] (V →ₗ[A] W)` onto the `K ⊗[k] A`-linear maps
`K ⊗[k] V → K ⊗[k] W`, where `f_K = baseChangeLinearMap k K A f` is the base change of `f`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.2.4, p. 28, which states it for a flat extension and a
finitely presented module; for a finite extension, a basis gives it for every module. -/
noncomputable def homEquiv :
    K ⊗[k] (V →ₗ[A] W) ≃ₗ[K] (K ⊗[k] V →ₗ[K ⊗[k] A] K ⊗[k] W) :=
  LinearEquiv.ofBijective (homLinearMap k K A) (homLinearMap_bijective k K A)

@[simp]
theorem homEquiv_tmul (c : K) (f : V →ₗ[A] W) :
    homEquiv k K A (c ⊗ₜ f) = c • baseChangeLinearMap k K A f :=
  homLinearMap_tmul k K A c f

end TensorProduct.BaseChange
