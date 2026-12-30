/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Tactic.Abel

/-!
# Factoring a surjection through the kernel of a splitting functional

Let `f : M → N` be a surjective linear map over a (not necessarily commutative) ring, from a module
`M` to a module `N` whose additive structure need only be a commutative monoid, `c ∈ ker f`, and
`φ : M → R` a functional with `φ c = 1`. Then `f` factors as `M → P → N` through a submodule `P ⊆ M`
(namely `ker φ`), with both maps surjective and the first map killing exactly the multiples of `c`.
The statement over a commutative ring with `N` an additive group is a special case.

## Main declarations

* `LinearMap.exists_factor_submodule_of_apply_eq_zero`
-/

@[expose] public section

namespace LinearMap

/-- A surjective linear map `f : M →ₗ[R] N` with `f c = 0` and a functional `φ` with `φ c = 1` factors through a
submodule `P` as `f = h ∘ g` with `g`, `h` surjective and `ker g = R ∙ c`.

The ring `R` need not be commutative and `N` need only be an additive commutative monoid; the
case of a commutative ring and an additive group `N` is a special case. -/
theorem exists_factor_submodule_of_apply_eq_zero
    {R M N : Type*}
    [Ring R]
    [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (c : M) (φ : M →ₗ[R] R)
    (hc : f c = 0) (hφ : φ c = 1)
    (hf : Function.Surjective f) :
    ∃ (P : Submodule R M) (g : M →ₗ[R] P) (h : P →ₗ[R] N),
      Function.Surjective g ∧
      Function.Surjective h ∧
      (∀ x : M, f x = h (g x)) ∧
      (∀ x : M, g x = 0 ↔ ∃ a : R, x = a • c) := by
  have hfc : ∀ x : M, f (x - φ x • c) = f x := fun x => by
    rw [sub_eq_add_neg, ← neg_smul, map_add, map_smul, hc, smul_zero, add_zero]
  let P : Submodule R M := LinearMap.ker φ
  let g : M →ₗ[R] P :=
    { toFun := fun x =>
        ⟨x - (φ x) • c, by
          change φ (x - (φ x) • c) = 0
          simp [hφ]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change
          (x + y) - φ (x + y) • c =
            (x - φ x • c) + (y - φ y • c)
        rw [φ.map_add, add_smul]
        abel
      map_smul' := by
        intro a x
        apply Subtype.ext
        change a • x - φ (a • x) • c = a • (x - φ x • c)
        simp [smul_sub, smul_smul] }
  let h : P →ₗ[R] N := f.comp P.subtype
  refine ⟨P, g, h, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨(z : M), ?_⟩
    apply Subtype.ext
    have hz : φ (z : M) = 0 := by
      exact z.property
    change (z : M) - φ (z : M) • c = (z : M)
    simp [hz]
  · intro y
    rcases hf y with ⟨x, rfl⟩
    refine ⟨g x, ?_⟩
    exact hfc x
  · intro x
    exact (hfc x).symm
  · intro x
    constructor
    · intro hx
      refine ⟨φ x, ?_⟩
      have hv := congrArg (fun z : P => (z : M)) hx
      change x - φ x • c = 0 at hv
      exact sub_eq_zero.mp hv
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      change a • c - φ (a • c) • c = 0
      simp [hφ]

end LinearMap
