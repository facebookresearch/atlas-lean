/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.CategoryTheory.LefschetzDecomposition
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Primitive decomposition of cohomology under hard Lefschetz: wanted result

A target statement for an object `X` of the bounded derived category of an abelian category `A`
and a morphism `u : X ⟶ X⟦2⟧` satisfying hard Lefschetz centered in degree `n`: for every `i ≥ 0`,
the cohomology object `Hⁿ⁻ⁱ(X)`, and through `uⁱ` also `Hⁿ⁺ⁱ(X)`, is the direct sum of the
primitive parts `₀Hⁿ⁻ⁱ⁻²ᵏ(X)` mapped by the powers of `u`.

## Conventions

* `Dᵇ(A)` is Mathlib's `DerivedCategory.Bounded A`, and `t` is `DerivedCategory.TStructure.t`.
* `Hʲ(X)` is main's `(cohomologyFunctor t j).obj X.obj`, in the heart of `t`, standing for `A`.
* The map `Hʲ(X) ⟶ Hʲ'(X)` induced by `uᵏ` (`2k + j = j'`) is `lefschetzCohomologyMap t u j j' k`.
* Hard Lefschetz centered in degree `n` is `hu`: the maps `Hⁿ⁻ⁱ(X) ⟶ Hⁿ⁺ⁱ(X)` are isomorphisms.
* The primitive part `₀Hⁿ⁻ⁱ(X)` is `P i` with `ι i`, a kernel of `uⁱ⁺¹` in the heart.
* `⨁_{k ≥ 0}` is a biproduct over `k : Fin N`, for any `N` with `Hⁿ⁻ⁱ⁻²ᵏ(X) = 0` when `k ≥ N`.

## Implementation notes

`lefschetzCohomologyMap` is built from main's `lefschetzPower` as main's `lefschetzMorphism` is.

## References

* As stated on the repository page [Primitive decomposition of cohomology under hard
  Lefschetz](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/CategoryTheory/triangulated-categories/lefschetz-decomposition/lefschetz-primitive-decomposition.md),
  which credits Deligne (1.6), p. 108 (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.LefschetzPrimitiveDecompositionWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Triangulated
open _root_.MathlibExt.CategoryTheory.LefschetzDecomposition

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (j : ℤ), (shiftFunctor C j).Additive] [Pretriangulated C]
  [IsTriangulated C]

-- The map `Hʲ(K) ⟶ Hʲ'(K)` induced by the `k`th power of `u` when `2k + j = j'`: shift `uᵏ`
-- by `j`, identify `K⟦2k⟧⟦j⟧` with `K⟦j'⟧`, and take the degree-zero slice, as main's
-- `lefschetzMorphism` does for `j = -k` and `j' = k`.
@[nolint docBlame]
noncomputable def lefschetzCohomologyMap (t : TStructure C) {K : C} (u : K ⟶ K⟦(2 : ℤ)⟧)
    (j j' : ℤ) (k : ℕ) (h : 2 * (k : ℤ) + j = j') :
    (cohomologyFunctor t j).obj K ⟶ (cohomologyFunctor t j').obj K :=
  (t.truncGELE 0 0).map ((lefschetzPower u k)⟦j⟧' ≫
    (shiftFunctorAdd' C (2 * (k : ℤ)) j j' h).inv.app K)

/-- **Primitive decomposition of cohomology under hard Lefschetz.** Let $\mathcal A$ be an
abelian category, let $D^b(\mathcal A)$ be its bounded derived category, the full subcategory of
the derived category formed by the bounded complexes, and let $X$ be an object of
$D^b(\mathcal A)$ with cohomology objects $H^j(X)$. Let $n$ be an integer and
$u : X \to X[2]$ a morphism whose iterates induce isomorphisms
$u^i : H^{n-i}(X) \to H^{n+i}(X)$ for every integer $i \ge 0$. For $i \ge 0$, the primitive part
${}_0H^{n-i}(X)$ of $H^{n-i}(X)$ is the kernel of $u^{i+1} : H^{n-i}(X) \to H^{n+i+2}(X)$.
Then for every $i \ge 0$ the two morphisms

$$\bigoplus_{k \ge 0} u^k : \bigoplus_{k \ge 0} {}_0H^{n-i-2k}(X) \to H^{n-i}(X),$$

$$\bigoplus_{k \ge 0} u^{k+i} : \bigoplus_{k \ge 0} {}_0H^{n-i-2k}(X) \to H^{n+i}(X)$$

are isomorphisms.

The target statement takes $D^b(\mathcal A)$ to be the full subcategory of the derived category
on the objects that are bounded for its standard t-structure, that is, with only finitely many
nonzero cohomology objects, and takes the cohomology objects $H^j(X)$ in the heart of that
t-structure, which stands for $\mathcal A$. Each primitive part is given as an object of the heart
with a morphism to $H^{n-i}(X)$ that is a kernel of $u^{i+1}$ in the heart, and each direct sum
runs over $0 \le k < N$ for any $N$ beyond which $H^{n-i-2k}(X)$ vanishes.

Source: as stated on the repository page [Primitive decomposition of cohomology under hard
Lefschetz](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/CategoryTheory/triangulated-categories/lefschetz-decomposition/lefschetz-primitive-decomposition.md),
which credits Deligne (1.6), p. 108 (not read; unverified). -/
theorem_wanted lefschetz_primitive_decomposition {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (X : DerivedCategory.Bounded A) (n : ℤ)
    (u : X.obj ⟶ X.obj⟦(2 : ℤ)⟧)
    (hu : ∀ i : ℕ, IsIso
      (lefschetzCohomologyMap DerivedCategory.TStructure.t u (n - i) (n + i) i (by omega)))
    (P : ℕ → DerivedCategory A) (hP : ∀ i, DerivedCategory.TStructure.t.heart (P i))
    (ι : ∀ i : ℕ, P i ⟶ (cohomologyFunctor DerivedCategory.TStructure.t (n - i)).obj X.obj)
    (hι : ∀ i : ℕ, ι i ≫ lefschetzCohomologyMap DerivedCategory.TStructure.t u (n - i)
      (n + i + 2) (i + 1) (by omega) = 0)
    (hker : ∀ (i : ℕ) (Z : DerivedCategory A), DerivedCategory.TStructure.t.heart Z →
      ∀ g : Z ⟶ (cohomologyFunctor DerivedCategory.TStructure.t (n - i)).obj X.obj,
        g ≫ lefschetzCohomologyMap DerivedCategory.TStructure.t u (n - i) (n + i + 2) (i + 1)
          (by omega) = 0 → ∃! h : Z ⟶ P i, h ≫ ι i = g)
    (i N : ℕ)
    (hN : ∀ k : ℕ, N ≤ k → IsZero
      ((cohomologyFunctor DerivedCategory.TStructure.t (n - (i + 2 * k : ℕ))).obj X.obj)) :
    IsIso (biproduct.desc fun k : Fin N => ι (i + 2 * (k : ℕ)) ≫
        lefschetzCohomologyMap DerivedCategory.TStructure.t u (n - (i + 2 * (k : ℕ) : ℕ))
          (n - i) (k : ℕ) (by omega)) ∧
      IsIso (biproduct.desc fun k : Fin N => ι (i + 2 * (k : ℕ)) ≫
        lefschetzCohomologyMap DerivedCategory.TStructure.t u (n - (i + 2 * (k : ℕ) : ℕ))
          (n + i) ((k : ℕ) + i) (by omega))

/-- At `j = -i`, `j' = i` and `k = i`, the helper map is main's `lefschetzMorphism`, so that hard
Lefschetz centered in degree `0` is main's `HasHardLefschetz`. -/
example (t : TStructure C) {K : C} (u : K ⟶ K⟦(2 : ℤ)⟧) (i : ℕ) :
    lefschetzCohomologyMap t u (-(i : ℤ)) i i (by omega) = lefschetzMorphism t u i :=
  rfl

end MathlibExt.CategoryTheory.LefschetzPrimitiveDecompositionWanted
