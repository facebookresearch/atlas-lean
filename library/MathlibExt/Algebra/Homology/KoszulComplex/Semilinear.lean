/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.KoszulComplex
public import MathlibExt.LinearAlgebra.ExteriorPowerSemilinear
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive

/-!
# Semilinear maps of exterior Koszul complexes

Let φ : R → S be a homomorphism of commutative rings, f : M → N a φ-semilinear map, and x : M
→ₗ[R] R, y : N →ₗ[S] S functionals with y(f(m)) = φ(x(m)). The semilinear exterior maps
commute with every Koszul boundary: F_n ∘ d_x = d_y ∘ F_(n+1).

When R and S are algebras over a common commutative ring k and φ is a k-algebra map, these
exterior maps are k-linear after restriction of scalars. They define a chain map between the
two scalar-restricted Koszul complexes and send every decomposable wedge to the wedge of its
f-images.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uR uS uM uN uk

namespace KoszulComplex

section Differential

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
  {M : Type uM} {N : Type uN} [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N]

/-- Let R and S be commutative rings, M an R-module, N an S-module, φ : R →+* S and f : M →ₛₗ[φ]
N. Let x : M →ₗ[R] R and y : N →ₗ[S] S satisfy y(f(m)) = φ(x(m)) for all m. For n : ℕ,
ExteriorAlgebra.powMapₛₗ n φ f ∘ differential R M x n = differential S N y n ∘
ExteriorAlgebra.powMapₛₗ (n + 1) φ f, as semilinear maps ⋀[R]^(n+1) M → ⋀[S]^n N. -/
theorem differential_semilinear
    (φ : R →+* S) (x : M →ₗ[R] R) (y : N →ₗ[S] S)
    (f : M →ₛₗ[φ] N) (hf : ∀ m, y (f m) = φ (x m)) (n : ℕ) :
    (ExteriorAlgebra.powMapₛₗ n φ f).comp (differential R M x n) =
      (differential S N y n).comp (ExteriorAlgebra.powMapₛₗ (n + 1) φ f) := by
  letI : Module R (⋀[S]^n N) := Module.compHom (⋀[S]^n N) φ
  let l := (ExteriorAlgebra.powMapₛₗ n φ f).comp (differential R M x n)
  let r := (differential S N y n).comp (ExteriorAlgebra.powMapₛₗ (n + 1) φ f)
  let L : (⋀[R]^(n + 1) M) →ₗ[R] (⋀[S]^n N) :=
    { toFun := fun z => l z
      map_add' := fun z z' => l.map_add z z'
      map_smul' := fun a z => l.map_smulₛₗ a z }
  let T : (⋀[R]^(n + 1) M) →ₗ[R] (⋀[S]^n N) :=
    { toFun := fun z => r z
      map_add' := fun z z' => r.map_add z z'
      map_smul' := fun a z => r.map_smulₛₗ a z }
  have hLT : L = T := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    change ExteriorAlgebra.powMapₛₗ n φ f
      (differential R M x n (exteriorPower.ιMulti R (n + 1) a)) =
        differential S N y n
          (ExteriorAlgebra.powMapₛₗ (n + 1) φ f
            (exteriorPower.ιMulti R (n + 1) a))
    rw [differential_apply_ιMulti, map_sum,
      ExteriorAlgebra.powMapₛₗ_ιMulti, differential_apply_ιMulti]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smulₛₗ, ExteriorAlgebra.powMapₛₗ_ιMulti,
      map_pow, map_neg, map_one, hf, Function.comp_def]
  apply DFunLike.ext
  intro z
  exact DFunLike.congr_fun hLT z

end Differential

section Ground

variable (k : Type uk) [CommRing k]
  {R S : Type uR} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]

/-- Let k be a commutative ring, R and S commutative k-algebras, M an R-module and N an S-module.
Let φ : R →ₐ[k] S and f : M →ₛₗ[φ.toRingHom] N. For every n : ℕ, `ExteriorAlgebra.powMapₛₗ n
φ.toRingHom f` gives a k-linear map from ⋀[R]^n M to ⋀[S]^n N, with both exterior powers
viewed by restriction of scalars along their k-algebra maps. -/
def semilinearGroundLevel (φ : R →ₐ[k] S) (f : M →ₛₗ[φ.toRingHom] N) (n : ℕ) :
    ((ModuleCat.restrictScalars (algebraMap k R)).obj (ModuleCat.of R (⋀[R]^n M))) ⟶
      ((ModuleCat.restrictScalars (algebraMap k S)).obj (ModuleCat.of S (⋀[S]^n N))) :=
  by
    let X := (ModuleCat.restrictScalars (algebraMap k R)).obj (ModuleCat.of R (⋀[R]^n M))
    let Y := (ModuleCat.restrictScalars (algebraMap k S)).obj (ModuleCat.of S (⋀[S]^n N))
    let l := ExteriorAlgebra.powMapₛₗ n φ.toRingHom f
    let L : X →ₗ[k] Y :=
      { toFun := fun z => l z
        map_add' := fun z z' => l.map_add z z'
        map_smul' := by
          intro c z
          have h := l.map_smulₛₗ (algebraMap k R c) z
          have hc : φ.toRingHom (algebraMap k R c) = algebraMap k S c := φ.commutes c
          exact h.trans (congrArg (fun a => a • l z) hc) }
    exact ModuleCat.ofHom (R := k) (X := X) (Y := Y) L

/-- Let k be a commutative ring, R and S commutative k-algebras, M an R-module and N an S-module.
Let φ : R →ₐ[k] S and f : M →ₛₗ[φ.toRingHom] N. Let x : M →ₗ[R] R and y : N →ₗ[S] S satisfy
y(f(m)) = φ(x(m)) for every m : M. The degree maps ExteriorAlgebra.powMapₛₗ n φ.toRingHom f
form a chain map from the Koszul complex on (R, M, x), restricted to k, to the Koszul complex
on (S, N, y), restricted to k. Both complexes retain their down-ℕ shape. -/
def semilinearMap (φ : R →ₐ[k] S)
    (x : M →ₗ[R] R) (y : N →ₗ[S] S) (f : M →ₛₗ[φ.toRingHom] N)
    (hf : ∀ m, y (f m) = φ (x m)) :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex (.down ℕ)).obj
        (complex R M x) ⟶
      ((ModuleCat.restrictScalars (algebraMap k S)).mapHomologicalComplex (.down ℕ)).obj
        (complex S N y) :=
  ChainComplex.ofHom (fun n => semilinearGroundLevel k φ f n) (by
    intro n
    change semilinearGroundLevel k φ f (n + 1) ≫
      (ModuleCat.restrictScalars (algebraMap k S)).map ((complex S N y).d (n + 1) n) =
        (ModuleCat.restrictScalars (algebraMap k R)).map ((complex R M x).d (n + 1) n) ≫
          semilinearGroundLevel k φ f n
    rw [complex_d_succ, complex_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change differential S N y n (ExteriorAlgebra.powMapₛₗ (n + 1) φ.toRingHom f z) =
      ExteriorAlgebra.powMapₛₗ n φ.toRingHom f (differential R M x n z)
    exact (DFunLike.congr_fun (differential_semilinear φ.toRingHom x y f hf n) z).symm)

/-- Let k be a commutative ring, R and S commutative k-algebras, M an R-module and N an S-module.
Let φ : R →ₐ[k] S and f : M →ₛₗ[φ.toRingHom] N. Let x : M →ₗ[R] R and y : N →ₗ[S] S satisfy
y(f(m)) = φ(x(m)) for every m : M. For every n : ℕ and z : ⋀[R]^n M, the value of
(semilinearMap k φ x y f hf).f n on z equals ExteriorAlgebra.powMapₛₗ n φ.toRingHom f z. -/
theorem semilinearMap_f_apply (φ : R →ₐ[k] S)
    (x : M →ₗ[R] R) (y : N →ₗ[S] S) (f : M →ₛₗ[φ.toRingHom] N)
    (hf : ∀ m, y (f m) = φ (x m)) (n : ℕ) (z : ⋀[R]^n M) :
    ((semilinearMap k φ x y f hf).f n).hom z =
      ExteriorAlgebra.powMapₛₗ n φ.toRingHom f z := rfl

/-- Let k be a commutative ring, R and S commutative k-algebras, M an R-module and N an S-module.
Let φ : R →ₐ[k] S and f : M →ₛₗ[φ.toRingHom] N. Let x : M →ₗ[R] R and y : N →ₗ[S] S satisfy
y(f(m)) = φ(x(m)) for every m : M. For n : ℕ and a : Fin n → M, the degree-n component of
semilinearMap sends exteriorPower.ιMulti R n a to exteriorPower.ιMulti S n (fun j => f(a_j)). -/
theorem semilinearMap_f_ιMulti (φ : R →ₐ[k] S)
    (x : M →ₗ[R] R) (y : N →ₗ[S] S) (f : M →ₛₗ[φ.toRingHom] N)
    (hf : ∀ m, y (f m) = φ (x m)) (n : ℕ) (a : Fin n → M) :
    ((semilinearMap k φ x y f hf).f n).hom (exteriorPower.ιMulti R n a) =
      exteriorPower.ιMulti S n (fun j => f (a j)) :=
  ExteriorAlgebra.powMapₛₗ_ιMulti n φ.toRingHom f a

end Ground

end KoszulComplex
