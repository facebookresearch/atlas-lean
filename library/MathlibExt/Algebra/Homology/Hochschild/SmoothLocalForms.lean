/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.WeakRegularLocalForms
public import MathlibExt.RingTheory.RegularLocalRing.WeakRegularKernel
public import MathlibExt.RingTheory.RegularLocalRing.Smooth

/-!
# Derived self-intersection of a smooth local diagonal

Let `A` be a smooth commutative algebra over a field `k`, let `p` be a prime ideal of `A`, and
write `B = Aₚ`. Localizing `A ⊗[k] A` at the inverse image of `p` under multiplication gives a
ring `S`. The kernel of `S → B` has a finite weakly regular generating sequence, and the derived
self-tensor of `B` over `S` in degree `n` is `S`-linearly isomorphic to `B ⊗[B] Ωⁿ(B/k)`.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.WeakRegularLocalDiagonal

universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
variable (p : Ideal A) [p.IsPrime]

local notation "E" => A ⊗[k] A
local notation "μ" => (Algebra.TensorProduct.lmul' (S := A) k : E →ₐ[k] A)
local notation "Sₚ" => Localization.AtPrime (p.comap (AlgHom.toRingHom μ))
local notation "Bₚ" => Localization.AtPrime p

/-- At each prime of a smooth affine algebra the localized diagonal ideal has a finite
weakly regular sequence of generators. -/
theorem exists_weaklyRegular_localDiagonal : ∃ (r : ℕ) (c : Fin r → Sₚ),
    RingHom.ker (localDiagonalHom k A p) = Ideal.span (Set.range c) ∧
      RingTheory.Sequence.IsWeaklyRegular Sₚ (List.ofFn c) := by
  have regA : IsRegularRing A := IsRegularRing.of_smooth (R := k)
  have regE : IsRegularRing E := IsRegularRing.of_smooth (R := A)
  obtain ⟨rs, hker, hr⟩ := IsRegularLocalRing.exists_weaklyRegular_ofList_ker
    (localDiagonalHom k A p) (localDiagonalHom_surjective k A p)
  refine ⟨rs.length, rs.get, hker.trans ?_, by simpa only [List.ofFn_get] using hr⟩
  apply congrArg Ideal.span
  exact Set.ext fun _ ↦ List.mem_iff_get

attribute [local instance] localDiagonalAlgebra

/-- The localized diagonal derived tensor of the support ring with itself is isomorphic to the
relative forms of the support localization, as a module over the ambient local ring. -/
theorem nonempty_smoothLocalDerivedFormsIso (n : ℕ) : Nonempty
    (((KoszulComplex.coefficientTensorFunctor Sₚ (ModuleCat.of Sₚ Bₚ)).leftDerived n).obj
      (ModuleCat.of Sₚ Bₚ) ≅
        ModuleCat.of Sₚ (Bₚ ⊗[Bₚ] KaehlerDifferential.DeRham.Forms k Bₚ n)) := by
  obtain ⟨_, c, hker, hr⟩ := exists_weaklyRegular_localDiagonal k A p
  exact ⟨localWeakRegularDerivedFormsIso k A p Bₚ c hker hr n⟩

end ModuleCat.Algebra.Hochschild.WeakRegularLocalDiagonal
