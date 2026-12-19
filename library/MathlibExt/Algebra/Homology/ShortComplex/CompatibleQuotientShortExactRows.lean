/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSubmoduleShortExactRows

/-!
# Native quotient rows of original short exact module sequences

For a genuinely short exact module row and compatible original K₁,K₂,K₃,
native mapQ gives the quotient row S₁/K₁→S₂/K₂→S₃/K₃. The last map is
surjective from original ambient surjectivity. First injectivity is earned
from f⁻¹K₂=K₁; middle exactness is earned by lifting g(x₂) through K₂
when g(K₂)=K₃. These actual original conditions supply the quotient SES,
without assuming it or replacing any quotient-map factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]
  {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (hf : K₁ ≤ K₂.comap S.f.hom) (hg : K₂ ≤ K₃.comap S.g.hom)

/-- **The compatible original submodules give their actual native quotient row.**
For genuine S and Kᵢ with f(K₁)⊆K₂,g(K₂)⊆K₃, native mapQ(f),mapQ(g)
form S₁/K₁→S₂/K₂→S₃/K₃. Their zero composite is checked on original
representatives using S.f;S.g=0; no quotient exactness is supplied as a premise.

Source: derived here.
-/
def compatibleQuotientRow : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (ModuleCat.ofHom (K₁.mapQ K₂ S.f.hom hf))
    (ModuleCat.ofHom (K₂.mapQ K₃ S.g.hom hg)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := K₁.mkQ_surjective q
      change Submodule.Quotient.mk (S.g (S.f x)) = 0
      rw [S.moduleCat_zero_apply, Submodule.Quotient.mk_zero])

/-- **The original ambient last-map surjectivity makes the quotient last map surjective.**
For genuine S and any compatible Kᵢ, lift each original representative of
S₃/K₃ through S.g and take its class in S₂/K₂. No K₂-image equality or
splitting is required for this particular quotient surjectivity result.

Source: derived here.
-/
theorem compatibleQuotientRow_surjective_last :
    Function.Surjective (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).g := by
  intro q
  obtain ⟨x₃, rfl⟩ := K₃.mkQ_surjective q
  obtain ⟨x₂, rfl⟩ := hS.moduleCat_surjective_g x₃
  exact ⟨Submodule.Quotient.mk x₂, rfl⟩

/-- **The actual original first preimage equality earns quotient first-map injectivity.**
Assume f⁻¹K₂=K₁. If original [x],[y] have equal quotient first images,
f(x-y)∈K₂ and hence x-y∈K₁. Native quotient equality then gives [x]=[y].
This is the exact original obstruction condition and assumes no quotient injectivity result.

Source: derived here.
-/
theorem compatibleQuotientRow_injective_first (hpre : K₂.comap S.f.hom = K₁) :
    Function.Injective (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).f := by
  intro q r hqr
  obtain ⟨x, rfl⟩ := K₁.mkQ_surjective q
  obtain ⟨y, rfl⟩ := K₁.mkQ_surjective r
  apply (Submodule.Quotient.eq (p := K₁)).mpr
  rw [← hpre]
  change S.f.hom (x - y) ∈ K₂
  rw [map_sub]
  apply (Submodule.Quotient.eq (p := K₂)).mp
  exact hqr

/-- **The actual K₂-image equality earns middle exactness of the original quotient row.**
For [x₂] with quotient g-image zero, the original g(x₂) belongs to K₃.
If g(K₂)=K₃, choose y₂∈K₂ with g(y₂)=g(x₂), so x₂-y₂ lies in ker g.
Original exactness gives x₁ with f(x₁)=x₂-y₂; its quotient first image is [x₂].
The lift is earned from actual original submodule witnesses, not an expected quotient SES.

Source: derived here.
-/
theorem compatibleQuotientRow_exact (himage : K₂.map S.g.hom = K₃) :
    (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).Exact := by
  rw [moduleCat_exact_iff]
  intro q₂ hq₂
  obtain ⟨x₂, rfl⟩ := K₂.mkQ_surjective q₂
  have hx₃ : S.g x₂ ∈ K₃ := Submodule.Quotient.eq_zero_iff_mem.mp hq₂
  have hx : S.g x₂ ∈ K₂.map S.g.hom := by rwa [himage]
  rcases hx with ⟨y₂, hy₂, hgy⟩
  have hz : S.g (x₂ - y₂) = 0 := by rw [map_sub, hgy, sub_self]
  obtain ⟨x₁, hx₁⟩ := (moduleCat_exact_iff S).mp hS.exact (x₂ - y₂) hz
  refine ⟨Submodule.Quotient.mk x₁, ?_⟩
  apply (Submodule.Quotient.eq (p := K₂)).mpr
  change S.f x₁ - x₂ ∈ K₂
  rw [hx₁]
  have he : (x₂ - y₂) - x₂ = -y₂ := by abel
  rw [he]
  exact K₂.neg_mem hy₂

/-- **Actual original preimage/image conditions earn the quotient short exact row.**
For genuine S, compatible Kᵢ,f⁻¹K₂=K₁ and g(K₂)=K₃, the native quotient
row is short exact. The proof combines earned quotient first injectivity,
middle exactness and original ambient last surjectivity, without a supplied
quotient model, inverse, splitting or expected exactness hypothesis.

Source: derived here.
-/
theorem compatibleQuotientRow_shortExact
    (hpre : K₂.comap S.f.hom = K₁) (himage : K₂.map S.g.hom = K₃) :
    (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).ShortExact := by
  refine { exact := compatibleQuotientRow_exact hS K₁ K₂ K₃ hf hg himage,
    mono_f := ?_, epi_g := ?_ }
  · exact (ModuleCat.mono_iff_injective _).mpr
      (compatibleQuotientRow_injective_first hS K₁ K₂ K₃ hf hg hpre)
  · exact (ModuleCat.epi_iff_surjective _).mpr
      (compatibleQuotientRow_surjective_last hS K₁ K₂ K₃ hf hg)

end CategoryTheory.ShortComplex
