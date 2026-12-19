/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual compatible submodule rows of original short exact module sequences

Let S be genuinely short exact in ModuleCat R, with actual submodules K₁,K₂,K₃
preserved by its two maps. Their native restrictions form an actual submodule
short complex. The first inverse-image equality f⁻¹K₂=K₁ gives exactness at
the restricted middle object; g(K₂)=K₃ gives its last surjectivity. These are
structural original-submodule conditions, not a supplied short exact row or
expected quotient model. The original ring may be noncommutative.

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

/-- **The original compatible submodules have their actual native restricted row.**
For genuine S and submodules Kᵢ with f(K₁)⊆K₂,g(K₂)⊆K₃, restrict the
two original linear maps and package them in ModuleCat R. Their composite is
zero because S.f;S.g=0 on the same original representatives. No exactness of
this restricted row is assumed by its definition.

Source: derived here.
-/
def compatibleSubmoduleRow : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (ModuleCat.ofHom (S.f.hom.restrict hf))
    (ModuleCat.ofHom (S.g.hom.restrict hg)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact S.moduleCat_zero_apply x)

/-- **The first original restricted map is injective without extra submodule hypotheses.**
For genuine hS and any compatible Kᵢ, S.f is injective. Its restriction to
K₁→K₂ remains injective by equality of the original subtype values; no
expected kernel equality or splitting of S is required.

Source: derived here.
-/
theorem compatibleSubmoduleRow_injective_first :
    Function.Injective (compatibleSubmoduleRow (S := S) K₁ K₂ K₃ hf hg).f := by
  intro x y hxy
  apply Subtype.ext
  exact hS.moduleCat_injective_f (congrArg Subtype.val hxy)

/-- **The actual first preimage equality earns middle exactness of the restricted row.**
Assume S.f⁻¹(K₂)=K₁ in the original short exact row. For x₂∈K₂ with
S.g(x₂)=0, exactness of S gives x₁ with S.f(x₁)=x₂; the preimage equality
places that actual x₁ in K₁. Thus the restricted K₁→K₂→K₃ row is exact,
without a supplied submodule-row result or expected connecting map.

Source: derived here.
-/
theorem compatibleSubmoduleRow_exact (hpre : K₂.comap S.f.hom = K₁) :
    (compatibleSubmoduleRow (S := S) K₁ K₂ K₃ hf hg).Exact := by
  rw [moduleCat_exact_iff]
  intro x₂ hx₂
  have hz : S.g x₂ = 0 := congrArg Subtype.val hx₂
  obtain ⟨x₁, hx₁⟩ := (moduleCat_exact_iff S).mp hS.exact x₂ hz
  have hk : x₁ ∈ K₁ := by
    rw [← hpre]
    change S.f x₁ ∈ K₂
    rw [hx₁]
    exact x₂.property
  exact ⟨⟨x₁, hk⟩, Subtype.ext hx₁⟩

/-- **The actual second submodule image equality earns restricted last-map surjectivity.**
Assume K₂.map S.g=K₃. For each x₃∈K₃, the original image witness
supplies x₂∈K₂ with S.g(x₂)=x₃. Thus the actual restricted last map is
surjective; no ambient section, quotient model or expected row exactness is needed.

Source: derived here.
-/
theorem compatibleSubmoduleRow_surjective_last (himage : K₂.map S.g.hom = K₃) :
    Function.Surjective (compatibleSubmoduleRow (S := S) K₁ K₂ K₃ hf hg).g := by
  intro x₃
  have hx : (x₃ : S.X₃) ∈ K₂.map S.g.hom := by
    rw [himage]
    exact x₃.property
  rcases hx with ⟨x₂, hx₂, he⟩
  exact ⟨⟨x₂, hx₂⟩, Subtype.ext he⟩

/-- **Actual original preimage/image conditions earn a short exact restricted submodule row.**
For genuine S, compatible Kᵢ, S.f⁻¹K₂=K₁ and S.g(K₂)=K₃, the actual
restricted row is short exact. Native ModuleCat.shortComplex_shortExact combines
its earned middle exactness, original first injectivity and actual last image witness.
No supplied ShortExact conclusion or splitting premise appears among the inputs.

Source: derived here.
-/
theorem compatibleSubmoduleRow_shortExact
    (hpre : K₂.comap S.f.hom = K₁) (himage : K₂.map S.g.hom = K₃) :
    (compatibleSubmoduleRow (S := S) K₁ K₂ K₃ hf hg).ShortExact := by
  refine { exact := compatibleSubmoduleRow_exact hS K₁ K₂ K₃ hf hg hpre,
    mono_f := ?_, epi_g := ?_ }
  · exact (ModuleCat.mono_iff_injective _).mpr
      (compatibleSubmoduleRow_injective_first hS K₁ K₂ K₃ hf hg)
  · exact (ModuleCat.epi_iff_surjective _).mpr
      (compatibleSubmoduleRow_surjective_last hS K₁ K₂ K₃ hf hg himage)

end CategoryTheory.ShortComplex
