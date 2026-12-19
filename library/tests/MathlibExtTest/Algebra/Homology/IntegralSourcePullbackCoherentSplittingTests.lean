/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceNaturalSplittingCoefficientTransport
public import MathlibExtTest.Algebra.Homology.IntegralOperatorFamilyRowObstructionTests
public import MathlibExtTest.Algebra.Homology.SourceReindexNonflatCoefficientBoundaryTests
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Tactic.FinCases

/-!
# Actual coherent integral splittings under source pullback and nonflat coefficients

The original split row is ker(g)→ℤ²→ℤ with g(x,y)=y. Its actual
retraction reads (x,0) and its section inserts (0,z); original integral coordinate
identities earn a coherent splitting of the constant sequence functor over any
source C. Pullback along arbitrary F:D→C retains these original maps. This
split-map behavior coexists with the actual failure of ×2 injectivity after
coefficient extension ℤ→ZMod2, so source coherence does not assert blanket
target exactness or arbitrary-kernel preservation.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.IntegralSourcePullbackCoherentSplitting

open MathlibExtTest.IntegralOperatorFamilyRowObstruction

/-- **The actual integral retraction removes the final coordinate.**
For original M=ℤ², send x to (x₀,0)∈ker(g). Its actual second
coordinate is zero, and coordinatewise linearity makes this an original
module morphism r:M→ker(g), with no assumed splitting outcome.

Source: derived here.
-/
def r : S.X₂ →ₗ[ℤ] S.X₁ where
  toFun x := ⟨![x 0,0], rfl⟩
  map_add' x y := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  map_smul' n x := by apply Subtype.ext; funext i; fin_cases i <;> rfl

/-- **The actual integral section inserts the final coordinate.**
For z∈ℤ, set s(z)=(0,z)∈M. Its native linear map laws and actual
g(s(z))=z supply the section of the original row, with integral coefficient
order and the same original middle module retained.

Source: derived here.
-/
def s : S.X₃ →ₗ[ℤ] S.X₂ where
  toFun z := ![0,z]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' n x := by funext i; fin_cases i <;> rfl

/-- **The actual integral kernel inclusion has the original coordinate retraction.**
For x∈ker(g), original f then r gives (x₀,0). Its second coordinate
was already zero by x.property, hence the same actual kernel element is
recovered. Native subtype and coordinate extensionality prove the original split equation.

Source: derived here.
-/
theorem f_r : S.f ≫ ModuleCat.ofHom r = 𝟙 S.X₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · exact x.property.symm

/-- **The actual integral final projection has the original coordinate section.**
For z∈ℤ, s(z)=(0,z) and original g reads z. Thus the native original
map s followed by g is identity, without a quotient chart or an expected
section supplied as data.

Source: derived here.
-/
theorem s_g : ModuleCat.ofHom s ≫ S.g = 𝟙 S.X₃ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

/-- **The two actual coordinate summands recover the original middle identity.**
For x=(x₀,x₁), original r;f reads (x₀,0) and original g;s reads
(0,x₁). Their actual sum is x. This earns the native splitting compatibility
on ℤ², with no expected decomposition or categorical biproduct isomorphism premise.

Source: derived here.
-/
theorem r_f_add_g_s : ModuleCat.ofHom r ≫ S.f + S.g ≫ ModuleCat.ofHom s = 𝟙 S.X₂ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [r, s]

universe uC vC uD vD

variable (C : Type uC) [Category.{vC} C]

/-- **The actual split integral row gives a constant original sequence functor.**
For arbitrary C, L(X)=S=ker(g)→ℤ²→ℤ and source maps are native
identity row maps. The actual coordinate r,s above therefore supply coherent
original splitting maps over the whole source category, without finite or
nonempty indexing hypotheses.

Source: derived here.
-/
abbrev L : C ⥤ ShortComplex (ModuleCat.{0} ℤ) := (Functor.const C).obj S

/-- **The original coordinate retraction and section are source-coherent splitting data.**
For L, use the same original r,s at every X. Their native f_r,s_g and
middle identity proofs are earned above; identity source maps commute with
both actual maps. No ShortComplex.Splitting or boundary outcome is stored
as a field of the data.

Source: derived here.
-/
def σ : SequenceNaturalSplitting (L C) where
  r _ := ModuleCat.ofHom r
  s _ := ModuleCat.ofHom s
  f_r _ := f_r
  s_g _ := s_g
  id _ := r_f_add_g_s
  r_naturality := by intros; simp
  s_naturality := by intros; simp

/-- **Source pullback retains the actual integral coordinate splitting.**
For F:D→C and X∈D, pull back σ along the actual source functor.
Its native splitting at X uses the same coordinate retraction r and section s.
The resulting equality retains original integral modules and proves no target
coefficient exactness or arbitrary-kernel preservation statement.

Source: derived here.
-/
theorem pulled_split_retraction {D : Type uD} [Category.{vD} D] (F : D ⥤ C) (X : D) :
    (((σ C).reindex F).splitting X).r = ModuleCat.ofHom r := rfl

/-- **Actual coherent source splitting coexists with nonflat target coefficient failure.**
For X∈C, σ constructs a native splitting of the original row. Separately
χ:ℤ→ZMod2 sends the actual injective ×2 map to a noninjective map.
This juxtaposition retains the original split sequence and concrete nonflat
witness, rather than inferring blanket target exactness from source pullback.

Source: derived here.
-/
theorem original_split_and_nonflat_target (X : C) :
    Nonempty ((L C).obj X).Splitting ∧
      ¬ Function.Injective
        ((ModuleCat.extendScalars MathlibExtTest.SourceReindexNonflatCoefficientBoundary.χ).map
          (ModuleCat.ofHom MathlibExtTest.SourceReindexNonflatCoefficientBoundary.u)) :=
  ⟨⟨(σ C).splitting X⟩,
    MathlibExtTest.SourceReindexNonflatCoefficientBoundary.extend_u_not_injective⟩

end MathlibExtTest.IntegralSourcePullbackCoherentSplitting
