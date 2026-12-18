/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomKernelCoimageSequence

/-!
# Actual commuting operator squares induce exact-sequence morphisms

An actual integer-linear Hom map that intertwines two original End-Hom
operators sends their kernels and ranges to the corresponding target
submodules. Native restrictions and quotient maps then give literal morphisms
of the kernel-range, kernel-coimage and range-cokernel exact sequences.

The two sets of Hom endpoints live in the same preadditive category and retain
its original Hom carrier universe. No expected sequence isomorphism, splitting,
or injectivity of the original Hom map is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X X' Y Y' : E}

/-- **An actual commuting Hom square restricts to the original operator kernels.**
For \(L\circ P_e=P_{e'}\circ L\), the native map sends \(f\in K_e\) to \(L(f)\in K_{e'}\).

**Context.** \(L:\operatorname{Hom}(X,Y)\to\operatorname{Hom}(X',Y')\)
is integer-linear, and the displayed equation is its actual operator square.

Source: derived here. -/
def squareKernelMap (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    (postOperator X e).ker →ₗ[ℤ] (postOperator X' e').ker :=
  (L.domRestrict (postOperator X e).ker).codRestrict (postOperator X' e').ker (by
    intro f
    change postOperator X' e' (L f) = 0
    have hs := LinearMap.congr_fun hL (f : X ⟶ Y)
    change L (postOperator X e f) = postOperator X' e' (L f) at hs
    rw [← hs, f.property, L.map_zero])

/-- **The same actual square sends original range witnesses to target range witnesses.**
The native map sends \(P_e(f)\) to \(P_{e'}(L(f))\).

**Context.** The source range remains the original range and the same
Hom witness is retained; no desired range comparison is an input.

Source: derived here. -/
def squareRangeMap (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    (postOperator X e).range →ₗ[ℤ] (postOperator X' e').range :=
  (L.domRestrict (postOperator X e).range).codRestrict (postOperator X' e').range (by
    rintro ⟨f, g, hg⟩
    refine ⟨L g, ?_⟩
    have hs := LinearMap.congr_fun hL g
    change L (postOperator X e g) = postOperator X' e' (L g) at hs
    rw [← hs, hg])

/-- **The actual operator square induces native coimage quotient transport.**
The quotient map is \([f]\mapsto[L(f)]\) modulo the original operator kernels.

**Context.** The actual kernel restriction proves native quotient
well-definedness; no expected coimage comparison is assumed.

Source: derived here. -/
def squareCoimageMap (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    Coimage X e →ₗ[ℤ] Coimage X' e' :=
  (postOperator X e).ker.mapQ (postOperator X' e').ker L (by
    intro f hf
    exact (squareKernelMap e e' L hL ⟨f, hf⟩).property)

/-- **The actual operator square induces native cokernel quotient transport.**
The quotient map is \([f]\mapsto[L(f)]\) modulo the original operator ranges.

**Context.** The actual range witness gives native quotient
well-definedness, without inventing a source lift of a target coefficient map.

Source: derived here. -/
def squareCokernelMap (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    Cokernel X e →ₗ[ℤ] Cokernel X' e' :=
  (postOperator X e).range.mapQ (postOperator X' e').range L (by
    intro f hf
    exact (squareRangeMap e e' L hL ⟨f, hf⟩).property)

/-- **The kernel-range exact sequences retain the original commuting Hom square.**
The three actual maps are the kernel restriction, \(L\), and the range restriction.

**Context.** Both native source and target sequences are the actual
short exact kernel-range sequences of their original operators.

Source: derived here. -/
def kernelRangeSquare (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    kernelRangeSequence X e ⟶ kernelRangeSequence X' e' where
  τ₁ := ModuleCat.ofHom (squareKernelMap e e' L hL)
  τ₂ := ModuleCat.ofHom L
  τ₃ := ModuleCat.ofHom (squareRangeMap e e' L hL)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact (LinearMap.congr_fun hL f).symm

/-- **The kernel-coimage exact sequences retain the same actual square.**
The maps are the actual kernel restriction, \(L\), and the native coimage quotient map.

**Context.** Both quotient projections retain their original operator
kernel; no model-changing or splitting comparison is used.

Source: derived here. -/
def kernelCoimageSquare (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    kernelCoimageSequence X e ⟶ kernelCoimageSequence X' e' where
  τ₁ := ModuleCat.ofHom (squareKernelMap e e' L hL)
  τ₂ := ModuleCat.ofHom L
  τ₃ := ModuleCat.ofHom (squareCoimageMap e e' L hL)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl

/-- **The range-cokernel exact sequences retain the actual quotient square.**
The maps are the original range restriction, \(L\), and the native cokernel quotient map.

**Context.** The two actual operator ranges and quotient objects are
preserved, without a fullness or expected lift assumption.

Source: derived here. -/
def rangeCokernelSquare (e : End Y) (e' : End Y') (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) :
    rangeCokernelSequence X e ⟶ rangeCokernelSequence X' e' where
  τ₁ := ModuleCat.ofHom (squareRangeMap e e' L hL)
  τ₂ := ModuleCat.ofHom L
  τ₃ := ModuleCat.ofHom (squareCokernelMap e e' L hL)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    rfl

end MathlibExt.EndHom
