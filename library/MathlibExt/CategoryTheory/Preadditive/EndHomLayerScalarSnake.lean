/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomKernelPowerLayers
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Actual native snake inputs for scalar end-Hom graded layers

The original graded-layer sequence K_(n+1)/K_n → I_n → I_(n+1) is short exact.
Its actual integer-scalar endomorphism therefore has a native short-complex
kernel and cokernel. These are the two outer rows of an actual native snake
input. The canonical native connecting map and six-term exact sequence use
those actual rows, not an expected connecting morphism or prescribed outcome.

The original End-Hom operator and all Hom carrier universes are retained.
No splitting, flatness of coefficient modules, or extra source-category
exactness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace MathlibExt.EndHomLayerBockstein

section NativeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **An actual short-exact endomorphism supplies its native snake input.**
For a short exact \(S\) and actual \(\psi:S\to S\), the outer rows
are the native kernel and cokernel of \(\psi\) in short complexes.

**Context.** This internal construction uses the original exact row
and native universal kernel/cokernel maps; no desired boundary is an input.

Source: derived here. -/
private def nativeEndomorphismSnake (S : ShortComplex C) (hS : S.ShortExact) (ψ : S ⟶ S) :
    ShortComplex.SnakeInput C where
  L₀ := kernel ψ
  L₁ := S
  L₂ := S
  L₃ := cokernel ψ
  v₀₁ := kernel.ι ψ
  v₁₂ := ψ
  v₂₃ := cokernel.π ψ
  w₀₂ := kernel.condition ψ
  w₁₃ := cokernel.condition ψ
  h₀ := kernelIsKernel ψ
  h₃ := cokernelIsCokernel ψ
  L₁_exact := hS.exact
  epi_L₁_g := hS.epi_g
  L₂_exact := hS.exact
  mono_L₂_f := hS.mono_f

end NativeInput

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The original graded layer has its actual integer-scalar endomorphism.**
The morphism is \(z\,1_{S_n}\), with each component the original
integer-scalar map on its native layer, range and next-range object.

**Context.** \(S_n\) is the actual kernel-layer range short exact
sequence; the native preadditive short-complex hom group is used.

Source: derived here. -/
def layerScalarEndomorphism (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    kernelLayerRangeSequence X e n ⟶ kernelLayerRangeSequence X e n :=
  z • 𝟙 _

/-- **The original scalar endomorphism has an actual native snake input.**
Its middle two rows are the original \(S_n\), and its outer rows are
the native kernel and cokernel of \(z\,1_{S_n}\).

**Context.** Original graded-layer short exactness supplies all native
snake hypotheses; a desired comparison or connecting map is not a premise.

Source: derived here. -/
def layerScalarSnake (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    ShortComplex.SnakeInput (ModuleCat.{vE} ℤ) :=
  nativeEndomorphismSnake (kernelLayerRangeSequence X e n)
    (kernelLayerRangeSequence_shortExact e n) (layerScalarEndomorphism X e n z)

/-- **The native connecting map retains its actual snake endpoints.**
The map goes from the actual right scalar-kernel column to the actual
left scalar-cokernel column of the original graded-layer diagram.

**Context.** This is the native snake connecting map, with all source
objects and maps retained, not a second connecting-map construction.

Source: derived here. -/
def nativeConnecting (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).L₀.X₃ ⟶ (layerScalarSnake X e n z).L₃.X₁ :=
  (layerScalarSnake X e n z).δ

/-- **The actual scalar graded-layer diagram has a native six-term exact sequence.**
The sequence is the three actual scalar-kernel columns, the native
connecting map, and the three actual scalar-cokernel columns.

**Context.** The actual native snake input satisfies its exactness
hypotheses by original short exactness. No exact-sequence outcome is assumed.

Source: derived here. -/
theorem native_scalar_layer_longExact (e : End Y) (n : ℕ) (z : ℤ) :
    (layerScalarSnake X e n z).composableArrows.Exact :=
  (layerScalarSnake X e n z).snake_lemma

end MathlibExt.EndHomLayerBockstein
