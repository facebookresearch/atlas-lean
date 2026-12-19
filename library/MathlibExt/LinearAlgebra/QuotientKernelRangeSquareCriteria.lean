/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquare
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exact kernel and range criteria for actual square quotient maps

For an actual square b ∘ f = g ∘ a, the source quotient map is the native
map induced by a from M/ker f to P/ker g. Its kernel is the image of
a⁻¹(ker g) under the original quotient projection, and its range is the
image of range a under the target quotient projection.

In particular, its surjectivity is equivalent to ker g + range a = P.
These criteria refer to actual source and target submodules, without
surjectivity or invertibility assumptions on the coefficient maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LinearMap

universe u v w v' w'

variable {R : Type u} [Ring R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]
  {P : Type v'} [AddCommGroup P] [Module R P]
  {Q : Type w'} [AddCommGroup Q] [Module R Q]

/-- **The kernel of the actual square quotient map is an original submodule image.**
Let $R$ be a ring, $f:M\to_R N$, $g:P\to_R Q$, $a:M\to_R P$, $b:N\to_R Q$,
and $b\circ f=g\circ a$. The kernel of the map $M/\ker f\to_R P/\ker g$
is the image of $a^{-1}(\ker g)$ under the original projection $M\to M/\ker f$.

Source: derived here.
-/
theorem actualSquareQuotientMap_kernel
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    (actualSquareQuotientMap f g a b h).ker = (g.ker.comap a).map f.ker.mkQ := by
  exact Submodule.ker_mapQ f.ker g.ker a (actualSquare_ker_le_comap f g a b h)

/-- **The range of the actual square quotient map is the target projection of range a.**
For the same actual square, the map from $M/\ker f$ has range
$\operatorname{range}a$ projected into $P/\ker g$. Thus the original source map
alone controls which target quotient classes are reached.

Source: derived here.
-/
theorem actualSquareQuotientMap_range
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    (actualSquareQuotientMap f g a b h).range = a.range.map g.ker.mkQ := by
  exact Submodule.range_mapQ f.ker g.ker a (actualSquare_ker_le_comap f g a b h)

/-- **Surjectivity of the actual quotient map is an original kernel-plus-range criterion.**
For $b\circ f=g\circ a$, the induced map $M/\ker f\to_R P/\ker g$ is surjective
if and only if $\ker g+\operatorname{range}a=P$. Neither coefficient map is
assumed surjective; the criterion is derived from native quotient range and
the original target quotient projection.

Source: derived here.
-/
theorem actualSquareQuotientMap_surjective_iff
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    Function.Surjective (actualSquareQuotientMap f g a b h) ↔ g.ker ⊔ a.range = ⊤ := by
  rw [← LinearMap.range_eq_top, actualSquareQuotientMap_range]
  exact Submodule.map_mkQ_eq_top g.ker a.range

end LinearMap
