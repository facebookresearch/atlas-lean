/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquareCriteria

/-!
# Reflection criteria for the actual quotient map of a linear square

For b ∘ f = g ∘ a, the quotient map M/ker f → P/ker g is injective
exactly when a⁻¹(ker g)=ker f. Together with the native range criterion,
it is bijective exactly when this reflection equation and
ker g + range a = P both hold.

These conditions are original submodule conditions on the actual maps.
They impose no expected quotient isomorphism or outcome square.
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

/-- **Injectivity of the actual quotient map is the original kernel-reflection equation.**
Let $R$ be a ring and $b\circ f=g\circ a$ an actual square with
$f:M\to_R N$, $g:P\to_R Q$, $a:M\to_R P$ and $b:N\to_R Q$.
The induced map $M/\ker f\to_R P/\ker g$ is injective if and only if
$a^{-1}(\ker g)=\ker f$. Carrier universes remain independent.

Source: derived here.
-/
theorem actualSquareQuotientMap_injective_iff
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    Function.Injective (actualSquareQuotientMap f g a b h) ↔ g.ker.comap a = f.ker := by
  rw [← LinearMap.ker_eq_bot, actualSquareQuotientMap_kernel]
  rw [← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]
  constructor
  · intro hk
    exact le_antisymm hk (actualSquare_ker_le_comap f g a b h)
  · intro hk
    exact hk.le

/-- **Bijectivity of the actual quotient map is a pair of original submodule criteria.**
For the same actual square over $R$, the quotient map is bijective if and only if
$a^{-1}(\ker g)=\ker f$ and $\ker g+\operatorname{range}a=P$.
This is earned from the original kernel and range maps, not assumed as an
expected quotient equivalence.

Source: derived here.
-/
theorem actualSquareQuotientMap_bijective_iff
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    Function.Bijective (actualSquareQuotientMap f g a b h) ↔
      g.ker.comap a = f.ker ∧ g.ker ⊔ a.range = ⊤ := by
  exact and_congr (actualSquareQuotientMap_injective_iff f g a b h)
    (actualSquareQuotientMap_surjective_iff f g a b h)

end LinearMap
