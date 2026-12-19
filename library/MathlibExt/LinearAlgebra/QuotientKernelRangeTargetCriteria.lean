/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquare

/-!
# Original target-image criteria for actual range maps

An actual square b ∘ f = g ∘ a restricts b to range f → range g.
Surjectivity of this map means exactly that the actual image b(range f)
is the whole original range g. Equivalently, every value g(x) is some
value b(f(y)), so the criterion keeps the original source representatives.

The target coefficient map b is not assumed invertible or surjective
on its ambient module.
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

/-- **The actual range map is surjective exactly when every original target value lifts.**
Let $R$ be a ring and $b\circ f=g\circ a$ an actual linear square.
The induced map $\operatorname{range}f\to_R\operatorname{range}g$ is
surjective if and only if every $g(x)$ is $b(f(y))$ for some original $y\in M$.
No ambient surjectivity of $b$ is assumed.

Source: derived here.
-/
theorem actualSquareRangeMap_surjective_iff_original_lift
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    Function.Surjective (actualSquareRangeMap f g a b h) ↔
      ∀ x : P, ∃ y : M, b (f y) = g x := by
  constructor
  · intro hs x
    obtain ⟨y, hy⟩ := hs (⟨g x, ⟨x, rfl⟩⟩ : g.range)
    obtain ⟨z, hz⟩ := y.property
    refine ⟨z, ?_⟩
    have he := congrArg (fun q : g.range => (q : Q)) hy
    change b (y : N) = g x at he
    rw [hz]
    exact he
  · intro hs x
    obtain ⟨y, hy⟩ := x.property
    obtain ⟨z, hz⟩ := hs y
    refine ⟨⟨f z, ⟨z, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change b (f z) = (x : Q)
    exact hz.trans hy

/-- **An injective ambient target coefficient map reflects equality of actual range elements.**
For the actual square above, if $b:N\to_R Q$ is injective then its original
restriction $\operatorname{range}f\to_R\operatorname{range}g$ is injective.
The square still uses arbitrary source map $a$ and original maps $f,g$.

Source: derived here.
-/
theorem actualSquareRangeMap_injective_of_target
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) (hb : Function.Injective b) :
    Function.Injective (actualSquareRangeMap f g a b h) := by
  intro x y hxy
  apply Subtype.ext
  apply hb
  exact congrArg (fun q : g.range => (q : Q)) hxy

/-- **A surjective actual source map earns surjectivity of the original range map.**
For $b\circ f=g\circ a$, if $a:M\to_R P$ is surjective then every original
value $g(x)$ has a source representative $f(y)$ with $a(y)=x$.
Thus the actual range map is surjective without requiring ambient surjectivity of $b$.

Source: derived here.
-/
theorem actualSquareRangeMap_surjective_of_source
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) (ha : Function.Surjective a) :
    Function.Surjective (actualSquareRangeMap f g a b h) := by
  apply (actualSquareRangeMap_surjective_iff_original_lift f g a b h).2
  intro x
  obtain ⟨y, hy⟩ := ha x
  refine ⟨y, ?_⟩
  have hs := LinearMap.congr_fun h y
  change b (f y) = g (a y) at hs
  rw [hy] at hs
  exact hs

end LinearMap
