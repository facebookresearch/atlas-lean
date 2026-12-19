/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Native first-isomorphism charts for actual linear-map squares

Let R be any ring and let f : M →ₗ[R] N and g : P →ₗ[R] Q be linear maps, with
independent carrier universes. An actual commuting square b ∘ f = g ∘ a sends
the kernel of f into the kernel of g and the range of f into the range of g.
The native first-isomorphism charts identify the two induced maps on quotients
by kernels and on ranges, evaluated on the original representatives.

Neither the source map a nor the target map b is assumed invertible, injective
or surjective. The square is an input equation between actual maps, rather than
a desired quotient isomorphism.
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

/-- **An actual linear-map square carries the original kernel into the target kernel.**
Let $R$ be a ring, $f:M\to_R N$, $g:P\to_R Q$, $a:M\to_R P$ and $b:N\to_R Q$.
Assume the actual equation $b\circ f=g\circ a$. Then
$\ker f\le a^{-1}(\ker g)$, without injectivity or surjectivity assumptions.

Source: derived here.
-/
theorem actualSquare_ker_le_comap
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) : f.ker ≤ g.ker.comap a := by
  intro x hx
  change g (a x) = 0
  have hs : b (f x) = g (a x) := LinearMap.congr_fun h x
  rw [show f x = 0 from hx, b.map_zero] at hs
  exact hs.symm

/-- **The quotient map of an actual square uses the original source map on representatives.**
With $R,f,g,a,b$ and $b\circ f=g\circ a$ as above, define the map
$M/\ker f\to_R P/\ker g$ by the native Submodule.mapQ construction.
It is earned from kernel preservation of this actual square.

Source: derived here.
-/
def actualSquareQuotientMap
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) : (M ⧸ f.ker) →ₗ[R] P ⧸ g.ker :=
  f.ker.mapQ g.ker a (actualSquare_ker_le_comap f g a b h)

/-- **The actual quotient map sends the class of x to the class of a(x).**
For the actual square $b\circ f=g\circ a$ over the ring $R$ and $x\in M$,
the quotient map has value $[x]\mapsto[a(x)]$ in $P/\ker g$.

Source: derived here.
-/
@[simp]
theorem actualSquareQuotientMap_mk
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) (x : M) :
    actualSquareQuotientMap f g a b h (f.ker.mkQ x) = g.ker.mkQ (a x) := rfl

/-- **An actual square induces its target map on the original ranges.**
For $b\circ f=g\circ a$, the restriction $\operatorname{range}f\to_R
\operatorname{range}g$ sends an original value $f(x)$ to $b(f(x))=g(a(x))$.
All four module carriers are kept in their independent universes.

Source: derived here.
-/
def actualSquareRangeMap
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) : f.range →ₗ[R] g.range :=
  b.restrict (fun y hy => by
    obtain ⟨x, hx⟩ := hy
    refine ⟨a x, ?_⟩
    have hs : b (f x) = g (a x) := LinearMap.congr_fun h x
    rw [hx] at hs
    exact hs.symm)

/-- **The range map is the actual target map on every range element.**
For the actual square $b\circ f=g\circ a$ and $y\in\operatorname{range}f$,
the underlying value of the induced range map is $b(y)$.

Source: derived here.
-/
@[simp]
theorem actualSquareRangeMap_coe
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) (y : f.range) :
    (actualSquareRangeMap f g a b h y : Q) = b y := rfl

/-- **Native first-isomorphism charts commute with the maps of an actual square.**
For $b\circ f=g\circ a$, the chart $M/\ker f\simeq_R\operatorname{range}f$,
followed by the actual range map, equals the quotient map followed by
$P/\ker g\simeq_R\operatorname{range}g$. Thus both routes retain the original
source and target maps without an assumed quotient comparison.

Source: derived here.
-/
theorem actualSquare_quotKerEquivRange_naturality
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (h : b.comp f = g.comp a) :
    (actualSquareRangeMap f g a b h).comp f.quotKerEquivRange.toLinearMap =
      g.quotKerEquivRange.toLinearMap.comp (actualSquareQuotientMap f g a b h) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  apply Subtype.ext
  change b (f y) = g (a y)
  exact LinearMap.congr_fun h y


/-- **The actual identity square induces the identity quotient map.**
For an arbitrary ring $R$ and linear map $f:M\to_R N$, use the actual identity
maps on $M$ and $N$. The induced endomorphism of $M/\ker f$ is its identity.

Source: derived here.
-/
@[simp]
theorem actualSquareQuotientMap_id (f : M →ₗ[R] N) :
    actualSquareQuotientMap f f LinearMap.id LinearMap.id
      (by simp only [LinearMap.id_comp, LinearMap.comp_id]) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  rfl

/-- **The actual identity square induces the identity range map.**
For $f:M\to_R N$, the actual identity square acts as the identity on
$\operatorname{range}f$, with no condition on the original map.

Source: derived here.
-/
@[simp]
theorem actualSquareRangeMap_id (f : M →ₗ[R] N) :
    actualSquareRangeMap f f LinearMap.id LinearMap.id
      (by simp only [LinearMap.id_comp, LinearMap.comp_id]) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

section Composition

universe v'' w''

variable {M' : Type v''} [AddCommGroup M'] [Module R M']
  {N' : Type w''} [AddCommGroup N'] [Module R N']

/-- **Composition of actual squares has the original composed source and target maps.**
For $f:M\to_R N$, $g:P\to_R Q$ and $q:M'\to_R N'$, suppose
$b\circ f=g\circ a$ and $d\circ g=q\circ c$. Then
$(d\circ b)\circ f=q\circ(c\circ a)$, so the quotient and range constructions
apply to the actual composite square.

Source: derived here.
-/
theorem actualSquare_comp
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (q : M' →ₗ[R] N')
    (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (c : P →ₗ[R] M') (d : Q →ₗ[R] N')
    (h : b.comp f = g.comp a) (k : d.comp g = q.comp c) :
    (d.comp b).comp f = q.comp (c.comp a) := by
  apply LinearMap.ext
  intro x
  change d (b (f x)) = q (c (a x))
  rw [LinearMap.congr_fun h x, LinearMap.congr_fun k (a x)]

/-- **The actual quotient maps compose through their original source maps.**
For the two actual squares $b\circ f=g\circ a$ and $d\circ g=q\circ c$,
the composite quotient map sends $[x]$ to $[c(a(x))]$ and equals the map of
the actual composite square. All six module universes remain independent.

Source: derived here.
-/
theorem actualSquareQuotientMap_comp
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (q : M' →ₗ[R] N')
    (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (c : P →ₗ[R] M') (d : Q →ₗ[R] N')
    (h : b.comp f = g.comp a) (k : d.comp g = q.comp c) :
    (actualSquareQuotientMap g q c d k).comp (actualSquareQuotientMap f g a b h) =
      actualSquareQuotientMap f q (c.comp a) (d.comp b)
        (actualSquare_comp f g q a b c d h k) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  rfl

/-- **The actual range maps compose through their original target maps.**
For the same two actual squares, the composite range map sends $y$ to
$d(b(y))$ and equals the map of the actual composite square. This formula
does not require either target map to preserve injectivity or surjectivity.

Source: derived here.
-/
theorem actualSquareRangeMap_comp
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (q : M' →ₗ[R] N')
    (a : M →ₗ[R] P) (b : N →ₗ[R] Q)
    (c : P →ₗ[R] M') (d : Q →ₗ[R] N')
    (h : b.comp f = g.comp a) (k : d.comp g = q.comp c) :
    (actualSquareRangeMap g q c d k).comp (actualSquareRangeMap f g a b h) =
      actualSquareRangeMap f q (c.comp a) (d.comp b)
        (actualSquare_comp f g q a b c d h k) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

end Composition

end LinearMap
