/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquare

/-!
# Inverse maps for actual equivalent linear-map squares

Let f : M →ₗ[R] N and g : P →ₗ[R] Q be linear maps over any ring R.
Actual linear equivalences a : M ≃ₗ[R] P and b : N ≃ₗ[R] Q satisfying
b ∘ f = g ∘ a give a reverse square through their inverses. Its quotient
and range maps are two-sided inverses of the original square maps.

The original quotient-by-kernel and range objects are used. No isomorphism
of those objects is supplied as an assumption.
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

/-- **An actual square of linear equivalences has its inverse square.**
Let $R$ be a ring, $f:M\to_R N$, $g:P\to_R Q$, and actual linear
equivalences $a:M\simeq_R P$, $b:N\simeq_R Q$. If $b\circ f=g\circ a$,
then $b^{-1}\circ g=f\circ a^{-1}$, retaining all four carrier universes.

Source: derived here.
-/
theorem actualSquare_equiv_inverse
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    b.symm.toLinearMap.comp g = f.comp a.symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply b.injective
  change b (b.symm (g x)) = b (f (a.symm x))
  rw [b.apply_symm_apply]
  have hs := LinearMap.congr_fun h (a.symm x)
  change b (f (a.symm x)) = g (a (a.symm x)) at hs
  rw [a.apply_symm_apply] at hs
  exact hs.symm

/-- **The reverse quotient map recovers every original quotient class.**
For the actual equivalence square $b\circ f=g\circ a$, compose its quotient
map with the quotient map of $b^{-1}\circ g=f\circ a^{-1}$.
This composite is the identity of $M/\ker f$, proved on original representatives.

Source: derived here.
-/
theorem actualSquareQuotientMap_equiv_left_inverse
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (actualSquareQuotientMap g f a.symm.toLinearMap b.symm.toLinearMap
      (actualSquare_equiv_inverse f g a b h)).comp
        (actualSquareQuotientMap f g a.toLinearMap b.toLinearMap h) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  change f.ker.mkQ (a.symm (a y)) = f.ker.mkQ y
  rw [a.symm_apply_apply]

/-- **The forward quotient map recovers every target quotient class after its reverse.**
For the same actual equivalence square, the other composite is the identity
of $P/\ker g$. No expected quotient comparison or quotient injectivity premise
is used; the original source equivalence acts on the representatives.

Source: derived here.
-/
theorem actualSquareQuotientMap_equiv_right_inverse
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (actualSquareQuotientMap f g a.toLinearMap b.toLinearMap h).comp
      (actualSquareQuotientMap g f a.symm.toLinearMap b.symm.toLinearMap
        (actualSquare_equiv_inverse f g a b h)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  change g.ker.mkQ (a (a.symm y)) = g.ker.mkQ y
  rw [a.apply_symm_apply]

/-- **The reverse range map recovers every original range element.**
For $b\circ f=g\circ a$ with actual equivalences $a,b$, the range map of the
inverse square followed after the original range map is the identity on
$\operatorname{range}f$. The proof uses the actual target equality
$b^{-1}(b(y))=y$, without replacing the range object.

Source: derived here.
-/
theorem actualSquareRangeMap_equiv_left_inverse
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (actualSquareRangeMap g f a.symm.toLinearMap b.symm.toLinearMap
      (actualSquare_equiv_inverse f g a b h)).comp
        (actualSquareRangeMap f g a.toLinearMap b.toLinearMap h) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change b.symm (b x) = (x : N)
  rw [b.symm_apply_apply]

/-- **The forward range map recovers every target range element after its reverse.**
Under the same actual equivalence square, the other composite is the identity
on $\operatorname{range}g$. Its underlying value is $b(b^{-1}(y))=y$.

Source: derived here.
-/
theorem actualSquareRangeMap_equiv_right_inverse
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (actualSquareRangeMap f g a.toLinearMap b.toLinearMap h).comp
      (actualSquareRangeMap g f a.symm.toLinearMap b.symm.toLinearMap
        (actualSquare_equiv_inverse f g a b h)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change b (b.symm x) = (x : Q)
  rw [b.apply_symm_apply]


/-- **The actual source equivalence carries the original kernel onto the target kernel.**
For the square $b\circ f=g\circ a$ over $R$, where $a:M\simeq_R P$ and
$b:N\simeq_R Q$ are actual linear equivalences, one has $a(\ker f)=\ker g$.
The reverse inclusion is earned from $a^{-1}$ and injectivity of $b$.

Source: derived here.
-/
theorem actualSquare_equiv_kernel_image
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    f.ker.map a.toLinearMap = g.ker := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x, hx, hxy⟩
    change g y = 0
    have hs := LinearMap.congr_fun h x
    change b (f x) = g (a x) at hs
    rw [show f x = 0 from hx, b.map_zero, hxy] at hs
    exact hs.symm
  · intro hy
    refine ⟨a.symm y, ?_, a.apply_symm_apply y⟩
    change f (a.symm y) = 0
    apply b.injective
    rw [b.map_zero]
    have hs := LinearMap.congr_fun h (a.symm y)
    change b (f (a.symm y)) = g (a (a.symm y)) at hs
    rw [a.apply_symm_apply, show g y = 0 from hy] at hs
    exact hs

/-- **The actual target equivalence carries the original range onto the target range.**
For the same square and actual equivalences $a,b$, one has
$b(\operatorname{range}f)=\operatorname{range}g$. Every original target value
$g(y)$ is reached by $b(f(a^{-1}(y)))$, so no expected range equality is assumed.

Source: derived here.
-/
theorem actualSquare_equiv_range_image
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    f.range.map b.toLinearMap = g.range := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x, ⟨z, hzx⟩, hxy⟩
    refine ⟨a z, ?_⟩
    have hs := LinearMap.congr_fun h z
    change b (f z) = g (a z) at hs
    rw [hzx, hxy] at hs
    exact hs.symm
  · rintro ⟨x, hxy⟩
    refine ⟨f (a.symm x), ⟨a.symm x, rfl⟩, ?_⟩
    have hs := LinearMap.congr_fun h (a.symm x)
    change b (f (a.symm x)) = g (a (a.symm x)) at hs
    rw [a.apply_symm_apply, hxy] at hs
    exact hs

/-- **Actual source and target equivalences earn the quotient-by-kernel equivalence.**
For the actual square $b\circ f=g\circ a$ with $a:M\simeq_R P$ and
$b:N\simeq_R Q$, the original quotient map becomes an equivalence
$M/\ker f\simeq_R P/\ker g$. Its inverse is exactly the quotient map of the
inverse square; the two identity laws are derived on native representatives.

Source: derived here.
-/
def actualSquareQuotientEquiv
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (M ⧸ f.ker) ≃ₗ[R] P ⧸ g.ker :=
  Submodule.Quotient.equiv f.ker g.ker a (actualSquare_equiv_kernel_image f g a b h)

/-- **Actual source and target equivalences earn the original range equivalence.**
For the same actual square, the original target restriction becomes
$\operatorname{range}f\simeq_R\operatorname{range}g$. Its inverse is the
restriction of $b^{-1}$ through the reverse square, retaining actual range elements.

Source: derived here.
-/
def actualSquareRangeEquiv
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) : f.range ≃ₗ[R] g.range :=
  (b.submoduleMap f.range).trans
    (LinearEquiv.ofEq _ _ (actualSquare_equiv_range_image f g a b h))

/-- **The earned quotient equivalence has the actual quotient map as its forward map.**
With the square and actual equivalences above, the forward linear map is the
original native quotient map, so no resampling of representative classes occurs.

Source: derived here.
-/
@[simp]
theorem actualSquareQuotientEquiv_toLinearMap
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (actualSquareQuotientEquiv f g a b h).toLinearMap =
      actualSquareQuotientMap f g a.toLinearMap b.toLinearMap h := rfl

/-- **The earned range equivalence has the actual range map as its forward map.**
The forward map of $\operatorname{range}f\simeq_R\operatorname{range}g$ is the
original restriction of $b$ on actual range elements.

Source: derived here.
-/
@[simp]
theorem actualSquareRangeEquiv_toLinearMap
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (a : M ≃ₗ[R] P) (b : N ≃ₗ[R] Q)
    (h : b.toLinearMap.comp f = g.comp a.toLinearMap) :
    (actualSquareRangeEquiv f g a b h).toLinearMap =
      actualSquareRangeMap f g a.toLinearMap b.toLinearMap h := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let hr := actualSquare_equiv_range_image f g a b h
  change (LinearEquiv.ofEq _ _ hr (b.submoduleMap f.range x) : Q) = b x
  calc
    (LinearEquiv.ofEq _ _ hr (b.submoduleMap f.range x) : Q) =
        (b.submoduleMap f.range x : Q) := LinearEquiv.coe_ofEq_apply hr _
    _ = b x := b.submoduleMap_apply f.range x

end LinearMap
