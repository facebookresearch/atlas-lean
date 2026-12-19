/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowQuotientRangeNaturalIso
public import MathlibExtTest.LinearAlgebra.QuotientKernelRangeIntegerSquares
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# Original integer arrow-square quotient and range values

The actual arrow square from multiplication by three to multiplication by six
has identity source map and scalar-two target map. The quotient functor keeps
the original class of one; both natural-chart routes read six in the original
target. A second actual square from six to twelve checks the composed target
map on the same preformed range element three.

All arrows, classes and range elements are formed before applying the tested
functors. The target scalar-two map is genuinely nonsurjective.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open MathlibExtTest.QuotientKernelRangeInteger

namespace MathlibExtTest.ModuleArrowInteger

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

def f : Arrow (ModuleCat.{0} ℤ) := Arrow.mk (ModuleCat.ofHom (scalar 3))
def g : Arrow (ModuleCat.{0} ℤ) := Arrow.mk (ModuleCat.ofHom (scalar 6))
def h : Arrow (ModuleCat.{0} ℤ) := Arrow.mk (ModuleCat.ofHom (scalar 12))

/-- **The actual integer arrow square retains identity source and scalar-two target.**
Let $f(x)=3x$ and $g(x)=6x$ on $\mathbb Z$. The original arrow morphism
$\alpha:f\to g$ has source $\mathrm{id}_{\mathbb Z}$ and target $x\mapsto2x$.

Source: derived here.
-/
def α : f ⟶ g :=
  Arrow.homMk (𝟙 Z) (ModuleCat.ofHom (scalar 2)) (by
    apply ModuleCat.hom_ext
    exact square_three_six.symm)

/-- **The second actual arrow square has the same nonsurjective target coefficient.**
From $g(x)=6x$ to $h(x)=12x$, the source map is the identity and the target
map is again multiplication by two, giving a genuine composable arrow square.

Source: derived here.
-/
def β : g ⟶ h :=
  Arrow.homMk (𝟙 Z) (ModuleCat.ofHom (scalar 2)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change 12 * x = 2 * (6 * x)
    ring)

def originalClass : (ModuleCat.actualArrowKernelQuotientFunctor ℤ).obj f :=
  f.hom.hom.ker.mkQ 1

def originalRange : f.hom.hom.range := ⟨3, ⟨1, rfl⟩⟩

/-- **The original integer quotient class has native chart value three.**
The preformed class $[1]\in\mathbb Z/\ker(3)$ is read through the native
chart at $f$ as the actual nonzero integer $3$.

Source: derived here.
-/
theorem originalClass_chart_three :
    (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app f).hom.hom originalClass : ℤ) =
      3 :=
  ModuleCat.actualArrowKernelQuotientRangeIso_hom_mk_coe ℤ f 1

/-- **The actual quotient functor preserves the original source representative.**
For the square $\alpha:f\to g$, its quotient map sends the preformed class
$[1]$ to $[1]\in\mathbb Z/\ker(6)$, retaining the identity source map.

Source: derived here.
-/
theorem quotient_square_original_one :
    ((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map α).hom originalClass =
      g.hom.hom.ker.mkQ 1 :=
  ModuleCat.actualArrowKernelQuotientFunctor_map_mk ℤ α 1

/-- **The actual range functor doubles the original value three to six.**
For the same square, its range map sends the preformed original range element
$3$ to the actual integer $6$, preserving the nonsurjective target coefficient.

Source: derived here.
-/
theorem range_square_original_three :
    (((ModuleCat.actualArrowRangeFunctor ℤ).map α).hom originalRange : ℤ) = 6 := rfl

/-- **The quotient-then-chart route reads the original target value six.**
The original class $[1]$ is transported by the actual square $\alpha$ and
read through the chart at $g$, producing $6$ rather than zero or $12$.

Source: derived here.
-/
theorem quotient_then_chart_six :
    (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app g).hom.hom
      (((ModuleCat.actualArrowKernelQuotientFunctor ℤ).map α).hom originalClass) : ℤ) =
      6 := by
  rw [quotient_square_original_one, ModuleCat.actualArrowKernelQuotientRangeIso_hom_mk_coe]
  rfl

/-- **The chart-then-range route reads the same actual integer six.**
The native chart at $f$ followed by the actual range map of $\alpha$ gives
$6$ on the preformed class, testing the natural comparison on nonzero data.

Source: derived here.
-/
theorem chart_then_range_six :
    (((ModuleCat.actualArrowRangeFunctor ℤ).map α).hom
      (((ModuleCat.actualArrowKernelQuotientRangeIso ℤ).app f).hom.hom originalClass) : ℤ) =
      6 := by
  rw [ModuleCat.actualArrowRangeFunctor_map_coe, originalClass_chart_three]
  rfl

/-- **Composition reads the original target coefficient product four.**
For $\alpha:f\to g$ and $\beta:g\to h$, the actual composite range map sends
the original element $3$ to $12$, using two successive scalar-two maps.

Source: derived here.
-/
theorem composite_range_twelve :
    (((ModuleCat.actualArrowRangeFunctor ℤ).map (α ≫ β)).hom originalRange : ℤ) = 12 := by
  rw [ModuleCat.actualArrowRangeFunctor_map_coe]
  change 2 * (2 * (3 : ℤ)) = 12
  norm_num

/-- **The quotient map of the original square is nonzero.**
If the actual quotient map of $\alpha$ were zero, the target chart would read
zero on $[1]$, contradicting the independently calculated value $6$.

Source: derived here.
-/
theorem quotient_square_nonzero : (ModuleCat.actualArrowKernelQuotientFunctor ℤ).map α ≠ 0 := by
  intro hz
  have he := quotient_then_chart_six
  rw [hz, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at he
  norm_num at he

/-- **The actual target coefficient is nonsurjective.**
The target component of $\alpha$ is the original map $x\mapsto2x$, and therefore
misses $1\in\mathbb Z$; neither arrow-model functor assumes its surjectivity.

Source: derived here.
-/
theorem actual_target_not_surjective : ¬ Function.Surjective α.right.hom :=
  scalar_two_not_surjective

end MathlibExtTest.ModuleArrowInteger
