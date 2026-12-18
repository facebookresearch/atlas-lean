/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalCriterion
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceFiniteHomotopy
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalModTwoCoefficientControl
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Actual nonflat tensor controls on raw mapped-difference cokernels

Native mod-two tensor-left loses injectivity of the original doubling
bond, with a genuine nonzero tensor word killed. The actual finite
cofinal maps on cokernels of the tensor images of the original product
differences are nevertheless constructed inverse Isos. This does not
assume preservation of the original products or cokernels and does not
assert invertibility of the horizontal comparison to the mapped tower.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open CategoryTheory.Limits.SequentialSubsequence

namespace MappedDifferenceCokernelNonflatTensorControls

open CofinalIntegerCokernel (tower evenIndex even_monotone even_cofinal twice)
open CofinalModTwoCoefficientControl (M tensorWord)

/-- **Actual native nonflat tensor coefficient functor.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and the integer module
$M=\mathbb Z/2$. The actual native tensor-left functor is $T=M\otimes_{\mathbb Z}-:C\to C$.

Source: derived here.
-/
def T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft M

/-- **The actual native tensor coefficient functor is additive.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T$ as above. Its native monoidal-preadditive structure supplies
$T(f+g)=T(f)+T(g)$, without a preservation-of-exactness hypothesis.

Source: derived here.
-/
instance T_additive : T.Additive := by
  dsimp only [T]
  infer_instance

/-- **Actual native tensor map of doubling has its original tensor-word readout.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T$ as above and the original bond $2:\mathbb Z\to\mathbb Z$.
The actual map $T(2)$ is $1_M\otimes2$ on $M\otimes_{\mathbb Z}\mathbb Z$.

Source: derived here.
-/
theorem tensor_twice_readout :
    (T.map twice).hom = CofinalModTwoCoefficientControl.tensorTwice := rfl

/-- **The actual coefficient functor loses the injective original bond.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T,2$ as above and $w=\overline1\otimes1\in M\otimes_{\mathbb Z}\mathbb Z$.
The actual original bond is injective while $T(2)$ is not, $w\ne0$ and $T(2)(w)=0$.
This is a genuine nonflat control, not an assumed failure of a comparison map.

Source: derived here.
-/
theorem actual_nonflat_tensor_word_control :
    Function.Injective twice.hom ∧ ¬ Function.Injective (T.map twice).hom ∧
      tensorWord ≠ 0 ∧ (T.map twice).hom tensorWord = 0 := by
  rw [tensor_twice_readout]
  exact ⟨CofinalModTwoCoefficientControl.integer_twice_injective,
    CofinalModTwoCoefficientControl.tensorTwice_not_injective,
    CofinalModTwoCoefficientControl.tensorWord_nonzero,
    CofinalModTwoCoefficientControl.tensorTwice_kills_word⟩

/-- **Actual even cofinal Iso on cokernels of tensor images of the original differences.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T$ as above, the original tower $A_n=\mathbb Z$ with bond $2$, and $s(n)=2n$.
The constructed native Iso
$\operatorname{coker}(T(D_A))\cong\operatorname{coker}(T(D_{s^*A}))$
has original finite-defect forward map and least-upper back under $T$.
It uses native cokernel existence in integer modules, not exact products.

Source: derived here.
-/
def tensorEvenCokernelIso :
    cokernel (T.map (sequentialDifference tower)) ≅
      cokernel (T.map (sequentialDifference (even_monotone.functor.op ⋙ tower))) :=
  mappedDifferenceCofinalCokernelIso T evenIndex even_monotone even_cofinal tower

/-- **Every upper back gives the actual tensor-even cokernel inverse.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T,A,s$ as above, monotone $u$ and $n\le s(u(n))$.
The actual original finite-defect back under $T$ equals the inverse of
the constructed raw mapped-difference cokernel Iso, despite the nonflat bond control.

Source: derived here.
-/
theorem tensorEvenCokernelIso_inverse_any (u : ℕ → ℕ) (hu : Monotone u)
    (hU : ∀ n, n ≤ evenIndex (u n)) :
    tensorEvenCokernelIso.inv =
      mappedDifferenceBackCokernelMap T evenIndex u even_monotone hu hU tower :=
  mappedDifferenceCofinalCokernelIso_inv_any T evenIndex u even_monotone hu even_cofinal hU tower

/-- **Actual horizontal raw tensor-cokernel comparison has the cofinal Iso criterion.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T,A,s$ as above and write
$\chi_{T,A}:\operatorname{coker}(T(D_A))\to\operatorname{coker}(D_{AT})$.
Then $\chi_{T,A}$ is an Iso iff $\chi_{T,s^*A}$ is one.
This exact criterion assumes neither horizontal outcome and preserves both original objects.

Source: derived here.
-/
theorem tensorCokernelComparison_cofinal_criterion :
    IsIso (mappedDifferenceCokernelComparison T tower) ↔
      IsIso (mappedDifferenceCokernelComparison T (even_monotone.functor.op ⋙ tower)) :=
  mappedDifferenceCokernelComparison_isIso_cofinal_iff T evenIndex even_monotone even_cofinal tower

/-- **Actual original finite homotopies retain tensor-mapped raw cokernel coefficients.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
Here $M=\mathbb Z/2$, $T=M\otimes_{\mathbb Z}-$ is native tensor-left and
$w=\overline1\otimes1\ne0\in T(\mathbb Z)$ is the original tensor kernel word.
The raw maps $\lambda_{T,s},\mu_{T,s,t}$ and $\chi_{T,A}$ use the original differences,
with only their displayed native cokernel objects.

Fix $C,M,T,A$ as above, an original tower coefficient $f:A\to A$ and $H:P_A\to P_A$.
The mapped native cokernel of the pair $R=P(f)+D_AH$, $Q=P(f)+HD_A$
equals the unperturbed map with both components $T(P(f))$.

Source: derived here.
-/
theorem tensor_original_homotopy_cokernel_control (f : tower ⟶ tower)
    (H : sequentialProduct tower ⟶ sequentialProduct tower) :
    mappedDifferencePerturbedCokernelMap T f H =
      cokernel.map (T.map (sequentialDifference tower)) (T.map (sequentialDifference tower))
        (T.map (sequentialProductMap f)) (T.map (sequentialProductMap f))
        (by simpa only [← T.map_comp] using T.congr_map (sequentialDifference_naturality f).symm) :=
  mappedDifferencePerturbedCokernelMap_eq T f H

end MappedDifferenceCokernelNonflatTensorControls
