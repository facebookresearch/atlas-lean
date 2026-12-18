/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveBoundaryCoefficientReflection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourDoubleComplexProjectiveTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonfullDiagonalQuotientTests

/-!
# Nonfull coefficient primitives recover the original boundary without lifting the tuple

In the original unbounded mod-four complex with differential two, the nonzero
boundary two has two distinct original primitives, identity and minus identity.
The native diagonal functor therefore has a target primitive tuple with these
two different coordinates. It has no original diagonal preimage. Exact faithful
reflection still recovers an original incoming primitive with the specified
differential. This separates boundary recovery from an unavailable fullness claim.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonfullPrimitiveRecovery

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective

private abbrev Δ : C ⥤ C × C := Functor.diag C
private instance : Δ.Additive := by infer_instance
private instance : Δ.Faithful := by infer_instance
private instance : PreservesFiniteLimits Δ := by infer_instance
private instance : PreservesFiniteColimits Δ := by infer_instance
private instance : Projective P := by infer_instance

private lemma negative_double : -double = double := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change -((2 : R) * x) = (2 : R) * x
  exact (by decide : ∀ x : R, -((2 : R) * x) = (2 : R) * x) x

private lemma double_cycle (n : ℤ) :
    double ≫ doubleComplex.d n (n + 1) = 0 := by
  rw [doubleComplex_d, double_square]

/-- **The target primitive uses two genuinely different original coordinates.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, free projective $P=R$,
original $K^n=P,d_K=2$ for every $n\in\mathbb Z$, and native nonfull exact
faithful $\Delta:C\to C\times C$. The actual morphism
$g_n=(\mathrm{id}_P,-\mathrm{id}_P):\Delta P\to\Delta K^{n-1}$ is a native
product-category tuple. Its second coordinate differs from its first on $1\in R$.

Source: derived here. -/
def pairedPrimitive (n : ℤ) : Δ.obj P ⟶ Δ.obj (doubleComplex.X (n - 1)) :=
  CategoryTheory.Prod.mkHom (𝟙 P) (-𝟙 P)

/-- **The distinct-coordinate tuple is an actual primitive of the mapped nonzero boundary.**
For $R=\mathbb Z/4$, $P=R$, original unbounded $K^n=P,d=2$,
$n\in\mathbb Z$ and native diagonal $\Delta$, the actual
$g_n=(\mathrm{id}_P,-\mathrm{id}_P)$ satisfies
$g_n;\Delta(d^{n-1,n})=\Delta(2\,\mathrm{id}_P)$.
Both coordinates have this differential because $-2=2$ in $R$.

Source: derived here. -/
lemma pairedPrimitive_comp (n : ℤ) :
    pairedPrimitive n ≫ Δ.map (doubleComplex.d (n - 1) n) = Δ.map double := by
  rw [doubleComplex_d_prev]
  apply Prod.ext
  · change 𝟙 P ≫ double = double
    rw [Category.id_comp]
  · change (-𝟙 P) ≫ double = double
    rw [neg_comp, Category.id_comp, negative_double]

/-- **The actual target primitive has no original preimage under the diagonal functor.**
Fix $R=\mathbb Z/4$, $P=R$, $K^n=P,d=2$, $n\in\mathbb Z$ and native
$\Delta:C\to C\times C$. There is no $b:P\to K^{n-1}$ with
$\Delta(b)=g_n=(\mathrm{id}_P,-\mathrm{id}_P)$.
The two native coordinates would give $b(1)=1$ and $b(1)=-1$, impossible in $R$.
This is a property of the supplied primitive itself, not of its differential.

Source: derived here. -/
lemma pairedPrimitive_no_diagonal_preimage (n : ℤ) :
    ¬ ∃ b : P ⟶ doubleComplex.X (n - 1), Δ.map b = pairedPrimitive n := by
  rintro ⟨b, hb⟩
  have h₁ := congrArg
    (fun f : Δ.obj P ⟶ Δ.obj (doubleComplex.X (n - 1)) => f.1 (1 : R)) hb
  have h₂ := congrArg
    (fun f : Δ.obj P ⟶ Δ.obj (doubleComplex.X (n - 1)) => f.2 (1 : R)) hb
  change b (1 : R) = (1 : R) at h₁
  change b (1 : R) = -(1 : R) at h₂
  exact (by decide : (1 : R) ≠ -1) (h₁.symm.trans h₂)

/-- **Exact faithful reflection nevertheless chooses an original incoming primitive.**
For $R=\mathbb Z/4$, free projective $P=R$, original $K^n=P,d=2$,
$n\in\mathbb Z$, native nonfull diagonal $\Delta$, and the actual
$g_n=(\mathrm{id}_P,-\mathrm{id}_P)$ with $g_n;\Delta d=\Delta(2\,\mathrm{id}_P)$,
define the earned original $b_n:P\to K^{n-1}$ by boundary reflection.
No equality $\Delta(b_n)=g_n$ is assumed or required.

Source: derived here. -/
def recoveredPrimitive (n : ℤ) : P ⟶ doubleComplex.X (n - 1) :=
  projectiveCycle_originalPrimitive Δ P doubleComplex n double (double_cycle n)
    (pairedPrimitive n) (pairedPrimitive_comp n)

/-- **The recovered original primitive has the prescribed nonzero differential.**
Fix $R=\mathbb Z/4$, $P=R$, original unbounded $K^n=P,d=2$,
$n\in\mathbb Z$, nonfull native $\Delta$ and actual $g_n=(\mathrm{id},-\mathrm{id})$.
The reflected original $b_n$ satisfies $b_n;d^{n-1,n}=2\,\mathrm{id}_P$.
The original boundary is nonzero, as the native value at $1\in R$ is two.

Source: derived here. -/
lemma recoveredPrimitive_comp (n : ℤ) :
    recoveredPrimitive n ≫ doubleComplex.d (n - 1) n = double :=
  projectiveCycle_originalPrimitive_comp Δ P doubleComplex n double (double_cycle n)
    (pairedPrimitive n) (pairedPrimitive_comp n)

/-- **The recovered primitive cannot recover the supplied tuple itself.**
For $R=\mathbb Z/4$, $P=R$, $K^n=P,d=2$, $n\in\mathbb Z$, native diagonal
$\Delta$ and actual tuple $g_n=(\mathrm{id},-\mathrm{id})$, the reflected original
$b_n$ has $\Delta(b_n)\ne g_n$. The no-preimage statement applies to every original
primitive, including the one chosen by the general reflection theorem.

Source: derived here. -/
lemma recoveredPrimitive_image_ne_tuple (n : ℤ) :
    Δ.map (recoveredPrimitive n) ≠ pairedPrimitive n := by
  intro h
  exact pairedPrimitive_no_diagonal_preimage n ⟨recoveredPrimitive n, h⟩

/-- **The two actual original primitives differ by an incoming cycle.**
Fix $R=\mathbb Z/4$, free $P=R$, original $K^n=P,d=2$ and $n\in\mathbb Z$.
The native primitives $\mathrm{id}_P$ and $-\mathrm{id}_P$ both have differential
$2\,\mathrm{id}_P$, so $(\mathrm{id}_P-(-\mathrm{id}_P));d^{n-1,n}=0$.
This verifies the affine primitive-set law on the actual distinct coordinates.

Source: derived here. -/
lemma original_primitives_difference_cycle (n : ℤ) :
    (𝟙 P - (-𝟙 P)) ≫ doubleComplex.d (n - 1) n = 0 := by
  apply originalPrimitive_difference_cycle double
  · rw [doubleComplex_d_prev, Category.id_comp]
  · rw [doubleComplex_d_prev, neg_comp, Category.id_comp, negative_double]

end MathlibExtTest.ModFourNonfullPrimitiveRecovery
