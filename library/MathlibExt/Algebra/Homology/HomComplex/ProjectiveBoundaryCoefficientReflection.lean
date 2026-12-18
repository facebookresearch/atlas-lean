/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ExactFaithfulProjectiveClassReflection
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Recovering original boundary primitives after exact faithful coefficients

A boundary of a mapped projective-source cycle determines a boundary of the original
cycle. The actual incoming primitive is recovered in the original complex, even when
the coefficient functor is not full and its image of the source is not projective.
Primitives form an affine set over incoming cycles; original source and complex maps
transport this set by their actual compositions. No naturality of a chosen primitive
is asserted.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

section ExactFaithful

variable (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ]
  [PreservesFiniteColimits Φ] [Φ.Faithful]
  (P : C) [Projective P] (K : CochainComplex C ℤ) (n : ℤ)

/-- **A mapped boundary has an original incoming primitive.**
Fix abelian $C,D$ with independent object and Hom worlds, exact additive faithful
$\Phi:C\to D$, projective $P\in C$, integer complex $K$ and $n\in\mathbb Z$.
For $f:P\to K^n$ with $f;d^{n,n+1}=0$, a morphism
$g:\Phi P\to\Phi K^{n-1}$ satisfies $g;\Phi(d^{n-1,n})=\Phi f$ if and only if
some original $b:P\to K^{n-1}$ satisfies $b;d^{n-1,n}=f$.
The native single-source boundary criterion and exact faithful class reflection
recover $b$ without fullness of $\Phi$ or projectivity of $\Phi P$.

Source: derived here. -/
lemma projectiveCycle_exactFaithful_boundary_iff (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0) :
    (∃ g : Φ.obj P ⟶ Φ.obj (K.X (n - 1)),
      g ≫ Φ.map (K.d (n - 1) n) = Φ.map f) ↔
      ∃ b : P ⟶ K.X (n - 1), b ≫ K.d (n - 1) n = f := by
  let F := (Φ.mapHomologicalComplex (.up ℤ)).obj K
  let z := Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf
  let hΦf : Φ.map f ≫ F.d n (n + 1) = 0 := by
    change Φ.map f ≫ Φ.map (K.d n (n + 1)) = 0
    rw [← Φ.map_comp, hf, Φ.map_zero]
  let zΦ := Cocycle.fromSingleMk (K := F) (Φ.map f)
    (zero_add n) (n + 1) rfl hΦf
  have ho := Cocycle.fromSingleMk_mem_coboundaries_iff f
    (zero_add n) (n + 1) rfl hf (n - 1) (by omega)
  have ht := Cocycle.fromSingleMk_mem_coboundaries_iff (K := F) (Φ.map f)
    (zero_add n) (n + 1) rfl hΦf (n - 1) (by omega)
  constructor
  · intro h
    have hzΦ : CohomologyClass.mk zΦ = 0 :=
      (CohomologyClass.mk_eq_zero_iff zΦ).2 (ht.2 h)
    have hz : CohomologyClass.mk z = 0 := by
      apply (projectiveClass_exactFaithful_eq_zero Φ P K n
        (CohomologyClass.mk z)).1
      dsimp only [z]
      rw [mappedSingleClass_native_representative]
      exact hzΦ
    exact ho.1 ((CohomologyClass.mk_eq_zero_iff z).1 hz)
  · rintro ⟨b, hb⟩
    exact ⟨Φ.map b, by rw [← Φ.map_comp, hb]⟩

/-- **A supplied target primitive determines a chosen original primitive.**
For abelian $C,D$ with independent worlds, exact additive faithful $\Phi$, projective
$P$, integer complex $K$, $n\in\mathbb Z$, a cycle $f:P\to K^n$, and an actual
$g:\Phi P\to\Phi K^{n-1}$ with $g;\Phi d=\Phi f$, choose an original
$b:P\to K^{n-1}$ using the earned boundary equivalence. This definition makes
no claim that the choice commutes with coefficient, source, or complex maps.

Source: derived here. -/
def projectiveCycle_originalPrimitive (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0)
    (g : Φ.obj P ⟶ Φ.obj (K.X (n - 1)))
    (hg : g ≫ Φ.map (K.d (n - 1) n) = Φ.map f) : P ⟶ K.X (n - 1) :=
  ((projectiveCycle_exactFaithful_boundary_iff Φ P K n f hf).1 ⟨g, hg⟩).choose

/-- **The recovered primitive has the original differential.**
Fix abelian $C,D$ with independent worlds, exact additive faithful $\Phi$, projective
$P$, integer complex $K$, $n\in\mathbb Z$, original cycle $f$, and an actual target
primitive $g$ with $g;\Phi d=\Phi f$. The preceding chosen original primitive $b$
satisfies the literal equation $b;d^{n-1,n}=f$.

Source: derived here. -/
lemma projectiveCycle_originalPrimitive_comp (f : P ⟶ K.X n)
    (hf : f ≫ K.d n (n + 1) = 0)
    (g : Φ.obj P ⟶ Φ.obj (K.X (n - 1)))
    (hg : g ≫ Φ.map (K.d (n - 1) n) = Φ.map f) :
    projectiveCycle_originalPrimitive Φ P K n f hf g hg ≫ K.d (n - 1) n = f :=
  ((projectiveCycle_exactFaithful_boundary_iff Φ P K n f hf).1 ⟨g, hg⟩).choose_spec

end ExactFaithful

section PrimitiveTransport

variable {P : C} {K : CochainComplex C ℤ} {n : ℤ}

/-- **Original primitives differ by an incoming cycle.**
For abelian $C$ with object world $u_C$ and Hom world $v_C$, arbitrary $P$, integer
complex $K$, $n\in\mathbb Z$, and $b,b':P\to K^{n-1}$ satisfying $b;d=b';d=f$,
the difference obeys $(b-b');d^{n-1,n}=0$. The statement concerns the actual
primitive set and requires no coefficient functor or projectivity assumption.

Source: derived here. -/
lemma originalPrimitive_difference_cycle (f : P ⟶ K.X n)
    (b b' : P ⟶ K.X (n - 1))
    (hb : b ≫ K.d (n - 1) n = f) (hb' : b' ≫ K.d (n - 1) n = f) :
    (b - b') ≫ K.d (n - 1) n = 0 := by
  rw [sub_comp, hb, hb', sub_self]

/-- **Adding an incoming cycle preserves the original primitive.**
Fix abelian $C$ with independent object/Hom worlds, arbitrary $P$, integer complex
$K$, $n\in\mathbb Z$, $b:P\to K^{n-1}$ with $b;d=f$, and $c:P\to K^{n-1}$
with $c;d=0$. Then $(b+c);d=f$. This describes the affine primitive set without
requiring a natural choice of its element.

Source: derived here. -/
lemma originalPrimitive_add_cycle (f : P ⟶ K.X n)
    (b c : P ⟶ K.X (n - 1))
    (hb : b ≫ K.d (n - 1) n = f) (hc : c ≫ K.d (n - 1) n = 0) :
    (b + c) ≫ K.d (n - 1) n = f := by
  rw [add_comp, hb, hc, add_zero]

/-- **Source precomposition transports an actual original primitive.**
For abelian $C$ with independent worlds, arbitrary $P',P$, $a:P'\to P$, integer
complex $K$, $n\in\mathbb Z$, and $b:P\to K^{n-1}$ with $b;d=f$,
the original composite $a;b$ satisfies $(a;b);d=a;f$.

Source: derived here. -/
lemma originalPrimitive_source {P' : C} (a : P' ⟶ P) (f : P ⟶ K.X n)
    (b : P ⟶ K.X (n - 1)) (hb : b ≫ K.d (n - 1) n = f) :
    (a ≫ b) ≫ K.d (n - 1) n = a ≫ f := by
  rw [Category.assoc, hb]

/-- **An original complex map transports an actual boundary primitive.**
For abelian $C$ with independent worlds, arbitrary $P$, integer complexes $K,L$,
$q:K\to L$, $n\in\mathbb Z$, and $b:P\to K^{n-1}$ with $b;d_K=f$,
the original primitive $b;q^{n-1}$ satisfies $(b;q^{n-1});d_L=f;q^n$.

Source: derived here. -/
lemma originalPrimitive_complex {L : CochainComplex C ℤ} (q : K ⟶ L)
    (f : P ⟶ K.X n) (b : P ⟶ K.X (n - 1))
    (hb : b ≫ K.d (n - 1) n = f) :
    (b ≫ q.f (n - 1)) ≫ L.d (n - 1) n = f ≫ q.f n := by
  rw [Category.assoc, ← q.comm (n - 1) n, ← Category.assoc, hb]

/-- **Two original primitive transports give the same source-complex rectangle.**
Fix abelian $C$ with independent worlds, arbitrary $P',P$, integer complexes
$K,L$, maps $a:P'\to P$ and $q:K\to L$, $n\in\mathbb Z$, and an original
primitive $b:P\to K^{n-1}$ of $f$. Both actual transports have differential
$a;f;q^n$; this is a statement about the primitive set, not a chosen inverse.

Source: derived here. -/
lemma originalPrimitive_source_complex {P' : C} {L : CochainComplex C ℤ}
    (a : P' ⟶ P) (q : K ⟶ L) (f : P ⟶ K.X n)
    (b : P ⟶ K.X (n - 1)) (hb : b ≫ K.d (n - 1) n = f) :
    (a ≫ b ≫ q.f (n - 1)) ≫ L.d (n - 1) n = a ≫ f ≫ q.f n := by
  rw [← Category.assoc a b (q.f (n - 1))]
  rw [originalPrimitive_complex q (a ≫ f) (a ≫ b)
    (originalPrimitive_source a f b hb), Category.assoc]

end PrimitiveTransport

end CochainComplex.HomComplex
