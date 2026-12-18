/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCoefficientMaps
import Mathlib.Tactic.Omega

/-!
# Actual single-source quotient classes and coefficient comparison

A native single-source cocycle retains its original cycle map. If the actual
incoming differential vanishes, its quotient class detects zero and equality of
those original maps. An additive-functor coefficient transformation sends that
class to the class of the actual coefficient composite. Thus the quotient detects
equality or vanishing of coefficient images without an assumed class comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {Q : D} {L : CochainComplex D ℤ} {n : ℤ}

/-- **An original single-source class detects its cycle map
when the incoming differential is zero.**
Fix preadditive $D$ with independent object/Hom worlds and a zero object,
$Q\in D$, integer complex $L$, $n\in\mathbb Z$ and $f:Q\to L^n$ with
$f;d^{n,n+1}=0$. If the actual incoming differential $d^{n-1,n}$ is zero,
the native quotient class of the original cycle $f$ is zero if and only if $f=0$.

Source: derived here. -/
lemma fromSingleClass_eq_zero_iff_of_zero_incoming (f : Q ⟶ L.X n)
    (hf : f ≫ L.d n (n + 1) = 0) (hd : L.d (n - 1) n = 0) :
    CohomologyClass.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) = 0 ↔ f = 0 := by
  rw [CohomologyClass.mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff f (zero_add n) (n + 1) rfl hf
      (n - 1) (by omega)]
  constructor
  · rintro ⟨g, hg⟩
    rw [hd, comp_zero] at hg
    exact hg.symm
  · intro h
    exact ⟨0, by rw [zero_comp, h]⟩

/-- **The same original quotient class detects equality of two cycle maps.**
Fix preadditive $D$ with a zero object, $Q\in D$, integer complex $L$,
$n\in\mathbb Z$, and original cycles $f,g:Q\to L^n$.
If $d^{n-1,n}=0$, their native single-source quotient classes are equal if and
only if the actual original cycle morphisms satisfy $f=g$.

Source: derived here. -/
lemma fromSingleClass_eq_iff_of_zero_incoming (f g : Q ⟶ L.X n)
    (hf : f ≫ L.d n (n + 1) = 0) (hg : g ≫ L.d n (n + 1) = 0)
    (hd : L.d (n - 1) n = 0) :
    CohomologyClass.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf) =
      CohomologyClass.mk (Cocycle.fromSingleMk g (zero_add n) (n + 1) rfl hg) ↔ f = g := by
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub,
    ← Cocycle.fromSingleMk_sub f g (zero_add n) (n + 1) rfl hf hg,
    fromSingleClass_eq_zero_iff_of_zero_incoming _ _ hd, sub_eq_zero]

/-- **An original source coefficient precomposes the actual single-source quotient cycle.**
Fix preadditive $D$ with a zero object, integer complex $L$, $n\in\mathbb Z$,
objects $Q',Q\in D$, $a:Q'\to Q$ and cycle $f:Q\to L^n$.
The actual native source quotient map sends $[z_f]$ to $[z_{a;f}]$.
This applies to original morphisms between projective generating objects.

Source: derived here. -/
lemma fromSingleClass_precomp {Q' : D} (a : Q' ⟶ Q) (f : Q ⟶ L.X n)
    (hf : f ≫ L.d n (n + 1) = 0) :
    CohomologyClass.precompAddHom ((CochainComplex.singleFunctor D 0).map a)
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      CohomologyClass.mk (Cocycle.fromSingleMk (a ≫ f) (zero_add n) (n + 1) rfl
        (by rw [Category.assoc, hf, comp_zero])) := by
  rw [CohomologyClass.precompAddHom_mk]
  exact congrArg CohomologyClass.mk
    (Cocycle.fromSingleMk_precomp a f (zero_add n) (n + 1) rfl hf).symm

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] {K : CochainComplex C ℤ}

/-- **The actual coefficient composite of an original mapped cycle is a cycle.**
Fix preadditive $C,D$ with independent worlds and a zero object in $D$,
additive $\Phi,\Psi:C\to D$ and any $\tau:\Phi\to\Psi$. For integer complex $K$
and original cycle $f:Q\to\Phi(K^n)$, the actual composite
$f;\tau_{K^n}:Q\to\Psi(K^n)$ is a cycle by native naturality of $\tau$.

Source: derived here. -/
lemma coefficient_fromSingle_cycle (τ : Φ ⟶ Ψ)
    (f : Q ⟶ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).X n)
    (hf : f ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0) :
    (f ≫ τ.app (K.X n)) ≫ ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0 := by
  change f ≫ Φ.map (K.d n (n + 1)) = 0 at hf
  change (f ≫ τ.app (K.X n)) ≫ Ψ.map (K.d n (n + 1)) = 0
  rw [Category.assoc, ← τ.naturality (K.d n (n + 1)), ← Category.assoc, hf, zero_comp]

/-- **An original coefficient sends the native class to its actual cycle composite.**
Fix preadditive $C,D$ with independent worlds and a zero object in $D$,
additive $\Phi,\Psi:C\to D$, $\tau:\Phi\to\Psi$, integer complex $K$,
$n\in\mathbb Z$ and original cycle $f:Q\to\Phi(K^n)$.
If $z_f$ is its native single-source cocycle, then the actual complex coefficient
map gives $(\tau_K)_*[z_f]=[z_{f;\tau_{K^n}}]$ in the original quotient.

Source: derived here. -/
lemma coefficient_fromSingleClass (τ : Φ ⟶ Ψ)
    (f : Q ⟶ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).X n)
    (hf : f ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0) :
    CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K)
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      CohomologyClass.mk (Cocycle.fromSingleMk (f ≫ τ.app (K.X n)) (zero_add n)
        (n + 1) rfl (coefficient_fromSingle_cycle τ f hf)) := by
  rw [CohomologyClass.postcompAddHom_mk]
  exact congrArg CohomologyClass.mk
    (Cocycle.fromSingleMk_postcomp f (zero_add n) (n + 1) rfl hf
      ((τ.mapHomologicalComplex (.up ℤ)).app K)).symm

/-- **When the incoming target differential vanishes,
coefficient images are detected on original maps.**
Fix preadditive $C,D$ with independent worlds and a zero object in $D$,
additive $\Phi,\Psi:C\to D$, two actual coefficients $\tau,\sigma:\Phi\to\Psi$,
integer complex $K$ and original cycle $f:Q\to\Phi(K^n)$.
If $(\Psi K).d(n-1,n)=0$, the two original quotient images of $[z_f]$ are equal
if and only if $f;\tau_{K^n}=f;\sigma_{K^n}$ as actual morphisms.

Source: derived here. -/
lemma coefficient_fromSingleClass_eq_iff (τ σ : Φ ⟶ Ψ)
    (f : Q ⟶ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).X n)
    (hf : f ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hd : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0) :
    CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K)
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      CohomologyClass.postcompAddHom ((σ.mapHomologicalComplex (.up ℤ)).app K)
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) ↔
      f ≫ τ.app (K.X n) = f ≫ σ.app (K.X n) := by
  rw [coefficient_fromSingleClass τ f hf, coefficient_fromSingleClass σ f hf,
    fromSingleClass_eq_iff_of_zero_incoming _ _ _ _ hd]

/-- **The same incoming-zero criterion detects vanishing of an actual coefficient image.**
For preadditive $C,D$ with independent worlds, additive $\Phi,\Psi$, coefficient
$\tau:\Phi\to\Psi$, integer complex $K$ and cycle $f:Q\to\Phi(K^n)$,
the condition $(\Psi K).d(n-1,n)=0$ implies
$(\tau_K)_*[z_f]=0\iff f;\tau_{K^n}=0$.

Source: derived here. -/
lemma coefficient_fromSingleClass_eq_zero_iff (τ : Φ ⟶ Ψ)
    (f : Q ⟶ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).X n)
    (hf : f ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hd : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0) :
    CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K)
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) = 0 ↔
      f ≫ τ.app (K.X n) = 0 := by
  rw [coefficient_fromSingleClass τ f hf,
    fromSingleClass_eq_zero_iff_of_zero_incoming _ _ hd]

end CochainComplex.HomComplex
