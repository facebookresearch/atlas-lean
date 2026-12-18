/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomFunctorTransport
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual target-functor transport of end-Hom coimages

The native coimage of an end-Hom operator is its Hom group modulo its actual
operator kernel. An additive target functor induces a quotient map because
the native Hom map intertwines the actual operators. Faithfulness makes
this map injective and fullness makes it surjective.

The native first-isomorphism range charts commute with the original target
functor map. The result is a genuine Hom-operator quotient comparison; it
uses no pending finite-projective coefficient-class factory.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE uD vD

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : E ⥤ D) [H.Additive] {X Y : E}

/-- **The actual end-Hom coimage is the native kernel quotient.**
For \(e\in\operatorname{End}(Y)\), the module is
\(\operatorname{Hom}(X,Y)/\ker P_e\), with its native integer-module structure.

Source: derived here. -/
abbrev Coimage (X : E) (e : End Y) := (X ⟶ Y) ⧸ (postOperator X e).ker

/-- **The actual target functor induces the coimage quotient map.**
The map sends \([f]\) to \([H(f)]\) modulo \(\ker P_{H(e)}\).

**Context.** Native operator intertwining proves the needed kernel
inclusion, rather than assuming a desired quotient comparison exists.

Source: derived here. -/
def targetCoimageMap (X : E) (e : End Y) :
    Coimage X e →ₗ[ℤ] Coimage (H.obj X) (H.mapEndRingHom Y e) :=
  (postOperator X e).ker.mapQ (postOperator (H.obj X) (H.mapEndRingHom Y e)).ker
    (H.mapLinearMap ℤ) (by
      intro f hf
      change postOperator X e f = 0 at hf
      change postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map f) = 0
      rw [← map_postOperator, hf, H.map_zero])

/-- **The coimage map retains the actual functor image of a Hom representative.**
For \(f:X\to Y\), its value is the native quotient class \([H(f)]\).

Source: derived here. -/
@[simp] theorem targetCoimageMap_mk (e : End Y) (f : X ⟶ Y) :
    targetCoimageMap H X e (Submodule.Quotient.mk f) = Submodule.Quotient.mk (H.map f) := rfl

/-- **A faithful actual target functor reflects zero in the operator coimage.**
For faithful \(H\), its coimage map satisfies \(Q_H(q)=0\iff q=0\).

**Context.** Native quotient zero is original operator-kernel membership;
the already proved faithful Hom test reflects this actual condition.

Source: derived here. -/
theorem targetCoimageMap_zero_iff [H.Faithful] (e : End Y) (q : Coimage X e) :
    targetCoimageMap H X e q = 0 ↔ q = 0 := by
  obtain ⟨f, rfl⟩ := (postOperator X e).ker.mkQ_surjective q
  rw [targetCoimageMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  exact mapped_postOperator_zero_iff H e f

/-- **Faithfulness makes the actual coimage map injective.**
If \(H\) is faithful, \(Q_H\) is injective on the native Hom coimage.

**Context.** Integer-linear subtraction and the actual zero-reflection
criterion prove injectivity; no expected comparison isomorphism is assumed.

Source: derived here. -/
theorem targetCoimageMap_injective [H.Faithful] (e : End Y) :
    Function.Injective (targetCoimageMap H X e) := by
  intro q q' h
  apply sub_eq_zero.mp
  apply (targetCoimageMap_zero_iff H e (q - q')).mp
  rw [map_sub, h, sub_self]

/-- **Fullness gives actual representative lifts for the coimage map.**
If \(H\) is full, then \(Q_H\) is surjective.

**Context.** A native Hom preimage of the target representative supplies
the source class. No natural coefficient lift or objectwise expected outcome is used.

Source: derived here. -/
theorem targetCoimageMap_surjective [H.Full] (e : End Y) :
    Function.Surjective (targetCoimageMap H X e) := by
  intro q
  obtain ⟨f, rfl⟩ := (postOperator (H.obj X) (H.mapEndRingHom Y e)).ker.mkQ_surjective q
  refine ⟨Submodule.Quotient.mk (H.preimage f), ?_⟩
  rw [targetCoimageMap_mk, H.map_preimage]

/-- **A full faithful actual target functor earns a coimage equivalence.**
The map \([f]\mapsto[H(f)]\) is a linear equivalence of the two native coimages.

**Context.** Its injectivity and surjectivity have been proved from the
actual functor properties. The native linear-equivalence constructor is reused.

Source: derived here. -/
def targetCoimageEquiv [H.Full] [H.Faithful] (X : E) (e : End Y) :
    Coimage X e ≃ₗ[ℤ] Coimage (H.obj X) (H.mapEndRingHom Y e) :=
  LinearEquiv.ofBijective (targetCoimageMap H X e)
    ⟨targetCoimageMap_injective H e, targetCoimageMap_surjective H e⟩

/-- **The native operator-range chart commutes with actual target transport.**
The range element of \(Q_H(q)\) has underlying Hom morphism equal to
\(H\) of the range element of \(q\).

**Context.** Both charts are the existing native first-isomorphism theorem;
their equality retains the original source Hom representative and operator.

Source: derived here. -/
theorem targetCoimageMap_rangeChart (e : End Y) (q : Coimage X e) :
    ((postOperator (H.obj X) (H.mapEndRingHom Y e)).quotKerEquivRange
      (targetCoimageMap H X e q) : H.obj X ⟶ H.obj Y) =
      H.map ((postOperator X e).quotKerEquivRange q : X ⟶ Y) := by
  obtain ⟨f, rfl⟩ := (postOperator X e).ker.mkQ_surjective q
  change postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map f) = H.map (postOperator X e f)
  exact (map_postOperator H e f).symm

end MathlibExt.EndHom
