/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientHomLinear
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientCentralizers
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso

/-!
# Derived transport of actual coefficient centralizers

Native right derivation preserves coefficient addition and composition.
Consequently it transports the actual commutator to the commutator of the
derived coefficients, sends commuting maps to commuting maps, and respects
the ordered conjugation by an actual natural isomorphism. The comparison
uses the original native derived assignment at every degree.

These statements concern endomorphisms of additive coefficient functors;
they do not posit scalar linearity over a noncommutative ring. The derived
centralizer and Hom probes use the canonical integer-linear hom groups.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace MathlibExt.DerivedCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {F G : C ⥤ E} [F.Additive] [G.Additive]

/-- **Native derivation preserves the actual coefficient commutator.**
For \(a,e:F\Rightarrow F\), the equation is
\(R^n(ae-ea)=R^n(a)R^n(e)-R^n(e)R^n(a)\), with categorical order retained.

**Context.** The original functor is additive, the categories abelian,
and the source has native injective resolutions. The proved coefficient
linear map and native coefficient-composition theorem earn the equality.

Source: derived here. -/
theorem nativeRightDerived_commutator (n : ℕ) (e a : F ⟶ F) :
    NatTrans.rightDerived (CoefficientHom.commutatorLinear e a) n =
      CoefficientHom.commutatorLinear (NatTrans.rightDerived e n)
        (NatTrans.rightDerived a n) := by
  change NatTrans.rightDerived (a ≫ e - e ≫ a) n =
    NatTrans.rightDerived a n ≫ NatTrans.rightDerived e n -
      NatTrans.rightDerived e n ≫ NatTrans.rightDerived a n
  rw [nativeRightDerived_sub, NatTrans.rightDerived_comp, NatTrans.rightDerived_comp]

/-- **Native derived coefficients preserve centralizer membership.**
If \(a\gg e=e\gg a\), then \(R^na\gg R^ne=R^ne\gg R^na\).

**Context.** All objects and coefficient maps are the native derived ones;
no expected comparison isomorphism or assumed zero-commutator outcome occurs.

Source: derived here. -/
theorem nativeRightDerived_mem_centralizer (n : ℕ) (e a : F ⟶ F)
    (ha : a ∈ CoefficientHom.coefficientCentralizer e) :
    NatTrans.rightDerived a n ∈
      CoefficientHom.coefficientCentralizer (NatTrans.rightDerived e n) := by
  rw [CoefficientHom.mem_coefficientCentralizer_iff] at ha ⊢
  rw [← NatTrans.rightDerived_comp, ha, NatTrans.rightDerived_comp]

/-- **Native derived centralizer membership gives actual component Hom equations.**
For \(a\in Z(e)\), every \(f:U\to R^nF(X)\) satisfies
\(f\gg(R^na)_X\gg(R^ne)_X=f\gg(R^ne)_X\gg(R^na)_X\).

**Context.** \(U\) and \(X\) are arbitrary; neither is assumed
finite projective, injective, or flat. The equation is an actual Hom test.

Source: derived here. -/
theorem nativeRightDerived_centralizer_source_tests (n : ℕ) (e a : F ⟶ F)
    (ha : a ∈ CoefficientHom.coefficientCentralizer e) (X : C) (U : E)
    (f : U ⟶ (F.rightDerived n).obj X) :
    f ≫ ((NatTrans.rightDerived a n).app X ≫ (NatTrans.rightDerived e n).app X) =
      f ≫ ((NatTrans.rightDerived e n).app X ≫ (NatTrans.rightDerived a n).app X) := by
  rw [CoefficientHom.component_commutes_of_mem_coefficientCentralizer
    (NatTrans.rightDerived e n) (NatTrans.rightDerived a n)
    (nativeRightDerived_mem_centralizer n e a ha) X]

/-- **Native derived coefficient conjugation retains the original conjugate.**
For an actual \(s:F\cong G\), one has
\(R^n(s^{-1}as)=(R^ns)^{-1}(R^na)(R^ns)\).

**Context.** The isomorphism is the one just constructed from its original
maps; the equation uses only native preservation of coefficient composition.

Source: derived here. -/
theorem nativeRightDerived_conjugate (s : F ≅ G) (n : ℕ) (a : F ⟶ F) :
    NatTrans.rightDerived (CoefficientHom.coefficientConjugateLinear s a) n =
      CoefficientHom.coefficientConjugateLinear (NatIso.rightDerived s n)
        (NatTrans.rightDerived a n) := by
  change NatTrans.rightDerived ((s.inv ≫ a) ≫ s.hom) n =
    (NatTrans.rightDerived s.inv n ≫ NatTrans.rightDerived a n) ≫
      NatTrans.rightDerived s.hom n
  rw [NatTrans.rightDerived_comp, NatTrans.rightDerived_comp]

/-- **An original intertwiner transports derived centralizer membership.**
From \(e\gg s=s\gg d\) and \(a\in Z(e)\), one obtains
\((R^ns)^{-1}(R^na)(R^ns)\in Z(R^nd)\) in each native derived degree.

**Context.** The given isomorphism and coefficient maps are retained,
and the source and target functors are additive. No commutativity of an
underlying module ring is used.

Source: derived here. -/
theorem nativeRightDerived_conjugate_mem_centralizer (s : F ≅ G)
    (e a : F ⟶ F) (d : G ⟶ G) (hs : e ≫ s.hom = s.hom ≫ d)
    (ha : a ∈ CoefficientHom.coefficientCentralizer e) (n : ℕ) :
    CoefficientHom.coefficientConjugateLinear (NatIso.rightDerived s n)
      (NatTrans.rightDerived a n) ∈
        CoefficientHom.coefficientCentralizer (NatTrans.rightDerived d n) := by
  apply CoefficientHom.conjugate_mem_coefficientCentralizer
    (NatIso.rightDerived s n) (NatTrans.rightDerived e n)
    (NatTrans.rightDerived a n) (NatTrans.rightDerived d n)
  · exact NatIso.rightDerived_hom_naturality s s e d hs n
  · exact nativeRightDerived_mem_centralizer n e a ha

end MathlibExt.DerivedCoefficient
