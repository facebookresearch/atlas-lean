/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutingLiftObstruction

/-!
# Source naturality of commuting points and their obstruction

Let C be preadditive, let s split S, and fix two row endomorphisms f,g.
All source objects P,Q,R are arbitrary objects of C. A morphism u:Q→P
precomposes the first and middle commuting points and the last endpoints.
It also maps the first-commutator image at P into that at Q, and therefore
induces a native additive quotient map on their cokernels.

The resulting squares with the first inclusion, last endpoint and
obstruction commute literally under precomposition. These are source
naturality laws for the earned commuting-lift row, with no assumption
that Hom(P,-) is exact and no projective-source restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C] {S : ShortComplex C}

/-- Precomposition acts additively on middle commuting points.
For \(u:Q\to P\), \(u^*:K_2(P)\to K_2(Q)\) is \(x\mapsto u\star x\).

Source: derived here. -/
def commutingPointPrecompose (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    commutingPointSubgroup f g P →+ commutingPointSubgroup f g Q where
  toFun x := ⟨u ≫ x.val, commutingPointSubgroup_precompose f g u x.property⟩
  map_zero' := by
    apply Subtype.ext
    exact Limits.comp_zero _
  map_add' x z := by
    apply Subtype.ext
    exact Preadditive.comp_add _ _ _ _ _ _

/-- Precomposition acts additively on first commuting points.
The map \(u^*:K_1(P)\to K_1(Q)\) sends \(a\) to \(u\star a\).

Source: derived here. -/
def firstCommutingPointPrecompose (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    firstCommutingPointSubgroup f g P →+ firstCommutingPointSubgroup f g Q where
  toFun a := ⟨u ≫ a.val, by
    change (u ≫ a.val) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) = 0
    rw [Category.assoc, a.property, Limits.comp_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact Limits.comp_zero _
  map_add' a b := by
    apply Subtype.ext
    exact Preadditive.comp_add _ _ _ _ _ _

/-- The first inclusion commutes with source precomposition.
\(u^*\circ i_P=i_Q\circ u^*\).

Source: derived here. -/
theorem commutingPointFirstMap_precompose
    (s : S.Splitting) (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    (commutingPointPrecompose f g u).comp (commutingPointFirstMap s f g P) =
      (commutingPointFirstMap s f g Q).comp (firstCommutingPointPrecompose f g u) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  change u ≫ (a.val ≫ S.f) = (u ≫ a.val) ≫ S.f
  exact (Category.assoc _ _ _).symm

/-- The last endpoint commutes with source precomposition.
\(u^*(p_Px)=p_Q(u^*x)\).

Source: derived here. -/
theorem commutingPointLastMap_precompose
    (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    (Preadditive.leftComp S.X₃ u).comp (commutingPointLastMap f g P) =
      (commutingPointLastMap f g Q).comp (commutingPointPrecompose f g u) := by
  apply AddMonoidHom.ext
  intro x
  exact (Category.assoc _ _ _).symm

/-- The first-commutator image is stable under source precomposition.
For \(A_P(a)=a\star(f_1g_1-g_1f_1)\), \(u^*(\operatorname{im}A_P)\subseteq
\operatorname{im}A_Q\).

Source: derived here. -/
theorem firstCommutatorRange_precompose
    (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    (Preadditive.rightComp P (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range ≤
      (Preadditive.rightComp Q (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range.comap
        (Preadditive.leftComp S.X₁ u) := by
  rintro z ⟨a, rfl⟩
  exact ⟨u ≫ a, Category.assoc _ _ _⟩

/-- The native quotient map induced by source precomposition.
\(\bar u^*:\operatorname{coker}A_P\to\operatorname{coker}A_Q\) sends
\([z]\) to \([u\star z]\), using the proved range containment.

Source: derived here. -/
def commutingObstructionPrecompose (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P) :
    (P ⟶ S.X₁) ⧸ (Preadditive.rightComp P
        (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range →+
      (Q ⟶ S.X₁) ⧸ (Preadditive.rightComp Q
        (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range :=
  QuotientAddGroup.map _ _ (Preadditive.leftComp S.X₁ u)
    (firstCommutatorRange_precompose f g u)

/-- The obstruction is natural in the source object.
\(\bar u^*\omega_P(y)=\omega_Q(u\star y)\).

Source: derived here. -/
theorem commutingLiftObstruction_precompose
    (s : S.Splitting) (f g : S ⟶ S) {P Q : C} (u : Q ⟶ P)
    (y : P ⟶ S.X₃) :
    commutingObstructionPrecompose f g u (commutingLiftObstruction s f g P y) =
      commutingLiftObstruction s f g Q (u ≫ y) := by
  change ((u ≫ (y ≫ (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)))) :
    (Q ⟶ S.X₁) ⧸ (Preadditive.rightComp Q
      (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range) = _
  rw [← Category.assoc]
  rfl

/-- Identity precomposition is the identity on commuting points.
\((1_P)^*=1_{K_2(P)}\).

Source: derived here. -/
theorem commutingPointPrecompose_id (f g : S ⟶ S) (P : C) :
    commutingPointPrecompose f g (𝟙 P) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact Category.id_comp _

/-- The middle commuting-point maps compose contravariantly.
For \(v:R\to Q\), \(v^*\circ u^*=(v\star u)^*\).

Source: derived here. -/
theorem commutingPointPrecompose_comp
    (f g : S ⟶ S) {P Q R : C} (u : Q ⟶ P) (v : R ⟶ Q) :
    (commutingPointPrecompose f g v).comp (commutingPointPrecompose f g u) =
      commutingPointPrecompose f g (v ≫ u) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

end CategoryTheory.ShortComplex.Splitting
