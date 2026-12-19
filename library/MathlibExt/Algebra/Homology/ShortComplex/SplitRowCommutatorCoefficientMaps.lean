/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplitRowCommutingLiftObstruction

/-!
# Additive coefficient maps on the commuting-lift row

Let H:C→D be additive, with C,D preadditive in independent object and hom
universes. A splitting s of S maps to its native additive image s.map H.
The actual map H on each hom group sends first and middle commuting
points to the corresponding groups for the two mapped row actions.

The first-commutator image maps into the corresponding image in D. The
native quotient map therefore transports the last-endpoint obstruction,
and the first and last maps form literal commuting squares. Additivity
supplies these maps; no exactness, flatness, faithfulness or global
preservation of kernels is required. The final criterion identifies the
two original coordinate expressions whose images detect commutation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Splitting

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {S : ShortComplex C} (H : C ⥤ D) [H.Additive]

/-- An additive functor sends a commuting middle point to a commuting mapped point.
\(x\mapsto H(x):K_2(P)\to K_2^H(H(P))\).

Source: derived here. -/
def commutingPointCoefficientMap (f g : S ⟶ S) (P : C) :
    commutingPointSubgroup f g P →+
      commutingPointSubgroup (H.mapShortComplex.map f) (H.mapShortComplex.map g)
        (H.obj P) where
  toFun x := ⟨H.map x.val, by
    change H.map x.val ≫
      (H.map f.τ₂ ≫ H.map g.τ₂ - H.map g.τ₂ ≫ H.map f.τ₂) = 0
    have hx : x.val ≫ (f.τ₂ ≫ g.τ₂ - g.τ₂ ≫ f.τ₂) = 0 := x.property
    simpa only [H.map_comp, H.map_sub, H.map_zero] using congrArg H.map hx⟩
  map_zero' := by
    apply Subtype.ext
    exact H.map_zero _ _
  map_add' x z := by
    apply Subtype.ext
    exact H.map_add

/-- The first commuting-point coefficient map is the restricted actual map on homs.
\(a\mapsto H(a):K_1(P)\to K_1^H(H(P))\).

Source: derived here. -/
def firstCommutingPointCoefficientMap (f g : S ⟶ S) (P : C) :
    firstCommutingPointSubgroup f g P →+
      firstCommutingPointSubgroup (H.mapShortComplex.map f) (H.mapShortComplex.map g)
        (H.obj P) where
  toFun a := ⟨H.map a.val, by
    change H.map a.val ≫
      (H.map f.τ₁ ≫ H.map g.τ₁ - H.map g.τ₁ ≫ H.map f.τ₁) = 0
    have ha : a.val ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) = 0 := a.property
    simpa only [H.map_comp, H.map_sub, H.map_zero] using congrArg H.map ha⟩
  map_zero' := by
    apply Subtype.ext
    exact H.map_zero _ _
  map_add' a b := by
    apply Subtype.ext
    exact H.map_add

/-- The first inclusion commutes with additive coefficient transport.
\(H_*\circ i_P=i^H_{H(P)}\circ H_*\).

Source: derived here. -/
theorem commutingPointFirstMap_coefficient
    (s : S.Splitting) (f g : S ⟶ S) (P : C) :
    (commutingPointCoefficientMap H f g P).comp (commutingPointFirstMap s f g P) =
      (commutingPointFirstMap (s.map H)
        (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.obj P)).comp
          (firstCommutingPointCoefficientMap H f g P) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  change H.map (a.val ≫ S.f) = H.map a.val ≫ H.map S.f
  exact H.map_comp _ _

/-- The last endpoint commutes with coefficient transport.
\(H(p_Px)=p^H_{H(P)}(H_*x)\).

Source: derived here. -/
theorem commutingPointLastMap_coefficient (f g : S ⟶ S) (P : C) :
    (H.mapAddHom : (P ⟶ S.X₃) →+ _).comp (commutingPointLastMap f g P) =
      (commutingPointLastMap (H.mapShortComplex.map f) (H.mapShortComplex.map g)
        (H.obj P)).comp (commutingPointCoefficientMap H f g P) := by
  apply AddMonoidHom.ext
  intro x
  exact H.map_comp _ _

/-- Additivity and composition give the containment needed by the native quotient map.
\(H(\operatorname{im}A_P)\subseteq\operatorname{im}A^H_{H(P)}\).

Source: derived here. -/
theorem firstCommutatorRange_coefficient (f g : S ⟶ S) (P : C) :
    (Preadditive.rightComp P (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range ≤
      (Preadditive.rightComp (H.obj P)
        (H.map f.τ₁ ≫ H.map g.τ₁ - H.map g.τ₁ ≫ H.map f.τ₁)).range.comap
          (H.mapAddHom : (P ⟶ S.X₁) →+ _) := by
  rintro z ⟨a, rfl⟩
  refine ⟨H.map a, ?_⟩
  change H.map a ≫ (H.map f.τ₁ ≫ H.map g.τ₁ - H.map g.τ₁ ≫ H.map f.τ₁) =
    H.map (a ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁))
  rw [H.map_comp, H.map_sub, H.map_comp, H.map_comp]

/-- The coefficient quotient map uses the proved first-commutator range containment.
\(\bar H_P:\operatorname{coker}A_P\to\operatorname{coker}A^H_{H(P)}\)
sends \([z]\) to \([H(z)]\).

Source: derived here. -/
def commutingObstructionCoefficientMap (f g : S ⟶ S) (P : C) :
    (P ⟶ S.X₁) ⧸ (Preadditive.rightComp P
        (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁)).range →+
      (H.obj P ⟶ H.obj S.X₁) ⧸ (Preadditive.rightComp (H.obj P)
        (H.map f.τ₁ ≫ H.map g.τ₁ - H.map g.τ₁ ≫ H.map f.τ₁)).range :=
  QuotientAddGroup.map _ _ (H.mapAddHom : (P ⟶ S.X₁) →+ _)
    (firstCommutatorRange_coefficient H f g P)

/-- The obstruction is compatible with the actual additive coefficient map.
\(\bar H_P(\omega_P(y))=\omega^H_{H(P)}(H(y))\).

Source: derived here. -/
theorem commutingLiftObstruction_coefficient
    (s : S.Splitting) (f g : S ⟶ S) (P : C) (y : P ⟶ S.X₃) :
    commutingObstructionCoefficientMap H f g P (commutingLiftObstruction s f g P y) =
      commutingLiftObstruction (s.map H)
        (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.obj P) (H.map y) := by
  have hd : H.map (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) =
      sourceDefect (s.map H) (s.map H)
        (H.mapShortComplex.map f ≫ H.mapShortComplex.map g) -
      sourceDefect (s.map H) (s.map H)
        (H.mapShortComplex.map g ≫ H.mapShortComplex.map f) := by
    rw [H.map_sub, map_sourceDefect, map_sourceDefect,
      H.mapShortComplex.map_comp, H.mapShortComplex.map_comp]
  change ((H.map (y ≫
    (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)))) :
      (H.obj P ⟶ H.obj S.X₁) ⧸ (Preadditive.rightComp (H.obj P)
        (H.map f.τ₁ ≫ H.map g.τ₁ - H.map g.τ₁ ≫ H.map f.τ₁)).range) = _
  rw [H.map_comp, hd]
  rfl

/-- Commutation after an additive coefficient functor is detected by two original
coordinate images. It holds exactly when \(H(aA+y(d_{fg}-d_{gf}))=0\) and
\(H(y(q_fq_g-q_gq_f))=0\), for \(a=x\star s.r\), \(y=x\star S.g\).
This allows loss of an original obstruction; no faithfulness is imposed.

Source: derived here. -/
theorem mapped_point_actions_commute_iff_coordinates
    (s : S.Splitting) (f g : S ⟶ S) {P : C} (x : P ⟶ S.X₂) :
    H.map ((x ≫ f.τ₂) ≫ g.τ₂) = H.map ((x ≫ g.τ₂) ≫ f.τ₂) ↔
      H.map ((x ≫ s.r) ≫ (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) +
        (x ≫ S.g) ≫
          (sourceDefect s s f ≫ g.τ₁ + f.τ₃ ≫ sourceDefect s s g -
            (sourceDefect s s g ≫ f.τ₁ + g.τ₃ ≫ sourceDefect s s f))) = 0 ∧
      H.map ((x ≫ S.g) ≫ (f.τ₃ ≫ g.τ₃ - g.τ₃ ≫ f.τ₃)) = 0 := by
  have h := point_actions_commute_iff_coordinates (s.map H)
    (H.mapShortComplex.map f) (H.mapShortComplex.map g) (H.map x)
  change (H.map x ≫ H.map f.τ₂) ≫ H.map g.τ₂ =
      (H.map x ≫ H.map g.τ₂) ≫ H.map f.τ₂ ↔ _ at h
  simpa only [← map_sourceDefect H s s f, ← map_sourceDefect H s s g,
    ← H.map_comp, ← H.map_sub, ← H.map_add] using h

/-- Commutation of the mapped row actions is detected by three original images.
It is equivalent to \(H(f_1g_1-g_1f_1)=0\), \(H(f_3g_3-g_3f_3)=0\), and
\(H(d_{fg}-d_{gf})=0\). These are actual coordinate images, not an assumed
faithfulness condition or a supplied mapped-commutation conclusion.

Source: derived here. -/
theorem mapped_endomorphisms_commute_iff_coordinates
    (s : S.Splitting) (f g : S ⟶ S) :
    H.mapShortComplex.map f ≫ H.mapShortComplex.map g =
      H.mapShortComplex.map g ≫ H.mapShortComplex.map f ↔
      H.map (f.τ₁ ≫ g.τ₁ - g.τ₁ ≫ f.τ₁) = 0 ∧
      H.map (f.τ₃ ≫ g.τ₃ - g.τ₃ ≫ f.τ₃) = 0 ∧
      H.map (sourceDefect s s (f ≫ g) - sourceDefect s s (g ≫ f)) = 0 := by
  have h := endomorphisms_commute_iff_coordinates (s.map H)
    (H.mapShortComplex.map f) (H.mapShortComplex.map g)
  rw [← sourceDefect_comp, ← sourceDefect_comp] at h
  rw [← H.mapShortComplex.map_comp, ← H.mapShortComplex.map_comp,
    ← map_sourceDefect H, ← map_sourceDefect H] at h
  change _ ↔ H.map f.τ₁ ≫ H.map g.τ₁ = H.map g.τ₁ ≫ H.map f.τ₁ ∧
    H.map f.τ₃ ≫ H.map g.τ₃ = H.map g.τ₃ ≫ H.map f.τ₃ ∧ _ at h
  simpa only [← H.map_comp, H.map_sub, sub_eq_zero] using h

end CategoryTheory.ShortComplex.Splitting
