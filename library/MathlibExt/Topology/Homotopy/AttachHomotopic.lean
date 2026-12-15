/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import MathlibExt.Topology.Homotopy.Cofibration
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.CompactOpen

/-!
# Homotopic attaching maps

For an inclusion with the homotopy extension property, changing the attaching map by a
homotopy leaves the adjunction space homotopy equivalent relative to the old space. Both
endpoint attachments retract from the attachment along the whole homotopy.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  Proposition 0.18, p. 16. Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits ContinuousMap Set Topology
open scoped unitInterval

noncomputable section

universe u

namespace Topology.AttachingHomotopy

variable {X Y P M : TopCat.{u}} {A : Set X}

private abbrev ind (A : Set X) : TopCat.of A ⟶ X := TopCat.ofHom (subtypeVal A)
private abbrev side (A : Set X) : TopCat.of (I × A) ⟶ TopCat.of (I × X) :=
  TopCat.ofHom ((ContinuousMap.id I).prodMap (subtypeVal A))

-- Glue a time-parametrized family with a stationary Y leg by currying into the path space.
private theorem glue_homotopy {D U V W Z : TopCat.{u}} {a : D ⟶ U} {b : D ⟶ V}
    {j : U ⟶ W} {k : V ⟶ W} (sq : IsPushout a b j k) (H : C(I × U, Z)) (v : V ⟶ Z)
    (h : ∀ t d, H (t, a d) = v (b d)) :
    ∃ L : C(I × W, Z), (∀ t z, L (t, j z) = H (t, z)) ∧ ∀ t z, L (t, k z) = v z := by
  let l : U ⟶ TopCat.of C(I, Z) := TopCat.ofHom ((H.comp prodSwap).curry)
  let r : V ⟶ TopCat.of C(I, Z) := TopCat.ofHom ((ContinuousMap.const' (X := I)).comp v.hom)
  have e : a ≫ l = b ≫ r := ConcreteCategory.hom_ext _ _ fun d ↦ ContinuousMap.ext fun t ↦ h t d
  let F := sq.desc l r e
  exact ⟨F.hom.uncurry.comp prodSwap,
    fun t z ↦ DFunLike.congr_fun (ConcreteCategory.congr_hom (sq.inl_desc l r e) z) t,
    fun t z ↦ DFunLike.congr_fun (ConcreteCategory.congr_hom (sq.inr_desc l r e) z) t⟩

-- A single endpoint attachment is a retract of the attachment along the whole track.
-- The time homeomorphism lets the same construction start from either end.
private theorem endpoint {a : TopCat.of A ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}
    (sq : IsPushout (ind A) a j k)
    (hA : A.HasHomotopyExtensionProperty.{u, u})
    {F : TopCat.of (I × A) ⟶ Y} {J : TopCat.of (I × X) ⟶ M} {K : Y ⟶ M}
    (sm : IsPushout (side A) F J K) (θ : I ≃ₜ I) (hθ : ∀ z : A, F (θ 0, z) = a z) :
    ∃ (i : P ⟶ M) (r : M ⟶ P), (∀ z : X, i (j z) = J (θ 0, z)) ∧
      k ≫ i = K ∧ K ≫ r = k ∧ i ≫ r = 𝟙 P ∧
      (ContinuousMap.id M).HomotopicRel (r ≫ i).hom (range i) := by
  let j₀ : X ⟶ M := TopCat.ofHom (J.hom.comp
    ⟨fun z ↦ (θ 0, z), continuous_const.prodMk continuous_id⟩)
  have hj (t : I) (z : A) : J (t, z.val) = K (F (t, z)) := ConcreteCategory.congr_hom sm.w (t, z)
  have hj₀ : ind A ≫ j₀ = a ≫ K := ConcreteCategory.hom_ext _ _ fun z ↦
    (hj (θ 0) z).trans (congrArg K (hθ z))
  let i := sq.desc j₀ K hj₀
  have hi (z : X) : i (j z) = J (θ 0, z) := ConcreteCategory.congr_hom (sq.inl_desc ..) z
  have hik (z : Y) : i (k z) = K z := ConcreteCategory.congr_hom (sq.inr_desc ..) z
  -- Extending into this fiber product keeps the endpoint retraction synchronized with a
  -- map of the cylinder to itself; no closedness assumption on A is used in gluing.
  let B := {p : P × (I × X) // i p.1 = J p.2}
  let u₀ : C(X, B) := ⟨fun z ↦ ⟨(j z, (θ 0, z)), hi z⟩,
    (j.hom.continuous.prodMk (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let uA : C(I × A, B) := ⟨fun p ↦ ⟨(k (F (θ p.1, p.2)), (θ p.1, p.2.val)),
    (hik _).trans (hj _ _).symm⟩, by fun_prop⟩
  obtain ⟨T, h₀, hS⟩ := hA B u₀ uA (fun z ↦ Subtype.ext (Prod.ext
    ((congrArg k (hθ z)).trans (ConcreteCategory.congr_hom sq.w z).symm) rfl))
  let E : C(I × X, B) := T.comp ((ContinuousMap.ofClass θ.symm).prodMap (ContinuousMap.id X))
  have e₀ (z : X) : E (θ 0, z) = u₀ z := by
    change T (θ.symm (θ 0), z) = _; rw [θ.symm_apply_apply, h₀]
  have eA (t : I) (z : A) : (E (t, z.val)).val = (k (F (t, z)), (t, z.val)) := by
    change (T (θ.symm t, z.val)).val = _
    rw [hS _ z]; dsimp [uA]; rw [θ.apply_symm_apply]
  have ce : Continuous (fun z : I × X ↦ (E z).val) := continuous_subtype_val.comp E.continuous
  let rX : TopCat.of (I × X) ⟶ P := TopCat.ofHom ⟨fun z ↦ (E z).val.1, ce.fst⟩
  have hrX : side A ≫ rX = F ≫ k :=
    ConcreteCategory.hom_ext _ _ fun p ↦ congrArg Prod.fst (eA p.1 p.2)
  let r := sm.desc rX k hrX
  have hrJ (p : I × X) : r (J p) = (E p).val.1 := ConcreteCategory.congr_hom (sm.inl_desc ..) p
  have hrK (z : Y) : r (K z) = k z := ConcreteCategory.congr_hom (sm.inr_desc ..) z
  have hr₀ (z : X) : r (J (θ 0, z)) = j z := (hrJ _).trans (congrArg (fun p : B ↦ p.val.1) (e₀ z))
  refine ⟨i, r, hi, sq.inr_desc .., sm.inr_desc .., ?_, ?_⟩
  · apply sq.hom_ext
    · exact ConcreteCategory.hom_ext _ _ fun z ↦ (congrArg r (hi z)).trans (hr₀ z)
    · exact ConcreteCategory.hom_ext _ _ fun z ↦ (congrArg r (hik z)).trans (hrK z)
  · let time (v t : I) := θ (Icc.convexComb 0 (θ.symm t) v)
    let D : C(I × (I × X), M) := ⟨fun p ↦ J
      (Icc.convexComb p.2.1 (E p.2).val.2.1 p.1, (E (time p.1 p.2.1, p.2.2)).val.2.2), by
        apply J.hom.continuous.comp
        apply Continuous.prodMk
        · exact Icc.continuous_convexComb_prod.comp
            (continuous_snd.fst.prodMk ((ce.snd.fst.comp continuous_snd).prodMk continuous_fst))
        · apply ce.snd.snd.comp
          apply Continuous.prodMk _ continuous_snd.snd
          exact θ.continuous.comp (Icc.continuous_convexComb_prod.comp
            (continuous_const.prodMk ((θ.symm.continuous.comp continuous_snd.fst).prodMk
              continuous_fst)))⟩
    have dA (v : I) (p : I × A) : D (v, side A p) = K (F p) := by
      obtain ⟨t, z⟩ := p
      change J (Icc.convexComb t (E (t, z.val)).val.2.1 v, (E (time v t, z.val)).val.2.2) = _
      rw [eA t z, eA _ z, Icc.convexComb_eq]; exact hj t z
    obtain ⟨L, lJ, lK⟩ := glue_homotopy sm D K dA
    refine ⟨{ toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro w
      rcases Types.eq_or_eq_of_isPushout (sm.map (forget TopCat)) w with ⟨p, rfl⟩ | ⟨z, rfl⟩
      · refine (lJ 0 p).trans ?_
        change J (Icc.convexComb _ _ 0, (E (time 0 p.1, p.2)).val.2.2) = J p
        simp [time, e₀, u₀]
      · exact lK 0 z
    · intro w
      rcases Types.eq_or_eq_of_isPushout (sm.map (forget TopCat)) w with ⟨p, rfl⟩ | ⟨z, rfl⟩
      · refine (lJ 1 p).trans ?_
        change J (Icc.convexComb _ _ 1, (E (time 1 p.1, p.2)).val.2.2) = i (r (J p))
        simp only [Icc.convexComb_one, time, θ.apply_symm_apply, hrJ]; exact (E p).2.symm
      · exact (lK 1 z).trans (((congrArg i (hrK z)).trans (hik z)).symm)
    · rintro v _ ⟨p, rfl⟩
      rcases Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) p with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · change L (v, i (j x)) = i (j x); rw [hi, lJ]
        change J (Icc.convexComb (θ 0) (E (θ 0, x)).val.2.1 v,
          (E (time v (θ 0), x)).val.2.2) = J (θ 0, x)
        simp [time, e₀, u₀]
      · change L (v, i (k y)) = i (k y); rw [hik, lK]

/-- **An endpoint attachment retracts from the attachment along a homotopy.** Let $A\subseteq X$
have the homotopy extension property, and let $H:I\times A\to Y$ be continuous. Form the two
pushouts $P=Y\cup_{H(0,-)}X$ and $M=Y\cup_H(I\times X)$. The map $i:P\to M$ induced by the
bottom face and the identity on $Y$ has a retraction $r:M\to P$. The composite $ir$ is
homotopic to the identity of $M$ by a homotopy fixed on all of $i(P)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 0.18, p. 16, for CW pairs; here the homotopy extension
property of the inclusion suffices. -/
theorem exists_endpoint_deformation {a : TopCat.of A ⟶ Y} {j : X ⟶ P} {k : Y ⟶ P}
    (sq : IsPushout (TopCat.ofHom (subtypeVal A)) a j k)
    (hA : A.HasHomotopyExtensionProperty.{u, u})
    {F : TopCat.of (I × A) ⟶ Y} {J : TopCat.of (I × X) ⟶ M} {K : Y ⟶ M}
    (sm : IsPushout (TopCat.ofHom ((ContinuousMap.id I).prodMap (subtypeVal A))) F J K)
    (h₀ : ∀ z : A, F (0, z) = a z) :
    ∃ (i : P ⟶ M) (r : M ⟶ P), (∀ z : X, i (j z) = J (0, z)) ∧
      k ≫ i = K ∧ K ≫ r = k ∧ i ≫ r = 𝟙 P ∧
      (ContinuousMap.id M).HomotopicRel (r ≫ i).hom (range i) :=
  endpoint sq hA sm (Homeomorph.refl I) h₀

-- Pull a deformation of the common attachment back to the other endpoint, keeping Y fixed.
private theorem sandwich {Q : TopCat.{u}} {k : Y ⟶ P} {l : Y ⟶ Q} {K : Y ⟶ M}
    (i : P ⟶ M) (r : M ⟶ P) (j : Q ⟶ M) (s : M ⟶ Q) (hi : k ≫ i = K) (hj : l ≫ j = K)
    (hr : i ≫ r = 𝟙 P) (H : (ContinuousMap.id M).HomotopicRel (s ≫ j).hom (range j)) :
    ((j ≫ r).hom.comp (i ≫ s).hom).HomotopicRel (ContinuousMap.id P) (range k) := by
  obtain ⟨L⟩ := H.symm
  refine ⟨{ toFun p := r (L (p.1, i p.2))
            continuous_toFun := by fun_prop
            map_zero_left := fun z ↦ congrArg r (L.apply_zero (i z))
            map_one_left := fun z ↦ (congrArg r (L.apply_one (i z))).trans
              (ConcreteCategory.congr_hom hr z)
            prop' := ?_ }⟩
  rintro t _ ⟨y, rfl⟩
  have e : i (k y) = j (l y) := ConcreteCategory.congr_hom (hi.trans hj.symm) y
  exact congrArg r (L.eq_fst t ⟨l y, e.symm⟩)

/-- **Homotopic attaching maps give equivalent adjunction spaces relative to the old space.**
Let $A\subseteq X$ have the homotopy extension property. For homotopic maps $f,g:A\to Y$, the
pushouts $P=Y\cup_f X$ and $Q=Y\cup_g X$ are homotopy equivalent. Both directions carry the
canonical copy of each $y\in Y$ to the same $y$ in the other attachment. The two inverse
homotopies fix these copies pointwise throughout.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 0.18, p. 16, for a CW pair; the statement here uses only the
homotopy extension property. -/
theorem exists_homotopyEquiv_rel {Q : TopCat.{u}} {f g : TopCat.of A ⟶ Y}
    {j : X ⟶ P} {k : Y ⟶ P} {j' : X ⟶ Q} {k' : Y ⟶ Q}
    (p : IsPushout (TopCat.ofHom (subtypeVal A)) f j k)
    (q : IsPushout (TopCat.ofHom (subtypeVal A)) g j' k')
    (hA : A.HasHomotopyExtensionProperty.{u, u}) (H : f.hom.Homotopic g.hom) :
    ∃ e : HomotopyEquiv P Q, (∀ y, e (k y) = k' y) ∧ (∀ y, e.symm (k' y) = k y) ∧
      (e.invFun.comp e.toFun).HomotopicRel (ContinuousMap.id P) (range k) ∧
      (e.toFun.comp e.invFun).HomotopicRel (ContinuousMap.id Q) (range k') := by
  obtain ⟨L⟩ := H
  let F : TopCat.of (I × A) ⟶ Y := TopCat.ofHom L.toContinuousMap
  have m := IsPushout.of_hasPushout (side A) F
  obtain ⟨i, r, _, hi, hr, hir, D⟩ := endpoint p hA m (Homeomorph.refl I) L.apply_zero
  obtain ⟨j₁, s, _, hj, hs, hjs, D'⟩ := endpoint q hA m unitInterval.symmHomeomorph
    (fun z ↦ (congrArg (fun t ↦ L (t, z)) unitInterval.symm_zero).trans (L.apply_one z))
  have hP := sandwich i r j₁ s hi hj hir D'
  have hQ := sandwich j₁ s i r hj hi hjs D
  let e : HomotopyEquiv P Q := ⟨(i ≫ s).hom, (j₁ ≫ r).hom, hP.homotopic, hQ.homotopic⟩
  refine ⟨e, ?_, ?_, hP, hQ⟩
  · intro y
    exact (congrArg s (ConcreteCategory.congr_hom hi y)).trans (ConcreteCategory.congr_hom hs y)
  · intro y
    exact (congrArg r (ConcreteCategory.congr_hom hj y)).trans (ConcreteCategory.congr_hom hr y)

end Topology.AttachingHomotopy
