/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFTestSections
public import MathlibExt.AlgebraicGeometry.DFLocalFrames
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections

/-!
# Equality and gluing of line sections on tests

Detect equality on a framing open by comparing the two regular coefficients, then
check those coefficients on étale neighborhoods. Restricting the tests to an open
cover also detects equality of pulled sections.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace AlgebraicGeometry.Scheme.Modules.TestSection

universe u v

variable {X Y Z : Scheme.{u}} {L : X.Modules} {p : Y ⟶ X} {q : Z ⟶ X}
  {V U : X.Opens}

/-- Local frames from `exists_isFrameOn_of_pullback_iso_unit` for a line bundle. -/
theorem exists_frame (hL : IsLineBundle L) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(L, U), IsFrameOn s U := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  exact ⟨U, hx, exists_isFrameOn_of_pullback_iso_unit U e⟩

/-- Evaluation of a frame on its domain gives a frame by `frame_localPullbackOn`. -/
theorem frame_eval (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ V) {s : Γ(L, V)} (hs : IsFrameOn s V) :
    IsFrameOn (eval p h s) ⊤ := frame_localPullbackOn p h hs

/-- By `localPullbackOn_res`, restricting to an open containing the test image
does not change evaluation. -/
theorem eval_restrict (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ V) (k : V ≤ U) (s : Γ(L, U)) :
    eval p h (L.presheaf.map (homOfLE k).op s) =
      eval p (fun _ hx => k (h hx)) s := localPullbackOn_res p h k s

private theorem eval_open_injective (L : X.Modules) (V : X.Opens) :
    Function.Injective (eval (L := L) V.ι (U := V) (fun y _ => y.2)) := by
  intro s t e
  unfold eval at e
  rw [← restrict_localPullbackOn, ← restrict_localPullbackOn] at e
  have h := (ConcreteCategory.bijective_of_isIso
    (((restrictFunctorIsoPullback V.ι).hom.app L).app ⊤)).1 e
  have h' := (ConcreteCategory.bijective_of_isIso (L.restrictAppIso V.ι ⊤).inv).1 h
  have hi : IsIso (homOfLE (V.ι_image_le ⊤)) := by
    exact ⟨⟨homOfLE V.ι_image_top.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact (ConcreteCategory.bijective_of_isIso (L.presheaf.map (homOfLE
    (V.ι_image_le ⊤)).op)).1 h'

/-- Two test sections agree if their restrictions agree on every member of an open cover of the
test scheme. -/
theorem eq_of_res {I : Type v} (U : I → Y.Opens) (cov : ∀ y : Y, ∃ i, y ∈ U i)
    {s t : TestSection L p}
    (h : ∀ i, res (U i).ι (rfl : (U i).ι ≫ p = _) s =
      res (U i).ι (rfl : (U i).ι ≫ p = _) t) : s = t := by
  apply eq_of_cover U cov
  intro i V e k
  have hi := (ConcreteCategory.bijective_of_isIso
    ((compare L (U i).ι (p := p) rfl).hom.app ⊤)).1 (h i)
  have he : ((pullback p).obj L).presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op s =
      ((pullback p).obj L).presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op t := by
    apply eval_open_injective
    rw [eval_restrict, eval_restrict]
    exact hi
  rw [← Modules.res_res k le_top, ← Modules.res_res k le_top t, he]

/-- Two sections of a line agree if their evaluations agree on étale neighborhoods
of the points of every test above their domain. -/
theorem ext (hL : IsLineBundle L) {s t : Γ(L, V)}
    (h : ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ V) (y : Y),
      ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
        eval (a ≫ p) (fun _ _ => hp trivial) s = eval (a ≫ p) (fun _ _ => hp trivial) t) :
    s = t := by
  choose U hx b hb using exists_frame hL
  apply eq_of_cover U (fun x => ⟨x, hx x⟩)
  intro i W e k
  have hf := ((hb i).map (homOfLE k)).mono k
  obtain ⟨r, hr⟩ := hf.bijective_self.2 (L.presheaf.map (homOfLE e).op s)
  obtain ⟨u, hu⟩ := hf.bijective_self.2 (L.presheaf.map (homOfLE e).op t)
  suffices r = u by rw [← hr, ← hu, this]
  apply eq_of_evalOn
  intro w
  obtain ⟨Z, a, ha, hw, he⟩ := h W.ι (fun y _ => e y.2) w
  refine ⟨Z, a, ha, hw, ?_⟩
  have hp : ⊤ ≤ (a ≫ W.ι) ⁻¹ᵁ W := fun z _ => (a z).2
  apply (frame_eval _ hp hf).bijective_self.1
  dsimp only at hr hu ⊢
  rw [← eval_smul, ← eval_smul, hr, hu, eval_restrict, eval_restrict]
  exact he


variable (P : ∀ {Y : Scheme.{u}} (p : Y ⟶ X), TestSection L p → Prop)
  (cov : ∀ {Y : Scheme.{u}} (p : Y ⟶ X), ⊤ ≤ p ⁻¹ᵁ V → ∀ y : Y,
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧ ∃ t, P (a ≫ p) t)
  (stable : ∀ {Y Z : Scheme.{u}} {p : Y ⟶ X} {s}, P p s → ∀ a : Z ⟶ Y,
    P (a ≫ p) (res a rfl s))
  (uniq : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t}, P p s → P p t → s = t)

include cov stable uniq in
private theorem glue_framed (h : U ≤ V) {b : Γ(L, U)} (hb : IsFrameOn b U) :
    ∃ s : Γ(L, U), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ U)
      (t : TestSection L p), P p t → eval p hp s = t := by
  let Q {Y : Scheme.{u}} (p : Y ⟶ X) (r : Γ(Y, ⊤)) :=
    ∃ hp : ⊤ ≤ p ⁻¹ᵁ U, P p (r • eval p hp b)
  suffices ∃ r : Γ(X, U), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ U)
      (a : Γ(Y, ⊤)), Q p a → p.evalOn U hp r = a by
    obtain ⟨r, hr⟩ := this
    refine ⟨r • b, fun {Y} p hp t ht => ?_⟩
    obtain ⟨a, rfl⟩ := (frame_eval p hp hb).bijective_self.2 t
    rw [eval_smul, hr p hp a ⟨hp, ht⟩]
  apply exists_etale_functionOn U Q
  · intro x
    obtain ⟨Z, a, ha, hx, t, ht⟩ := cov U.ι (fun y _ => h y.2) x
    have hp : ⊤ ≤ (a ≫ U.ι) ⁻¹ᵁ U := fun z _ => (a z).2
    obtain ⟨r, rfl⟩ := (frame_eval _ hp hb).bijective_self.2 t
    exact ⟨Z, a, ha, hx, r, hp, ht⟩
  · rintro Y Z p r ⟨hp, ht⟩ a
    have e := stable ht a
    rw [res_smul, res_eval] at e
    exact ⟨_, e⟩
  · rintro Y p r t ⟨hp, hr⟩ ⟨_, ht⟩
    exact (frame_eval _ hp hb).bijective_self.1 (uniq hr ht)

include cov stable uniq in
/-- A relation on pulled sections of a line specifies a section on an open if it is
stable under change of test, single-valued and solvable étale locally above that open. -/
theorem glue (hL : IsLineBundle L) :
    ∃ s : Γ(L, V), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ V)
      (t : TestSection L p), P p t → eval p hp s = t := by
  choose U hx b hb using exists_frame hL
  let D := fun x => V ⊓ U x
  choose s hs using fun x => glue_framed P cov stable uniq
    (show D x ≤ V from inf_le_left) (((hb x).map (homOfLE inf_le_right)).mono inf_le_right)
  have hc : V ≤ iSup D := fun x h => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, h, hx x⟩
  let F : TopCat.Sheaf Ab X := ⟨L.presheaf, L.isSheaf⟩
  have he : TopCat.Presheaf.IsCompatible L.presheaf D s := by
    intro i j
    apply ext hL
    intro Y p hp y
    obtain ⟨Z, a, ha, hy, t, ht⟩ := cov p (fun _ h => (hp h).1.1) y
    refine ⟨Z, a, ha, hy, ?_⟩
    erw [eval_restrict, eval_restrict, hs i _ _ t ht, hs j _ _ t ht]
  obtain ⟨r, hr, _⟩ := F.existsUnique_gluing' D V (fun _ => homOfLE inf_le_left) hc s he
  refine ⟨r, fun {Y} p hp t ht => ?_⟩
  apply eq_of_res (fun x => p ⁻¹ᵁ U x) (fun y => ⟨p y, hx _⟩)
  intro x
  let a := (p ⁻¹ᵁ U x).ι
  have hd : ⊤ ≤ (a ≫ p) ⁻¹ᵁ D x := fun y _ => ⟨hp trivial, y.2⟩
  have e := hs x _ hd _ (stable ht a)
  have hrx : L.presheaf.map (homOfLE (show D x ≤ V from inf_le_left)).op r = s x := hr x
  rw [← hrx, eval_restrict] at e
  rw [res_eval]
  exact e

end AlgebraicGeometry.Scheme.Modules.TestSection
