/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFLabelBaseChange
public import MathlibExt.AlgebraicGeometry.DFLineMapDescent

/-!
# Sections on a Deligne–Faltings chart

A change of chart takes a frame to a frame. Successive changes agree on sections
once the restricted labels are identified.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

variable {X : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
  {U V W : X.Etale} {a : Label A U} {b : Label A V} {c : Label A W}

/-- Global sections of the line assigned by `D` to the label `a` on its étale chart. -/
abbrev Sections {U : X.Etale} (a : Label A U) := Γ((D.chart U).module a, ⊤)

/-- If the chart arrow `i : V ⟶ U` restricts `a` to `b`, pull a global section at `a` back along
`i.left` and apply the reindexing isomorphism to obtain a global section at `b`. -/
def move (i : V ⟶ U) (h : A.obj.map i.op a = b) (s : D.Sections a) : D.Sections b :=
  ((D.reindex i a).hom ≫ eqToHom (congrArg (D.chart V).module h)).app ⊤
    (TestSection.eval i.left (U := ⊤) le_rfl s)

/-- If `i` restricts `a` to `b`, moving a frame of the line at `a` along `i` gives a frame of
the line at `b`. -/
theorem move_frame (i : V ⟶ U) (h : A.obj.map i.op a = b)
    {s : D.Sections a} (hs : IsFrameOn s ⊤) : IsFrameOn (D.move i h s) ⊤ :=
  isFrameOn_iso_app _ (TestSection.frame_eval i.left le_rfl hs)

/-- When `i` restricts `a` to `b`, moving sections along `i` is semilinear for pullback of
functions on the charts. -/
theorem move_smul (i : V ⟶ U) (h : A.obj.map i.op a = b)
    (r : Γ(U.left, ⊤)) (s : D.Sections a) :
    D.move i h (r • s) = i.left.appTop r • D.move i h s := by
  unfold move
  rw [TestSection.eval_smul, Hom.app_smul]
  exact congrArg (fun z : Γ(V.left, ⊤) => z • _) (ConcreteCategory.congr_hom
    (i.left.appLE_eq_app (U := ⊤)) r)

/-- Moving a section along the identity of its chart, with the identity restriction of its
label, fixes the section. -/
theorem move_id (s : D.Sections a) :
    D.move (𝟙 U) (ConcreteCategory.congr_hom (A.obj.map_id (op U)) a) s = s := by
  unfold move TestSection.eval
  rw [D.identity]
  refine (id_localPullbackOn (L := (D.chart U).module a) (U := ⊤) (U' := ⊤) le_rfl s).trans ?_
  simp

/-- If `i` restricts `a` to `b` and `j` restricts `b` to `c`, moving a section along `i` and
then `j` agrees with moving it along `j ≫ i`. -/
theorem move_move (i : V ⟶ U) (j : W ⟶ V)
    (h : A.obj.map i.op a = b) (k : A.obj.map j.op b = c) (s : D.Sections a) :
    D.move j k (D.move i h s) =
      D.move (j ≫ i) (by rw [mapComposition, h, k]) s := by
  subst b c
  unfold move TestSection.eval
  rw [D.composition, Category.assoc, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id,
    Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  have e := comp_inv_localPullbackOn i.left (U := ⊤) (V := ⊤) le_rfl j.left (W := ⊤) le_rfl s
  refine congrArg ((D.reindex j _).hom.app ⊤) ?_
  exact ((congrArg (((pullback j.left).map (D.reindex i a).hom).app ⊤) e).trans
    (map_localPullbackOn j.left (V := ⊤) le_rfl (D.reindex i a).hom _)).symm

/-- If the chart arrow `i : V ⟶ U` restricts `a` to `b`, moving the distinguished section at `a`
along `i` gives the distinguished section at `b`. -/
theorem move_section (i : V ⟶ U) (h : A.obj.map i.op a = b) :
    D.move i h (value ((D.chart U).sectionMap a)) = value ((D.chart V).sectionMap b) := by
  subst b
  unfold move TestSection.eval
  rw [eqToHom_refl, Category.comp_id, ← D.reindex_section, value_comp, value_pullbackSection]

/-- A source chart can be shrunk through any point so that its line has a global frame. -/
theorem exists_framed_chart (a : Label A U) (x : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧
      ∃ s : D.Sections (A.obj.map i.op a), IsFrameOn s ⊤ := by
  obtain ⟨B, hx, s, hs⟩ := TestSection.exists_frame ((D.chart U).line a) x
  let V := Scheme.Etale.mk (B.ι ≫ U.hom)
  let i : V ⟶ U := MorphismProperty.Over.homMk B.ι rfl
  exact ⟨V, i, ⟨⟨x, hx⟩, rfl⟩, _, isFrameOn_iso_app (D.reindex i a).hom
    (TestSection.frame_eval B.ι (fun y _ => y.2) hs)⟩

/-- A label on a neighborhood together with a global frame there. -/
structure Framed {Y : Scheme.{u}} (p : Y ⟶ X) extends Representative A p where
  vec : D.Sections label
  frame : IsFrameOn vec ⊤

namespace Framed

variable {D} {Y Z R : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ X} {r : R ⟶ X}

/-- Pull a framed representative of `p` back to `q = a ≫ p` by precomposing the lift and keeping
its label and frame. -/
def pull (t : D.Framed p) (a : Z ⟶ Y) (e : a ≫ p = q) : D.Framed q :=
  ⟨t.toRepresentative.pull a e, t.vec, t.frame⟩

/-- Pulling a framed representative back along the identity leaves it unchanged. -/
theorem pull_id (t : D.Framed p) : t.pull (𝟙 Y) (Category.id_comp p) = t := by
  let pack := fun i : (lifts p).obj t.chart.1 =>
    Framed.mk (D := D) ⟨(lifts p).elementsMk t.chart.1 i, t.label⟩ t.vec t.frame
  exact congrArg pack (show (t.pull (𝟙 Y) (Category.id_comp p)).chart.2 = t.chart.2 from
    Over.OverMorphism.ext (Category.id_comp _))

/-- For `a ≫ p = q` and `b ≫ q = r`, pulling a framed representative back along `a` and then `b`
agrees with pulling it back along `b ≫ a`. -/
theorem pull_pull (t : D.Framed p) (a : Z ⟶ Y) (b : R ⟶ Z) (e : a ≫ p = q) (h : b ≫ q = r) :
    (t.pull a e).pull b h = t.pull (b ≫ a) (by rw [Category.assoc, e, h]) := by
  let pack := fun i : (lifts r).obj t.chart.1 =>
    Framed.mk (D := D) ⟨(lifts r).elementsMk t.chart.1 i, t.label⟩ t.vec t.frame
  exact congrArg pack (show ((t.pull a e).pull b h).chart.2 =
    (t.pull (b ≫ a) (by rw [Category.assoc, e, h])).chart.2 from
    Over.OverMorphism.ext (Category.assoc b a t.chart.base).symm)

end Framed

open Neighborhood

/-- For a representative on a test `p`, every point of the test has an étale neighborhood on
which there is a framed representative related to the pullback of the original representative. -/
theorem local_frame {Y : Scheme.{u}} {p : Y ⟶ X} (b : Representative A p) (y : Y) :
    ∃ (Z : Scheme.{u}) (a : Z ⟶ Y), Etale a ∧ y ∈ Set.range a ∧
      ∃ s : D.Framed (a ≫ p), s.toRepresentative.Related (b.pull a rfl) := by
  obtain ⟨V, i, hi, s, hs⟩ := D.exists_framed_chart b.label (base b.chart y)
  obtain ⟨Z, a, ha, hy, w, hw⟩ := i.left.etale_lift (base b.chart) y hi
  have e : w ≫ V.hom = a ≫ p := by
    rw [← show i.left ≫ b.chart.1.hom = V.hom from Over.w i.hom, ← Category.assoc, ← hw,
      Category.assoc, over]
  let P := ofMap (U := V) w e
  exact ⟨Z, a, ha, hy, ⟨⟨P, A.obj.map i.op b.label⟩, s, hs⟩, P, 𝟙 P, arrow _ i hw.symm,
    ConcreteCategory.congr_hom (A.obj.map_id (op V)) _⟩

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
