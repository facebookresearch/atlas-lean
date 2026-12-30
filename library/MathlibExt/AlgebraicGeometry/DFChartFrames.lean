/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFEtaleLineGluing
public import MathlibExt.AlgebraicGeometry.DFPullbackFrames
public import MathlibExt.AlgebraicGeometry.DFLocalFrames

/-!
# Frames on the original charts

On the inverse image of a base open, divide the pulled frame by its coordinate in the
original chart. The transition formula makes these sections agree on smaller opens.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace AlgebraicGeometry.Scheme

universe u v

variable {X Z T : Scheme.{u}} {U : X.Opens} {V : Z.Opens} {W : T.Opens}

/-- By `Hom.appLE_comp_appLE`, evaluating a pulled function on a test landing in the
chosen subopen gives evaluation along the composite. -/
private theorem Hom.evalOn_appLE (f : Z ⟶ X) (h : V ≤ f ⁻¹ᵁ U) (l : T ⟶ Z)
    (k : ⊤ ≤ l ⁻¹ᵁ V) (s : Γ(X, U)) :
    l.evalOn V k (f.appLE U V h s) = (l ≫ f).evalOn U (fun _ hx => h (k hx)) s := by
  unfold Hom.evalOn
  rw [← CommRingCat.comp_apply, Hom.appLE_comp_appLE]

/-- Evaluation along the inclusion of the open is injective by
`ConcreteCategory.injective_of_mono_of_preservesPullback`. -/
theorem Opens.evalOn_injective (V : Z.Opens) :
    Function.Injective (V.ι.evalOn V (fun z _ => z.2)) :=
  ConcreteCategory.injective_of_mono_of_preservesPullback (V.ι.appLE V ⊤ fun z _ => z.2)

namespace FrameCocycle

variable {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
  {g : FrameCocycle p} {i : I} (a : Z ⟶ Y i)

namespace Coordinates

variable (c : g.Coordinates U) (h : V ≤ (a ≫ p i) ⁻¹ᵁ U)

/-- For coordinates on `U` and a test lift `a` to chart `i`, the coordinate function on an open
`V` with `V ≤ (a ≫ p i) ⁻¹ᵁ U`, obtained by evaluating on the open subscheme `V`. -/
def scalar (c : g.Coordinates U) (a : Z ⟶ Y i) (V : Z.Opens)
    (h : V ≤ (a ≫ p i) ⁻¹ᵁ U) : Γ(Z, V) :=
  V.topIso.hom (c.val (V.ι ≫ a) (fun z => h z.2))

/-- For coordinates of a frame cocycle on `U`, the coordinate on a lifted test is a unit on
every open `V` mapping into `U`. -/
theorem unit_scalar : IsUnit (c.scalar a V h) :=
  (c.unit (V.ι ≫ a) (fun z => h z.2)).map V.topIso.hom.hom

/-- For a chart lift `a` and an open `V` mapping into `U`, evaluating the coordinate on `V`
along a map `l` landing there gives the coordinate value on `l ≫ a`. -/
theorem eval_scalar (l : T ⟶ Z) (k : ⊤ ≤ l ⁻¹ᵁ V) :
    l.evalOn V k (c.scalar a V h) = c.val (l ≫ a) (fun _ => h (k trivial)) := by
  have hr : Set.range l ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨z, rfl⟩
    exact k (show z ∈ (⊤ : T.Opens) from trivial)
  let b := IsOpenImmersion.lift V.ι l hr
  have e : b ≫ V.ι = l := IsOpenImmersion.lift_fac _ _ _
  have he := Opens.evalOn_ι b (c.scalar a V h)
  have eq : V.topIso.inv (c.scalar a V h) = c.val (V.ι ≫ a) (fun z => h z.2) := by
    rw [scalar, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  rw [eq, c.res] at he
  revert k
  rw [← e]
  intro k
  simpa only [Category.assoc] using he

/-- If `V` maps into the coordinate domain by the chart lift `a` and `W ≤ f ⁻¹ᵁ V`, pulling the
coordinate on `V` back to `W` gives the coordinate for the lift `f ≫ a` on `W`. -/
theorem pull_scalar (f : T ⟶ Z) (k : W ≤ f ⁻¹ᵁ V) :
    f.appLE V W k (c.scalar a V h) =
      c.scalar (f ≫ a) W (fun _ hx => h (k hx)) := by
  apply W.evalOn_injective
  rw [Hom.evalOn_appLE, eval_scalar, eval_scalar]
  simp only [Category.assoc]

private theorem res_scalar {D : Z.Opens} (k : D ≤ V) :
    Z.presheaf.map (homOfLE k).op (c.scalar a V h) = c.scalar a D (k.trans h) := by
  apply D.evalOn_injective
  rw [Hom.evalOn_res, eval_scalar, eval_scalar]

end Coordinates

namespace LineModel

open Modules

variable (m : g.LineModel)

private theorem scalar_change (x y : X) (hx : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet x)
    (hy : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet y) :
    (m.coord x).scalar a V hx *
      (a ≫ p i).appLE (m.openSet x ⊓ m.openSet y) V (fun _ h => ⟨hx h, hy h⟩)
        (m.atlas.change x y inf_le_left inf_le_right) = (m.coord y).scalar a V hy := by
  apply V.evalOn_injective
  rw [map_mul, Coordinates.eval_scalar, Coordinates.eval_scalar, Hom.evalOn_appLE]
  have e := m.eval x y inf_le_left inf_le_right (V.ι ≫ a)
    (fun z _ => ⟨hx z.2, hy z.2⟩)
  simpa only [Category.assoc] using e

private theorem local_frame (x : X) (h : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet x) :
    ∃! s : Γ((pullback (a ≫ p i)).obj m.line, V),
      (m.coord x).scalar a V h • s =
        localPullbackOn (a ≫ p i) m.line (m.openSet x) V h (m.basis x) := by
  have u := (m.coord x).unit_scalar a h
  let t := localPullbackOn (a ≫ p i) m.line (m.openSet x) V h (m.basis x)
  generalize (m.coord x).scalar a V h = r at u ⊢
  obtain ⟨w, rfl⟩ := u
  exact ⟨w⁻¹ • t, smul_inv_smul w t, fun s hs => (inv_smul_eq_iff.mpr hs.symm).symm⟩

private theorem section_agree (x y : X) (hx : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet x)
    (hy : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet y)
    (s : Γ((pullback (a ≫ p i)).obj m.line, V))
    (hs : (m.coord x).scalar a V hx • s =
      localPullbackOn (a ≫ p i) m.line (m.openSet x) V hx (m.basis x)) :
    (m.coord y).scalar a V hy • s =
      localPullbackOn (a ≫ p i) m.line (m.openSet y) V hy (m.basis y) := by
  let H : V ≤ (a ≫ p i) ⁻¹ᵁ (m.openSet x ⊓ m.openSet y) := fun _ h => ⟨hx h, hy h⟩
  have e := congrArg (localPullbackOn (a ≫ p i) m.line _ V H)
    (m.transition x y _ inf_le_left inf_le_right)
  rw [localPullbackOn_res, localPullbackOn_smul, localPullbackOn_res] at e
  rw [← m.scalar_change a x y hx hy, mul_comm, mul_smul, hs]
  exact e.symm

/-- Every chart frame is realized by a frame in the native pullback, also after an
arbitrary change of test. Multiplication by the prescribed coordinate recovers each
pulled base frame. -/
theorem exists_frame {q : Z ⟶ X} (e : a ≫ p i = q) :
    ∃ s : Γ((pullback q).obj m.line, ⊤), IsFrameOn s ⊤ ∧
      ∀ x (V : Z.Opens) (h : V ≤ q ⁻¹ᵁ m.openSet x),
        (m.coord x).scalar a V (e.symm ▸ h) •
            ((pullback q).obj m.line).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s =
          localPullbackOn q m.line (m.openSet x) V h (m.basis x) := by
  subst q
  let t := fun x (V : Z.Opens) (h : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet x) =>
    (m.local_frame a x h).choose
  have ht x V (h : V ≤ (a ≫ p i) ⁻¹ᵁ m.openSet x) :=
    (m.local_frame a x h).choose_spec.1
  have hc : ∀ z : Z, ∃ x, z ∈ (a ≫ p i) ⁻¹ᵁ m.openSet x :=
    fun z => m.atlas.cover ((a ≫ p i) z)
  suffices ∃ s : Γ((pullback (a ≫ p i)).obj m.line, ⊤), IsFrameOn s ⊤ ∧
      ∀ x V h, ((pullback (a ≫ p i)).obj m.line).presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op s = t x V h by
    obtain ⟨s, hs, he⟩ := this
    refine ⟨s, hs, fun x V h => ?_⟩
    rw [he x V h]
    exact ht x V h
  apply glue_frames _ hc t
  · intro x V h
    apply isFrameOn_of_unit_smul ((m.coord x).unit_scalar a h)
    exact (ht x V h).symm ▸ frame_localPullbackOn _ h (m.frame x)
  · intro x V W h k
    apply (m.local_frame a x (k.trans h)).unique _ (ht x W _)
    have e := congrArg (((pullback (a ≫ p i)).obj m.line).presheaf.map (homOfLE k).op)
      (ht x V h)
    rw [Scheme.Modules.map_smul, Coordinates.res_scalar, res_localPullbackOn] at e
    exact e
  · intro x y V h k
    exact (m.local_frame a y k).unique (m.section_agree a x y h k _ (ht x V h)) (ht y V k)

end LineModel
end FrameCocycle
end AlgebraicGeometry.Scheme
