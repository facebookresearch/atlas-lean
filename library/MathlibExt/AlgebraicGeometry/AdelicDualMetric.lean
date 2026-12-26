/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
import MathlibExt.AlgebraicGeometry.AllPlacePower
import MathlibExt.AlgebraicGeometry.HermitianLinePullback
import MathlibExt.AlgebraicGeometry.AlgebraicLineDual
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.SchemeModulesIsFrameOn
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.Modules.PullbackStalk

/-!
# The dual of a fixed-gauge adelic metric

Let `L` be a line bundle with a fixed-gauge adelic metric, `D` an algebraic dual of `L`, and `F`
the given isomorphisms from the completed fibres of `D` to the duals of those of `L`. Then `dual`
gives the metric on the dual line for which, at each place `v` and point `p`, the norm of `z` is
`‖F.map v p z w‖ / ‖w‖` for every nonzero `w`.

Two sheaves of modules are dual to each other when they have local frames on the same opens whose
transition functions are inverse (`DualFrames`). Such families pull back, pass to tensor powers,
and determine the second sheaf up to isomorphism. The inverse of the line bundle on an arithmetic
model is its internal Hom into the structure sheaf, and the norm of a dual frame is the inverse of
the norm of the frame. So each model metric of `L` gives one of the dual line with the same base
and the same denominator, and the Cauchy estimates are unchanged.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace _root_.AlgebraicGeometry
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries MetrizedFibrePowerModels
open Scheme.Modules (IsFrameOn)
open GenericSectionMaps
open ModuleTensorPullbackSections (localPullback)
open HermitianModels (coord_frame pb_eq_unit)

section Frames

variable {S T : Scheme.{0}} {P N N' : S.Modules} {U V : S.Opens} {x : S}

-- A family of germs that is locally given by sections is given by a section.
private theorem exists_section_of_germs {C : Type 1} [Category.{0} C] {FC : C → C → Type}
    {CC : C → Type} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    [HasColimits C] [HasLimits C] [PreservesLimits (forget C)]
    [PreservesFilteredColimits (forget C)] [(forget C).ReflectsIsomorphisms] {X : TopCat.{0}}
    (F : TopCat.Sheaf C X) (U : Opens X) (G : ∀ x : X, ToType (F.presheaf.stalk x) → Prop)
    (uniq : ∀ x ∈ U, ∀ g g', G x g → G x g' → g = g')
    (h : ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (_ : V ≤ U) (t : ToType (F.obj.obj (op V))),
      ∀ y (hy : y ∈ V), G y (F.presheaf.germ V y hy t)) :
    ∃ t : ToType (F.obj.obj (op U)), ∀ x (hx : x ∈ U), G x (F.presheaf.germ U x hx t) := by
  choose V hV hVU t ht using h
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun x : U ↦ V x.1 x.2) U
    (fun x ↦ homOfLE (hVU x.1 x.2)) (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hV x hx⟩)
    (fun x ↦ t x.1 x.2) (fun x y ↦ by
      refine TopCat.Presheaf.section_ext F _ _ _ fun z hz ↦ uniq z (hVU x.1 x.2 hz.1) _ _ ?_ ?_
      · rw [TopCat.Presheaf.germ_res_apply]
        exact ht x.1 x.2 z hz.1
      · rw [TopCat.Presheaf.germ_res_apply]
        exact ht y.1 y.2 z hz.2)
  refine ⟨s, fun x hx ↦ ?_⟩
  have h := ht x hx x (hV x hx)
  rw [← hs ⟨x, hx⟩, TopCat.Presheaf.germ_res_apply] at h
  exact h

-- A proportionality between germs holds between sections on a smaller open.
private theorem exists_smul_of_germ {hU : x ∈ U} {hV : x ∈ V} {s : Γ(P, U)} {t : Γ(P, V)}
    {r : S.presheaf.stalk x}
    (h : P.presheaf.germ U x hU s = r • P.presheaf.germ V x hV t) :
    ∃ (W : S.Opens) (hx : x ∈ W) (i : W ≤ U) (j : W ≤ V) (a : Γ(S, W)),
      S.presheaf.germ W x hx a = r ∧
        P.presheaf.map (homOfLE i).op s = a • P.presheaf.map (homOfLE j).op t := by
  obtain ⟨W, hW, a, rfl⟩ := S.presheaf.exists_germ_eq r
  have hx : x ∈ W ⊓ V := ⟨hW, hV⟩
  have h' : P.presheaf.germ U x hU s = P.presheaf.germ (W ⊓ V) x hx
      (S.presheaf.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op a •
        P.presheaf.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op t) := by
    rw [h, Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply]
  obtain ⟨W', hW', i, j, e⟩ := TopCat.Presheaf.germ_eq P.presheaf x hU hx _ _ h'
  refine ⟨W', hW', i.le, j.le.trans inf_le_right,
    S.presheaf.map (homOfLE (j.le.trans inf_le_left)).op a, ?_, ?_⟩
  · rw [TopCat.Presheaf.germ_res_apply]
  · rw [Scheme.Modules.map_smul] at e
    refine e.trans ?_
    congr 1
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl

private theorem germ_of_smul {W : S.Opens} (i : W ≤ U) (j : W ≤ V) {s : Γ(P, U)} {t : Γ(P, V)}
    {a : Γ(S, W)} (h : P.presheaf.map (homOfLE i).op s = a • P.presheaf.map (homOfLE j).op t)
    (hx : x ∈ W) : P.presheaf.germ U x (i hx) s =
      S.presheaf.germ W x hx a • P.presheaf.germ V x (j hx) t := by
  have h := congrArg (P.presheaf.germ W x hx) h
  rwa [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply] at h

-- A section whose germs are bases of all stalks is a frame.
private theorem isFrameOn_of_germ (s : Γ(P, U)) (h : ∀ x (hx : x ∈ U),
    Function.Bijective fun r : S.presheaf.stalk x ↦ r • P.presheaf.germ U x hx s) :
    IsFrameOn s U := by
  intro W hW _
  have key (a : Γ(S, W)) (x : S) (hx : x ∈ W) :
      P.presheaf.germ W x hx (a • P.presheaf.map (homOfLE hW).op s) =
        S.presheaf.germ W x hx a • P.presheaf.germ U x (hW hx) s := by
    rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply]
  refine ⟨fun a b hab ↦ ?_, fun m ↦ ?_⟩
  · refine TopCat.Presheaf.section_ext S.sheaf W a b fun x hx ↦ (h x (hW hx)).1 ?_
    exact (key a x hx).symm.trans ((congrArg (P.presheaf.germ W x hx) hab).trans (key b x hx))
  · obtain ⟨a, ha⟩ := exists_section_of_germs S.sheaf W
      (fun x (r : S.presheaf.stalk x) ↦ ∃ hx : x ∈ W,
        r • P.presheaf.germ U x (hW hx) s = P.presheaf.germ W x hx m)
      (fun x hx r r' ⟨_, hr⟩ ⟨_, hr'⟩ ↦ (h x (hW hx)).1 (hr.trans hr'.symm)) (fun x hx ↦ by
        obtain ⟨r, hr⟩ := (h x (hW hx)).2 (P.presheaf.germ W x hx m)
        obtain ⟨V, hV, i, j, a, -, ha⟩ := exists_smul_of_germ hr.symm
        exact ⟨V, hV, i, a, fun y hy ↦ ⟨i hy, (germ_of_smul i j ha hy).symm⟩⟩)
    refine ⟨a, TopCat.Presheaf.section_ext ⟨P.presheaf, P.isSheaf⟩ W _ _ fun x hx ↦ ?_⟩
    exact (key a x hx).trans (ha x hx).2

private theorem germ_bijective {s : Γ(P, U)} (hs : IsFrameOn s U) (hx : x ∈ U) :
    Function.Bijective fun r : S.presheaf.stalk x ↦ r • P.presheaf.germ U x hx s :=
  (Function.bijective_iff_existsUnique _).mpr
    (P.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq s
      (fun _ h m ↦ hs.existsUnique h h m) hx)

private theorem germ_localPullback (f : T ⟶ S) {y : T} {hU : f y ∈ U} {hV : f y ∈ V}
    {s : Γ(P, U)} {t : Γ(P, V)} {r : S.presheaf.stalk (f y)}
    (h : P.presheaf.germ U (f y) hU s = r • P.presheaf.germ V (f y) hV t) :
    ((Scheme.Modules.pullback f).obj P).presheaf.germ (f ⁻¹ᵁ U) y hU (localPullback f P U s) =
      f.stalkMap y r • ((Scheme.Modules.pullback f).obj P).presheaf.germ (f ⁻¹ᵁ V) y hV
        (localPullback f P V t) :=
  (Scheme.Modules.stalkMap_smul_germ_localPullback f P y hV hU t s r h.symm).symm

private theorem localPullbackSection_eq (f : T ⟶ S) (P : S.Modules) (U : S.Opens) (s : Γ(P, U)) :
    localPullbackSection f P U (f ⁻¹ᵁ U) (by rfl) s = localPullback f P U s :=
  pb_eq_unit f P U s

-- A unit multiple of a generator is a generator.
private theorem bijective_smul_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : M} (h : Function.Bijective fun r : R ↦ r • m) {u : R} (hu : IsUnit u) :
    Function.Bijective fun r : R ↦ r • u • m := by
  simp only [smul_smul]
  exact h.comp (Units.mulRight hu.unit).bijective

private theorem exists_frame (hP : IsLineBundle P) (x : S) :
    ∃ (U : S.Opens) (_ : x ∈ U) (s : Γ(P, U)), IsFrameOn s U := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hP x
  exact ⟨U, hx, Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e⟩

private theorem isFrameOn_localPullback (f : T ⟶ S) (hP : IsLineBundle P) {s : Γ(P, U)}
    (hs : IsFrameOn s U) : IsFrameOn (localPullback f P U s) (f ⁻¹ᵁ U) := by
  refine isFrameOn_of_germ _ fun y hy ↦ ?_
  obtain ⟨V, hV, t, ht⟩ := exists_frame (hP.pullback f) y
  have ht := germ_bijective ht hV
  obtain ⟨r, hr⟩ := ht.2 (((Scheme.Modules.pullback f).obj P).presheaf.germ (f ⁻¹ᵁ U) y hy
    (localPullback f P U s))
  have hs := Scheme.Modules.span_germ_localPullback_eq_top f P y hy s
    ((Submodule.span_singleton_eq_top_iff _ _).mpr (germ_bijective hs hy).2)
  obtain ⟨r', hr'⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hs
    (((Scheme.Modules.pullback f).obj P).presheaf.germ V y hV t)
  have hu : r' * r = 1 := ht.1 (by
    dsimp only at hr ⊢
    rw [mul_smul, hr, hr', one_smul])
  dsimp only at hr
  rw [← hr]
  exact bijective_smul_smul ht (IsUnit.of_mul_eq_one_right _ hu)

private theorem isFrameOn_app (e : P ≅ N) {s : Γ(P, U)} (hs : IsFrameOn s U) :
    IsFrameOn (e.hom.app U s) U := by
  intro W hW hW'
  have h : (fun a : Γ(S, W) ↦ a • N.presheaf.map (homOfLE hW).op (e.hom.app U s)) =
      e.hom.app W ∘ fun a : Γ(S, W) ↦ a • P.presheaf.map (homOfLE hW).op s := by
    funext a
    refine Eq.trans ?_ (e.hom.app_smul a _).symm
    exact congrArg (a • ·) (NatTrans.naturality_apply e.hom.mapPresheaf (homOfLE hW).op s).symm
  rw [h]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp (hs hW hW')

-- Tensor and power sections.
private theorem moduleTensorIso_app (s : Γ(P, U)) (t : Γ(N, U)) :
    (Scheme.Modules.moduleTensorIso P N).hom.app U (tensorSectionAt P N U s t) =
      Scheme.Modules.tensorSections s t := rfl

private theorem tensorSectionAt_smul (a b : Γ(S, U)) (s : Γ(P, U)) (t : Γ(N, U)) :
    tensorSectionAt P N U (a • s) (b • t) = (a * b) • tensorSectionAt P N U s t := by
  apply (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.moduleTensorIso P N).hom.app U)).1
  rw [Scheme.Modules.Hom.app_smul, moduleTensorIso_app, moduleTensorIso_app,
    Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right, smul_smul]

private theorem tensorSectionAt_res {W : S.Opens} (i : W ⟶ U) (s : Γ(P, U)) (t : Γ(N, U)) :
    (CurvePositivity.moduleTensor S P N).presheaf.map i.op (tensorSectionAt P N U s t) =
      tensorSectionAt P N W (P.presheaf.map i.op s) (N.presheaf.map i.op t) := by
  let e := Scheme.Modules.moduleTensorIso P N
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app W)).1
  exact (NatTrans.naturality_apply e.hom.mapPresheaf i.op _).trans
    (Scheme.Modules.map_tensorSections i s t)

private theorem isFrameOn_tensorSectionAt {s : Γ(P, U)} {t : Γ(N, U)} (hs : IsFrameOn s U)
    (ht : IsFrameOn t U) : IsFrameOn (tensorSectionAt P N U s t) U := by
  let e := Scheme.Modules.moduleTensorIso P N
  have h : tensorSectionAt P N U s t = e.inv.app U (Scheme.Modules.tensorSections s t) :=
    (congrArg (fun φ ↦ φ.app U (tensorSectionAt P N U s t)) e.hom_inv_id).symm
  rw [h]
  exact isFrameOn_app e.symm (hs.tensorSections ht)

private theorem isFrameOn_powerSectionAt {s : Γ(P, U)} (hs : IsFrameOn s U) (n : ℕ) :
    IsFrameOn (powerSectionAt P U s n) U := by
  induction n with
  | zero =>
    intro W hW _
    change Function.Bijective fun a : Γ(S, W) ↦ a * S.presheaf.map (homOfLE hW).op 1
    simp only [map_one, mul_one]
    exact Function.bijective_id
  | succ n ih => exact isFrameOn_tensorSectionAt ih hs

private theorem powerSectionAt_smul (a : Γ(S, U)) (s : Γ(P, U)) (n : ℕ) :
    powerSectionAt P U (a • s) n = a ^ n • powerSectionAt P U s n := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n ih =>
    change tensorSectionAt _ _ _ (powerSectionAt P U (a • s) n) (a • s) = _
    rw [ih, tensorSectionAt_smul, ← pow_succ]
    rfl

private theorem powerSectionAt_res {W : S.Opens} (i : W ⟶ U) (s : Γ(P, U)) (n : ℕ) :
    (CurvePositivity.power P n).presheaf.map i.op (powerSectionAt P U s n) =
      powerSectionAt P W (P.presheaf.map i.op s) n := by
  induction n with
  | zero => exact (S.presheaf.map i.op).hom.map_one
  | succ n ih =>
    refine (tensorSectionAt_res i _ _).trans ?_
    rw [ih]
    rfl

private theorem germ_powerSectionAt {hU : x ∈ U} {hV : x ∈ V} {s : Γ(P, U)} {t : Γ(P, V)}
    {r : S.presheaf.stalk x} (h : P.presheaf.germ U x hU s = r • P.presheaf.germ V x hV t)
    (n : ℕ) : (CurvePositivity.power P n).presheaf.germ U x hU (powerSectionAt P U s n) =
      r ^ n • (CurvePositivity.power P n).presheaf.germ V x hV (powerSectionAt P V t n) := by
  obtain ⟨W, hW, i, j, a, rfl, e⟩ := exists_smul_of_germ h
  have h' := congrArg (fun s ↦ powerSectionAt P W s n) e
  dsimp only at h'
  rw [powerSectionAt_smul, ← powerSectionAt_res, ← powerSectionAt_res] at h'
  refine (germ_of_smul _ _ h' hW).trans ?_
  rw [map_pow]

private theorem isLineBundle_of_frames
    (h : ∀ x, ∃ (U : S.Opens) (_ : x ∈ U) (s : Γ(P, U)), IsFrameOn s U) : IsLineBundle P := fun x ↦
  have ⟨U, hx, _, hs⟩ := h x
  ⟨U, hx, hs.nonempty_pullback_iso_unit U le_rfl le_rfl⟩

variable (P N) in
/- Local frames `s i` of `P` and `t i` of `N`, inverse to each other: when a frame of `P` is
multiplied by a function, the corresponding frame of `N` is divided by it. -/
private structure DualFrames where
  ι : Type
  U : ι → S.Opens
  s : ∀ i, Γ(P, U i)
  t : ∀ i, Γ(N, U i)
  hs : ∀ i, IsFrameOn (s i) (U i)
  ht : ∀ i, IsFrameOn (t i) (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  trans : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) (r : S.presheaf.stalk x),
    P.presheaf.germ (U i) x hi (s i) = r • P.presheaf.germ (U j) x hj (s j) →
      N.presheaf.germ (U j) x hj (t j) = r • N.presheaf.germ (U i) x hi (t i)

namespace DualFrames

private theorem left (Q : DualFrames P N) : IsLineBundle P := isLineBundle_of_frames fun x ↦
  have ⟨i, hi⟩ := Q.cover x
  ⟨Q.U i, hi, Q.s i, Q.hs i⟩

private theorem right (Q : DualFrames P N) : IsLineBundle N := isLineBundle_of_frames fun x ↦
  have ⟨i, hi⟩ := Q.cover x
  ⟨Q.U i, hi, Q.t i, Q.ht i⟩

private def pullback (Q : DualFrames P N) (f : T ⟶ S) :
    DualFrames ((Scheme.Modules.pullback f).obj P) ((Scheme.Modules.pullback f).obj N) where
  ι := Q.ι
  U i := f ⁻¹ᵁ Q.U i
  s i := localPullback f P _ (Q.s i)
  t i := localPullback f N _ (Q.t i)
  hs i := isFrameOn_localPullback f Q.left (Q.hs i)
  ht i := isFrameOn_localPullback f Q.right (Q.ht i)
  cover y := Q.cover (f y)
  trans i j y hi hj r h := by
    obtain ⟨c, hc⟩ := (germ_bijective (Q.hs j) hj).2 (P.presheaf.germ (Q.U i) (f y) hi (Q.s i))
    have hr := (germ_bijective (isFrameOn_localPullback f Q.left (Q.hs j)) hj).1
      (h.symm.trans (germ_localPullback f hc.symm))
    rw [hr]
    exact germ_localPullback f (Q.trans i j (f y) hi hj c hc.symm)

private def power (Q : DualFrames P N) (n : ℕ) :
    DualFrames (CurvePositivity.power P n) (CurvePositivity.power N n) where
  ι := Q.ι
  U := Q.U
  s i := powerSectionAt P _ (Q.s i) n
  t i := powerSectionAt N _ (Q.t i) n
  hs i := isFrameOn_powerSectionAt (Q.hs i) n
  ht i := isFrameOn_powerSectionAt (Q.ht i) n
  cover := Q.cover
  trans i j x hi hj r h := by
    obtain ⟨c, hc⟩ := (germ_bijective (Q.hs j) hj).2 (P.presheaf.germ (Q.U i) x hi (Q.s i))
    have hr := (germ_bijective (isFrameOn_powerSectionAt (Q.hs j) n) hj).1
      (h.symm.trans (germ_powerSectionAt hc.symm n))
    rw [hr]
    exact germ_powerSectionAt (Q.trans i j x hi hj c hc.symm) n

private theorem germ_app (φ : P ⟶ N) {hU : x ∈ U} {hV : x ∈ V} {s : Γ(P, U)} {t : Γ(P, V)}
    {r : S.presheaf.stalk x} (h : P.presheaf.germ U x hU s = r • P.presheaf.germ V x hV t) :
    N.presheaf.germ U x hU (φ.app U s) = r • N.presheaf.germ V x hV (φ.app V t) := by
  obtain ⟨W, hW, i, j, a, rfl, e⟩ := exists_smul_of_germ h
  have h' := congrArg (φ.app W) e
  rw [φ.app_smul] at h'
  refine germ_of_smul i j ((NatTrans.naturality_apply φ.mapPresheaf (homOfLE i).op s).symm.trans
    (h'.trans ?_)) hW
  exact congrArg (a • ·) (NatTrans.naturality_apply φ.mapPresheaf (homOfLE j).op t)

private def map (Q : DualFrames P N) {P' : S.Modules} (g : P ≅ P') : DualFrames P' N where
  ι := Q.ι
  U := Q.U
  s i := g.hom.app _ (Q.s i)
  t := Q.t
  hs i := isFrameOn_app g (Q.hs i)
  ht := Q.ht
  cover := Q.cover
  trans i j x hi hj r h := by
    obtain ⟨c, hc⟩ := (germ_bijective (Q.hs j) hj).2 (P.presheaf.germ (Q.U i) x hi (Q.s i))
    have hr := (germ_bijective (isFrameOn_app g (Q.hs j)) hj).1
      (h.symm.trans (germ_app g.hom hc.symm))
    rw [hr]
    exact Q.trans i j x hi hj c hc.symm

-- The relation between germs of two inverses of the same line bundle.
private def Rel (Q : DualFrames P N) (R : DualFrames P N') (x : S) (b : N.presheaf.stalk x)
    (b' : N'.presheaf.stalk x) : Prop :=
  ∀ i j (hi : x ∈ Q.U i) (hj : x ∈ R.U j) (r c : S.presheaf.stalk x),
    P.presheaf.germ _ x hj (R.s j) = r • P.presheaf.germ _ x hi (Q.s i) →
      b = c • N.presheaf.germ _ x hi (Q.t i) → b' = (c * r) • N'.presheaf.germ _ x hj (R.t j)

private theorem rel_mk (Q : DualFrames P N) (R : DualFrames P N') {i j}
    (hi : x ∈ Q.U i) (hj : x ∈ R.U j) {r : S.presheaf.stalk x} (c : S.presheaf.stalk x)
    (h : P.presheaf.germ _ x hj (R.s j) = r • P.presheaf.germ _ x hi (Q.s i)) :
    Rel Q R x (c • N.presheaf.germ _ x hi (Q.t i)) ((c * r) • N'.presheaf.germ _ x hj (R.t j)) := by
  intro i₂ j₂ hi₂ hj₂ r₂ c₂ h₁ h₂
  obtain ⟨α, hα⟩ := (germ_bijective (Q.hs i) hi).2 (P.presheaf.germ _ x hi₂ (Q.s i₂))
  obtain ⟨β, hβ⟩ := (germ_bijective (R.hs j₂) hj₂).2 (P.presheaf.germ _ x hj (R.s j))
  dsimp only at hα hβ
  have hc : c₂ = c * α := (germ_bijective (Q.ht i₂) hi₂).1 (by
    dsimp only
    rw [← h₂, mul_smul, ← Q.trans i₂ i x hi₂ hi α hα.symm])
  have hr : r = β * r₂ * α := (germ_bijective (Q.hs i) hi).1 (by
    dsimp only
    rw [← h, mul_smul, hα, mul_smul, ← h₁, hβ])
  rw [R.trans j j₂ x hj hj₂ β hβ.symm, smul_smul, hc, hr]
  ring_nf

private theorem rel_unique {Q : DualFrames P N} {R : DualFrames P N'} {b : N.presheaf.stalk x}
    {b₁ b₂ : N'.presheaf.stalk x} (h₁ : Rel Q R x b b₁) (h₂ : Rel Q R x b b₂) : b₁ = b₂ := by
  obtain ⟨i, hi⟩ := Q.cover x
  obtain ⟨j, hj⟩ := R.cover x
  obtain ⟨r, hr⟩ := (germ_bijective (Q.hs i) hi).2 (P.presheaf.germ _ x hj (R.s j))
  obtain ⟨c, hc⟩ := (germ_bijective (Q.ht i) hi).2 b
  exact (h₁ i j hi hj r c hr.symm hc.symm).trans (h₂ i j hi hj r c hr.symm hc.symm).symm

private theorem rel_add {Q : DualFrames P N} {R : DualFrames P N'} {b d : N.presheaf.stalk x}
    {b' d' : N'.presheaf.stalk x} (h₁ : Rel Q R x b b') (h₂ : Rel Q R x d d') :
    Rel Q R x (b + d) (b' + d') := by
  intro i j hi hj r c hr hc
  obtain ⟨c₁, rfl⟩ := (germ_bijective (Q.ht i) hi).2 b
  obtain ⟨c₂, rfl⟩ := (germ_bijective (Q.ht i) hi).2 d
  dsimp only at hc
  rw [← add_smul] at hc
  rw [h₁ i j hi hj r c₁ hr rfl, h₂ i j hi hj r c₂ hr rfl, ← add_smul, ← add_mul,
    (germ_bijective (Q.ht i) hi).1 hc]

private theorem rel_smul {Q : DualFrames P N} {R : DualFrames P N'} {b : N.presheaf.stalk x}
    {b' : N'.presheaf.stalk x} (a : S.presheaf.stalk x) (h : Rel Q R x b b') :
    Rel Q R x (a • b) (a • b') := by
  intro i j hi hj r c hr hc
  obtain ⟨c₁, rfl⟩ := (germ_bijective (Q.ht i) hi).2 b
  dsimp only at hc
  rw [smul_smul] at hc
  rw [h i j hi hj r c₁ hr rfl, smul_smul, ← mul_assoc, (germ_bijective (Q.ht i) hi).1 hc]

private theorem exists_rel (Q : DualFrames P N) (R : DualFrames P N') (W : S.Opens) (n : Γ(N, W)) :
    ∃ n' : Γ(N', W), ∀ x (hx : x ∈ W),
      Rel Q R x (N.presheaf.germ W x hx n) (N'.presheaf.germ W x hx n') := by
  obtain ⟨n', h⟩ := exists_section_of_germs ⟨N'.presheaf, N'.isSheaf⟩ W
    (fun x (b : N'.presheaf.stalk x) ↦ ∃ hx : x ∈ W, Rel Q R x (N.presheaf.germ W x hx n) b)
    (fun x hx b b' ⟨_, h⟩ ⟨_, h'⟩ ↦ rel_unique h h') (fun x hx ↦ by
      obtain ⟨i, hi⟩ := Q.cover x
      obtain ⟨j, hj⟩ := R.cover x
      let V := W ⊓ (Q.U i ⊓ R.U j)
      have hVW : V ≤ W := inf_le_left
      have hVi : V ≤ Q.U i := inf_le_right.trans inf_le_left
      have hVj : V ≤ R.U j := inf_le_right.trans inf_le_right
      obtain ⟨c, hc⟩ := (Q.ht i hVi hVi).2 (N.presheaf.map (homOfLE hVW).op n)
      obtain ⟨r, hr⟩ := (Q.hs i hVi hVi).2 (P.presheaf.map (homOfLE hVj).op (R.s j))
      refine ⟨V, ⟨hx, hi, hj⟩, hVW, (c * r) • N'.presheaf.map (homOfLE hVj).op (R.t j),
        fun y hy ↦ ⟨hVW hy, ?_⟩⟩
      rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply, map_mul,
        germ_of_smul hVW hVi hc.symm hy]
      exact rel_mk Q R _ _ _ (germ_of_smul hVj hVi hr.symm hy))
  exact ⟨n', fun x hx ↦ (h x hx).2⟩

private theorem exists_hom (Q : DualFrames P N) (R : DualFrames P N') : ∃ φ : N ⟶ N',
    ∀ (W : S.Opens) (n : Γ(N, W)) (x : S) (hx : x ∈ W),
      Rel Q R x (N.presheaf.germ W x hx n) (N'.presheaf.germ W x hx (φ.app W n)) := by
  choose φ hφ using exists_rel Q R
  have ext {W : S.Opens} {m m' : Γ(N', W)}
      (h : ∀ x hx, N'.presheaf.germ W x hx m = N'.presheaf.germ W x hx m') : m = m' :=
    TopCat.Presheaf.section_ext ⟨N'.presheaf, N'.isSheaf⟩ W _ _ h
  refine ⟨⟨PresheafOfModules.homMk (M₁ := N.val) (M₂ := N'.val)
    { app W := AddCommGrpCat.ofHom (AddMonoidHom.mk' (φ W.unop) fun n m ↦ ext fun x hx ↦ ?_)
      naturality W W' i := ?_ } fun W r m ↦ ext fun x hx ↦ ?_⟩, fun W n x hx ↦ hφ W n x hx⟩
  · refine rel_unique (hφ _ _ x hx) ?_
    rw [map_add, map_add]
    exact rel_add (hφ _ n x hx) (hφ _ m x hx)
  · ext n
    refine ext fun x hx ↦ rel_unique (hφ _ _ x hx) ?_
    have h := hφ W.unop n x (i.unop.le hx)
    rw [← TopCat.Presheaf.germ_res_apply N.presheaf i.unop x hx,
      ← TopCat.Presheaf.germ_res_apply N'.presheaf i.unop x hx] at h
    exact h
  · refine rel_unique (hφ _ _ x hx) ?_
    have h := rel_smul (S.presheaf.germ W.unop x hx r) (hφ _ m x hx)
    rw [← Scheme.Modules.germ_smul, ← Scheme.Modules.germ_smul] at h
    exact h

private theorem exists_iso (Q : DualFrames P N) (R : DualFrames P N') : ∃ e : N ≅ N',
    ∀ (W : S.Opens) (n : Γ(N, W)) (x : S) (hx : x ∈ W),
      Rel Q R x (N.presheaf.germ W x hx n) (N'.presheaf.germ W x hx (e.hom.app W n)) := by
  obtain ⟨φ, hφ⟩ := exists_hom Q R
  obtain ⟨ψ, hψ⟩ := exists_hom R Q
  have key {N N' : S.Modules} {Q : DualFrames P N} {R : DualFrames P N'} {φ : N ⟶ N'} {ψ : N' ⟶ N}
      (hφ : ∀ (W : S.Opens) (n : Γ(N, W)) (x : S) (hx : x ∈ W),
        Rel Q R x (N.presheaf.germ W x hx n) (N'.presheaf.germ W x hx (φ.app W n)))
      (hψ : ∀ (W : S.Opens) (n : Γ(N', W)) (x : S) (hx : x ∈ W),
        Rel R Q x (N'.presheaf.germ W x hx n) (N.presheaf.germ W x hx (ψ.app W n))) :
      φ ≫ ψ = 𝟙 N := by
    apply Scheme.Modules.hom_ext
    intro W
    ext n
    refine TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ W _ _ fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Q.cover x
    obtain ⟨j, hj⟩ := R.cover x
    obtain ⟨r, hr⟩ := (germ_bijective (Q.hs i) hi).2 (P.presheaf.germ _ x hj (R.s j))
    obtain ⟨r', hr'⟩ := (germ_bijective (R.hs j) hj).2 (P.presheaf.germ _ x hi (Q.s i))
    obtain ⟨c, hc⟩ := (germ_bijective (Q.ht i) hi).2 (N.presheaf.germ W x hx n)
    dsimp only at hr hr' hc
    have h : r * r' = 1 := (germ_bijective (R.hs j) hj).1 (by
      dsimp only
      rw [mul_smul, hr', hr, one_smul])
    refine (hψ W _ x hx j i hj hi r' _ hr'.symm
      (hφ W n x hx i j hi hj r c hr.symm hc.symm)).trans ?_
    rw [mul_assoc, h, mul_one]
    exact hc
  exact ⟨⟨φ, ψ, key hφ hψ, key hψ hφ⟩, hφ⟩

-- The value of a pairing on two local sections.
private def pair (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S) (s : Γ(P, U))
    (t : Γ(N, U)) : Γ(S, U) := b.app U (tensorSectionAt P N U s t)

private theorem pair_smul (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S)
    (r c : Γ(S, U)) (s : Γ(P, U)) (t : Γ(N, U)) :
    pair b (r • s) (c • t) = r * c * pair b s t := by
  unfold pair
  rw [tensorSectionAt_smul]
  exact b.app_smul _ _

private theorem pair_res (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S) {W : S.Opens}
    (i : W ⟶ U) (s : Γ(P, U)) (t : Γ(N, U)) :
    S.presheaf.map i.op (pair b s t) = pair b (P.presheaf.map i.op s) (N.presheaf.map i.op t) := by
  unfold pair
  rw [← tensorSectionAt_res]
  exact (NatTrans.naturality_apply b.mapPresheaf i.op _).symm

private theorem germ_pair (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S)
    {hU : x ∈ U} {hV : x ∈ V} {s : Γ(P, U)} {t : Γ(N, U)} {s' : Γ(P, V)} {t' : Γ(N, V)}
    {r c : S.presheaf.stalk x} (hs : P.presheaf.germ U x hU s = r • P.presheaf.germ V x hV s')
    (ht : N.presheaf.germ U x hU t = c • N.presheaf.germ V x hV t') :
    S.presheaf.germ U x hU (pair b s t) = r * c * S.presheaf.germ V x hV (pair b s' t') := by
  have res {U W : S.Opens} (i : W ≤ U) (hx : x ∈ W) (s : Γ(P, U)) (t : Γ(N, U)) :
      S.presheaf.germ W x hx (pair b (P.presheaf.map (homOfLE i).op s)
        (N.presheaf.map (homOfLE i).op t)) = S.presheaf.germ U x (i hx) (pair b s t) := by
    rw [← pair_res, TopCat.Presheaf.germ_res_apply]
  obtain ⟨W, hW, i, j, a, rfl, e⟩ := exists_smul_of_germ hs
  have ht' : N.presheaf.germ W x hW (N.presheaf.map (homOfLE i).op t) =
      c • N.presheaf.germ W x hW (N.presheaf.map (homOfLE j).op t') := by
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, ht]
  obtain ⟨W', hW', i', j', d, rfl, e'⟩ := exists_smul_of_germ ht'
  rw [← res i hW, e, ← res j hW, ← res i' hW', ← res j' hW', Scheme.Modules.map_smul, e', pair_smul,
    map_mul, map_mul, TopCat.Presheaf.germ_res_apply]

private theorem isFrameOn_of_pair {b : CurvePositivity.moduleTensor S P N ⟶ structureModule S}
    (hP : IsLineBundle P) (hN : IsLineBundle N) {s : Γ(P, U)} {t : Γ(N, U)} (h : pair b s t = 1) :
    IsFrameOn s U ∧ IsFrameOn t U := by
  have key (x) (hx : x ∈ U) :
      (Function.Bijective fun r : S.presheaf.stalk x ↦ r • P.presheaf.germ U x hx s) ∧
        Function.Bijective fun r : S.presheaf.stalk x ↦ r • N.presheaf.germ U x hx t := by
    obtain ⟨V₁, h₁, s₁, hs₁⟩ := exists_frame hP x
    obtain ⟨V₂, h₂, t₂, ht₂⟩ := exists_frame hN x
    have hV : x ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
    have hs := germ_bijective ((hs₁.map (homOfLE inf_le_left)).mono inf_le_left) hV
    have ht := germ_bijective ((ht₂.map (homOfLE inf_le_right)).mono inf_le_right) hV
    obtain ⟨r, hr⟩ := hs.2 (P.presheaf.germ U x hx s)
    obtain ⟨c, hc⟩ := ht.2 (N.presheaf.germ U x hx t)
    have h' := germ_pair b hr.symm hc.symm
    rw [h, map_one, mul_assoc] at h'
    dsimp only at hr hc
    rw [← hr, ← hc]
    exact ⟨bijective_smul_smul hs (IsUnit.of_mul_eq_one _ h'.symm),
      bijective_smul_smul ht (IsUnit.of_mul_eq_one _ ((mul_left_comm _ _ _).trans h'.symm))⟩
  exact ⟨isFrameOn_of_germ _ fun x hx ↦ (key x hx).1, isFrameOn_of_germ _ fun x hx ↦ (key x hx).2⟩

private def ofPairing (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S)
    (hP : IsLineBundle P) (hN : IsLineBundle N)
    (h : ∀ x, ∃ (U : S.Opens) (_ : x ∈ U) (s : Γ(P, U)) (t : Γ(N, U)), pair b s t = 1) :
    DualFrames P N where
  ι := {i : Σ U : S.Opens, Γ(P, U) × Γ(N, U) // pair b i.2.1 i.2.2 = 1}
  U i := i.1.1
  s i := i.1.2.1
  t i := i.1.2.2
  hs i := (isFrameOn_of_pair hP hN i.2).1
  ht i := (isFrameOn_of_pair hP hN i.2).2
  cover x :=
    have ⟨U, hx, s, t, e⟩ := h x
    ⟨⟨⟨U, s, t⟩, e⟩, hx⟩
  trans i j x hi hj r e := by
    obtain ⟨c, hc⟩ := (germ_bijective (isFrameOn_of_pair hP hN j.2).2 hj).2
      (N.presheaf.germ i.1.1 x hi i.1.2.2)
    have h' := germ_pair b e hc.symm
    rw [i.2, j.2, map_one, map_one, mul_one] at h'
    dsimp only at hc
    rw [← hc, smul_smul, ← h', one_smul]

-- The local frames of a line bundle and of its algebraic dual, paired to one.
private def ofDualLine {K : Type} [Field K] {X : Over (Spec (.of K))} {L : X.left.Modules}
    (hL : IsLineBundle L) (D : MetrizedLineOperationModels.DualLine K X L) :
    DualFrames L D.line :=
  ofPairing D.evaluation hL D.isLine fun x ↦ by
    obtain ⟨U, hx, s, hs⟩ := exists_frame hL x
    obtain ⟨t, -, ht⟩ := MetrizedLineOperations.exists_normalized_dualFrame D hs
    exact ⟨U, hx, s, t, ht⟩

end DualFrames

end Frames

section Valued

open ValuedLineFibres MetrizedLineOperationModels

variable {K : Type} [NormedField K] {Y : Over (Spec (.of K))} {S : Scheme.{0}}
  {P N : Y.left.Modules}

-- The value of a germ in the completed fibre.
private abbrev value (p : Point K Y) (a : P.presheaf.stalk p.schemePoint) : Fibre K Y P p :=
  (1 : CompletedResidue K Y p) ⊗ₜ[Y.left.presheaf.stalk p.schemePoint] a

private theorem value_smul (p : Point K Y) (r : Y.left.presheaf.stalk p.schemePoint)
    (a : P.presheaf.stalk p.schemePoint) :
    value p (r • a) = localScalarMap K Y p r • value p a := by
  rw [value, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    smul_eq_mul, mul_one]
  rfl

private theorem evaluate_localPullback (f : Y.left ⟶ S) {M : S.Modules} {p : Point K Y}
    {U V : S.Opens} {hU : f p.schemePoint ∈ U} {hV : f p.schemePoint ∈ V} {s : Γ(M, U)}
    {t : Γ(M, V)} {r : S.presheaf.stalk (f p.schemePoint)}
    (h : M.presheaf.germ U _ hU s = r • M.presheaf.germ V _ hV t) :
    evaluateSection K Y _ (localPullback f M U s) p hU =
      localScalarMap K Y p (f.stalkMap _ r) •
        evaluateSection K Y _ (localPullback f M V t) p hV :=
  (congrArg (value p) (germ_localPullback f h)).trans (value_smul p _ _)

private theorem evaluate_ne_zero {U : Y.left.Opens} {s : Γ(P, U)} (hs : IsFrameOn s U)
    {p : Point K Y} (hp : p.schemePoint ∈ U) : evaluateSection K Y P s p hp ≠ 0 := by
  obtain ⟨e, he⟩ := coord_frame p hp s hs
  intro h
  rw [h, map_zero] at he
  exact zero_ne_one he

private theorem exists_smul_eq {U : Y.left.Opens} {s : Γ(P, U)} (hs : IsFrameOn s U)
    {p : Point K Y} (hp : p.schemePoint ∈ U) (z : Fibre K Y P p) :
    ∃ c : CompletedResidue K Y p, z = c • evaluateSection K Y P s p hp := by
  obtain ⟨e, he⟩ := coord_frame p hp s hs
  exact ⟨e z, e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])⟩

/- The norm on a line dual to a normed line: the dual of a frame has the inverse norm. The
frame used at each point is irrelevant (`dualNorm_mul`). -/
private def dualNorm (Q : DualFrames P N) (n : MetrizedLine K Y P) (p : Point K Y) :
    FibreNorm K Y N p :=
  let h := Q.cover p.schemePoint
  let e := (coord_frame p h.choose_spec _ (Q.ht _)).choose
  let w := (n.fibreNorm p).norm (evaluateSection K Y P (Q.s _) p h.choose_spec)
  have hw : 0 < w := (n.fibreNorm p).nonnegative _ |>.lt_of_ne' fun hw ↦
    evaluate_ne_zero (Q.hs _) h.choose_spec (((n.fibreNorm p).zero _).mp hw)
  { norm := fun z ↦ ‖e z‖ * w⁻¹
    nonnegative := fun z ↦ by positivity
    zero := fun z ↦ by simp [hw.ne']
    triangle := fun z z' ↦ by
      rw [map_add, ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    homogeneous := fun a z ↦ by rw [map_smul, smul_eq_mul, norm_mul, mul_assoc] }

private theorem dualNorm_mul (Q : DualFrames P N) (n : MetrizedLine K Y P) (p : Point K Y) {i}
    (hi : p.schemePoint ∈ Q.U i) {r : Y.left.presheaf.stalk p.schemePoint}
    {a : P.presheaf.stalk p.schemePoint} {b : N.presheaf.stalk p.schemePoint}
    (ha : a = r • P.presheaf.germ _ _ hi (Q.s i)) (hb : N.presheaf.germ _ _ hi (Q.t i) = r • b) :
    (dualNorm Q n p).norm (value p b) * (n.fibreNorm p).norm (value p a) = 1 := by
  obtain ⟨j, hj, h⟩ : ∃ j, ∃ hj : p.schemePoint ∈ Q.U j,
      (dualNorm Q n p).norm (value p (N.presheaf.germ _ _ hj (Q.t j))) *
        (n.fibreNorm p).norm (value p (P.presheaf.germ _ _ hj (Q.s j))) = 1 := by
    have hj := (Q.cover p.schemePoint).choose_spec
    refine ⟨_, hj, ?_⟩
    change ‖(coord_frame p hj _ (Q.ht _)).choose (evaluateSection K Y N (Q.t _) p hj)‖ *
      ((n.fibreNorm p).norm (evaluateSection K Y P (Q.s _) p hj))⁻¹ *
        (n.fibreNorm p).norm (evaluateSection K Y P (Q.s _) p hj) = 1
    rw [(coord_frame p hj _ (Q.ht _)).choose_spec, norm_one, one_mul, inv_mul_cancel₀]
    exact fun h ↦ evaluate_ne_zero (Q.hs _) hj (((n.fibreNorm p).zero _).mp h)
  obtain ⟨c, hc⟩ := (germ_bijective (Q.hs j) hj).2 (P.presheaf.germ _ _ hi (Q.s i))
  dsimp only at hc
  rw [Q.trans i j _ hi hj c hc.symm, hb, smul_smul, value_smul, (dualNorm Q n p).homogeneous] at h
  rw [ha, ← hc, smul_smul, value_smul, (n.fibreNorm p).homogeneous, mul_comm r c, ← h]
  ring

/- The dual of a metrized line. -/
private def dualMetrized (Q : DualFrames P N) (n : MetrizedLine K Y P) : MetrizedLine K Y N where
  line := Q.right
  fibreNorm := dualNorm Q n
  continuous V t := continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨i, hi⟩ := Q.cover x.1.schemePoint
    let W := V ⊓ Q.U i
    obtain ⟨a, ha⟩ := (Q.ht i (inf_le_right : W ≤ _) inf_le_right).2
      (N.presheaf.map (homOfLE inf_le_left).op t)
    let D : Set {p : Point K Y // p.schemePoint ∈ V} := {p | p.1.schemePoint ∈ Q.U i}
    have hD : IsOpen D := by
      refine IsOpen.preimage (t := {p : Point K Y | p.schemePoint ∈ Q.U i}) continuous_subtype_val
        (TopologicalSpace.isOpen_generateFrom_of_mem ⟨Q.U i, 0, Set.univ, isOpen_univ, ?_⟩)
      ext p
      simp
    let w : D → {p : Point K Y // p.schemePoint ∈ W} := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
    have hw : Continuous w :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    let σ := P.presheaf.map (homOfLE (inf_le_right : W ≤ Q.U i)).op (Q.s i)
    have h₁ := (n.continuous W (a • σ)).comp hw
    have h₂ := (n.continuous W σ).comp hw
    have hσ (p : D) : evaluateSection K Y P σ p.1.1 (w p).2 =
        evaluateSection K Y P (Q.s i) p.1.1 p.2 :=
      congrArg (value p.1.1) (TopCat.Presheaf.germ_res_apply _ _ _ _ _)
    have h₀ (p : D) : (n.fibreNorm p.1.1).norm (evaluateSection K Y P σ p.1.1 (w p).2) ≠ 0 :=
      fun h ↦ evaluate_ne_zero (Q.hs i) p.2 ((hσ p).symm.trans (((n.fibreNorm _).zero _).mp h))
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hD.mem_nhds hi)
    refine (h₁.mul ((h₂.inv₀ h₀).pow 2)).congr fun p ↦ ?_
    have h₃ := dualNorm_mul Q n p.1.1 p.2 (one_smul _ _).symm (one_smul _ _).symm
    have h₄ : evaluateSection K Y N t p.1.1 p.1.2 = completionUnit K Y p.1.1
        (Y.left.evaluation W _ (w p).2 a) • value p.1.1 (N.presheaf.germ _ _ p.2 (Q.t i)) :=
      (congrArg (value p.1.1)
        (germ_of_smul inf_le_left inf_le_right ha.symm (w p).2)).trans (value_smul _ _ _)
    have h₅ := h₀ p
    change (n.fibreNorm p.1.1).norm (evaluateSection K Y P (a • σ) p.1.1 (w p).2) *
      ((n.fibreNorm p.1.1).norm (evaluateSection K Y P σ p.1.1 (w p).2))⁻¹ ^ 2 =
        (dualNorm Q n p.1.1).norm (evaluateSection K Y N t p.1.1 p.1.2)
    rw [evaluateSection_smul, (n.fibreNorm _).homogeneous, h₄, (dualNorm Q n _).homogeneous]
    change _ * (n.fibreNorm p.1.1).norm (evaluateSection K Y P (Q.s i) p.1.1 p.2) = 1 at h₃
    rw [← hσ] at h₃
    rw [eq_inv_of_mul_eq_one_left h₃]
    field_simp
    rfl

private theorem exists_comparison {Z : Over (Spec (.of K))} {j : Y ⟶ Z} {l l' : Z.left.Modules}
    (F : PullbackFibre K Z l' j) (hl : IsLineBundle l) (p : Point K Y) :
    letI := (F.embedding p).toAlgebra
    ∃ c : CompletedResidue K Y p ⊗[CompletedResidue K Z (mapPoint K Y j p)]
        Fibre K Z l (mapPoint K Y j p) ≃ₗ[CompletedResidue K Y p]
          Fibre K Y ((Scheme.Modules.pullback j.left).obj l) p,
      ∀ (U : Z.left.Opens) (s : Γ(l, U)) (hp : j.left p.schemePoint ∈ U),
        c (1 ⊗ₜ evaluateSection K Z l s (mapPoint K Y j p) hp) =
          evaluateSection K Y _
            (localPullbackSection j.left l U (j.left ⁻¹ᵁ U) (by rfl) s) p hp := by
  let := (F.embedding p).toAlgebra
  obtain ⟨V, hV, t, ht⟩ := exists_frame hl (j.left p.schemePoint)
  obtain ⟨e, he⟩ := coord_frame (mapPoint K Y j p) hV t ht
  obtain ⟨d, hd⟩ := coord_frame p hV _ (isFrameOn_localPullback j.left hl ht)
  refine ⟨((e.baseChange _ (CompletedResidue K Y p) _ _).trans
    (TensorProduct.AlgebraTensorModule.rid (CompletedResidue K Z (mapPoint K Y j p))
      (CompletedResidue K Y p) (CompletedResidue K Y p))).trans d.symm, fun U s hp ↦ ?_⟩
  obtain ⟨r, hr⟩ := (germ_bijective ht hV).2 (l.presheaf.germ U _ hp s)
  have h₁ : evaluateSection K Z l s (mapPoint K Y j p) hp =
      localScalarMap K Z (mapPoint K Y j p) r • evaluateSection K Z l t _ hV :=
    (congrArg (value (mapPoint K Y j p)) hr.symm).trans (value_smul _ _ _)
  have h₂ : F.embedding p (localScalarMap K Z (mapPoint K Y j p) r) =
      localScalarMap K Y p (j.left.stalkMap _ r) :=
    (F.unit_normalized p _).trans (congrArg (completionUnit K Y p)
      (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap j.left p.schemePoint) r))
  rw [localPullbackSection_eq, evaluate_localPullback j.left hr.symm]
  apply d.injective
  rw [map_smul, hd, LinearEquiv.trans_apply, d.apply_symm_apply, h₁]
  change TensorProduct.AlgebraTensorModule.rid (CompletedResidue K Z (mapPoint K Y j p))
    (CompletedResidue K Y p) (CompletedResidue K Y p) ((1 : CompletedResidue K Y p) ⊗ₜ e _) = _
  rw [map_smul, he, TensorProduct.AlgebraTensorModule.rid_tmul, smul_eq_mul, mul_one,
    Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
  exact h₂

-- The residue field maps of a pullback do not depend on the line.
private def changeFibre {Z : Over (Spec (.of K))} {j : Y ⟶ Z} {l l' : Z.left.Modules}
    (F : PullbackFibre K Z l' j) (hl : IsLineBundle l) : PullbackFibre K Z l j where
  embedding := F.embedding
  unit_normalized := F.unit_normalized
  isometry := F.isometry
  comparison p := (exists_comparison F hl p).choose
  section_normalized U s p hp := (exists_comparison F hl p).choose_spec U s hp

end Valued

section Adelic

open PlacewiseMetrizedLineModels AdelicCompletionEvaluations RationalAdelicModelMetrics
open BoundaryMetricCompletionModels MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open ValuedLineFibres (evaluateSection)

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L P N : X.left.Modules}

private def dualMetric (Q : DualFrames P N) (m : MetrizedLine A X P) : MetrizedLine A X N where
  line := Q.right
  metric v := dualMetrized (Q.pullback (placeProjection A X v)) (m.metric v)

private theorem dualMetric_mul (Q : DualFrames P N) (m : MetrizedLine A X P) {v : A.places}
    {p : Point (A := A) (X := X) v} {U V : X.left.Opens} {a : Γ(P, U)} {b : Γ(N, V)}
    {hU : placeProjection A X v p.schemePoint ∈ U} {hV : placeProjection A X v p.schemePoint ∈ V}
    {i} (hi : placeProjection A X v p.schemePoint ∈ Q.U i)
    {r : X.left.presheaf.stalk (placeProjection A X v p.schemePoint)}
    (ha : P.presheaf.germ U _ hU a = r • P.presheaf.germ _ _ hi (Q.s i))
    (hb : N.presheaf.germ _ _ hi (Q.t i) = r • N.presheaf.germ V _ hV b) :
    norm (dualMetric Q m) v p
        (evaluateSection _ _ _ (localPullback (placeProjection A X v) N V b) p hV) *
      norm m v p (evaluateSection _ _ _ (localPullback (placeProjection A X v) P U a) p hU) = 1 :=
  dualNorm_mul (Q.pullback (placeProjection A X v)) (m.metric v) p hi
    (germ_localPullback _ ha) (germ_localPullback _ hb)

private theorem placeSection_eq (U : X.left.Opens) (s : Γ(L, U)) (v : A.places) :
    placeSection U s v = localPullback (placeProjection A X v) L U s :=
  localPullbackSection_eq _ _ _ _

private theorem norm_dualMetric (hL : IsLineBundle L) {D : AlgebraicDual (X := X) (L := L)}
    (F : AllPlaceDual (A := A) D) (m : MetrizedLine A X L) (v : A.places)
    (p : Point (A := A) (X := X) v) (z : Vector (L := D.line) v p) (w : Vector (L := L) v p)
    (hw : w ≠ 0) : norm (dualMetric (DualFrames.ofDualLine hL D) m) v p z =
      ‖F.map v p z w‖ / norm m v p w := by
  let Q := DualFrames.ofDualLine hL D
  obtain ⟨i, hi⟩ := Q.cover (placeProjection A X v p.schemePoint)
  let Qv := Q.pullback (placeProjection A X v)
  have h₁ := dualMetric_mul Q m (v := v) (p := p) hi (one_smul _ _).symm (one_smul _ _).symm
  have h₂ := F.normalized _ (Q.s i) (Q.t i) v p hi
  rw [placeSection_eq, placeSection_eq] at h₂
  have h₂ := h₂.trans ((congrArg (fun x : Γ(X.left, Q.U i) ↦
    ValuedLineFibres.completionUnit _ _ p ((placeScheme A X v).left.evaluation _ p.schemePoint hi
      ((placeProjection A X v).app _ x))) i.2).trans (by rw [map_one, map_one, map_one]))
  obtain ⟨c, rfl⟩ := exists_smul_eq (Qv.ht i) hi z
  obtain ⟨d, rfl⟩ := exists_smul_eq (Qv.hs i) hi w
  have hz := ((dualMetric Q m).metric v).fibreNorm p |>.homogeneous c
    (evaluateSection _ _ _ (Qv.t i) p hi)
  have hw' := (m.metric v).fibreNorm p |>.homogeneous d (evaluateSection _ _ _ (Qv.s i) p hi)
  have hF : F.map v p (c • evaluateSection _ _ _ (Qv.t i) p hi)
      (d • evaluateSection _ _ _ (Qv.s i) p hi) = c * d := by
    rw [map_smul, map_smul, LinearMap.smul_apply]
    refine (congrArg (fun x ↦ d • c • x) h₂).trans ?_
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  refine hz.trans ((eq_div_iff fun h ↦ hw ((norm_zero_iff _ _ _ _).mp h)).mpr ?_)
  rw [hF, norm_mul]
  refine (congrArg (_ * ·) hw').trans ((mul_mul_mul_comm _ _ _ _).trans ?_)
  exact (congrArg (‖c‖ * ‖d‖ * ·) h₁).trans (mul_one _)

private theorem dualMetric_power (Q : DualFrames P N) {n : ℕ}
    (G : AllPlacePower (A := A) (X := X) (L := P) n)
    (G' : AllPlacePower (A := A) (X := X) (L := N) n)
    {m : MetrizedLine A X P} {m' : MetrizedLine A X (CurvePositivity.power P n)}
    (h : ∀ v p z, norm m' v p (G.map v p z) = norm m v p z ^ n) (v : A.places)
    (p : Point (A := A) (X := X) v) (z : Vector (L := N) v p) :
    norm (dualMetric (Q.power n) m') v p (G'.map v p z) = norm (dualMetric Q m) v p z ^ n := by
  obtain ⟨i, hi⟩ := Q.cover (placeProjection A X v p.schemePoint)
  let Qv := Q.pullback (placeProjection A X v)
  have h₁ := dualMetric_mul Q m (v := v) (p := p) hi (one_smul _ _).symm (one_smul _ _).symm
  have h₂ := dualMetric_mul (Q.power n) m' (v := v) (p := p) hi (one_smul _ _).symm
    (one_smul _ _).symm
  have hG := G.section_normalized _ (Q.s i) v p hi
  have hG' := G'.section_normalized _ (Q.t i) v p hi
  rw [placeSection_eq, placeSection_eq] at hG hG'
  obtain ⟨c, rfl⟩ := exists_smul_eq (Qv.ht i) hi z
  have hT := h v p (evaluateSection _ _ _ (Qv.s i) p hi)
  have hz := ((dualMetric Q m).metric v).fibreNorm p |>.homogeneous c
    (evaluateSection _ _ _ (Qv.t i) p hi)
  have hz' := ((dualMetric (Q.power n) m').metric v).fibreNorm p |>.homogeneous (c ^ n)
    (evaluateSection _ _ _ (((Q.power n).pullback (placeProjection A X v)).t i) p hi)
  have h₃ := (congrArg (_ * ·) ((congrArg (norm m' v p) hG).symm.trans hT)).symm.trans h₂
  have h₄ := (mul_pow _ _ n).symm.trans ((congrArg (· ^ n) h₁).trans (one_pow n))
  have hn := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₄) (h₃.trans h₄.symm)
  refine (congrArg (norm (dualMetric (Q.power n) m') v p)
    ((G'.homogeneous v p c _).trans (congrArg (c ^ n • ·) hG'))).trans (hz'.trans ?_)
  exact (congrArg₂ (· * ·) (norm_pow c n) hn).trans
    ((mul_pow _ _ n).symm.trans (congrArg (· ^ n) hz).symm)

end Adelic

section Model

open PlacewiseMetrizedLineModels AdelicCompletionEvaluations AdelicArithmeticModelFrames
open ValuedLineFibres (evaluateSection)
open Scheme.Modules (pullbackComp)

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {P N : X.left.Modules}

private theorem localPullback_natural {X Y : Scheme.{0}} (f : Y ⟶ X) {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).map φ).app (f ⁻¹ᵁ U) (localPullback f M U s) =
      localPullback f N U (φ.app U s) :=
  (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality φ)).symm

private theorem pullModelSection_eq (M : ArithmeticModel A X P) (v : A.places) {U : M.scheme.Opens}
    (s : Γ(M.line, U)) : pullModelSection M v s =
      localPullback (placeProjection A X v) P ((M.openMap.left ≫ M.genericMap) ⁻¹ᵁ U)
        (M.genericLine.hom.app _ (localPullback (M.openMap.left ≫ M.genericMap) M.line U s)) := by
  refine Eq.trans ?_ (localPullback_natural (placeProjection A X v) M.genericLine.hom
    ((M.openMap.left ≫ M.genericMap) ⁻¹ᵁ U)
      (localPullback (M.openMap.left ≫ M.genericMap) M.line U s))
  exact congrArg (((Scheme.Modules.pullback (placeProjection A X v)).map M.genericLine.hom).app _)
    (Scheme.Modules.PullSections.pullbackComp_inv_app_localPullback (placeProjection A X v)
      (M.openMap.left ≫ M.genericMap) M.line U s)

-- The same arithmetic model with another line on the total space.
private def replaceLine (M : ArithmeticModel A X P) (l : M.scheme.Modules) (hl : IsLineBundle l)
    (e : (Scheme.Modules.pullback (M.openMap.left ≫ M.genericMap)).obj l ≅ N) :
    ArithmeticModel A X N := { M with line := l, isLine := hl, genericLine := e }

-- Model sections of two dual lines on the total space take inverse norms.
private theorem dualMetric_model (Q : DualFrames P N) (m : MetrizedLine A X P)
    (M : ArithmeticModel A X P) {l : M.scheme.Modules} (Q₀ : DualFrames M.line l)
    (hl : IsLineBundle l)
    {e : (Scheme.Modules.pullback (M.openMap.left ≫ M.genericMap)).obj l ≅ N}
    (he : ∀ (W : X.left.Opens) n (x : X.left) (hx : x ∈ W),
      ((Q₀.pullback (M.openMap.left ≫ M.genericMap)).map M.genericLine).Rel Q x
        (Scheme.Modules.presheaf _ |>.germ W x hx n) (N.presheaf.germ W x hx (e.hom.app W n)))
    {v : A.places} {p : Point (A := A) (X := X) v} (i : Q₀.ι)
    (hi : placeModelMap M v p.schemePoint ∈ Q₀.U i) :
    norm (dualMetric Q m) v p
        (evaluateSection _ _ _ (pullModelSection (replaceLine M l hl e) v (Q₀.t i)) p hi) *
      norm m v p (evaluateSection _ _ _ (pullModelSection M v (Q₀.s i)) p hi) = 1 := by
  rw [pullModelSection_eq, pullModelSection_eq]
  let Q₁ := (Q₀.pullback (M.openMap.left ≫ M.genericMap)).map M.genericLine
  obtain ⟨j, hj⟩ := Q.cover (placeProjection A X v p.schemePoint)
  have hi' : placeProjection A X v p.schemePoint ∈ Q₁.U i := hi
  obtain ⟨r, hr⟩ := (germ_bijective (Q.hs j) hj).2 (P.presheaf.germ _ _ hi' (Q₁.s i))
  obtain ⟨r', hr'⟩ := (germ_bijective (Q₁.hs i) hi').2 (P.presheaf.germ _ _ hj (Q.s j))
  dsimp only at hr hr'
  have h : r * r' = 1 := (germ_bijective (Q₁.hs i) hi').1 (by
    dsimp only
    rw [mul_smul, hr', hr, one_smul])
  refine dualMetric_mul Q m hj hr.symm ?_
  have h' := he _ (Q₁.t i) _ hi' i j hi' hj r' 1 hr'.symm (one_smul _ _).symm
  rw [one_mul] at h'
  refine Eq.trans ?_ (congrArg (r • ·) h').symm
  dsimp only
  rw [smul_smul, h, one_smul]

open CompactificationMetricExtensions MetrizedLineOperationModels

private theorem localPullback_comp_hom {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules)
    (U : X.Opens) (s : Γ(M, U)) :
    ((pullbackComp g f).hom.app M).app (g ⁻¹ᵁ f ⁻¹ᵁ U)
      (localPullback g _ (f ⁻¹ᵁ U) (localPullback f M U s)) = localPullback (g ≫ f) M U s := by
  rw [← Scheme.Modules.PullSections.pullbackComp_inv_app_localPullback]
  exact congrArg (fun φ ↦ φ.app (g ⁻¹ᵁ f ⁻¹ᵁ U) (localPullback (g ≫ f) M U s))
    ((pullbackComp g f).inv_hom_id_app M)

private theorem evaluate_congr {K : Type} [NormedField K] {Y : Over (Spec (.of K))} {S : Scheme.{0}}
    {f g : Y.left ⟶ S} (h : f = g) {l : S.Modules} {P : Y.left.Modules}
    (e : (Scheme.Modules.pullback g).obj l ≅ P) {U : S.Opens} (s : Γ(l, U))
    (p : ValuedLineFibres.Point K Y) (hf : f p.schemePoint ∈ U) (hg : g p.schemePoint ∈ U) :
    evaluateSection K Y P ((eqToIso (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj l) h) ≪≫
      e).hom.app (f ⁻¹ᵁ U) (localPullback f l U s)) p hf =
      evaluateSection K Y P (e.hom.app (g ⁻¹ᵁ U) (localPullback g l U s)) p hg := by
  subst h
  rw [eqToIso_refl, Iso.refl_trans]

private theorem placeOpen_model (M : ArithmeticModel A X P) (v : A.places) :
    (placeOpen M v).left ≫ placeProjection A M.compactification v ≫ M.genericMap =
      placeModelMap M v := by
  rw [← Category.assoc, placeOpen_projection]
  rfl

-- Both descriptions of a model section on the open part have the same value.
private theorem evaluate_placeOpenLine (M : ArithmeticModel A X P) (v : A.places)
    {U : M.scheme.Opens} (s : Γ(M.line, U)) (p : Point (A := A) (X := X) v)
    (hp : (placeOpen M v).left p.schemePoint ∈
      placeProjection A M.compactification v ⁻¹ᵁ M.genericMap ⁻¹ᵁ U)
    (hp' : placeModelMap M v p.schemePoint ∈ U) :
    evaluateSection _ _ _ ((placeOpenLine M v).hom.app _
      (localPullback (placeOpen M v).left _ _
        (localPullback (placeProjection A M.compactification v) _ _
        (localPullback M.genericMap M.line U s)))) p hp =
      evaluateSection _ _ _ (pullModelSection M v s) p hp' := by
  have h := placeOpen_model M v
  refine Eq.trans ?_ (evaluate_congr h (placeModelLine M v) s p hp hp')
  refine congrArg (fun z ↦ evaluateSection _ _ _ ((eqToIso (congrArg
    (fun g ↦ (Scheme.Modules.pullback g).obj M.line) h) ≪≫ placeModelLine M v).hom.app _ z) p hp) ?_
  let j := (placeOpen M v).left
  let q := placeProjection A M.compactification v
  refine (congrArg (((pullbackComp j (q ≫ M.genericMap)).hom.app M.line).app _)
    ((localPullback_natural j ((pullbackComp q M.genericMap).hom.app M.line) _ _).trans
      (congrArg (localPullback j _ _) (localPullback_comp_hom M.genericMap q M.line U s)))).trans ?_
  exact localPullback_comp_hom (q ≫ M.genericMap) j M.line U s

private def comapMetric {K : Type} [NormedField K] {Y : Over (Spec (.of K))} {P N : Y.left.Modules}
    (hP : IsLineBundle P) {e : P ≅ N} (F : FibreIso K Y P N e)
    (n : ValuedLineFibres.MetrizedLine K Y N) : ValuedLineFibres.MetrizedLine K Y P where
  line := hP
  fibreNorm p := {
    norm := fun z ↦ (n.fibreNorm p).norm (F.map p z)
    nonnegative := fun _ ↦ (n.fibreNorm p).nonnegative _
    zero := fun z ↦ ((n.fibreNorm p).zero _).trans (F.map p).map_eq_zero_iff
    triangle := fun z w ↦ by
      rw [map_add]
      exact (n.fibreNorm p).triangle _ _
    homogeneous := fun a z ↦ by
      rw [map_smul]
      exact (n.fibreNorm p).homogeneous _ _ }
  continuous U s := (n.continuous U (e.hom.app U s)).congr fun p ↦
    congrArg (n.fibreNorm p.val).norm (F.section_normalized U s p.val p.property).symm

-- The norm of a model section on the open part is that of its value on the compactification.
private theorem norm_pullModelSection {m : MetrizedLine A X P} {M : ArithmeticModel A X P}
    (E : Extension M m) {v : A.places} {p : Point (A := A) (X := X) v} {U : M.scheme.Opens}
    (s : Γ(M.line, U)) (hp : (placeOpen M v).left p.schemePoint ∈
      placeProjection A M.compactification v ⁻¹ᵁ M.genericMap ⁻¹ᵁ U)
    (hp' : placeModelMap M v p.schemePoint ∈ U) :
    norm m v p (evaluateSection _ _ _ (pullModelSection M v s) p hp') =
      norm E.metric v (mapPoint _ _ (placeOpen M v) p) (evaluateSection _ _ _
        (localPullback (placeProjection A M.compactification v) (compactLine M) _
          (localPullback M.genericMap M.line U s)) _ hp) := by
  let t := localPullback (placeProjection A M.compactification v) (compactLine M) _
    (localPullback M.genericMap M.line U s)
  have h₁ := (E.lineFibre v).section_normalized _
    (localPullbackSection (placeOpen M v).left _ _ _ (by rfl) t) p hp
  have h₂ := (E.fibre v).section_normalized _ t p hp
  have h₃ := (E.pullback v).normalized p 1 (evaluateSection _ _ _ t _ hp)
  rw [norm_one, one_mul] at h₃
  refine Eq.trans ?_ ((E.norm_normalized v p _).trans
    ((congrArg ((E.pullback v).metric.fibreNorm p).norm h₂).symm.trans h₃))
  refine congrArg (norm m v p) (Eq.trans ?_ h₁.symm)
  refine (evaluate_placeOpenLine M v s p hp hp').symm.trans ?_
  exact congrArg (fun t ↦ evaluateSection _ _ _ ((placeOpenLine M v).hom.app _ t) p hp)
    (localPullbackSection_eq (placeOpen M v).left _ _ t).symm

/- A metric on the target of an isomorphism from a pulled back line is a pullback metric as soon as
it has the right values on local frames. -/
private def pullbackMetricOfFrames {K : Type} [NormedField K] {Y Z : Over (Spec (.of K))}
    {j : Y ⟶ Z} {l : Z.left.Modules} {P : Y.left.Modules} (F : PullbackFibre K Z l j)
    {e : (Scheme.Modules.pullback j.left).obj l ≅ P} (G : FibreIso K Y _ P e)
    (n : ValuedLineFibres.MetrizedLine K Z l) (n' : ValuedLineFibres.MetrizedLine K Y P)
    (h : ∀ p : ValuedLineFibres.Point K Y, ∃ (U : Z.left.Opens) (hp : j.left p.schemePoint ∈ U)
      (t : Γ(l, U)), IsFrameOn t U ∧ (n'.fibreNorm p).norm (evaluateSection K Y P
        (e.hom.app _ (localPullbackSection j.left l U _ (by rfl) t)) p hp) =
          (n.fibreNorm (mapPoint K Y j p)).norm (evaluateSection K Z l t _ hp)) :
    PullbackMetric K Z l j F n where
  metric := comapMetric (n.line.pullback _) G n'
  normalized p a w := by
    let := (F.embedding p).toAlgebra
    obtain ⟨U, hp, t, ht, h⟩ := h p
    obtain ⟨c, rfl⟩ := exists_smul_eq ht hp w
    have h₁ : F.comparison p (a ⊗ₜ (c • evaluateSection K Z l t _ hp)) =
        (a * F.embedding p c) • evaluateSection K Y _
          (localPullbackSection j.left l U _ (by rfl) t) p hp := by
      rw [← F.section_normalized U t p hp, ← map_smul]
      congr 1
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, mul_comm]
      rfl
    change (n'.fibreNorm p).norm (G.map p _) = _
    rw [h₁, map_smul, G.section_normalized, (n'.fibreNorm p).homogeneous, h,
      (n.fibreNorm _).homogeneous, norm_mul, F.isometry, mul_assoc]

private theorem dualMetric_compactification (Q : DualFrames P N) {m : MetrizedLine A X P}
    (M : ArithmeticModel A X P) {l : M.scheme.Modules} (Q₀ : DualFrames M.line l)
    (hl : IsLineBundle l)
    {e : (Scheme.Modules.pullback (M.openMap.left ≫ M.genericMap)).obj l ≅ N}
    (he : ∀ (W : X.left.Opens) n (x : X.left) (hx : x ∈ W),
      ((Q₀.pullback (M.openMap.left ≫ M.genericMap)).map M.genericLine).Rel Q x
        (Scheme.Modules.presheaf _ |>.germ W x hx n) (N.presheaf.germ W x hx (e.hom.app W n)))
    (E : Extension M m) {v : A.places} {p : Point (A := A) (X := X) v} (i : Q₀.ι)
    (hi : (placeOpen M v).left p.schemePoint ∈
      placeProjection A M.compactification v ⁻¹ᵁ M.genericMap ⁻¹ᵁ Q₀.U i)
    (hi' : placeModelMap M v p.schemePoint ∈ Q₀.U i) :
    norm (dualMetric Q m) v p
        (evaluateSection _ _ _ (pullModelSection (replaceLine M l hl e) v (Q₀.t i)) p hi') =
      norm (dualMetric (Q₀.pullback M.genericMap) E.metric) v (mapPoint _ _ (placeOpen M v) p)
        (evaluateSection _ _ _ (localPullback (placeProjection A M.compactification v) _ _
          (localPullback M.genericMap l _ (Q₀.t i))) _ hi) := by
  have h₃ := dualMetric_model Q m M Q₀ hl he i hi'
  have h₄ := norm_pullModelSection E (Q₀.s i) hi hi'
  have h₅ := dualMetric_mul (Q₀.pullback M.genericMap) E.metric (v := v)
    (p := mapPoint _ _ (placeOpen M v) p) hi (one_smul _ _).symm (one_smul _ _).symm
  have h₃ := (congrArg (_ * ·) h₄).symm.trans h₃
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₅) (h₃.trans h₅.symm)

private theorem exists_compactification_frame (Q : DualFrames P N) {m : MetrizedLine A X P}
    (M : ArithmeticModel A X P) {l : M.scheme.Modules} (Q₀ : DualFrames M.line l)
    (hl : IsLineBundle l)
    {e : (Scheme.Modules.pullback (M.openMap.left ≫ M.genericMap)).obj l ≅ N}
    (he : ∀ (W : X.left.Opens) n (x : X.left) (hx : x ∈ W),
      ((Q₀.pullback (M.openMap.left ≫ M.genericMap)).map M.genericLine).Rel Q x
        (Scheme.Modules.presheaf _ |>.germ W x hx n) (N.presheaf.germ W x hx (e.hom.app W n)))
    (E : Extension M m) (v : A.places) (p : Point (A := A) (X := X) v) :
    ∃ (U : (placeScheme A M.compactification v).left.Opens)
      (hp : (placeOpen (replaceLine M l hl e) v).left p.schemePoint ∈ U)
      (t : Γ(placeLine A M.compactification (compactLine (replaceLine M l hl e)) v, U)),
        IsFrameOn t U ∧ (((dualMetric Q m).metric v).fibreNorm p).norm (evaluateSection _ _ _
          ((placeOpenLine (replaceLine M l hl e) v).hom.app _
            (localPullbackSection (placeOpen (replaceLine M l hl e) v).left _ U _ (by rfl) t))
              p hp) =
          (((dualMetric (Q₀.pullback M.genericMap) E.metric).metric v).fibreNorm
            (mapPoint _ _ (placeOpen (replaceLine M l hl e) v) p)).norm
              (evaluateSection _ _ _ t _ hp) := by
  let q := placeProjection A M.compactification v
  obtain ⟨i, hi⟩ := Q₀.cover (M.genericMap (q ((placeOpen M v).left p.schemePoint)))
  have hi' : placeModelMap M v p.schemePoint ∈ Q₀.U i := by
    rw [← placeOpen_model]
    exact hi
  refine ⟨q ⁻¹ᵁ M.genericMap ⁻¹ᵁ Q₀.U i, hi, localPullback q _ _ ((Q₀.pullback M.genericMap).t i),
    ((Q₀.pullback M.genericMap).pullback q).ht i, ?_⟩
  refine Eq.trans ?_ (dualMetric_compactification Q M Q₀ hl he E i hi hi')
  refine congrArg (((dualMetric Q m).metric v).fibreNorm p).norm (Eq.trans ?_
    (evaluate_placeOpenLine (replaceLine M l hl e) v (Q₀.t i) p hi hi'))
  exact congrArg
    (fun t ↦ evaluateSection _ _ _ ((placeOpenLine (replaceLine M l hl e) v).hom.app _ t) p hi)
    (localPullbackSection_eq (placeOpen (replaceLine M l hl e) v).left _ _ _)

private def dualExtension (Q : DualFrames P N) {m : MetrizedLine A X P} (M : ArithmeticModel A X P)
    {l : M.scheme.Modules} (Q₀ : DualFrames M.line l)
    (hl : IsLineBundle l)
    {e : (Scheme.Modules.pullback (M.openMap.left ≫ M.genericMap)).obj l ≅ N}
    (he : ∀ (W : X.left.Opens) n (x : X.left) (hx : x ∈ W),
      ((Q₀.pullback (M.openMap.left ≫ M.genericMap)).map M.genericLine).Rel Q x
        (Scheme.Modules.presheaf _ |>.germ W x hx n) (N.presheaf.germ W x hx (e.hom.app W n)))
    (E : Extension M m) : Extension (replaceLine M l hl e) (dualMetric Q m) where
  metric := dualMetric (Q₀.pullback M.genericMap) E.metric
  fibre v := changeFibre (E.fibre v)
    ((dualMetric (Q₀.pullback M.genericMap) E.metric).metric v).line
  pullback v := pullbackMetricOfFrames _ (MetrizedLineOperations.lineFibreIso _ _ _ _ _)
    ((dualMetric (Q₀.pullback M.genericMap) E.metric).metric v) ((dualMetric Q m).metric v)
    (exists_compactification_frame Q M Q₀ hl he E v)
  lineFibre _ := MetrizedLineOperations.lineFibreIso _ _ _ _ _
  norm_normalized _ _ _ := rfl

open ModelLineMetrics

private def unitBasis {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : M)
    (h : Function.Bijective fun r : R ↦ r • m) : Module.Basis Unit R M :=
  (Module.Basis.singleton Unit R).map (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M m) h)

private theorem unitBasis_apply {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : M)
    (h : Function.Bijective fun r : R ↦ r • m) : unitBasis m h () = m := by
  simp [unitBasis]

private theorem unitBasis_repr {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : M)
    (h : Function.Bijective fun r : R ↦ r • m) (c : R) : (unitBasis m h).repr (c • m) () = c := by
  have h' : (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M m) h).symm m = 1 :=
    (LinearEquiv.symm_apply_eq _).mpr (one_smul R m).symm
  simp [unitBasis, h']

private theorem basis_bijective {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis Unit R M) : Function.Bijective fun r : R ↦ r • b () :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ b.repr x (), fun r ↦ by simp, fun x ↦ by simpa using b.sum_repr x⟩

private theorem evaluate_bijective {K : Type} [NormedField K] {Y : Over (Spec (.of K))}
    {P : Y.left.Modules} {U : Y.left.Opens} {s : Γ(P, U)} (hs : IsFrameOn s U)
    {p : ValuedLineFibres.Point K Y} (hp : p.schemePoint ∈ U) : Function.Bijective
      fun c : ValuedLineFibres.CompletedResidue K Y p ↦ c • evaluateSection K Y P s p hp := by
  obtain ⟨e, he⟩ := coord_frame p hp s hs
  have h : (fun c : ValuedLineFibres.CompletedResidue K Y p ↦ c • evaluateSection K Y P s p hp) =
      e.symm := by
    funext c
    apply e.injective
    rw [map_smul, he, smul_eq_mul, mul_one, e.apply_symm_apply]
  rw [h]
  exact e.symm.bijective

private def DualFrames.ofInverse {S : Scheme.{0}} {P N : S.Modules} (hP : IsLineBundle P)
    (hN : IsLineBundle N) (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S)
    (hb : ∀ (U : S.Opens) (s : Γ(P, U)), IsFrameOn s U → ∃ t : Γ(N, U), DualFrames.pair b s t = 1) :
    DualFrames P N := DualFrames.ofPairing b hP hN fun x ↦
  have ⟨U, hx, s, hs⟩ := exists_frame hP x
  have ⟨t, ht⟩ := hb U s hs
  ⟨U, hx, s, t, ht⟩

private theorem exists_frameAt (Q : DualFrames P N) {m : MetrizedLine A X P}
    (M : ArithmeticModel A X P) {l : M.scheme.Modules} (hl : IsLineBundle l)
    {b : CurvePositivity.moduleTensor M.scheme M.line l ⟶ structureModule M.scheme}
    (hb : ∀ (U : M.scheme.Opens) (s : Γ(M.line, U)), IsFrameOn s U →
      ∃ t : Γ(l, U), DualFrames.pair b s t = 1)
    {e : (Scheme.Modules.pullback (M.openMap.left ≫ M.genericMap)).obj l ≅ N}
    (he : ∀ (W : X.left.Opens) n (x : X.left) (hx : x ∈ W),
      (((DualFrames.ofInverse M.isLine hl b hb).pullback (M.openMap.left ≫ M.genericMap)).map
        M.genericLine).Rel Q x (Scheme.Modules.presheaf _ |>.germ W x hx n)
          (N.presheaf.germ W x hx (e.hom.app W n)))
    {v : A.places} {h : ∀ a b : A.completion v, ‖a + b‖ ≤ max ‖a‖ ‖b‖}
    {p : ValuedLineFibres.NonArchPoint (A.completion v) (placeScheme A X v)} {C : Centre M v h p}
    (F : FrameAt M C) (hF : ∀ z, norm m v p.val z = AdelicArithmeticModelFrames.frameNorm M F z) :
    ∃ F' : FrameAt (replaceLine M l hl e) ⟨C.map, C.base, C.generic⟩, ∀ z,
      norm (dualMetric Q m) v p.val z = AdelicArithmeticModelFrames.frameNorm _ F' z := by
  have hs : IsFrameOn F.sectionValue F.openSet := isFrameOn_of_germ _ fun y hy ↦ by
    have := basis_bijective (F.basis y hy)
    rwa [F.local_generator] at this
  obtain ⟨t, ht⟩ := hb _ _ hs
  have hT := (DualFrames.isFrameOn_of_pair M.isLine hl ht).2
  have hT' : IsFrameOn (pullModelSection (replaceLine M l hl e) v t)
      (placeModelMap M v ⁻¹ᵁ F.openSet) := by
    rw [pullModelSection_eq]
    exact isFrameOn_localPullback _ Q.right (isFrameOn_app e (isFrameOn_localPullback _ hl hT))
  refine ⟨{
    openSet := F.openSet
    centre_mem := F.centre_mem
    point_mem := F.point_mem
    sectionValue := t
    basis := fun y hy ↦ unitBasis _ (germ_bijective hT hy)
    local_generator := fun y hy ↦ unitBasis_apply _ _
    fibreBasis := unitBasis _ (evaluate_bijective hT' F.point_mem)
    fibre_generator := unitBasis_apply _ _ }, fun z ↦ ?_⟩
  have hσ : norm m v p.val (evaluateSection _ _ _ (pullModelSection M v F.sectionValue) p.val
      F.point_mem) = 1 := by
    rw [hF, ← F.fibre_generator]
    simp [AdelicArithmeticModelFrames.frameNorm]
  have hτ := dualMetric_model Q m M (DualFrames.ofInverse M.isLine hl b hb) hl he (v := v)
    (p := p.val) ⟨⟨F.openSet, F.sectionValue, t⟩, ht⟩ F.point_mem
  have hτ := (congrArg (_ * ·) hσ).symm.trans hτ
  rw [mul_one] at hτ
  obtain ⟨c, rfl⟩ := (evaluate_bijective hT' F.point_mem).2 z
  refine (((dualMetric Q m).metric v).fibreNorm p.val |>.homogeneous c _).trans ?_
  refine (congrArg (‖c‖ * ·) hτ).trans ((mul_one _).trans ?_)
  exact (congrArg norm (unitBasis_repr _ (evaluate_bijective hT' F.point_mem) c)).symm

private theorem exists_dualIntegral (Q : DualFrames P N)
    (I : AdelicModelMetricSequences.ModelMetric (A := A) (X := X) (L := P))
    (E : Extension I.model I.metric) :
    ∃ I' : AdelicModelMetricSequences.ModelMetric (A := A) (X := X) (L := N),
      I'.model.base = I.model.base ∧ I'.metric = dualMetric Q I.metric ∧
        Nonempty (Extension I'.model I'.metric) := by
  obtain ⟨l, hl, b, hb⟩ := MetrizedLineOperations.exists_dualPairing I.model.isLine
  let Q₀ := DualFrames.ofInverse I.model.isLine hl b hb
  obtain ⟨e, he⟩ := DualFrames.exists_iso
    ((Q₀.pullback (I.model.openMap.left ≫ I.model.genericMap)).map I.model.genericLine) Q
  choose F hF using fun v h p ↦
    exists_frameAt Q I.model hl hb he (I.frame v h p) (I.normalized v h p)
  exact ⟨⟨replaceLine I.model l hl e, dualMetric Q I.metric, _, F, hF⟩, rfl, rfl,
    ⟨dualExtension Q I.model Q₀ hl he E⟩⟩

end Model

section Model

open PlacewiseMetrizedLineModels AdelicCompletionEvaluations RationalAdelicModelMetrics
open BoundaryMetricCompletionModels MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open Filter Topology

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))} {L : X.left.Modules}

private theorem exists_dualModel {D : AlgebraicDual (X := X) (L := L)}
    (F : AllPlaceDual (A := A) D) (M : ModelMetric (A := A) (X := X) (L := L)) :
    ∃ M' : ModelMetric (A := A) (X := X) (L := D.line),
      M'.integral.model.base = M.integral.model.base ∧ ∀ v p z w, w ≠ 0 →
        norm M'.metric v p z = ‖F.map v p z w‖ / norm M.metric v p w := by
  let Q := DualFrames.ofDualLine M.metric.line D
  obtain ⟨I, hI, hm, ⟨E⟩⟩ :=
    exists_dualIntegral (Q.power M.denominator) M.integral M.compactification
  exact ⟨⟨M.denominator, I, E, dualMetric Q M.metric,
    RationalAdelicModelOperations.allPlacePower A X D.line D.isLine _, fun v p z ↦ hm ▸
      dualMetric_power Q M.power _ M.root_normalized v p z⟩, hI,
    norm_dualMetric _ F M.metric⟩

private theorem exists_dualSequence {B : EffectiveBoundary A X}
    {D : AlgebraicDual (X := X) (L := L)}
    (F : AllPlaceDual (A := A) D) (S : ModelSequence (L := L) B) :
    ∃ S' : ModelSequence (L := D.line) B, ∀ n v p z w, w ≠ 0 →
      norm (S'.model n).metric v p z = ‖F.map v p z w‖ / norm (S.model n).metric v p w := by
  choose M hb hM using fun n ↦ exists_dualModel F (S.model n)
  refine ⟨⟨S.base, M, fun n ↦ (hb n).trans (S.common_base n), fun ε hε ↦ ?_⟩, hM⟩
  obtain ⟨N, hN⟩ := S.cauchy ε hε
  refine ⟨N, fun m n hm hn v p z hz ↦ ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, F.map v p z w ≠ 0 := by
    by_contra! h
    exact hz ((F.map v p).map_eq_zero_iff.mp (LinearMap.ext h))
  have hw' : w ≠ 0 := fun h ↦ hw (by rw [h, map_zero])
  have h₀ (n) : norm (S.model n).metric v p w ≠ 0 := fun h ↦ hw' ((norm_zero_iff _ _ _ _).mp h)
  rw [hM m v p z w hw', hM n v p z w hw', Real.log_div (norm_ne_zero_iff.mpr hw) (h₀ m),
    Real.log_div (norm_ne_zero_iff.mpr hw) (h₀ n), sub_sub_sub_cancel_left]
  exact hN n m hn hm v p w hw'

variable (A X L) (B : EffectiveBoundary A X)

/-- Dual model norms use the actual functional/value quotient. -/
public def dual (m : FixedGaugeAdelicMetric (L := L) B) (D : AlgebraicDual (X := X) (L := L))
    (F : AllPlaceDual (A := A) D) : DualResult B m D F where
  metric := ⟨(exists_dualSequence F m.property.choose).choose.class, _, rfl⟩
  normalized v p z w hw := by
    have hm := m.property.choose_spec
    have h := (exists_dualSequence F m.property.choose).choose_spec
    have h₁ := fibreNorm_tendsto B (exists_dualSequence F m.property.choose).choose.toCauchy v p z
    have h₂ := fibreNorm_tendsto B m.property.choose.toCauchy v p w
    refine (tendsto_nhds_unique h₁ ((tendsto_const_nhds.div h₂ ?_).congr fun n ↦
      (h n v p z w hw).symm)).trans ?_
    · exact fun h ↦ hw ((fibreNorm_zero_iff B _ v p w).mp h)
    · exact congrArg (fun x ↦ ‖F.map v p z w‖ / fibreNorm B x v p w) hm

end Model

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
