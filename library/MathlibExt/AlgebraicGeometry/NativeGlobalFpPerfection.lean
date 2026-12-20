/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The affine limit construction adapts the affine-cone argument from
`Mathlib/AlgebraicGeometry/AffineTransitionLimit.lean` (Mathlib).
Copyright (c) 2025 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Andrew Yang, Christian Merten
-/
module

public import MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels
import MathlibExt.AlgebraicGeometry.FrobeniusGeometry
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Global perfection of schemes over the prime field

We construct perfection on the quasi-compact, quasi-separated $\mathbb{F}_p$-schemes of
`FpSchemes p`; Bertapelle and González-Avilés ([arXiv:1611.02060](https://arxiv.org/abs/1611.02060),
§5) give the affine description and the universal property (5.2)–(5.3).

A map into the perfection is a sequence of maps compatible with Frobenius.
This presheaf is represented on affine schemes by the spectrum of the direct
colimit. Its restriction to an open chart is the pullback along the zeroth
projection, because absolute Frobenius fixes points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels

open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open GeneralArcCoverModels FrobeniusPerfectionModels FrobeniusGeometry

private abbrev Threads {X : Scheme.{0}} (e : X ⟶ X) (W : Scheme.{0}) :=
  { a : ℕ → (W ⟶ X) // ∀ n, a (n + 1) ≫ e = a n }

private def threads {X : Scheme.{0}} (e : X ⟶ X) : Scheme.{0}ᵒᵖ ⥤ Type where
  obj W := Threads e W.unop
  map f := ↾fun a ↦ ⟨fun n ↦ f.unop ≫ a.1 n, fun n ↦ by rw [Category.assoc, a.2]⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (funext fun n ↦ Category.id_comp (a.1 n))
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (funext fun _ ↦ Category.assoc ..)

private def evalThread {X : Scheme.{0}} (e : X ⟶ X) (n : ℕ) : threads e ⟶ yoneda.obj X where
  app _ := ↾fun a ↦ a.1 n

private def mapThreads {X Y : Scheme.{0}} {e : X ⟶ X} {d : Y ⟶ Y}
    (f : X ⟶ Y) (h : e ≫ f = f ≫ d) : threads e ⟶ threads d where
  app _ := ↾fun a ↦ ⟨fun n ↦ a.1 n ≫ f, fun n ↦ by rw [Category.assoc, ← h, ← Category.assoc, a.2]⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (funext fun _ ↦ Category.assoc ..)

private theorem threads_sheaf {X : Scheme.{0}} (e : X ⟶ X) :
    Presheaf.IsSheaf Scheme.zariskiTopology (threads e) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro W S hS x hx
  have hs := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (yoneda.obj X) S hS
  let a (n : ℕ) : W ⟶ X := hs.amalgamate _ (hx.map (evalThread e n))
  have fac {V : Scheme} (i : V ⟶ W) (hi : S i) (n : ℕ) : i ≫ a n = (x i hi).1 n :=
    hs.valid_glue (hx.map (evalThread e n)) i hi
  refine ⟨⟨a, fun n ↦ ?_⟩, fun V i hi ↦ Subtype.ext (funext (fac i hi)), ?_⟩
  · apply hs.isSeparatedFor.ext
    intro V i hi
    change i ≫ a (n + 1) ≫ e = i ≫ a n
    rw [← Category.assoc, fac i hi, fac i hi, (x i hi).2]
  · intro b hb
    apply Subtype.ext
    funext n
    apply hs.isSeparatedFor.ext
    intro V i hi
    exact (congrArg (fun t : Threads e V ↦ t.1 n) (hb i hi)).trans (fac i hi n).symm

private theorem point_eq_zero {X W : Scheme.{0}} {e : X ⟶ X}
    (he : ∀ x : X, e x = x) (a : Threads e W) (n : ℕ) (w : W) : a.1 n w = a.1 0 w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((he _).symm.trans (congrArg (fun f : W ⟶ X ↦ f w) (a.2 n))).trans ih

private theorem open_thread_square {X U : Scheme.{0}} {d : U ⟶ U} {e : X ⟶ X}
    (j : U ⟶ X) [IsOpenImmersion j] (h : d ≫ j = j ≫ e) (he : ∀ x : X, e x = x) :
    IsPullback (mapThreads j h) (evalThread d 0) (evalThread e 0) (yoneda.map j) := by
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨W⟩
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, fun a b hab ↦ Subtype.ext (funext fun n ↦ (cancel_mono j).mp ?_), ?_⟩
  · exact congrArg (fun t : Threads e W ↦ t.1 n) hab.1
  · intro a b h₀
    change W ⟶ U at b
    change a.1 0 = b ≫ j at h₀
    have im (n : ℕ) : Set.range (a.1 n) ⊆ Set.range j := by
      rintro _ ⟨w, rfl⟩
      exact ⟨b w, (congrArg (fun f : W ⟶ X ↦ f w) h₀.symm).trans (point_eq_zero he a n w).symm⟩
    let u (n : ℕ) := IsOpenImmersion.lift j (a.1 n) (im n)
    have fac (n : ℕ) : u n ≫ j = a.1 n := IsOpenImmersion.lift_fac ..
    refine ⟨⟨u, fun n ↦ (cancel_mono j).mp ?_⟩, Subtype.ext (funext fac), (cancel_mono j).mp ?_⟩
    · rw [Category.assoc, h, ← Category.assoc, fac, a.2, fac]
    · exact (fac 0).trans h₀

private abbrev seqDiagram {X : Scheme.{0}} (e : X ⟶ X) : ℕᵒᵖ ⥤ Scheme.{0} :=
  Functor.ofOpSequence (X := fun _ ↦ X) (fun _ ↦ e)

private def threadCone {X W : Scheme.{0}} {e : X ⟶ X} (a : Threads e W) : Cone (seqDiagram e) where
  pt := W
  π := NatTrans.ofOpSequence a.1 fun n ↦ by
    change 𝟙 W ≫ a.1 n = a.1 (n + 1) ≫ _
    rw [Category.id_comp, Functor.ofOpSequence_map_homOfLE_succ, a.2]

private def limitRep {X : Scheme.{0}} {e : X ⟶ X} (c : Cone (seqDiagram e)) (hc : IsLimit c) :
    (threads e).RepresentableBy c.pt where
  homEquiv :=
    { toFun := fun f ↦ ⟨fun n ↦ f ≫ c.π.app (op n), fun n ↦ by
        have w := c.w (homOfLE (Nat.le_succ n)).op
        change c.π.app (op (n + 1)) ≫ _ = c.π.app (op n) at w
        rw [Functor.ofOpSequence_map_homOfLE_succ] at w
        exact (Category.assoc f (c.π.app (op (n + 1))) e).trans (congrArg (f ≫ ·) w)⟩
      invFun := fun a ↦ hc.lift (threadCone a)
      left_inv := fun f ↦ hc.hom_ext fun ⟨n⟩ ↦ hc.fac _ _
      right_inv := fun a ↦ Subtype.ext (funext fun n ↦ hc.fac _ (op n)) }
  homEquiv_comp := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Category.assoc ..)

private theorem affine_rep {X : Scheme.{0}} [IsAffine X] (e : X ⟶ X) :
    (threads e).IsRepresentable := by
  let D := seqDiagram e
  let α : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
    Functor.whiskerLeft D ΓSpec.adjunction.unit
  have (n : ℕᵒᵖ) : IsAffine (D.obj n) := ‹IsAffine X›
  have (n : ℕᵒᵖ) : IsIso (α.app n) := IsAffine.affine
  let : IsIso α := NatIso.isIso_of_isIso_app α
  let h := (IsLimit.postcomposeInvEquiv (asIso α) _).symm
    (isLimitOfPreserves Scheme.Spec (limit.isLimit (D ⋙ Scheme.Γ.rightOp)))
  exact ⟨_, ⟨limitRep _ h⟩⟩

-- Pull the affine cover back along evaluation at zero. The cartesian chart squares
-- identify those pullbacks with representable open subfunctors of the sheaf of threads.
private theorem global_rep {X : Scheme.{0}} (e : X ⟶ X) (he : ∀ x : X, e x = x) :
    (threads e).IsRepresentable := by
  let U := X.affineCover
  let j := U.f
  let d (i : U.I₀) := IsOpenImmersion.lift (j i) (j i ≫ e) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, (he _).symm⟩)
  have h (i : U.I₀) : d i ≫ j i = j i ≫ e := IsOpenImmersion.lift_fac ..
  let R (i : U.I₀) := threads (d i)
  have (i : U.I₀) : (R i).IsRepresentable := affine_rep (d i)
  let g (i : U.I₀) := (R i).reprW.hom ≫ mapThreads (j i) (h i)
  let q (i : U.I₀) := (R i).reprW.hom ≫ evalThread (d i) 0
  have sq (i : U.I₀) : IsPullback (g i) (q i) (evalThread e 0) (yoneda.map (j i)) :=
    (open_thread_square _ (h i) he).of_iso' (R i).reprW (.refl _) (.refl _) (.refl _)
      (by simp [g]) (by simp [q]) (by simp) (by simp)
  have hop (i : U.I₀) : IsOpenImmersion.presheaf (g i) := by
    let := MorphismProperty.relative_isStableUnderBaseChange (@IsOpenImmersion) (F := yoneda)
    exact MorphismProperty.of_isPullback (sq i).flip (MorphismProperty.relative_map (U.map_prop i))
  let H : Sheaf Scheme.zariskiTopology (Type 0) := ⟨_, threads_sheaf e⟩
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc g) := by
    constructor
    intro W a
    apply Scheme.zariskiTopology.superset_covering _ (Scheme.zariskiTopology.pullback_stable
      (a.1 0) U.mem_grothendieckTopology)
    rintro V f ⟨_, b, _, ⟨i⟩, hb⟩
    have w : (evalThread e 0).app (op V) ((threads e).map f.op a) =
        (yoneda.map (j i)).app (op V) b := hb.symm
    obtain ⟨v, hv, _⟩ := Types.exists_of_isPullback ((sq i).map ((evaluation _ _).obj (op V))) _ _ w
    refine ⟨(Sigma.ι (fun k ↦ yoneda.obj (R k).reprX) i).app (op V) v, ?_⟩
    exact (congrArg (fun u ↦ (u : yoneda.obj (R i).reprX ⟶ threads e).app (op V) v)
      (Sigma.ι_comp_desc g i)).trans hv
  exact Scheme.LocalRepresentability.isRepresentable (F := H) (f := g) hop

private def representedCone {X Y : Scheme.{0}} {e : X ⟶ X}
    (r : (threads e).RepresentableBy Y) : Cone (seqDiagram e) :=
  threadCone (r.homEquiv (𝟙 Y))

private def representedLimit {X Y : Scheme.{0}} {e : X ⟶ X}
    (r : (threads e).RepresentableBy Y) : IsLimit (representedCone r) where
  lift s := r.homEquiv.symm ⟨fun n ↦ s.π.app (op n), fun n ↦ by
    have w := s.w (homOfLE (Nat.le_succ n)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at w
    exact w⟩
  fac s i := by
    obtain ⟨n⟩ := i
    apply congrArg (fun t : Threads e s.pt ↦ t.1 n)
      ((r.homEquiv_eq _).symm.trans (r.homEquiv.apply_symm_apply _))
  uniq s f hf := by
    apply r.homEquiv.injective
    rw [Equiv.apply_symm_apply, r.homEquiv_eq]
    exact Subtype.ext (funext fun n ↦ hf (op n))

-- Every transition fixes points, so the inverse image of an affine open is that same open.
-- The affine-transition limit theorem now makes the projection affine as well.
private theorem affine_projection_of_rep {X Y : Scheme.{0}} {e : X ⟶ X}
    (he : ∀ x : X, e x = x) (r : (threads e).RepresentableBy Y) :
    IsAffineHom ((r.homEquiv (𝟙 Y)).1 0) := by
  let D := seqDiagram e
  have ha : IsAffineHom e := ⟨fun U hU ↦ by
    have h : e ⁻¹ᵁ U = U := by
      ext x
      change e x ∈ U ↔ x ∈ U
      rw [he]
    exact h.symm ▸ hU⟩
  have hf (i k : ℕ) : IsAffineHom (D.map (homOfLE (Nat.le_add_right i k)).op) := by
    induction k with
    | zero =>
      change IsAffineHom (D.map (𝟙 (op i)))
      rw [D.map_id]
      infer_instance
    | succ k ih =>
      rw [← homOfLE_comp (Nat.le_add_right i k) (Nat.le_succ (i + k)), op_comp, D.map_comp,
        Functor.ofOpSequence_map_homOfLE_succ]
      infer_instance
  have {i j : ℕᵒᵖ} (f : i ⟶ j) : IsAffineHom (D.map f) := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f.unop)
    exact hf j k
  exact isAffineHom_π_app D (representedCone r) (representedLimit r) (op 0)

variable {p : ℕ} [Fact p.Prime]

private abbrev Fr (X : FpSchemes p) : X.left.scheme ⟶ X.left.scheme :=
  absoluteFrobenius _ p (isInCharacteristic_of_over
    (Over.mk (T := Scheme) (Y := X.left.scheme) (X.hom : X.left.scheme ⟶ Spec (.of (ZMod p)))))

private theorem fr_nat {X Y : FpSchemes p} (f : X.left.scheme ⟶ Y.left.scheme) :
    Fr X ≫ f = f ≫ Fr Y := absoluteFrobenius_naturality p _ _ f

private def globalModel (X : FpSchemes p) : Σ Y : Scheme.{0}, (threads (Fr X)).RepresentableBy Y :=
  letI := global_rep (Fr X) (fun _ ↦ rfl)
  ⟨_, (threads (Fr X)).representableBy⟩

private abbrev point (X : FpSchemes p) := (globalModel X).1
private abbrev rep (X : FpSchemes p) := (globalModel X).2
private abbrev proj (X : FpSchemes p) (n : ℕ) : point X ⟶ X.left.scheme :=
  ((rep X).homEquiv (𝟙 _)).1 n

private theorem proj_step (X : FpSchemes p) (n : ℕ) : proj X (n + 1) ≫ Fr X = proj X n :=
  ((rep X).homEquiv (𝟙 _)).2 n

private theorem coord {X : FpSchemes p} {V : Scheme.{0}} (f : V ⟶ point X) (n : ℕ) :
    ((rep X).homEquiv f).1 n = f ≫ proj X n :=
  congrArg (fun t : Threads (Fr X) V ↦ t.1 n) ((rep X).homEquiv_eq f)

private theorem lift_proj {X : FpSchemes p} {V : Scheme.{0}} (a : Threads (Fr X) V) (n : ℕ) :
    (rep X).homEquiv.symm a ≫ proj X n = a.1 n := by
  rw [← coord]
  exact congrArg (fun t : Threads (Fr X) V ↦ t.1 n) ((rep X).homEquiv.apply_symm_apply a)

private theorem point_ext {X : FpSchemes p} {V : Scheme.{0}} {f g : V ⟶ point X}
    (h : ∀ n, f ≫ proj X n = g ≫ proj X n) : f = g :=
  (rep X).homEquiv.injective (Subtype.ext (funext fun n ↦ (coord f n).trans ((h n).trans
    (coord g n).symm)))

private def pointMap {X Y : FpSchemes p} (f : X ⟶ Y) : point X ⟶ point Y :=
  (rep Y).homEquiv.symm ⟨fun n ↦ proj X n ≫ f.left, fun n ↦ by
    rw [Category.assoc, ← fr_nat (X := X) (Y := Y), ← Category.assoc, proj_step]⟩

private theorem map_proj {X Y : FpSchemes p} (f : X ⟶ Y) (n : ℕ) :
    pointMap f ≫ proj Y n = proj X n ≫ f.left := lift_proj _ _

private def perfObj (X : FpSchemes p) : FpSchemes p := by
  letI : IsAffineHom (proj X 0) := affine_projection_of_rep (fun _ ↦ rfl) (rep X)
  let Y : QcqsScheme :=
    { scheme := point X
      compact := QuasiCompact.compactSpace_of_compactSpace (proj X 0)
      quasiSeparated := quasiSeparatedSpace_of_quasiSeparated (proj X 0) }
  exact Over.mk (Y := Y) (proj X 0 ≫ X.hom)

private def perfFunctor : FpSchemes p ⥤ FpSchemes p where
  obj := perfObj
  map {X Y} f := Over.homMk (U := perfObj X) (V := perfObj Y) (pointMap f) (by
    change pointMap f ≫ proj Y 0 ≫ Y.hom = proj X 0 ≫ X.hom
    rw [← Category.assoc, map_proj, Category.assoc]
    exact congrArg (fun t : X.left.scheme ⟶ Spec (.of (ZMod p)) ↦ proj X 0 ≫ t) (Over.w f))
  map_id X := by
    apply Over.OverMorphism.ext
    apply point_ext (X := X)
    intro n
    change pointMap (𝟙 X) ≫ _ = 𝟙 _ ≫ _
    rw [map_proj, Category.id_comp]
    exact Category.comp_id _
  map_comp {X Y Z} f g := by
    apply Over.OverMorphism.ext
    apply point_ext (X := Z)
    intro n
    change pointMap (f ≫ g) ≫ _ = (pointMap f ≫ pointMap g) ≫ _
    rw [map_proj, Category.assoc, map_proj, ← Category.assoc, map_proj, Category.assoc]
    rfl

private def perfProj : perfFunctor (p := p) ⟶ 𝟭 _ where
  app X := Over.homMk (proj X 0) rfl
  naturality _ _ f := Over.OverMorphism.ext (map_proj f 0)

-- Dropping the first term of a compatible sequence inverts Frobenius on the limit.
private theorem perf_frob_iso (X : FpSchemes p) : IsIso (Fr (perfObj X)) := by
  let a : Threads (Fr X) (point X) := ⟨fun n ↦ proj X (n + 1), fun n ↦ proj_step X (n + 1)⟩
  let s := (rep X).homEquiv.symm a
  have hs (n : ℕ) : s ≫ proj X n = proj X (n + 1) := lift_proj a n
  refine ⟨s, point_ext (X := X) fun n ↦ ?_, point_ext (X := X) fun n ↦ ?_⟩
  · rw [Category.assoc, hs, fr_nat (X := perfObj X) (Y := X), proj_step, Category.id_comp]
  · rw [Category.assoc, fr_nat (X := perfObj X) (Y := X), ← Category.assoc, hs, proj_step,
      Category.id_comp]

private theorem frob_affine (F : FrobeniusSource p) (A : FpAlgebras p) :
    Fr (affineFp A) = Spec.map ((ringFrobenius F).app A) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ (Fr (affineFp A)).appTop =
    (Scheme.ΓSpecIso _).inv ≫ (Spec.map ((ringFrobenius F).app A)).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext a
  change (Fr (affineFp A)).appTop ((Scheme.ΓSpecIso _).inv a) =
    (Scheme.ΓSpecIso _).inv ((F.endomorphism.app A).hom a)
  rw [F.value, map_pow]
  exact absoluteFrobenius_app_apply _ p _ ⊤ _

private theorem fr_open {X Y : FpSchemes p} (j : X ⟶ Y) [IsOpenImmersion j.left] :
    IsPullback (Fr X) j.left j.left (Fr Y) :=
  IsOpenImmersion.isPullback _ _ _ _ (fr_nat (X := X) (Y := Y) j.left).symm rfl

private theorem perfect_of_iso (F : FrobeniusSource p) (X : FpSchemes p) (h : IsIso (Fr X)) :
    IsPerfectFpScheme F X := by
  intro A j hj
  have hi := (fr_open j).isIso_fst_of_isIso h
  rw [frob_affine F A] at hi
  change IsIso (Scheme.Spec.map (((ringFrobenius F).app A).op)) at hi
  have hr : IsIso (((ringFrobenius F).app A).op) :=
    isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso ((ringFrobenius F).app A) := isIso_of_op _
  exact ConcreteCategory.bijective_of_isIso ((ringFrobenius F).app A)

private theorem iso_of_perfect (F : FrobeniusSource p) (X : FpSchemes p)
    (hX : IsPerfectFpScheme F X) : IsIso (Fr X) := by
  let U := X.left.scheme.affineCover
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) U).mpr
  intro i
  let R : CommRingCat := (X.left.scheme.local_affine i).choose_spec.choose
  let j : Spec R ⟶ X.left.scheme := U.f i
  let φ : CommRingCat.of (ZMod p) ⟶ R := Spec.preimage (j ≫ X.hom)
  let : Algebra (ZMod p) R := φ.hom.toAlgebra
  let A := CommAlgCat.of (ZMod p) R
  let k : affineFp A ⟶ X := Over.homMk j (Spec.map_preimage _).symm
  have hj : IsOpenImmersion k.left := U.map_prop i
  have hb := hX A k hj
  have : IsIso ((ringFrobenius F).app A) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have : IsIso (Fr (affineFp A)) := by
    rw [frob_affine F A]
    exact inferInstanceAs (IsIso (Scheme.Spec.map (((ringFrobenius F).app A).op)))
  let sq := (fr_open k).flip
  change IsIso (pullback.snd (Fr X) k.left)
  rw [← sq.isoPullback_inv_snd]
  infer_instance

private def overLift {X W : FpSchemes p} (a : Threads (Fr X) W.left.scheme)
    (h : a.1 0 ≫ X.hom = W.hom) : W ⟶ perfObj X :=
  Over.homMk ((rep X).homEquiv.symm a) (by
    change (rep X).homEquiv.symm a ≫ proj X 0 ≫ X.hom = W.hom
    rw [← Category.assoc, lift_proj, h])

private theorem universal_perf (F : FrobeniusSource p) (X W : FpSchemes p)
    (hW : IsPerfectFpScheme F W) :
    Function.Bijective (fun f : W ⟶ perfObj X ↦ f ≫ perfProj.app X) := by
  have := iso_of_perfect F W hW
  constructor
  · intro f g h
    apply Over.OverMorphism.ext
    apply point_ext (X := X)
    intro n
    induction n with
    | zero => exact congrArg (fun k : W ⟶ X ↦ k.left) h
    | succ n ih =>
      apply (cancel_epi (Fr W)).mp
      rw [fr_nat (X := W) (Y := X) (f.left ≫ _), fr_nat (X := W) (Y := X) (g.left ≫ _),
        Category.assoc, Category.assoc, proj_step, ih]
  · intro f
    let a : ℕ → (W.left.scheme ⟶ X.left.scheme) := Nat.rec f.left (fun _ t ↦ inv (Fr W) ≫ t)
    have step (n : ℕ) : a (n + 1) ≫ Fr X = a n := by
      change (inv (Fr W) ≫ a n) ≫ Fr X = a n
      rw [Category.assoc, ← fr_nat (X := W) (Y := X) (a n), IsIso.inv_hom_id_assoc]
    exact ⟨overLift (X := X) (W := W) ⟨a, step⟩ (Over.w f),
      Over.OverMorphism.ext (lift_proj (X := X) ⟨a, step⟩ 0)⟩

private theorem cartesian_perf {Y X : FpSchemes p} (j : Y ⟶ X) (hj : IsOpenImmersion j.left) :
    IsPullback (perfFunctor.map j) (perfProj.app Y) (perfProj.app X) j := by
  have hs : IsPullback (pointMap j) (proj Y 0) (proj X 0) j.left := by
    apply IsPullback.of_map_of_faithful yoneda
    apply (open_thread_square j.left (fr_nat (X := Y) (Y := X) j.left) (fun _ ↦ rfl)).of_iso'
      (rep Y).toIso (rep X).toIso (.refl _) (.refl _)
    · apply NatTrans.ext
      funext V
      apply ConcreteCategory.hom_ext
      intro f
      apply Subtype.ext
      funext n
      change ((rep Y).homEquiv f).1 n ≫ j.left = ((rep X).homEquiv (f ≫ pointMap j)).1 n
      rw [coord (X := Y) f n, coord (X := X) (f ≫ pointMap j) n,
        Category.assoc f (proj Y n) j.left, Category.assoc f (pointMap j) (proj X n), map_proj j n]
    · apply NatTrans.ext
      funext V
      apply ConcreteCategory.hom_ext
      intro f
      exact coord (X := Y) f 0
    · apply NatTrans.ext
      funext V
      apply ConcreteCategory.hom_ext
      intro f
      exact coord (X := X) f 0
    · simp
  refine ⟨⟨perfProj.naturality j⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    have w := congrArg (fun k : s.pt ⟶ X ↦ k.left) s.condition
    refine Over.homMk (U := s.pt) (V := perfObj Y) (hs.lift s.fst.left s.snd.left w) ?_
    change hs.lift _ _ _ ≫ proj Y 0 ≫ Y.hom = s.pt.hom
    rw [hs.lift_snd_assoc]
    exact Over.w s.snd
  · intro s; exact Over.OverMorphism.ext (hs.lift_fst ..)
  · intro s; exact Over.OverMorphism.ext (hs.lift_snd ..)
  · intro s m h₁ h₂
    apply Over.OverMorphism.ext
    apply hs.hom_ext
    · exact (congrArg (fun k : s.pt ⟶ perfObj X ↦ k.left) h₁).trans (hs.lift_fst ..).symm
    · exact (congrArg (fun k : s.pt ⟶ Y ↦ k.left) h₂).trans (hs.lift_snd ..).symm

-- Evaluate the given ring colimit at A, then take spectra. Its cone maps are the
-- spectra of the actual stage maps, not merely some maps with isomorphic targets.
private def nativeCone (F : FrobeniusSource p) (A : FpAlgebras p) :
    LimitCone (seqDiagram (Fr (affineFp A))) := by
  let E := (evaluation (FpAlgebras p) CommRingCat).obj A
  let D := (directDiagram F ⋙ E).op ⋙ Scheme.Spec
  let β : D ⟶ seqDiagram (Fr (affineFp A)) := NatTrans.ofOpSequence (fun _ ↦ 𝟙 _) fun n ↦ by
    change Spec.map (((directDiagram F).map (homOfLE (Nat.le_succ n))).app A) ≫ 𝟙 _ =
      𝟙 _ ≫ (seqDiagram (Fr (affineFp A))).map (homOfLE (Nat.le_succ n)).op
    simp only [directDiagram, seqDiagram, Functor.ofSequence_map_homOfLE_succ,
      Functor.ofOpSequence_map_homOfLE_succ, Category.id_comp, Category.comp_id]
    exact (frob_affine F A).symm
  have (i : ℕᵒᵖ) : IsIso (β.app i) := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso β := NatIso.isIso_of_isIso_app β
  exact ⟨_, (IsLimit.postcomposeHomEquiv (asIso β) _).symm
    (isLimitOfPreserves Scheme.Spec
      (isColimitOfPreserves E (colimit.isColimit (directDiagram F))).op)⟩

private theorem native_leg (F : FrobeniusSource p) (A : FpAlgebras p) (n : ℕ) :
    (nativeCone F A).cone.π.app (op n) = Spec.map ((stage F n).app A) := Category.comp_id _

private def comparison (F : FrobeniusSource p) (A : FpAlgebras p) :
    point (affineFp A) ≅ Spec (perfectionRing F A) :=
  (representedLimit (rep (affineFp A))).conePointUniqueUpToIso (nativeCone F A).isLimit

private theorem comparison_leg (F : FrobeniusSource p) (A : FpAlgebras p) (n : ℕ) :
    (comparison F A).hom ≫ Spec.map ((stage F n).app A) = proj (affineFp A) n := by
  rw [← native_leg]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

private def comparisonOver (F : FrobeniusSource p) (A : FpAlgebras p) :
    perfObj (affineFp A) ≅ affinePerfectFp F A :=
  Over.isoMk
    { hom := (comparison F A).hom
      inv := (comparison F A).inv
      hom_inv_id := (comparison F A).hom_inv_id
      inv_hom_id := (comparison F A).inv_hom_id } (by
    change (comparison F A).hom ≫ Spec.map (perfectFpStructure F A) =
      proj (affineFp A) 0 ≫ Spec.map (fpStructure A)
    rw [perfectFpStructure, Spec.map_comp, ← Category.assoc, comparison_leg])

private def affineComparison (F : FrobeniusSource p) :
    affineFpFunctor ⋙ perfFunctor ≅ affinePerfectFpFunctor F :=
  NatIso.ofComponents (fun A ↦ comparisonOver F A.unop) fun {A B} f ↦ by
    apply Over.OverMorphism.ext
    apply (nativeCone F B.unop).isLimit.hom_ext
    rintro ⟨n⟩
    rw [native_leg]
    change (pointMap (affineFpFunctor.map f) ≫ (comparison F B.unop).hom) ≫ _ =
      ((comparison F A.unop).hom ≫ Spec.map ((perfectionFunctor F).map f.unop)) ≫ _
    rw [Category.assoc, comparison_leg]
    erw [map_proj (affineFpFunctor.map f) n]
    rw [Category.assoc, ← Spec.map_comp,
      ← (stage F n).naturality f.unop, Spec.map_comp, ← Category.assoc, comparison_leg]
    rfl

end MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels

end

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels

open FrobeniusPerfectionModels

/-- **The perfection of $\mathbb{F}_p$-schemes.** For a prime $p$ and the Frobenius
$r \mapsto r^p$ of $\mathbb{F}_p$-algebras (`FrobeniusSource p`): an endofunctor
$X \mapsto X_{\mathrm{perf}}$ of $\mathbb{F}_p$-schemes with a natural projection
$X_{\mathrm{perf}} \to X$ such that, for every $\mathbb{F}_p$-algebra $A$,
$(\operatorname{Spec} A)_{\mathrm{perf}}$ is identified, naturally in $A$ and compatibly with the
projection, with $\operatorname{Spec}$ of the direct colimit $A_{\mathrm{perf}}$ of
$A \to A \to \cdots$ along Frobenius; every $X_{\mathrm{perf}}$ is perfect (Frobenius is bijective
on the coordinate ring of every affine open); the square formed by an open immersion $Y \to X$, its
perfection and the two projections is cartesian; and every morphism from a perfect
$\mathbb{F}_p$-scheme to $X$ factors uniquely through the projection
(`GlobalPerfectionSource F`). -/
def native_global_fp_perfection {p : ℕ} (F : FrobeniusSource p) : GlobalPerfectionSource F := by
  letI : Fact p.Prime := ⟨F.prime⟩
  exact
    { functor := perfFunctor
      projection := perfProj
      affine_comparison := affineComparison F
      affine_projection := fun A ↦ CategoryTheory.Over.OverMorphism.ext (comparison_leg F A 0)
      perfect := fun X ↦ perfect_of_iso F _ (perf_frob_iso X)
      open_cartesian := fun j hj ↦ cartesian_perf j hj
      universal := fun X W hW ↦ universal_perf F X W hW }

end MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels
