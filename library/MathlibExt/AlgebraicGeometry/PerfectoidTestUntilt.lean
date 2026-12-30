/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltingMaps

/-!
# Untilts of arbitrary test objects under a tilt

Let `X` be an affine untilt and let `f` be a map from its tilt to an arbitrary complete uniform
Tate Huber pair `C`. There is a map from `X` to a Huber pair `D` such that, naturally in the
affine untilt `Y` over `X`, the maps from `Y` to `D` under `X` correspond to the maps from the
tilt of `Y` to `C` under the tilt of `X`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidTestUntilt.Internal

open CategoryTheory TopologicalSpace WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal.HuberPair (perfectCore)
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open IntegralTiltModels AffineUntiltingGeometry PerfectoidIntegralTilt.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal

variable {p : ℕ} [hp : Fact p.Prime]

/-- Composition of maps of Huber pairs. -/
def ringMapComp {C₁ C₂ C₃ : HuberPair} (g : RingMap C₂ C₃) (f : RingMap C₁ C₂) :
    RingMap C₁ C₃ where
  hom := g.hom.comp f.hom
  continuous := g.continuous.comp f.continuous
  plus _ h := g.plus _ (f.plus _ h)

/-- A Huber pair `D` under `X` whose maps from `Y` match those from the tilt of `Y` to `C`. -/
structure TestUntilt (X : AffineUntilting p) (C : HuberPair)
    (f : RingMap X.tilt.pair.toHuberPair C) where
  /-- The Huber pair under `X`. -/
  D : HuberPair
  /-- Its structure map. -/
  map : RingMap X.pair.toHuberPair D
  /-- The relation between maps from the tilt of `Y` to `C` and maps from `Y` to `D`. -/
  Rel : ∀ {Y : AffineUntilting p}, RingMap Y.tilt.pair.toHuberPair C →
    RingMap Y.pair.toHuberPair D → Prop
  /-- Every map from `Y` to `D` under `X` is related to a map from the tilt of `Y` to `C`. -/
  exists_tilt : ∀ {Y : AffineUntilting p} (q : Y ⟶ X) (k : RingMap Y.pair.toHuberPair D),
    k.hom.comp q.original.hom = map.hom → ∃ g, g.hom.comp q.tilted.hom = f.hom ∧ Rel g k
  /-- Every map from the tilt of `Y` to `C` under that of `X` is related to a map to `D`. -/
  exists_untilt : ∀ {Y : AffineUntilting p} (q : Y ⟶ X) (g : RingMap Y.tilt.pair.toHuberPair C),
    g.hom.comp q.tilted.hom = f.hom → ∃ k, k.hom.comp q.original.hom = map.hom ∧ Rel g k
  /-- A map from `Y` to `D` is related to at most one map from the tilt of `Y` to `C`. -/
  tilt_unique : ∀ {Y : AffineUntilting p} {g g' : RingMap Y.tilt.pair.toHuberPair C}
    {k : RingMap Y.pair.toHuberPair D}, Rel g k → Rel g' k → g = g'
  /-- A map from the tilt of `Y` to `C` is related to at most one map from `Y` to `D`. -/
  untilt_unique : ∀ {Y : AffineUntilting p} {g : RingMap Y.tilt.pair.toHuberPair C}
    {k k' : RingMap Y.pair.toHuberPair D}, Rel g k → Rel g k' → k = k'
  /-- The relation is preserved by composition with maps of affine untilts. -/
  natural : ∀ {Y Y' : AffineUntilting p} (r : Y' ⟶ Y) {g : RingMap Y'.tilt.pair.toHuberPair C}
    {k : RingMap Y'.pair.toHuberPair D}, Rel g k →
      Rel (ringMapComp g r.tilted) (ringMapComp k r.original)
  /-- If `f s` is a unit with all `f t / f s` in `C.plus`, the same holds for the sharps in `D`. -/
  fractions : ∀ (T : Finset (IntegralRing p X.pair)) (s : IntegralRing p X.pair),
    (∃ u : C.ringˣ, (u : C.ring) = f.hom (TiltModel.integralMap p X.pair X.tilt s) ∧ ∀ t ∈ T,
      f.hom (TiltModel.integralMap p X.pair X.tilt t) * ((u⁻¹ : C.ringˣ) : C.ring) ∈ C.plus) →
    ∃ u : D.ringˣ, (u : D.ring) = map.hom (sharp p X.pair s) ∧ ∀ t ∈ T,
      map.hom (sharp p X.pair t) * ((u⁻¹ : D.ringˣ) : D.ring) ∈ D.plus

/-- Two maps from an affine untilt which agree on all sharps are equal. -/
private theorem ringMap_ext_of_sharp {Y : AffineUntilting p} {D : HuberPair}
    {k k' : RingMap Y.pair.toHuberPair D}
    (h : ∀ a, k.hom (sharp p Y.pair a) = k'.hom (sharp p Y.pair a)) : k = k' := by
  apply RingMap.ext
  refine HuberPair.ringHom_ext_of_powerbounded fun x hx ↦ ?_
  have key : ∀ (n : ℕ) (x : Y.pair.powerbounded), ∃ y : Y.pair.powerbounded,
      k.hom x - k'.hom x = (p : D.ring) ^ n * (k.hom y - k'.hom y) := by
    intro n
    induction n with
    | zero => exact fun x ↦ ⟨x, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨c, z, hz⟩ := exists_eq_untilt_add y
      have h1 : (y : Y.pair.ring) = sharp p Y.pair c + p * z := congrArg Subtype.val hz
      refine ⟨z, ?_⟩
      rw [hy, h1, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, h]
      ring
  have hpn : IsTopologicallyNilpotent (p : D.ring) := by
    have := Y.pair.p_nilpotent.map k.continuous
    rwa [map_natCast] at this
  by_contra hne
  have hU : ({k.hom x - k'.hom x}ᶜ : Set D.ring) ∈ nhds (0 : D.ring) :=
    isOpen_compl_singleton.mem_nhds fun h0 ↦ hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0).symm)
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_subset hpn hU
  obtain ⟨y, hy⟩ := key n ⟨x, hx⟩
  exact hn _ (sub_mem (HuberPair.map_mem_powerbounded k y.2)
    (HuberPair.map_mem_powerbounded k' y.2)) hy.symm

/-- Two maps from the tilt of an affine untilt which agree on the integral tilt are equal. -/
private theorem ringMap_ext_of_integralMap {Y : AffineUntilting p} {C : HuberPair}
    {g g' : RingMap Y.tilt.pair.toHuberPair C}
    (h : ∀ a, g.hom (TiltModel.integralMap p Y.pair Y.tilt a) =
      g'.hom (TiltModel.integralMap p Y.pair Y.tilt a)) : g = g' := by
  apply RingMap.ext
  refine HuberPair.ringHom_ext_of_powerbounded fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := exists_integralMap_eq_of_mem_powerbounded Y.tilt hx
  exact h a

section Nontrivial

variable {C : HuberPair} [CharP C.ring p]

/-- The homomorphism from the integral tilt to the perfect core of a test object. -/
private def coreHom {Y : AffineUntilting p} (g : RingMap Y.tilt.pair.toHuberPair C) :
    IntegralRing p Y.pair →+* perfectCore C p :=
  (g.hom.comp (TiltModel.integralMap p Y.pair Y.tilt)).codRestrict (perfectCore C p) fun a ↦
    ⟨HuberPair.map_mem_powerbounded g (integralMap_mem_powerbounded Y.tilt a), fun k ↦
      ⟨g.hom (TiltModel.integralMap p Y.pair Y.tilt (rt p a k)), by
        rw [RingHom.comp_apply, ← map_pow, ← map_pow, rt_pow]⟩⟩

private theorem coe_coreHom {Y : AffineUntilting p} (g : RingMap Y.tilt.pair.toHuberPair C)
    (a : IntegralRing p Y.pair) :
    (coreHom g a : C.ring) = g.hom (TiltModel.integralMap p Y.pair Y.tilt a) := rfl

/-- The perfect model on the perfect core of a test object under the tilt of `X`. -/
private def coreModel {X : AffineUntilting p} (F : Frame X)
    (f : RingMap X.tilt.pair.toHuberPair C) : PerfectModel p (perfectCore C p) where
  ϖ := coreHom f F.ϖ
  regular := by
    rw [mem_nonZeroDivisors_iff_left]
    intro b hb
    have hu : IsUnit (coreHom f F.ϖ : C.ring) :=
      (isUnit_integralMap X.tilt F.isUniformizer.isUnit).map f.hom
    exact Subtype.ext (hu.mul_right_eq_zero.mp (congrArg Subtype.val hb))
  complete := HuberPair.isAdicComplete_perfectCore p _
    ((isUnit_integralMap X.tilt F.isUniformizer.isUnit).map f.hom)
    ((isTopologicallyNilpotent_integralMap X.tilt F.isUniformizer.nilpotent).map f.continuous)
  saturated a ha := by
    have hu : IsUnit (coreHom f F.ϖ : C.ring) :=
      (isUnit_integralMap X.tilt F.isUniformizer.isUnit).map f.hom
    obtain ⟨u, hu'⟩ := hu
    have h1 : (a : C.ring) = (coreHom f F.ϖ : C.ring) * (((u⁻¹ : C.ringˣ) : C.ring) * a) := by
      rw [← hu', Units.mul_inv_cancel_left]
    refine HuberPair.dvd_of_powerbounded_dvd p (hu' ▸ u.isUnit) ?_ h1
    refine HuberPair.mem_powerbounded_of_forall_root hp.out.one_lt
      (t := fun n ↦ ((rt p (coreHom f F.ϖ) n : perfectCore C p) : C.ring)) u.isUnit
      (fun n ↦ by
        rw [← SubmonoidClass.coe_pow, rt_pow, hu'])
      (fun n ↦ (rt p (coreHom f F.ϖ) n : perfectCore C p).2.1)
      fun n ↦ ?_
    obtain ⟨b, hb⟩ := ha n
    have h2 : ((rt p (coreHom f F.ϖ) n : perfectCore C p) : C.ring) * a = u * b := by
      rw [hu']
      exact congrArg Subtype.val hb
    rw [mul_left_comm, h2, Units.inv_mul_cancel_left]
    exact b.2.1
  ξ := WittVector.map (coreHom f) F.ξ
  z := WittVector.map (coreHom f) F.z
  ξ_eq := by rw [F.ξ_eq, map_add, map_mul, map_pow, map_natCast, map_teichmuller]
  plus := C.plus.comap (perfectCore C p).subtype
  plus_mem a := by
    change ((coreHom f F.ϖ : perfectCore C p) : C.ring) * a ∈ C.plus
    refine HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul ?_ a.2.1)
    exact (isTopologicallyNilpotent_integralMap X.tilt F.isUniformizer.nilpotent).map f.continuous
  plus_integral := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨Subtype.val_injective, fun {x} hx ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    change (x : C.ring) ∈ C.plus
    let i : C.plus.comap (perfectCore C p).subtype →+* C.plus :=
      ((perfectCore C p).subtype.comp (Subring.subtype _)).codRestrict C.plus fun y ↦ y.2
    have h1 : IsIntegral C.plus (x : C.ring) := by
      obtain ⟨q, hq, hq0⟩ := hx
      refine ⟨q.map i, hq.map i, ?_⟩
      rw [Polynomial.eval₂_map]
      have h2 := congrArg (perfectCore C p).subtype hq0
      rw [Polynomial.hom_eval₂, map_zero] at h2
      exact h2
    have := C.plus_integral
    obtain ⟨y, hy⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := C.plus) (A := C.ring)).mp h1
    rw [← hy]
    exact y.2

private theorem isCompatible_coreHom {X Y : AffineUntilting p} (F : Frame X)
    (f : RingMap X.tilt.pair.toHuberPair C) (q : Y ⟶ X) (g : RingMap Y.tilt.pair.toHuberPair C)
    (hg : g.hom.comp q.tilted.hom = f.hom) :
    (coreHom g).comp q.integral = coreHom f ∧
      IsCompatible (coreModel F f) (F.map q) (coreHom g) := by
  have h : (coreHom g).comp q.integral = coreHom f := by
    ext a
    rw [coe_coreHom, ← hg, RingHom.comp_apply, coe_coreHom]
    exact congrArg g.hom (q.sharp a).1.symm
  refine ⟨h, ⟨RingHom.congr_fun h F.ϖ, ?_⟩⟩
  change WittVector.map (coreHom g) (WittVector.map q.integral F.ξ) = WittVector.map (coreHom f) F.ξ
  rw [← h, WittVector.map_comp, RingHom.comp_apply]

private theorem coreHom_mem_plus {X Y : AffineUntilting p} (F : Frame X)
    (f : RingMap X.tilt.pair.toHuberPair C) (g : RingMap Y.tilt.pair.toHuberPair C)
    (a : IntegralRing p Y.pair) (ha : sharp p Y.pair a ∈ Y.pair.plus) :
    coreHom g a ∈ (coreModel F f).plus :=
  g.plus _ ((integralMap_mem_plus Y.tilt).mpr ha)

/-- A homomorphism from the integral tilt of `Y` to the perfect core which is compatible with the
homomorphism induced by `f` on the integral tilt of `X`, and which preserves the plus subrings, is
induced by a map from the tilt of `Y`. -/
private theorem exists_ringMap_of_coreHom {X Y : AffineUntilting p} (F : Frame X)
    (f : RingMap X.tilt.pair.toHuberPair C) (q : Y ⟶ X)
    (g₀ : IntegralRing p Y.pair →+* perfectCore C p) (h : g₀.comp q.integral = coreHom f)
    (hplus : ∀ a, sharp p Y.pair a ∈ Y.pair.plus → (g₀ a : C.ring) ∈ C.plus) :
    ∃ g : RingMap Y.tilt.pair.toHuberPair C, coreHom g = g₀ := by
  let G := F.map q
  let ϖ : Y.tilt.pair.powerbounded := integralEquiv Y.tilt G.ϖ
  have hu : IsUnit (ϖ : Y.tilt.pair.ring) := isUnit_integralMap Y.tilt G.isUniformizer.isUnit
  have hn : IsTopologicallyNilpotent (ϖ : Y.tilt.pair.ring) :=
    isTopologicallyNilpotent_integralMap Y.tilt G.isUniformizer.nilpotent
  let : IsLocalization.Away ϖ Y.tilt.pair.ring := HuberPair.isLocalization_powerbounded ϖ hu hn
  have hϖ : (g₀ G.ϖ : C.ring) = f.hom (TiltModel.integralMap p X.pair X.tilt F.ϖ) :=
    congrArg Subtype.val (RingHom.congr_fun h F.ϖ)
  let g₁ : Y.tilt.pair.powerbounded →+* C.ring :=
    ((perfectCore C p).subtype.comp g₀).comp (integralEquiv Y.tilt).symm.toRingHom
  have hg₁ : ∀ a, g₁ (integralEquiv Y.tilt a) = g₀ a := by
    intro a
    change ((g₀ ((integralEquiv Y.tilt).symm (integralEquiv Y.tilt a)) : perfectCore C p) :
      C.ring) = _
    rw [RingEquiv.symm_apply_apply]
  have hunit : IsUnit (g₁ ϖ) := by
    rw [hg₁, hϖ]
    exact (isUnit_integralMap X.tilt F.isUniformizer.isUnit).map f.hom
  let g₂ : Y.tilt.pair.ring →+* C.ring := IsLocalization.Away.lift ϖ hunit
  have hg₂ : ∀ a, g₂ (TiltModel.integralMap p Y.pair Y.tilt a) = g₀ a := by
    intro a
    have := IsLocalization.Away.lift_eq (S := Y.tilt.pair.ring) ϖ hunit (integralEquiv Y.tilt a)
    rw [hg₁] at this
    exact this
  have hg₂' : ∀ x ∈ Y.tilt.pair.powerbounded, g₂ x ∈ C.powerbounded := by
    intro x hx
    obtain ⟨a, rfl⟩ := exists_integralMap_eq_of_mem_powerbounded Y.tilt hx
    rw [hg₂]
    exact (g₀ a).2.1
  obtain ⟨u, hu'⟩ := hu
  refine ⟨⟨g₂, ?_, ?_⟩, ?_⟩
  · refine HuberPair.continuous_of_map_powerbounded g₂ hg₂' u ?_
    rw [hu']
    change IsTopologicallyNilpotent (g₂ (TiltModel.integralMap p Y.pair Y.tilt G.ϖ))
    rw [hg₂, hϖ]
    exact (isTopologicallyNilpotent_integralMap X.tilt F.isUniformizer.nilpotent).map f.continuous
  · intro x hx
    obtain ⟨a, rfl, ha⟩ := (Y.tilt.plus x).mp hx
    change g₂ (TiltModel.integralMap p Y.pair Y.tilt a) ∈ C.plus
    rw [hg₂]
    exact hplus a ha
  · ext a
    exact hg₂ a

private theorem nonempty_testUntilt_of_charP (X : AffineUntilting p)
    (f : RingMap X.tilt.pair.toHuberPair C) : Nonempty (TestUntilt X C f) := by
  obtain ⟨F⟩ := nonempty_frame X
  let N := coreModel F f
  have hX := isCompatible_coreHom F f (𝟙 X) f (by ext a; rfl)
  let fs : RingMap X.pair.toHuberPair N.untilt :=
    hX.2.ringMap (coreHom_mem_plus F f f)
  have hfs : ∀ w : WittVector p (IntegralRing p X.pair),
      fs.hom (fontaineTheta X.pair.powerbounded p w : X.pair.powerbounded) =
        N.inc (Untilt.mk N.ξ (WittVector.map (coreHom f) w)) := fun w ↦ by
    change hX.2.hom _ = _
    rw [hX.2.hom_coe, hX.2.integralHom_theta]
  have hfs' : ∀ a, fs.hom (sharp p X.pair a) = N.sh (coreHom f a) := hX.2.hom_sharp
  refine ⟨
    { D := N.untilt
      map := fs
      Rel := fun {Y} g k ↦ ∀ a, k.hom (sharp p Y.pair a) = N.sh (coreHom g a)
      exists_tilt := ?_
      exists_untilt := ?_
      tilt_unique := ?_
      untilt_unique := fun h h' ↦ ringMap_ext_of_sharp fun a ↦ (h a).trans (h' a).symm
      natural := ?_
      fractions := ?_ }⟩
  · intro Y q k hk
    obtain ⟨g₀, hg₀⟩ := exists_tiltHom N k
    have h : g₀.comp q.integral = coreHom f := by
      ext a : 1
      refine N.eq_of_forall_sh_rt_eq fun n ↦ ?_
      rw [RingHom.comp_apply, hg₀, ← map_rt, ← hfs', ← hk, RingHom.comp_apply]
      refine congrArg k.hom ?_
      rw [untiltRoot_eq_untilt_rt, ← map_rt, untilt_integral]
      rfl
    have hsh : ∀ a, N.sh (g₀ a) = k.hom (sharp p Y.pair a) := fun a ↦ hg₀ a 0
    obtain ⟨g, rfl⟩ := exists_ringMap_of_coreHom F f q g₀ h (fun a ha ↦ by
      have h1 : N.sh (g₀ a) ∈ N.untilt.plus := by
        rw [hsh]
        exact k.plus _ ha
      exact N.sh_mem_plus_iff.mp h1)
    refine ⟨g, ?_, fun a ↦ (hsh a).symm⟩
    refine HuberPair.ringHom_ext_of_powerbounded fun x hx ↦ ?_
    obtain ⟨a, rfl⟩ := exists_integralMap_eq_of_mem_powerbounded X.tilt hx
    rw [RingHom.comp_apply, (q.sharp a).1]
    exact congrArg Subtype.val (RingHom.congr_fun h a)
  · intro Y q g hg
    obtain ⟨h1, h2⟩ := isCompatible_coreHom F f q g hg
    refine ⟨h2.ringMap (coreHom_mem_plus F f g), ?_, h2.hom_sharp⟩
    refine HuberPair.ringHom_ext_of_powerbounded fun x hx ↦ ?_
    obtain ⟨w, hw⟩ := surjective_fontaineTheta X.pair.frobenius_surjective ⟨x, hx⟩
    have hw' : x = (fontaineTheta X.pair.powerbounded p w : X.pair.powerbounded) :=
      (congrArg Subtype.val hw).symm
    rw [hw', hfs, RingHom.comp_apply]
    have h3 : q.original.hom (fontaineTheta X.pair.powerbounded p w : X.pair.powerbounded) =
        (fontaineTheta Y.pair.powerbounded p (WittVector.map q.integral w) :
          Y.pair.powerbounded) :=
      (congrArg Subtype.val (fontaineTheta_map_integral q w)).symm
    rw [h3]
    change h2.hom _ = _
    rw [h2.hom_coe, h2.integralHom_theta, ← h1, WittVector.map_comp, RingHom.comp_apply]
  · intro Y g g' k h h'
    have h1 : coreHom g = coreHom g' := by
      ext a : 1
      refine N.eq_of_forall_sh_rt_eq fun n ↦ ?_
      rw [← map_rt, ← map_rt, ← h, ← h']
    exact ringMap_ext_of_integralMap fun a ↦ congrArg Subtype.val (RingHom.congr_fun h1 a)
  · intro Y Y' r g k h a
    change k.hom (r.original.hom (sharp p Y.pair a)) = _
    rw [(r.sharp a).2, h]
    refine congrArg N.sh (Subtype.ext ?_)
    exact congrArg g.hom (r.sharp a).1.symm
  · rintro T s ⟨u, hu, hT⟩
    have hus : (coreHom f s : C.ring) = u := hu.symm
    -- the inverse of `s` up to a power of the uniformizer
    obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded
      ((isTopologicallyNilpotent_integralMap X.tilt F.isUniformizer.nilpotent).map f.continuous)
      ((u⁻¹ : C.ringˣ) : C.ring)
    have hdvd : coreHom f s ∣ N.ϖ ^ n := by
      refine HuberPair.dvd_of_powerbounded_dvd p (hus ▸ u.isUnit) hn ?_
      rw [hus, mul_left_comm, Units.mul_inv, mul_one]
      rfl
    obtain ⟨b, hb⟩ := hdvd
    have hunit : IsUnit (N.sh (coreHom f s)) := by
      have h1 : IsUnit (N.sh (N.ϖ ^ n)) := by
        rw [N.sh_pow]
        exact (N.isUnit_inc_root 0).pow n
      rw [hb, N.sh_mul] at h1
      exact isUnit_of_mul_isUnit_left h1
    obtain ⟨v, hv⟩ := hunit
    refine ⟨v, by rw [hv, hfs'], fun t ht ↦ ?_⟩
    have h1 := hT t ht
    have h2 : coreHom f s ∣ coreHom f t := by
      refine HuberPair.dvd_of_powerbounded_dvd p (hus ▸ u.isUnit) (C.plus_bound h1) ?_
      rw [hus, mul_left_comm, Units.mul_inv, mul_one]
      rfl
    obtain ⟨c, hc⟩ := h2
    have h3 : (c : C.ring) = f.hom (TiltModel.integralMap p X.pair X.tilt t) *
        ((u⁻¹ : C.ringˣ) : C.ring) := by
      have h4 : f.hom (TiltModel.integralMap p X.pair X.tilt t) = u * c := by
        rw [← hus]
        exact congrArg Subtype.val hc
      rw [h4, mul_comm (u : C.ring), Units.mul_inv_cancel_right]
    rw [hfs', hc, N.sh_mul, ← hv, mul_comm (v : N.untilt.ring), Units.mul_inv_cancel_right]
    refine N.sh_mem_plus_iff.mpr ?_
    change (c : C.ring) ∈ C.plus
    rw [h3]
    exact h1

end Nontrivial

/-- Every map from the tilt of `X` to a Huber pair has a `TestUntilt`. -/
theorem nonempty_testUntilt (X : AffineUntilting p) (C : HuberPair)
    (f : RingMap X.tilt.pair.toHuberPair C) : Nonempty (TestUntilt X C f) := by
  rcases subsingleton_or_nontrivial C.ring with hC | hC
  · -- every map to the zero ring exists and is unique
    let zero (Y : HuberPair) : RingMap Y C :=
      { hom :=
          { toFun := fun _ ↦ 0
            map_one' := Subsingleton.elim _ _
            map_mul' := fun _ _ ↦ Subsingleton.elim _ _
            map_zero' := rfl
            map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
        continuous := continuous_const
        plus := fun _ _ ↦ C.plus.zero_mem }
    have hext : ∀ {Y : HuberPair} (g g' : RingMap Y C), g = g' := fun g g' ↦
      RingMap.ext _ _ (RingHom.ext fun _ ↦ Subsingleton.elim _ _)
    exact ⟨
      { D := C
        map := zero _
        Rel := fun _ _ ↦ True
        exists_tilt := fun _ _ _ ↦ ⟨zero _, RingHom.ext fun _ ↦ Subsingleton.elim _ _, trivial⟩
        exists_untilt := fun _ _ _ ↦ ⟨zero _, RingHom.ext fun _ ↦ Subsingleton.elim _ _, trivial⟩
        tilt_unique := fun _ _ ↦ hext _ _
        untilt_unique := fun _ _ ↦ hext _ _
        natural := fun _ _ _ _ ↦ trivial
        fractions := fun _ _ _ ↦ ⟨1, Subsingleton.elim _ _, fun _ _ ↦ by
          rw [Subsingleton.elim (_ * _) (0 : C.ring)]
          exact C.plus.zero_mem⟩ }⟩
  · have h0 : (p : C.ring) = 0 := by
      rw [← map_natCast f.hom, CharP.cast_eq_zero, map_zero]
    have : CharP C.ring p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h0
    exact nonempty_testUntilt_of_charP X f

end MathlibExt.AlgebraicGeometry.PerfectoidTestUntilt.Internal
