/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
public import MathlibExt.AlgebraicGeometry.HuberPairPerfectCore
public import MathlibExt.AlgebraicGeometry.PerfectoidIntegralTilt
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel
public import MathlibExt.RingTheory.Perfectoid.Functoriality

/-!
# Maps from an affine untilt to the untilt of a perfect ring

Let `Y` be an affine untilt with a uniformizer `ϖ` of its integral tilt and a distinguished element
`ξ = p + [ϖ] ^ 2 z` of the kernel of Fontaine's map, and let `N` be a perfect model with ring `A`.
A ring homomorphism from the integral tilt of `Y` to `A` which maps `ϖ` to the uniformizer of `N`,
`ξ` (on Witt vectors) to the distinguished Witt vector of `N`, and every element with sharp in the
plus subring of `Y` into the integrally closed subring of `N`, induces a map from `Y` to the untilt
of `N`.

For every map `k` from `Y` to the untilt of `N` there is a ring homomorphism `g` from the integral
tilt of `Y` to `A` such that, for all `a` and `n`, `k` maps the sharp of the `p ^ n`-th root of `a`
to the image of the `p ^ n`-th root of `g a` under the multiplicative map from `A` to the untilt.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltingMaps.Internal

open TopologicalSpace WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open IntegralTiltModels AffineUntiltingGeometry
open PerfectoidIntegralTilt.Internal PerfectoidUntiltModel.Internal

variable {p : ℕ} [hp : Fact p.Prime]

/-- The element `PreTilt.untiltRoot a n` is the untilt of the `p ^ n`-th root of `a`. -/
theorem untiltRoot_eq_untilt_rt {P : PerfectoidPair p} [IntegralInput p P]
    (a : IntegralRing p P) (n : ℕ) :
    PreTilt.untiltRoot a n = PreTilt.untilt (rt p a n) := rfl

/-- A uniformizer `ϖ` and an element `p + [ϖ] ^ 2 z` of the kernel of Fontaine's map. -/
structure Frame (Y : AffineUntilting p) where
  /-- The uniformizer. -/
  ϖ : IntegralRing p Y.pair
  /-- The distinguished element. -/
  ξ : WittVector p (IntegralRing p Y.pair)
  /-- The coefficient of `[ϖ] ^ 2` in the distinguished element. -/
  z : WittVector p (IntegralRing p Y.pair)
  /-- The element `ϖ` satisfies `IsUniformizer`. -/
  isUniformizer : IsUniformizer Y.pair ϖ
  /-- The distinguished element is `p + [ϖ] ^ 2 z`. -/
  ξ_eq : ξ = p + teichmuller p ϖ ^ 2 * z
  /-- The distinguished element lies in the kernel of Fontaine's map. -/
  theta_ξ : fontaineTheta Y.pair.powerbounded p ξ = 0

/-- Every affine untilt has a `Frame`. -/
theorem nonempty_frame (Y : AffineUntilting p) : Nonempty (Frame Y) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer Y.pair
  obtain ⟨ξ, z, h1, h2⟩ := exists_fontaineTheta_eq_zero hϖ
  exact ⟨⟨ϖ, ξ, z, hϖ, h1, h2⟩⟩

/-- The map of power-bounded elements induced by a map of Huber pairs: `RingHom.restrict`. -/
abbrev powerboundedMap {C C' : HuberPair} (f : RingMap C C') :
    C.powerbounded →+* C'.powerbounded :=
  f.hom.restrict C.powerbounded C'.powerbounded fun _ ↦ HuberPair.map_mem_powerbounded f

/-- The untilt of `q.integral a` is the image under `q` of the untilt of `a`. -/
theorem untilt_integral {X Y : AffineUntilting p} (q : Y ⟶ X) (a : IntegralRing p X.pair) :
    PreTilt.untilt (q.integral a) = powerboundedMap q.original (PreTilt.untilt a) :=
  Subtype.ext (q.sharp_integral a).symm

/-- Corollary of `WittVector.fontaineTheta_map`: Fontaine's map is natural in affine untilts. -/
theorem fontaineTheta_map_integral {X Y : AffineUntilting p} (q : Y ⟶ X)
    (w : WittVector p (IntegralRing p X.pair)) :
    fontaineTheta Y.pair.powerbounded p (WittVector.map q.integral w) =
      powerboundedMap q.original (fontaineTheta X.pair.powerbounded p w) := by
  have h : q.integral = PreTilt.map p (powerboundedMap q.original) := by
    refine RingHom.ext fun a ↦ Perfection.ext fun n ↦ ?_
    change PreTilt.coeff n _ = PreTilt.coeff n _
    rw [PreTilt.coeff_map, ← PreTilt.mk_untiltRoot, ← PreTilt.mk_untiltRoot, ModP.map_mk,
      untiltRoot_eq_untilt_rt, ← map_rt, untilt_integral]
    rfl
  rw [h, fontaineTheta_map]

/-- The frame of `Y` obtained from a frame of `X` by a map `Y ⟶ X` of affine untilts. -/
def Frame.map {X Y : AffineUntilting p} (F : Frame X) (q : Y ⟶ X) : Frame Y where
  ϖ := q.integral F.ϖ
  ξ := WittVector.map q.integral F.ξ
  z := WittVector.map q.integral F.z
  isUniformizer :=
    { isUnit := by
        rw [← q.sharp_integral]
        exact F.isUniformizer.isUnit.map q.original.hom
      nilpotent := by
        rw [← q.sharp_integral]
        exact F.isUniformizer.nilpotent.map q.original.continuous
      sq_dvd := by
        rw [untilt_integral, ← map_pow, ← map_natCast (powerboundedMap q.original)]
        exact map_dvd _ F.isUniformizer.sq_dvd }
  ξ_eq := by rw [F.ξ_eq, map_add, map_mul, map_pow, map_natCast, map_teichmuller]
  theta_ξ := by rw [fontaineTheta_map_integral, F.theta_ξ, map_zero]

/-- The distinguished element divides every element of the kernel of Fontaine's map. -/
theorem Frame.dvd_of_theta_eq_zero {Y : AffineUntilting p} (F : Frame Y)
    {x : WittVector p (IntegralRing p Y.pair)}
    (hx : fontaineTheta Y.pair.powerbounded p x = 0) : F.ξ ∣ x :=
  dvd_of_fontaineTheta_eq_zero Y.tilt F.isUniformizer.isUnit F.isUniformizer.nilpotent
    (z := teichmuller p F.ϖ * F.z) (by rw [F.ξ_eq]; ring) F.theta_ξ hx

section Maps

variable {A : Type} [CommRing A] [CharP A p] [PerfectRing A p] (N : PerfectModel p A)
  {Y : AffineUntilting p} (F : Frame Y)

/-- The map `g` sends the uniformizer and distinguished element of `F` to those of `N`. -/
structure IsCompatible (g : IntegralRing p Y.pair →+* A) : Prop where
  /-- The map `g` sends the uniformizer of `F` to that of `N`. -/
  map_ϖ : g F.ϖ = N.ϖ
  /-- The map induced by `g` on Witt vectors sends `F.ξ` to `N.ξ`. -/
  map_ξ : WittVector.map g F.ξ = N.ξ

variable {N F} {g : IntegralRing p Y.pair →+* A}

/-- The map from the power-bounded elements to the integral model `Untilt N.ξ` induced by `g`. -/
def IsCompatible.integralHom (hg : IsCompatible N F g) :
    Y.pair.powerbounded →+* Untilt N.ξ :=
  RingHom.liftOfSurjective (fontaineTheta Y.pair.powerbounded p)
    (surjective_fontaineTheta Y.pair.frobenius_surjective)
    ⟨(Untilt.mk N.ξ).comp (WittVector.map g), fun x hx ↦ by
      obtain ⟨w, rfl⟩ := F.dvd_of_theta_eq_zero hx
      rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, hg.map_ξ, Untilt.mk_eq_zero_iff]
      exact dvd_mul_right _ _⟩

/-- The map `integralHom` sends `fontaineTheta _ p w` to the class of `WittVector.map g w`. -/
theorem IsCompatible.integralHom_theta (hg : IsCompatible N F g)
    (w : WittVector p (IntegralRing p Y.pair)) :
    hg.integralHom (fontaineTheta Y.pair.powerbounded p w) =
      Untilt.mk N.ξ (WittVector.map g w) :=
  RingHom.liftOfSurjective_comp_apply ..

private theorem IsCompatible.integralHom_untilt (hg : IsCompatible N F g)
    (a : IntegralRing p Y.pair) :
    hg.integralHom (PreTilt.untilt a) = Untilt.mk N.ξ (teichmuller p (g a)) := by
  rw [← fontaineTheta_teichmuller, hg.integralHom_theta, map_teichmuller]

/-- The ring of `Y` is the localization of its power-bounded elements at the sharp of `F.ϖ`. -/
theorem Frame.isLocalization (F : Frame Y) :
    IsLocalization.Away (PreTilt.untilt F.ϖ : Y.pair.powerbounded) Y.pair.ring :=
  HuberPair.isLocalization_powerbounded _ F.isUniformizer.isUnit F.isUniformizer.nilpotent

/-- The ring homomorphism from the ring of `Y` to the untilt of `N` induced by `g`. -/
def IsCompatible.hom (hg : IsCompatible N F g) : Y.pair.ring →+* N.untilt.ring :=
  letI := F.isLocalization
  IsLocalization.Away.lift (PreTilt.untilt F.ϖ : Y.pair.powerbounded)
    (g := N.inc.comp hg.integralHom) (by
      rw [RingHom.comp_apply, hg.integralHom_untilt, hg.map_ϖ]
      exact N.isUnit_inc_root 0)

/-- On power-bounded elements, `hom` is `integralHom` followed by the inclusion `N.inc`. -/
theorem IsCompatible.hom_coe (hg : IsCompatible N F g) (x : Y.pair.powerbounded) :
    hg.hom x = N.inc (hg.integralHom x) :=
  letI := F.isLocalization
  IsLocalization.Away.lift_eq _ _ x

/-- The map `hom` sends the sharp of `a` to `N.sh (g a)`. -/
theorem IsCompatible.hom_sharp (hg : IsCompatible N F g) (a : IntegralRing p Y.pair) :
    hg.hom (sharp p Y.pair a) = N.sh (g a) := by
  change hg.hom ((PreTilt.untilt a : Y.pair.powerbounded) : Y.pair.ring) = _
  rw [hg.hom_coe, hg.integralHom_untilt]
  rfl

/-- The map of Huber pairs from `Y` to the untilt of `N` induced by `g`, if `g` respects `plus`. -/
def IsCompatible.ringMap (hg : IsCompatible N F g)
    (hplus : ∀ a, sharp p Y.pair a ∈ Y.pair.plus → g a ∈ N.plus) :
    RingMap Y.pair.toHuberPair N.untilt where
  hom := hg.hom
  continuous := by
    obtain ⟨u, hu⟩ := F.isUniformizer.isUnit
    refine HuberPair.continuous_of_map_powerbounded hg.hom (fun x hx ↦ ?_) u ?_
    · rw [hg.hom_coe ⟨x, hx⟩]
      exact N.inc_mem _
    · rw [hu, hg.hom_sharp, hg.map_ϖ]
      exact N.isTopologicallyNilpotent_inc_root_zero
  plus x hx := by
    obtain ⟨w, hw⟩ := surjective_fontaineTheta Y.pair.frobenius_surjective ⟨x, Y.pair.plus_bound hx⟩
    have h1 : hg.hom x = N.inc (Untilt.mk N.ξ (WittVector.map g w)) := by
      rw [hg.hom_coe ⟨x, Y.pair.plus_bound hx⟩, ← hw, hg.integralHom_theta]
    rw [h1]
    refine N.inc_mk_mem_plus ?_
    rw [map_coeff]
    refine hplus _ ?_
    -- the sharp of the zeroth coefficient is congruent to `x` modulo `p`
    obtain ⟨y, hy⟩ := exists_eq_teichmuller_add w
    have h2 : (PreTilt.untilt (w.coeff 0) : Y.pair.powerbounded) =
        ⟨x, Y.pair.plus_bound hx⟩ - p * fontaineTheta Y.pair.powerbounded p y := by
      rw [← hw]
      nth_rewrite 2 [hy]
      rw [map_add, map_mul, map_natCast, fontaineTheta_teichmuller]
      ring
    have h3 : sharp p Y.pair (w.coeff 0) =
        x - (p : Y.pair.ring) * (fontaineTheta Y.pair.powerbounded p y : Y.pair.powerbounded) :=
      congrArg Subtype.val h2
    rw [h3]
    exact sub_mem hx (HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul Y.pair.p_nilpotent (Subtype.prop _)))

omit [CharP A p] [PerfectRing A p] in
/-- Up to a multiple of `p`, `PreTilt.untiltRoot (a + b) n` is the sum of those of `a` and `b`. -/
theorem mk_untiltRoot_add {P : PerfectoidPair p} [IntegralInput p P] (a b : IntegralRing p P)
    (n : ℕ) : ∃ y : P.powerbounded, PreTilt.untiltRoot (a + b) n - PreTilt.untiltRoot a n -
      PreTilt.untiltRoot b n = p * y := by
  have h : Ideal.Quotient.mk (Ideal.span {(p : P.powerbounded)}) (PreTilt.untiltRoot (a + b) n -
      PreTilt.untiltRoot a n - PreTilt.untiltRoot b n) = 0 := by
    rw [map_sub, map_sub, PreTilt.mk_untiltRoot, PreTilt.mk_untiltRoot, PreTilt.mk_untiltRoot,
      map_add]
    ring
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h

variable (N) in
/-- For every map `k` some ring map `g` has `N.sh (rt p (g a) n) = k (untiltRoot a n)`. -/
theorem exists_tiltHom (k : RingMap Y.pair.toHuberPair N.untilt) :
    ∃ g : IntegralRing p Y.pair →+* A, ∀ a n,
      N.sh (rt p (g a) n) = k.hom (PreTilt.untiltRoot a n : Y.pair.powerbounded) := by
  have hmem : ∀ (a : IntegralRing p Y.pair) (n : ℕ),
      k.hom (PreTilt.untiltRoot a n : Y.pair.powerbounded) ∈ N.untilt.powerbounded :=
    fun a n ↦ HuberPair.map_mem_powerbounded k (Subtype.prop _)
  have hroot : ∀ (a : IntegralRing p Y.pair) (n : ℕ),
      k.hom (PreTilt.untiltRoot a (n + 1) : Y.pair.powerbounded) ^ p =
        k.hom (PreTilt.untiltRoot a n : Y.pair.powerbounded) := by
    intro a n
    rw [← map_pow, ← PreTilt.untiltRoot_succ_pow a n]
    rfl
  choose g hg using fun a ↦ N.exists_sh_rt_eq _ (hmem a) (hroot a)
  refine ⟨
    { toFun := g
      map_one' := N.eq_of_forall_sh_rt_eq fun n ↦ ?_
      map_mul' := fun a b ↦ N.eq_of_forall_sh_rt_eq fun n ↦ ?_
      map_zero' := N.eq_of_forall_sh_rt_eq fun n ↦ ?_
      map_add' := fun a b ↦ N.eq_of_forall_sh_rt_eq fun n ↦ ?_ }, hg⟩
  · have h1 : PreTilt.untiltRoot (1 : IntegralRing p Y.pair) n = 1 := by
      rw [PreTilt.untiltRoot, iterate_map_one, map_one]
    have h2 : rt p (1 : A) n = 1 := by rw [rt, iterate_map_one]
    rw [hg, h1, h2, N.sh_one]
    exact map_one k.hom
  · rw [hg, untiltRoot_mul, rt_mul, N.sh_mul, hg, hg]
    exact map_mul k.hom _ _
  · have h2 : rt p (0 : A) n = 0 := by rw [rt, iterate_map_zero]
    rw [hg, untiltRoot_zero, h2, N.sh_zero]
    exact map_zero k.hom
  · rw [hg]
    refine (N.sh_rt_add_eq (hmem (a + b)) (hroot (a + b)) (fun m ↦ ?_) n).symm
    obtain ⟨y, hy⟩ := mk_untiltRoot_add a b m
    refine ⟨k.hom y, HuberPair.map_mem_powerbounded k y.2, ?_⟩
    have h1 := congrArg (Subtype.val : Y.pair.powerbounded → Y.pair.ring) hy
    rw [hg, hg, ← map_sub, ← map_sub]
    refine (congrArg k.hom h1).trans ?_
    change k.hom ((p : Y.pair.ring) * y) = _
    rw [map_mul, map_natCast]

end Maps

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltingMaps.Internal
