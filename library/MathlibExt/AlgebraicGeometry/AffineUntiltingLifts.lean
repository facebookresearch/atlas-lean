/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
public import MathlibExt.AlgebraicGeometry.IntegralTiltTheta
import MathlibExt.RingTheory.Perfectoid.Functoriality

/-!
# Lifting morphisms of tilts to morphisms of affine untilts

Let `U` be an affine perfectoid untilt. The tilt of a morphism of affine untilts determines the
morphism (`AffineUntilting.hom_ext_of_tilted`). For morphisms `f₁ : V₁ ⟶ U` and `f₂ : V₂ ⟶ U`, every
morphism from the tilt of `V₁` to the tilt of `V₂` over the tilt of `U` is the tilt of a morphism
`V₁ ⟶ V₂` (`AffineUntilting.exists_hom_tilted_eq`), hence of a morphism over `U`.

The morphism is constructed as follows. Let `Vᵢ°` be the powerbounded subring of `Vᵢ` and `Vᵢ°♭` its
integral tilt. Fontaine's map identifies `Vᵢ°` with the quotient of `W(Vᵢ°♭)` by an element `ξᵢ`
that is the image of an element `ξ` for `U`. A map of tilts over the tilt of `U` induces a map
`W(V₂°♭) → W(V₁°♭)` that maps `ξ₂` to `ξ₁`, and hence a map `V₂° → V₁°`.

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Theorems 3.13 and 3.17,
pp. 17–18.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.IntegralTiltModels

open Ideal WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair

variable {p : ℕ} [hp : Fact p.Prime] {P Q : PerfectoidPair p} [IntegralInput p P]
  [IntegralInput p Q]

/-- Fontaine's map is natural for a morphism of pairs that commutes with `♯` along a map of integral
tilts. -/
private theorem theta_map (f : RingMap P.toHuberPair Q.toHuberPair)
    (ε : IntegralRing p P →+* IntegralRing p Q)
    (hf : ∀ a, f.hom (sharp p P a) = sharp p Q (ε a)) (x : WittVector p (IntegralRing p P)) :
    theta Q (WittVector.map ε x) = f.powerboundedMap (theta P x) := by
  have h : (theta Q).comp (WittVector.map ε) = f.powerboundedMap.comp (theta P) := by
    refine ringHom_ext_of_teichmuller fun b => Subtype.ext ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, map_teichmuller,
      fontaineTheta_teichmuller, RingMap.coe_powerboundedMap, fontaineTheta_teichmuller]
    exact (hf b).symm
  exact RingHom.congr_fun h x

/-- A morphism of pairs is determined by its values on the elements `a♯`. -/
private theorem ringMap_ext_of_sharp {f g : RingMap P.toHuberPair Q.toHuberPair}
    (h : ∀ a, f.hom (sharp p P a) = g.hom (sharp p P a)) : f = g := by
  have h1 : f.powerboundedMap.comp (theta P) = g.powerboundedMap.comp (theta P) := by
    refine ringHom_ext_of_teichmuller fun b => Subtype.ext ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingMap.coe_powerboundedMap,
      RingMap.coe_powerboundedMap, fontaineTheta_teichmuller]
    exact h b
  have h2 : ∀ a ∈ P.powerbounded, f.hom a = g.hom a := fun a ha => by
    obtain ⟨x, hx⟩ :=
      surjective_fontaineTheta (R := P.powerbounded) (p := p) P.frobenius_surjective ⟨a, ha⟩
    have h3 := congrArg Subtype.val (RingHom.congr_fun h1 x)
    rw [RingHom.comp_apply, RingHom.comp_apply, hx] at h3
    exact h3
  refine RingMap.ext _ _ (RingHom.ext fun z => ?_)
  have ht := isPseudouniformizer_sharp_rootElement (P := P)
  obtain ⟨n, hn⟩ := (ht.isTopologicallyNilpotent.eventually_pow_mul_mem
    (P.toHuberPair.isOpen_powerbounded.mem_nhds (zero_mem _)) z).exists
  have h3 := h2 _ hn
  rw [map_mul, map_mul, map_pow, map_pow, h] at h3
  exact ((ht.isUnit.map g.hom).pow n).mul_left_cancel h3

/-- Let `P` and `Q` be perfectoid pairs with tilt models, and let `ε` be a ring homomorphism from
the integral tilt of `P` to the one of `Q` that respects the plus rings. Let `π` be an element of
the integral tilt of `P` such that both `π♯` and `(ε π)♯` are pseudouniformizers, and let `α` be a
Witt vector over this integral tilt such that `p + [π]α` lies in the kernel of Fontaine's map of
`P`, which it then generates. If the map of Witt vectors induced by `ε` takes `p + [π]α` into the
kernel of Fontaine's map of `Q`, then there is a morphism of pairs `f` with `f(a♯) = (ε a)♯` for
every `a` in the integral tilt of `P`. -/
private theorem exists_ringMap (M : TiltModel p P) (N : TiltModel p Q)
    (ε : IntegralRing p P →+* IntegralRing p Q)
    (hε : ∀ a ∈ M.integralPlus, ε a ∈ N.integralPlus) {π : IntegralRing p P}
    (hπ : IsPseudouniformizer (sharp p P π)) (hπ' : IsPseudouniformizer (sharp p Q (ε π)))
    {α : WittVector p (IntegralRing p P)} (h : theta P (p + teichmuller p π * α) = 0)
    (h' : theta Q (WittVector.map ε (p + teichmuller p π * α)) = 0) :
    ∃ f : RingMap P.toHuberPair Q.toHuberPair, ∀ a, f.hom (sharp p P a) = sharp p Q (ε a) := by
  -- the map on powerbounded subrings
  have hker : RingHom.ker (theta P) ≤ RingHom.ker ((theta Q).comp (WittVector.map ε)) := by
    rw [M.ker_theta_eq_span hπ h, span_le, Set.singleton_subset_iff]
    exact h'
  let g : P.powerbounded →+* Q.powerbounded :=
    (theta P).liftOfSurjective (surjective_fontaineTheta P.frobenius_surjective)
      ⟨(theta Q).comp (WittVector.map ε), hker⟩
  have hg : ∀ x, g (theta P x) = theta Q (WittVector.map ε x) := fun x =>
    RingHom.liftOfSurjective_comp_apply _ _ _ x
  have hgs : ∀ a, (g (PreTilt.untilt a) : Q.ring) = sharp p Q (ε a) := fun a => by
    rw [← fontaineTheta_teichmuller]
    exact (congrArg Subtype.val (hg _)).trans
      (by rw [map_teichmuller, fontaineTheta_teichmuller]; rfl)
  -- its extension to the whole ring
  have := isLocalization_away_of_isOpen P.toHuberPair.isOpen_powerbounded
    (t := PreTilt.untilt π) hπ
  have hu : IsUnit ((Q.powerbounded.subtype.comp g) (PreTilt.untilt π)) := by
    rw [RingHom.comp_apply, Subring.subtype_apply, hgs]
    exact hπ'.isUnit
  let F : P.ring →+* Q.ring := IsLocalization.Away.lift (PreTilt.untilt π : P.powerbounded) hu
  have hF : ∀ a : P.powerbounded, F a = g a := fun a =>
    IsLocalization.Away.lift_eq (PreTilt.untilt π : P.powerbounded) hu a
  refine ⟨⟨F, ?_, ?_⟩, fun a => (hF _).trans (hgs a)⟩
  · rw [continuous_def]
    intro V hV
    rw [P.toHuberPair.isOpen_iff hπ]
    intro z hz
    obtain ⟨m, hm⟩ := (Q.toHuberPair.isOpen_iff hπ').mp hV _ hz
    refine ⟨m, fun y hy => ?_⟩
    rw [Set.mem_preimage, map_add, map_mul, map_pow]
    have h1 : F (sharp p P π) = sharp p Q (ε π) := (hF _).trans (hgs π)
    rw [h1, hF ⟨y, hy⟩]
    exact hm _ (g ⟨y, hy⟩).2
  · intro a ha
    obtain ⟨y, hy⟩ := (M.mem_plus_iff (r := ⟨a, P.plus_bound ha⟩)).mp ha
    have h1 : F a = theta Q (WittVector.map ε (WittVector.map M.integralPlus.subtype y)) := by
      rw [← hg, hy, ← hF]
    rw [h1, N.mem_plus_iff]
    refine ⟨WittVector.map (ε.restrict M.integralPlus N.integralPlus hε) y, ?_⟩
    congr 1

end MathlibExt.AlgebraicGeometry.IntegralTiltModels

namespace MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry

open CategoryTheory WittVector
open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair
open IntegralTiltModels AffinePerfectoidVSite

variable {p : ℕ} [hp : Fact p.Prime] {U V W : AffineUntilting p}

/-- For affine untilts `V` and `W`, the map from the integral tilt of `W` to the one of `V` induced
by a morphism from the tilt of `V` to the tilt of `W`. -/
noncomputable def integralOfTilted (h : V.tilt.pair ⟶ W.tilt.pair) :
    IntegralRing p W.pair →+* IntegralRing p V.pair :=
  (V.tilt.integralEquiv.symm.toRingHom.comp (RingMap.powerboundedMap h)).comp
    W.tilt.integralEquiv.toRingHom

/-- For a morphism `h` from the tilt of the affine untilt `V` to the tilt of the affine untilt `W`,
the ring homomorphism of `h` restricts on the integral tilts to the map `integralOfTilted h`. -/
theorem integralMap_integralOfTilted (h : V.tilt.pair ⟶ W.tilt.pair) (a : IntegralRing p W.pair) :
    TiltModel.integralMap p V.pair V.tilt (integralOfTilted h a) =
      h.hom (TiltModel.integralMap p W.pair W.tilt a) := by
  rw [← TiltModel.coe_integralEquiv]
  change ((V.tilt.integralEquiv (V.tilt.integralEquiv.symm _) : V.tilt.pair.powerbounded) :
    V.tilt.pair.ring) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- The map of integral tilts of a morphism of untilts is induced by its tilt. -/
private theorem integral_eq_integralOfTilted (f : V ⟶ W) :
    f.integral = integralOfTilted f.tilted := by
  refine RingHom.ext fun a => V.tilt.integralMap_injective ?_
  rw [integralMap_integralOfTilted]
  exact (RingHom.congr_fun f.tilted_integral a).symm

/-- Two morphisms of affine untilts with the same source, target and tilt are equal. -/
theorem AffineUntilting.hom_ext_of_tilted {f g : V ⟶ W} (h : f.tilted = g.tilted) : f = g := by
  have hi : f.integral = g.integral := by
    rw [integral_eq_integralOfTilted, integral_eq_integralOfTilted, h]
  refine Hom.ext f g ?_ h hi
  exact ringMap_ext_of_sharp fun a => by rw [f.sharp_integral, g.sharp_integral, hi]

/-- Let `h` be a morphism from the tilt of the affine untilt `V` to the tilt of the affine untilt
`W`. Let `π` be an element of the integral tilt of `W` such that `π♯` is a pseudouniformizer, and
let `α` be a Witt vector over it such that `p + [π]α` lies in the kernel of Fontaine's map for `W`.
If the map of Witt vectors induced by `h` takes `p + [π]α` into the kernel of Fontaine's map for
`V`, then `h` is the tilt of a morphism from `V` to `W`. -/
theorem AffineUntilting.exists_hom_tilted_eq_of_theta (h : V.tilt.pair ⟶ W.tilt.pair)
    {π : IntegralRing p W.pair} (hπ : IsPseudouniformizer (sharp p W.pair π))
    {α : WittVector p (IntegralRing p W.pair)}
    (hξ : theta W.pair (p + teichmuller p π * α) = 0)
    (hξ' : theta V.pair (WittVector.map (integralOfTilted h) (p + teichmuller p π * α)) = 0) :
    ∃ f : V ⟶ W, f.tilted = h := by
  have hplus : ∀ a ∈ W.tilt.integralPlus, integralOfTilted h a ∈ V.tilt.integralPlus :=
    fun a ha => by
      change _ ∈ V.tilt.pair.plus
      rw [integralMap_integralOfTilted]
      exact h.plus _ ha
  obtain ⟨f, hf⟩ := exists_ringMap W.tilt V.tilt (integralOfTilted h) hplus hπ
    (V.tilt.isPseudouniformizer_sharp (by
      rw [integralMap_integralOfTilted]
      exact IsPseudouniformizer.map (W.tilt.isPseudouniformizer_integralMap hπ) h)) hξ hξ'
  exact ⟨⟨f, h, integralOfTilted h, RingHom.ext fun a =>
    (integralMap_integralOfTilted h a).symm, hf⟩, rfl⟩

/-- For morphisms `f : V ⟶ U` and `g : W ⟶ U` of affine untilts, every morphism from the tilt of `V`
to the tilt of `W` over the tilt of `U` is the tilt of a morphism from `V` to `W`. -/
theorem AffineUntilting.exists_hom_tilted_eq (f : V ⟶ U) (g : W ⟶ U)
    (h : V.tilt.pair ⟶ W.tilt.pair) (w : h ≫ g.tilted = f.tilted) : ∃ k : V ⟶ W, k.tilted = h := by
  obtain ⟨π, α, hπ, hξ⟩ := U.tilt.exists_theta_eq_zero
  have hmap : ∀ (T : AffineUntilting p) (k : T ⟶ U), theta T.pair (WittVector.map k.integral
      (p + teichmuller p π.1 * WittVector.map U.tilt.integralPlus.subtype α)) = 0 := fun T k => by
    rw [theta_map k.original k.integral k.sharp_integral, hξ, map_zero]
  have hg := hmap W g
  have hf := hmap V f
  rw [map_add, map_mul, map_teichmuller, map_natCast] at hg
  refine AffineUntilting.exists_hom_tilted_eq_of_theta h ?_ hg ?_
  · rw [← g.sharp_integral]
    exact hπ.map g.original
  · have hc : (integralOfTilted h).comp g.integral = f.integral := by
      rw [integral_eq_integralOfTilted f, ← w]
      refine RingHom.ext fun a => V.tilt.integralMap_injective ?_
      rw [RingHom.comp_apply, integralMap_integralOfTilted, integralMap_integralOfTilted,
        integral_eq_integralOfTilted, integralMap_integralOfTilted]
      rfl
    rw [← hc, WittVector.map_comp, RingHom.comp_apply, map_add (WittVector.map g.integral),
      map_mul (WittVector.map g.integral), map_teichmuller, map_natCast] at hf
    exact hf

end MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
