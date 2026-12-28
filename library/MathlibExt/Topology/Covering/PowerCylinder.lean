/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.MappingCone
public import MathlibExt.Topology.Homotopy.MappingCylinder
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.ZMod
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
# The universal cover of a circle power-map cylinder

Use turns on the circle and put the cone tip at height one. Over the unwrapped target circle
the mapping cylinder of multiplication by `m` becomes a line times a cone on `ZMod m`. At the
outer boundary the cone gives `m` separate lines, cyclically permuted by the deck generator.
This is the single mapping-cylinder piece, not the tree obtained by gluing many such pieces.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.2,
  Example 1.29, p. 52, and §1.3, Example 1.35, pp. 65–66. Page numbers here are those of
  that edition.
-/

open Topology Set Function
open scoped unitInterval

noncomputable section

namespace MappingCylinder.CirclePower

local notation "power" m:arg => m • ContinuousMap.id UnitAddCircle
local notation "Base" m:arg => MappingCylinder (power m)
local notation "Spokes" m:arg => TopCat.of (ZMod m)
local macro "Star " m:term:arg : term => `(↥(TopCat.cone (TopCat.of (ZMod $m))))

private def arm (m : ℕ) (p : ZMod m × I) : Star m :=
  TopCat.coneCylinder (Spokes m) (p.1, TopCat.I.homeomorph.symm p.2)

private abbrev tip (m : ℕ) : Star m := TopCat.conePoint (Spokes m) PUnit.unit

private lemma arm_one (m : ℕ) (j : ZMod m) : arm m (j, 1) = tip m :=
  TopCat.coneCylinder_eq_conePoint_of_snd_eq_one _ _ (by apply TopCat.I.homeomorph.injective; simp)

private lemma arm_zero (m : ℕ) (j : ZMod m) : arm m (j, 0) = TopCat.coneBase (Spokes m) j := by
  have hh : TopCat.I.homeomorph.symm 0 = (0 : TopCat.I.{0}) :=
    TopCat.I.homeomorph.injective (by simp)
  change TopCat.coneCylinder (Spokes m) (j, _) = _
  rw [hh]; rfl

private lemma arm_quotient (m : ℕ) : IsQuotientMap (arm m) := by
  let e := (Homeomorph.refl (ZMod m)).prodCongr TopCat.I.homeomorph.symm
  exact (TopCat.coneCylinder_isQuotientMap (Spokes m)).comp e.isQuotientMap

private lemma arm_onto (m : ℕ) (s : Star m) : ∃ (j : ZMod m) (u : I), arm m (j, u) = s := by
  obtain ⟨⟨j, u⟩, he⟩ := (arm_quotient m).surjective s
  exact ⟨j, u, he⟩

variable (m : ℕ) [NeZero m]

private def phase (t : ℝ) (j : ZMod m) : UnitAddCircle := ↑(t / (m : ℝ)) + j.toAddCircle

private lemma continuous_phase : Continuous (fun p : ℝ × ZMod m ↦ phase m p.1 p.2) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_fst.div_const (m : ℝ))).add
    ((continuous_of_discreteTopology : Continuous (ZMod.toAddCircle : ZMod m → UnitAddCircle)).comp
      continuous_snd)

private lemma power_phase (t : ℝ) (j : ZMod m) : (power m) (phase m t j) = (t : UnitAddCircle) := by
  change m • ((↑(t / (m : ℝ)) : UnitAddCircle) + j.toAddCircle) = _
  have hj : m • j.toAddCircle = 0 := by rw [← map_nsmul]; simp
  rw [nsmul_add, hj, add_zero, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

private lemma phase_surj (t : ℝ) (z : UnitAddCircle) (hz : (power m) z = (t : UnitAddCircle)) :
    ∃ j, phase m t j = z := by
  let a : UnitAddCircle := ↑(t / (m : ℝ))
  have ha : m • a = (t : UnitAddCircle) := by simpa [phase, a] using power_phase m t 0
  have hd : m • (z - a) = 0 := by rw [nsmul_sub, ha, show m • z = _ from hz, sub_self]
  obtain ⟨k, _, h⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp hd
  refine ⟨(k : ZMod m), ?_⟩
  change a + ZMod.toAddCircle _ = _
  rw [ZMod.toAddCircle_natCast, ← mul_one (k / (m : ℝ)), h]; abel

private def parametrization : C(ℝ × (ZMod m × I), ℝ × Star m) :=
  ⟨Prod.map id (arm m), continuous_id.prodMap (arm_quotient m).continuous⟩

private def raw : C(ℝ × (ZMod m × I), Base m) :=
  ⟨fun z ↦ cylinder (power m) (phase m z.1 z.2.1, z.2.2), (cylinder (power m)).continuous.comp
    (((continuous_phase m).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd)⟩

private lemma factors : FactorsThrough (raw m) (parametrization m) := by
  rintro ⟨t, j, u⟩ ⟨t', k, v⟩ h
  obtain rfl : t = t' := congrArg Prod.fst h
  rcases TopCat.coneCylinder_eq_or (Spokes m) _ _ (congrArg Prod.snd h) with he | ⟨hu, hv⟩
  · obtain rfl : j = k := congrArg Prod.fst he
    obtain rfl : u = v := TopCat.I.homeomorph.symm.injective (congrArg Prod.snd he)
    rfl
  · have ht (s : I) (h : TopCat.I.homeomorph.symm s = (1 : TopCat.I.{0})) : s = 1 := by
      simpa using congrArg TopCat.I.homeomorph h
    obtain rfl := ht u hu
    obtain rfl := ht v hv
    change cylinder _ (_, 1) = cylinder _ (_, 1)
    rw [cylinder_one, cylinder_one, power_phase, power_phase]

omit [NeZero m] in
private lemma parametrization_quotient : IsQuotientMap (parametrization m) :=
  (arm_quotient m).prodMap_right (K := ℝ)

/-- **Projection from the line times a finite star to a circle power-map cylinder.**
For $m>0$, let $C_m$ be the cone on $\mathbb Z/m$ and $M_m$ the mapping cylinder of
$x\mapsto mx$ on $\mathbb R/\mathbb Z$. The map $P_m:\mathbb R\times C_m\to M_m$ sends
$(t,[j,u])$ to the cylinder point with angle $(t+j)/m$ modulo one and height $u$. At the cone
tip $u=1$ it takes the value $t$ modulo one on the target circle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, pp. 65–66, for the single power-map cylinder with
$m\ge2$. The signed coordinates and extension to $m=1$ are derived here. -/
public def projection : C(ℝ × Star m, Base m) :=
  (parametrization_quotient m).lift (raw m) (factors m)

private lemma proj_arm (t : ℝ) (j : ZMod m) (u : I) :
    projection m (t, arm m (j, u)) = cylinder (power m) (phase m t j, u) :=
  DFunLike.congr_fun ((parametrization_quotient m).lift_comp (raw m) (factors m)) (t, j, u)

private lemma proj_tip (t : ℝ) :
    projection m (t, tip m) = target (power m) (t : UnitAddCircle) := by
  rw [← arm_one m 0, proj_arm, cylinder_one, power_phase]

/-- **Spoke and core coordinates of the power-cylinder projection.**
Let $m>0$, $t\in\mathbb R$, $j\in\mathbb Z/m$ and $0\le u\le1$. The lifted spoke at $(t,j,u)$
projects to $([t/m]+[j/m],u)$ in the mapping cylinder, and the lifted core at $(t,\mathrm{tip})$
projects to $[t]$ on its target circle. Brackets on real numbers denote reduction modulo one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, pp. 65–66, for the star product when $m\ge2$.
The coordinate equations for every positive $m$ are derived here. -/
public theorem projection_coordinates (t : ℝ) (j : ZMod m) (u : I) :
    projection m (t, TopCat.coneCylinder (Spokes m) (j, TopCat.I.homeomorph.symm u)) =
        cylinder (power m) ((↑(t / (m : ℝ)) : UnitAddCircle) + j.toAddCircle, u) ∧
      projection m (t, TopCat.conePoint (Spokes m) PUnit.unit) =
        target (power m) (t : UnitAddCircle) :=
  ⟨proj_arm m t j u, proj_tip m t⟩

-- Restrict the ordinary product cover to the graph of the mapping-cylinder retraction.
private abbrev graph (m : ℕ) : Set (UnitAddCircle × Base m) := {z | z.1 = retract (power m) z.2}
private abbrev pulled (m : ℕ) := (Prod.map ((↑) : ℝ → UnitAddCircle) (id : Base m → Base m)) ⁻¹'
  graph m

private def intoPullback (z : ℝ × Star m) : pulled m := ⟨(z.1, projection m z), by
  obtain ⟨t, s⟩ := z
  obtain ⟨j, u, rfl⟩ := arm_onto m s
  change (t : UnitAddCircle) = retract (power m) (projection m (t, arm m (j, u)))
  rw [proj_arm, retract_cylinder, power_phase]⟩

private lemma continuous_intoPullback : Continuous (intoPullback m) :=
  (continuous_fst.prodMk (projection m).continuous).subtype_mk _

private lemma onto_pullback : Surjective (intoPullback m) := by
  rintro ⟨⟨t, x⟩, hx⟩
  induction x using Quot.ind with | _ a =>
    rcases a with ⟨z, h⟩ | y
    · obtain ⟨j, hj⟩ := phase_surj m t z hx.symm
      refine ⟨(t, arm m (j, h)), Subtype.ext (Prod.ext rfl ?_)⟩
      exact (proj_arm ..).trans (congrArg (fun v ↦ cylinder (power m) (v, h)) hj)
    · refine ⟨(t, tip m), Subtype.ext (Prod.ext rfl ?_)⟩
      exact (proj_tip ..).trans (congrArg (target (power m)) hx)

private abbrev unitPhase : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

-- This disk coordinate separates the spokes away from the glued end and vanishes at that end.
private def diskCoordinate : C(Base m, I × ℂ) := by
  let f : C(UnitAddCircle × I, I × ℂ) :=
    ⟨fun p ↦ (p.2, ((1 - (p.2 : ℝ) : ℝ) : ℂ) * (unitPhase p.1 : ℂ)), by fun_prop⟩
  exact ⟨Quot.lift (Sum.elim f (fun _ ↦ (1, 0))) (by rintro _ _ ⟨z, rfl, rfl⟩; simp [f]),
    continuous_quot_lift _ (f.continuous.sumElim continuous_const)⟩

private def coordinates : pulled m → ℝ × (I × ℂ) := fun a ↦ (a.val.1, diskCoordinate m a.val.2)

omit [NeZero m] in
private lemma continuous_coordinates : Continuous (coordinates m) :=
  (continuous_fst.prodMk ((diskCoordinate m).continuous.comp continuous_snd)).comp
    continuous_subtype_val

private lemma coordinates_injective : Injective (coordinates m ∘ intoPullback m) := by
  rintro ⟨t, s⟩ ⟨v, s'⟩ hh
  obtain rfl : t = v := congrArg Prod.fst hh
  obtain ⟨j, u, rfl⟩ := arm_onto m s
  obtain ⟨k, u', rfl⟩ := arm_onto m s'
  change (t, diskCoordinate m (projection m (t, arm m (j, u)))) =
    (t, diskCoordinate m (projection m (t, arm m (k, u')))) at hh
  rw [proj_arm, proj_arm] at hh
  obtain rfl : u = u' := congrArg (fun x : ℝ × (I × ℂ) ↦ x.2.1) hh
  by_cases he : u = 1
  · subst u; rw [arm_one, arm_one]
  · have hab := congrArg (fun x : ℝ × (I × ℂ) ↦ x.2.2) hh
    let b : ℂ := ((1 - (u : ℝ) : ℝ) : ℂ)
    change b * (unitPhase (phase m t j) : ℂ) = b * (unitPhase (phase m t k) : ℂ) at hab
    have hn : b ≠ 0 := by
      have hu : (u : ℝ) ≠ 1 := fun h ↦ he (Subtype.ext h)
      change ((1 - (u : ℝ) : ℝ) : ℂ) ≠ 0
      exact_mod_cast sub_ne_zero.mpr hu.symm
    have hcircle := unitPhase.injective (Subtype.ext (mul_left_cancel₀ hn hab))
    rw [ZMod.toAddCircle_injective m (add_left_cancel hcircle)]

private def pullbackChart : ℝ × Star m ≃ₜ pulled m := by
  apply IsHomeomorph.homeomorph (intoPullback m)
  apply isHomeomorph_iff_isEmbedding_surjective.mpr
  refine ⟨IsEmbedding.of_comp (continuous_intoPullback m) (continuous_coordinates m) ?_,
    onto_pullback m⟩
  let f := coordinates m ∘ intoPullback m
  have hf := (continuous_coordinates m).comp (continuous_intoPullback m)
  have : CompactSpace (Star m) :=
    (arm_quotient m).surjective.compactSpace (arm_quotient m).continuous
  have hpr : IsProperMap f :=
    isProperMap_of_comp_of_t2 hf continuous_fst isProperMap_fst_of_compactSpace
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hf (coordinates_injective m)
    hpr.isClosedMap).isEmbedding

private def graphHomeo : graph m ≃ₜ Base m where
  toFun z := z.val.2
  invFun z := ⟨(retract (power m) z, z), rfl⟩
  left_inv := fun z ↦ Subtype.ext (Prod.ext z.prop.symm rfl)
  right_inv := fun _ ↦ rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := ((retract (power m)).continuous.prodMk continuous_id).subtype_mk _

/-- **Universal cover of the mapping cylinder of a circle power map.**
For $m>0$, the star projection from $\mathbb R\times C_m$ onto the mapping cylinder of
$x\mapsto mx$ on $\mathbb R/\mathbb Z$ is a surjective covering map with contractible total
space, where $C_m$ is the cone on the discrete set $\mathbb Z/m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, p. 65, for $m\ge2$. The case $m=1$ is included here. -/
public theorem universalCover : IsCoveringMap (projection m) ∧ Surjective (projection m) ∧
    ContractibleSpace (ℝ × Star m) := by
  let f := Prod.map ((↑) : ℝ → UnitAddCircle) (id : Base m → Base m)
  have hc : IsCoveringMap f :=
    (AddCircle.isCoveringMap_coe 1).prodMap (Homeomorph.refl _).isCoveringMap
  refine ⟨((hc.restrictPreimage (graph m)).comp_homeomorph (pullbackChart m)).homeomorph_comp
    (graphHomeo m), ?_, ?_⟩
  · intro y
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (retract (power m) y)
    obtain ⟨z, hz⟩ := onto_pullback m (⟨(t, y), ht⟩ : pulled m)
    exact ⟨z, congrArg (fun e : pulled m ↦ e.val.2) hz⟩
  · have : ContractibleSpace (Star m) := (contractible_iff_id_nullhomotopic _).mpr
      ⟨tip m, ⟨TopCat.coneContractingHomotopy (Spokes m)⟩⟩
    infer_instance

private lemma coreAngle (x : ℝ × Star m) :
    retract (power m) (projection m x) = (x.1 : UnitAddCircle) :=
  (intoPullback m x).prop.symm

private lemma int_mod_one (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩

private def shifted (k : ℤ) : pulled m ≃ₜ pulled m where
  toFun x := ⟨(x.val.1 + k, x.val.2), by
    change ((x.val.1 + k : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, int_mod_one, add_zero]; exact x.prop⟩
  invFun x := ⟨(x.val.1 - k, x.val.2), by
    change ((x.val.1 - k : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_sub, int_mod_one, sub_zero]; exact x.prop⟩
  left_inv x := Subtype.ext (Prod.ext (add_sub_cancel_right ..) rfl)
  right_inv x := Subtype.ext (Prod.ext (sub_add_cancel ..) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def shift (k : ℤ) := ((pullbackChart m).trans (shifted m k)).trans (pullbackChart m).symm

private lemma shift_lift (k : ℤ) (x : ℝ × Star m) :
    intoPullback m (shift m k x) = shifted m k (intoPullback m x) :=
  (pullbackChart m).apply_symm_apply _

private lemma shift_proj (k : ℤ) (x : ℝ × Star m) : projection m (shift m k x) = projection m x :=
  congrArg (fun e : pulled m ↦ e.val.2) (shift_lift m k x)

private lemma shift_time (k : ℤ) (x : ℝ × Star m) : (shift m k x).1 = x.1 + k :=
  congrArg (fun e : pulled m ↦ e.val.1) (shift_lift m k x)

private lemma phase_shift (k : ℤ) (t : ℝ) (j : ZMod m) : phase m (t + k) (j - k) = phase m t j := by
  simp only [phase, add_div, AddCircle.coe_add, map_sub, ZMod.toAddCircle_intCast]; abel

private lemma shift_arm (k : ℤ) (t : ℝ) (j : ZMod m) (u : I) :
    shift m k (t, arm m (j, u)) = (t + k, arm m (j - k, u)) := by
  apply (pullbackChart m).injective
  change intoPullback m _ = _
  rw [shift_lift]
  apply Subtype.ext; refine Prod.ext (by rfl) ?_
  change projection m (t, arm m (j, u)) = projection m (t + k, arm m (j - k, u))
  rw [proj_arm, proj_arm, phase_shift]

private lemma fiber {x y : ℝ × Star m} :
    projection m x = projection m y ↔ ∃! k : ℤ, shift m k x = y := by
  constructor
  · intro h
    have hq : (y.1 : UnitAddCircle) = (x.1 : UnitAddCircle) :=
      (coreAngle m y).symm.trans ((congrArg (retract (power m)) h.symm).trans (coreAngle m x))
    have hd : ((y.1 - x.1 : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, hq, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hd
    have ht : x.1 + k = y.1 := by
      change k • (1 : ℝ) = _ at hk
      simpa [zsmul_eq_mul, add_comm] using eq_sub_iff_add_eq.mp hk
    refine ⟨k, ?_, fun l hl ↦ ?_⟩
    · apply (pullbackChart m).injective
      change intoPullback m _ = _
      rw [shift_lift]; exact Subtype.ext (Prod.ext ht h)
    · have htime := (shift_time m l x).symm.trans (congrArg Prod.fst hl)
      rw [← ht] at htime; exact_mod_cast add_left_cancel htime
  · rintro ⟨k, rfl, _⟩; exact (shift_proj m k x).symm

private def translations : Multiplicative ℤ →* _root_.deck (projection m) where
  toFun k := ⟨shift m k.toAdd, funext (shift_proj m k.toAdd)⟩
  map_one' := Subtype.ext (Homeomorph.ext fun x ↦ by
    apply (pullbackChart m).injective
    change intoPullback m (shift m 0 x) = intoPullback m x
    rw [shift_lift]; apply Subtype.ext; exact Prod.ext (by simp [shifted]) rfl)
  map_mul' k l := Subtype.ext (Homeomorph.ext fun x ↦ by
    apply (pullbackChart m).injective
    change intoPullback m (shift m (k.toAdd + l.toAdd) x) =
      intoPullback m (shift m k.toAdd (shift m l.toAdd x))
    rw [shift_lift, shift_lift, shift_lift]; apply Subtype.ext; refine Prod.ext ?_ rfl
    change x.1 + ((k.toAdd + l.toAdd : ℤ) : ℝ) = x.1 + l.toAdd + k.toAdd
    rw [Int.cast_add]; abel)

/-- **Integer deck group of the power-cylinder cover.**
For $m>0$, the deck transformation group of $P_m:\mathbb R\times C_m\to M_m$ is isomorphic to
$\mathbb Z$. The element indexed by $k$ translates the real coordinate by $k$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, p. 65, for the universal cover of the cylinder piece and
its infinite cyclic fundamental group when $m\ge2$. The normalized deck isomorphism is derived
here for $m>0$. -/
public def deckEquiv : Multiplicative ℤ ≃* _root_.deck (projection m) := by
  have : ContractibleSpace (ℝ × Star m) := (universalCover m).2.2
  let base : ℝ × Star m := (0, tip m)
  apply MulEquiv.ofBijective (translations m)
  constructor
  · intro k l h
    have e := congrArg (fun g : _root_.deck (projection m) ↦ (g • base).1) h
    change (shift m k.toAdd base).1 = (shift m l.toAdd base).1 at e
    rw [shift_time, shift_time] at e
    exact_mod_cast add_left_cancel e
  · intro g
    obtain ⟨k, hk, _⟩ := (fiber m (x := base) (y := g • base)).mp
      (_root_.deck.proj_smul g base).symm
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply (universalCover m).1.deck_eq_of_smul_eq (e := base)
    exact hk

/-- **Deck translations rotate the spokes by the opposite residue.**
For the power-cylinder cover of positive degree $m$, the deck transformation indexed by
$k\in\mathbb Z$ takes $(t,[j,u])$ to $(t+k,[j-k,u])$. In particular it preserves height
and the subtraction in the second coordinate is modulo $m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, pp. 65–66, for the lifted spokes. The signed action for
this choice of real coordinate and residue labels is derived here. -/
public theorem deckEquiv_spoke (k : ℤ) (t : ℝ) (j : ZMod m) (u : I) :
    deckEquiv m (Multiplicative.ofAdd k) •
        (t, TopCat.coneCylinder (Spokes m) (j, TopCat.I.homeomorph.symm u)) =
      (t + k, TopCat.coneCylinder (Spokes m) (j - k, TopCat.I.homeomorph.symm u)) :=
  shift_arm m k t j u

private abbrev outerMap : ℝ × ZMod m → ℝ × Star m := fun a ↦ (a.1, arm m (a.2, 0))

private lemma outer_iff (z : ℝ × Star m) :
    projection m z ∈ range (source (power m)) ↔ z ∈ range (outerMap m) := by
  constructor
  · obtain ⟨t, s⟩ := z
    obtain ⟨j, u, rfl⟩ := arm_onto m s
    rintro ⟨a, h⟩
    change source (power m) a = projection m (t, arm m (j, u)) at h
    rw [proj_arm] at h
    have hu : (0 : I) = u := congrArg (fun b ↦ (diskCoordinate m b).1) h
    subst u; exact ⟨(t, j), rfl⟩
  · rintro ⟨⟨b, i⟩, rfl⟩; exact ⟨phase m b i, (proj_arm m b i 0).symm⟩

/-- **The outer circle lifts to one real line per residue class.**
For $m>0$, the full inverse image of the source circle of $M_m$ under the power-cylinder
cover $P_m$ is homeomorphic to $\mathbb R\times\mathbb Z/m$, with discrete second factor.
The line labelled $j$ lies over the outer end of the spoke $j$ of the star.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, p. 65, for the $m$ boundary lines when $m\ge2$.
The residue labels and extension to $m=1$ are derived here. -/
public def boundaryLines : (ℝ × ZMod m) ≃ₜ (projection m ⁻¹' range (source (power m))) := by
  have he : IsEmbedding (fun j : ZMod m ↦ arm m (j, 0)) := by
    rw [funext (arm_zero m)]; exact TopCat.coneBase_isEmbedding (Spokes m)
  have emb : IsEmbedding (outerMap m) := IsEmbedding.id.prodMap he
  have hr : range (outerMap m) = projection m ⁻¹' range (source (power m)) :=
    Set.ext fun z ↦ (outer_iff m z).symm
  exact emb.toHomeomorph.trans (Homeomorph.setCongr hr)

/-- **Parametrization of the individual lifted boundary lines.**
In the degree-$m$ power cylinder, $m>0$, the point $(t,j)$ of the lifted outer circle is
$(t,[j,0])$ in the universal cover. Its projection belongs to the source circle at angle
$[t/m]+[j/m]$ in $\mathbb R/\mathbb Z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=74),
online edition, §1.3, Example 1.35, pp. 65–66, for the boundary lines at $m\ge2$.
Their parametrizations in turns for every positive $m$ are derived here. -/
public theorem boundaryLines_coordinates (t : ℝ) (j : ZMod m) :
    (boundaryLines m (t, j)).val = (t, TopCat.coneBase (Spokes m) j) ∧
      projection m (boundaryLines m (t, j)).val =
        source (power m) ((↑(t / (m : ℝ)) : UnitAddCircle) + j.toAddCircle) :=
  ⟨Prod.ext rfl (arm_zero m j), proj_arm m t j 0⟩

end MappingCylinder.CirclePower

end
