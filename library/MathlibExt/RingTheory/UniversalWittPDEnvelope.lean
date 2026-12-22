/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The divided-power envelope of the Witt reduction

We evaluate finite expressions in every compatible PD algebra under the Witt ring. Two
expressions represent the same element if all their evaluations agree. The resulting subring
of the product is small, being an image of the type of finite expressions. Its ideal consists
of the elements lying in the distinguished ideal in every coordinate. Divided powers are taken
coordinatewise on that ideal, and are zero elsewhere. Every evaluation is then a PD morphism;
naturality of expressions forces it to be the only such morphism to its target.

For a semiperfect base the Witt reduction is surjective. Initiality applied to rings with zero
PD ideal identifies the residue of any such envelope with the original base ring.

Sources: P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Proposition 4.1.3.
-/

set_option autoImplicit false

noncomputable section

namespace WantedExt.RingTheory.SemiperfectCrystallinePeriodRings

open MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
open CategoryTheory.Limits

private inductive Expr (W : Type) where
  | scalar (w : W)
  | add (a b : Expr W)
  | neg (a : Expr W)
  | mul (a b : Expr W)
  | divided (n : ℕ) (a : Expr W)

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

private abbrev Family (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] :=
  (B : PDAlgebra p R) → B.ring

private def powerFamily (n : ℕ) (x : Family p R) : Family p R := by
  classical
  exact if ∀ B, x B ∈ B.ideal then fun B ↦ B.dividedPowers.dpow n (x B) else 0

private def eval : Expr (WittRing p R) → Family p R
  | .scalar w => fun B ↦ B.scalars w
  | .add a b => eval a + eval b
  | .neg a => -eval a
  | .mul a b => eval a * eval b
  | .divided n a => powerFamily n (eval a)

private theorem natural (t : Expr (WittRing p R)) {B C : PDAlgebra p R} (f : PDHom B C) :
    f.hom (eval t B) = eval t C := by
  induction t with
  | scalar w => exact RingHom.congr_fun f.scalars w
  | add a b ha hb => exact (map_add f.hom _ _).trans (congrArg₂ (· + ·) ha hb)
  | neg a ha => exact (map_neg f.hom _).trans (congrArg Neg.neg ha)
  | mul a b ha hb => exact (map_mul f.hom _ _).trans (congrArg₂ (· * ·) ha hb)
  | divided n a ha =>
    change f.hom (powerFamily n (eval a) B) = powerFamily n (eval a) C
    delta powerFamily
    by_cases h : ∀ D, eval a D ∈ D.ideal
    · simpa only [ite_eq_left h, ha] using f.dividedPowers.map_dpow (n := n) (h B)
    · simpa only [ite_eq_right h, Pi.zero_apply] using map_zero f.hom

private def expressionRing (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] :
    Subring (Family p R) where
  carrier := Set.range eval
  zero_mem' := ⟨.scalar 0, funext fun B ↦ map_zero B.scalars⟩
  one_mem' := ⟨.scalar 1, funext fun B ↦ map_one B.scalars⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨.add a b, rfl⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨.mul a b, rfl⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨.neg a, rfl⟩

private instance : Small.{0} (expressionRing p R) :=
  small_of_surjective (f := fun t : Expr (WittRing p R) ↦
    (⟨eval t, t, rfl⟩ : expressionRing p R)) (by rintro ⟨_, t, rfl⟩; exact ⟨t, rfl⟩)

private abbrev Hull (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] :=
  Shrink.{0} (expressionRing p R)

private def coord (B : PDAlgebra p R) : Hull p R →+* B.ring :=
  (Pi.evalRingHom (fun D : PDAlgebra p R ↦ D.ring) B).comp
    ((expressionRing p R).subtype.comp (Shrink.ringEquiv (expressionRing p R)).toRingHom)

private theorem coord_ext {x y : Hull p R} (h : ∀ B, coord B x = coord B y) : x = y :=
  (Shrink.ringEquiv (expressionRing p R)).injective (Subtype.ext (funext h))

private def represent (t : Expr (WittRing p R)) : Hull p R :=
  (Shrink.ringEquiv (expressionRing p R)).symm ⟨eval t, t, rfl⟩

private theorem coord_represent (t : Expr (WittRing p R)) (B : PDAlgebra p R) :
    coord B (represent t) = eval t B :=
  congrArg (fun v : expressionRing p R ↦ v.val B)
    ((Shrink.ringEquiv (expressionRing p R)).apply_symm_apply _)

private theorem represented (x : Hull p R) : ∃ t, represent t = x := by
  let e := Shrink.ringEquiv (expressionRing p R)
  obtain ⟨t, ht⟩ := (e x).property
  exact ⟨t, coord_ext fun B ↦ (coord_represent t B).trans (congrFun ht B)⟩

private def coefficients : WittRing p R →+* Hull p R where
  toFun w := represent (.scalar w)
  map_zero' := coord_ext fun B ↦ (coord_represent _ B).trans
    ((map_zero B.scalars).trans (map_zero (coord B)).symm)
  map_one' := coord_ext fun B ↦ (coord_represent _ B).trans
    ((map_one B.scalars).trans (map_one (coord B)).symm)
  map_add' x y := by
    apply coord_ext; intro B
    simp only [map_add, coord_represent, eval]
  map_mul' x y := by
    apply coord_ext; intro B
    simp only [map_mul, coord_represent, eval]

private theorem coord_coeff (B : PDAlgebra p R) (w : WittRing p R) :
    coord B (coefficients w) = B.scalars w := coord_represent (.scalar w) B

private def hullIdeal : Ideal (Hull p R) where
  carrier := {x | ∀ B, coord B x ∈ B.ideal}
  zero_mem' B := by rw [map_zero]; exact B.ideal.zero_mem
  add_mem' hx hy B := by rw [map_add]; exact B.ideal.add_mem (hx B) (hy B)
  smul_mem' a x hx B := by rw [smul_eq_mul, map_mul]; exact B.ideal.mul_mem_left _ (hx B)

private def hullPower (n : ℕ) (x : Hull p R) : Hull p R :=
  represent (.divided n (represented x).choose)

private theorem coord_power (n : ℕ) {x : Hull p R} (hx : x ∈ hullIdeal) (B : PDAlgebra p R) :
    coord B (hullPower n x) = B.dividedPowers.dpow n (coord B x) := by
  have he (D : PDAlgebra p R) : eval (represented x).choose D = coord D x := by
    rw [← coord_represent, (represented x).choose_spec]
  have hm D := (he D).symm ▸ hx D
  change coord B (represent (.divided n (represented x).choose)) = _
  rw [coord_represent]
  change powerFamily n (eval (represented x).choose) B = _
  delta powerFamily
  simp only [ite_eq_left hm, he]

private theorem power_null (n : ℕ) {x : Hull p R} (hx : x ∉ hullIdeal) : hullPower n x = 0 := by
  have hm : ¬ ∀ D, eval (represented x).choose D ∈ D.ideal := by
    intro h; apply hx; intro D
    rw [← (represented x).choose_spec, coord_represent]
    exact h D
  apply coord_ext; intro B
  change coord B (represent (.divided n (represented x).choose)) = _
  rw [coord_represent, map_zero]
  change powerFamily n (eval (represented x).choose) B = 0
  delta powerFamily
  simp only [ite_eq_right hm, Pi.zero_apply]

private theorem power_mem {n : ℕ} (hn : n ≠ 0) {x : Hull p R} (hx : x ∈ hullIdeal) :
    hullPower n x ∈ hullIdeal := fun B ↦ by
  rw [coord_power n hx]; exact B.dividedPowers.dpow_mem hn (hx B)

private def hullDP : DividedPowers (hullIdeal (p := p) (R := R)) where
  dpow := hullPower
  dpow_null := power_null _
  dpow_zero hx := coord_ext fun B ↦ (coord_power 0 hx B).trans
    ((B.dividedPowers.dpow_zero (hx B)).trans (map_one (coord B)).symm)
  dpow_one hx := coord_ext fun B ↦ (coord_power 1 hx B).trans (B.dividedPowers.dpow_one (hx B))
  dpow_mem hn hx := power_mem hn hx
  dpow_add {n x y} hx hy := by
    apply coord_ext; intro B
    simp only [coord_power n (hullIdeal.add_mem hx hy), map_add, map_sum, map_mul,
      coord_power _ hx, coord_power _ hy, B.dividedPowers.dpow_add (hx B) (hy B)]
  dpow_mul {n a x} hx := by
    apply coord_ext; intro B
    simp only [coord_power n (hullIdeal.mul_mem_left a hx), map_mul, map_pow, coord_power _ hx,
      B.dividedPowers.dpow_mul (hx B)]
  mul_dpow hx := by
    apply coord_ext; intro B
    simp only [map_mul, coord_power _ hx, map_natCast, B.dividedPowers.mul_dpow (hx B)]
  dpow_comp hn hx := by
    apply coord_ext; intro B
    simp only [coord_power _ (power_mem hn hx), coord_power _ hx, map_mul, map_natCast,
      B.dividedPowers.dpow_comp hn (hx B)]

private def hullAlgebra : PDAlgebra p R where
  ring := CommRingCat.of (Hull p R)
  scalars := coefficients
  ideal := hullIdeal
  dividedPowers := hullDP
  kernel_mem := Ideal.map_le_iff_le_comap.mpr fun w hw B ↦ by
    rw [coord_coeff]; exact B.kernel_mem (Ideal.mem_map_of_mem _ hw)
  padicCompatible := by
    have hm : ∀ z ∈ Ideal.span {(p : PadicInt p)},
        coefficients (padicScalars p R z) ∈ hullIdeal := by
      intro z hz B
      rw [coord_coeff]; exact B.padicCompatible.ideal_comp (Ideal.mem_map_of_mem _ hz)
    refine ⟨Ideal.map_le_iff_le_comap.mpr hm, ?_⟩
    intro n z hz
    apply coord_ext; intro B
    change coord B (hullPower n (coefficients _)) = coord B (coefficients _)
    rw [coord_power _ (hm z hz), coord_coeff, coord_coeff]
    exact B.padicCompatible.dpow_comp z hz

private def projection (B : PDAlgebra p R) : PDHom hullAlgebra B where
  hom := coord B
  scalars := RingHom.ext (coord_coeff B)
  dividedPowers := ⟨Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ hx B,
    fun _ hx ↦ (coord_power _ hx B).symm⟩

private theorem projection_unique (B : PDAlgebra p R) (f : PDHom hullAlgebra B) :
    f = projection B := by
  apply PDHom.ext; apply RingHom.ext; intro x
  obtain ⟨t, rfl⟩ := represented x
  have h : eval t hullAlgebra = represent t := by
    apply coord_ext; intro D
    exact (natural t (projection D)).trans (coord_represent t D).symm
  exact (congrArg f.hom h.symm).trans ((natural t f).trans (coord_represent t B).symm)

private def envelope : UniversalEnvelope p R :=
  ⟨hullAlgebra, IsInitial.ofUniqueHom projection projection_unique⟩

-- A map killing the whole PD ideal commutes with divided powers into the zero ideal:
-- degree zero gives one, while every positive divided power still belongs to the ideal.
private theorem intoZeroIdeal {S T : Type} [CommRing S] [CommRing T] {I : Ideal S}
    (d : DividedPowers I) (f : S →+* T) (hf : I ≤ RingHom.ker f) :
    DividedPowers.IsDPMorphism d (dividedPowersBot T) f := by
  have hm {x : S} (hx : x ∈ I) : f x ∈ (⊥ : Ideal T) := Ideal.mem_bot.mpr (hf hx)
  apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
  refine ⟨Ideal.map_le_iff_le_comap.mpr (fun _ hx ↦ hm hx), ?_⟩
  intro n hn x hx
  exact (Ideal.mem_bot.mp ((dividedPowersBot T).dpow_mem hn (hm hx))).trans
    (show f (d.dpow n x) = 0 from hf (d.dpow_mem hn hx)).symm

private def zeroTarget {S : Type} [CommRing S] (s : R →+* S) : PDAlgebra p R where
  ring := CommRingCat.of S
  scalars := s.comp (reduction p R)
  ideal := ⊥
  dividedPowers := dividedPowersBot S
  kernel_mem := Ideal.map_le_iff_le_comap.mpr fun w hw ↦ Ideal.mem_bot.mpr
    (show s (reduction p R w) = 0 by rw [show reduction p R w = 0 from hw, map_zero])
  padicCompatible := by
    apply intoZeroIdeal
    apply Ideal.span_le.mpr
    rintro z (rfl : z = (p : PadicInt p))
    change s (reduction p R (padicScalars p R (p : PadicInt p))) = 0
    rw [map_natCast, map_natCast, CharP.cast_eq_zero R p, map_zero]

private theorem reduction_onto (hR : IsSemiperfect p R) : Function.Surjective (reduction p R) :=
  (Perfection.coeff_surjective hR 0).comp (WittVector.coeff_surjective (p := p) 0)

/-- Identify its residue with the original semiperfect R on every Witt coefficient. -/
public noncomputable def universalWittPDResidue
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) (A : UniversalEnvelope p R) : ResidueIdentification A := by
  let q := Ideal.Quotient.mk A.algebra.ideal
  let ι := q.comp A.algebra.scalars
  have hι : RingHom.ker (reduction p R) ≤ RingHom.ker ι := fun w hw ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (A.algebra.kernel_mem (Ideal.mem_map_of_mem _ hw))
  let e := (reduction p R).quotientKerEquivOfSurjective (reduction_onto hR)
  let back := (Ideal.Quotient.lift _ ι hι).comp e.symm.toRingHom
  have back_w (w : WittRing p R) : back (reduction p R w) = ι w := by
    change Ideal.Quotient.lift _ ι hι (e.symm (reduction p R w)) = ι w
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]; rfl
  let f : PDHom A.algebra (zeroTarget (RingHom.id R)) := A.to _
  have kills : A.algebra.ideal ≤ RingHom.ker f.hom := fun a ha ↦
    Ideal.mem_bot.mp (f.dividedPowers.ideal_comp (Ideal.mem_map_of_mem _ ha))
  let front := Ideal.Quotient.lift _ f.hom kills
  have front_w (w : WittRing p R) : front (ι w) = reduction p R w := RingHom.congr_fun f.scalars w
  -- Two maps to the quotient with zero PD ideal: the quotient map itself, and the round trip.
  let g : PDHom A.algebra (zeroTarget (p := p) back) :=
    ⟨q, RingHom.ext fun w ↦ (back_w w).symm,
      intoZeroIdeal _ q (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)⟩
  let k : PDHom A.algebra (zeroTarget (p := p) back) :=
    ⟨back.comp f.hom, RingHom.ext fun w ↦ congrArg back (RingHom.congr_fun f.scalars w),
      intoZeroIdeal _ _ (fun a ha ↦
        (congrArg back (show f.hom a = (0 : R) from kills ha)).trans (map_zero back))⟩
  have hk : k = g := A.initial.hom_ext k g
  refine ⟨RingEquiv.ofRingHom front back ?_ ?_, front_w⟩
  · apply RingHom.ext; intro r
    obtain ⟨w, rfl⟩ := reduction_onto hR r
    exact (congrArg front (back_w w)).trans (front_w w)
  · apply RingHom.ext; intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun m : PDHom A.algebra (zeroTarget (p := p) back) ↦ m.hom a) hk

-- Keep the original argument name for named applications. Semiperfectness is needed for
-- `universalWittPDResidue`, not for the initial PD algebra itself.
set_option linter.unusedVariables false in
/-- Construct the universal PD hull of the full original Witt kernel. -/
@[nolint unusedArguments]
public noncomputable def universalWittPDEnvelope
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) : UniversalEnvelope p R :=
  envelope

end WantedExt.RingTheory.SemiperfectCrystallinePeriodRings
