/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BrauerLocalInvariant
import Mathlib.FieldTheory.Galois.Profinite

/-!
# The primitive two-cocycle of a Frobenius layer

Every Frobenius layer and every base-field unit give a continuous two-cocycle with the
prescribed inhomogeneous values `primitiveValue`.
-/

noncomputable section

open AlgebraicGeometry.BrauerCoefficients AlgebraicGeometry.BrauerLocalInvariant
open CategoryTheory ContRepresentation TopRep

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

private lemma carry_assoc {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A]
    (u : A) (a b c : ZMod n) :
    (if n ≤ b.val + c.val then u else 0) + (if n ≤ a.val + (b + c).val then u else 0) =
      (if n ≤ (a + b).val + c.val then u else 0) + (if n ≤ a.val + b.val then u else 0) := by
  have val (x y : ZMod n) :
      x.val + y.val = (x + y).val + (if n ≤ x.val + y.val then n else 0) := by
    split
    · exact ZMod.val_add_val_of_le ‹_›
    · rw [ZMod.val_add_of_lt (not_le.mp ‹_›), add_zero]
  have hab := val a b
  have hbc := val b c
  have := ZMod.val_lt a
  have := ZMod.val_lt c
  split_ifs at * <;> first | rfl | exact add_comm _ _ | omega

private def ofFixedValues {G k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Ring k] [TopologicalSpace k]
    (X : TopRep k G) (f : G → G → X.V) (hf : Continuous (Function.uncurry f))
    (hfix : ∀ g a b, X.ρ g (f a b) = f a b)
    (hadd : ∀ a b c, f b c + f a (b * c) = f (a * b) c + f a b) :
    {z : ContinuousCohomology.cocycles X 2 //
      ∀ g h, ((homogeneousCochains X).iCycles 2 z).val 1 g (g * h) = f g h} := by
  let σ : C(G, C(G, C(G, X.V))) := ContinuousMap.curry (ContinuousMap.curry
    ⟨fun p : (G × G) × G => f (p.1.1⁻¹ * p.1.2) (p.1.2⁻¹ * p.2),
      hf.comp ((continuous_fst.fst.inv.mul continuous_fst.snd).prodMk
        (continuous_fst.snd.inv.mul continuous_snd))⟩)
  have hσ : σ ∈ ((resolution' X).X 2).ρ.invariants := by
    rw [mem_invariants]
    intro g
    ext x y z
    rw [coind₁_apply_apply, coind₁_apply_apply, coind₁_apply_apply]
    change X.ρ g (f ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)) ((g⁻¹ * y)⁻¹ * (g⁻¹ * z))) =
      f (x⁻¹ * y) (y⁻¹ * z)
    simp only [hfix, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  let C := homogeneousCochains X
  let s : C.X 2 := ⟨σ, hσ⟩
  have hs : (C.d 2 3).hom s = 0 := by
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    ext w x y z
    change f (x⁻¹ * y) (y⁻¹ * z) - (f (w⁻¹ * y) (y⁻¹ * z) -
      (f (w⁻¹ * x) (x⁻¹ * z) - f (w⁻¹ * x) (x⁻¹ * y))) = 0
    have h := hadd (w⁻¹ * x) (x⁻¹ * y) (y⁻¹ * z)
    simp only [mul_assoc, mul_inv_cancel_left] at h
    rw [sub_eq_zero, eq_sub_iff_add_eq, ← add_sub_assoc, sub_eq_iff_eq_add]
    exact h
  let t : TopModuleCat.ker (C.d 2 3) := ⟨s, hs⟩
  let i := TopModuleCat.kerι (C.d 2 3)
  have hnext : (ComplexShape.up ℕ).next 2 = 3 := by simp
  let lift := C.liftCycles i 3 hnext (TopModuleCat.kerι_comp _)
  refine ⟨lift t, fun g h => ?_⟩
  have ht : C.iCycles 2 (lift t) = s :=
    ConcreteCategory.congr_hom (C.liftCycles_i i 3 hnext (TopModuleCat.kerι_comp _)) t
  rw [ht]
  change f (1⁻¹ * g) (g⁻¹ * (g * h)) = f g h
  simp

/-- Construct the primitive cocycle of a Frobenius layer: an actual continuous two-cocycle whose
inhomogeneous values are the carry values `primitiveValue`, so that the normalization in
`NormalizedLocalInvariant` applies to an actual class of every layer. -/
public def source_primitive_cocycle (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension K E] (F : FrobeniusLayer K E) (π : Kˣ) :
    {c : TwoCocycles K // ∀ g h, inhomogeneousValue K c g h = primitiveValue K E F π g h} := by
  refine ofFixedValues (unitsRep K) (primitiveValue K E F π) ?_ ?_ ?_
  · have hsep : Continuous fun g : Field.absoluteGaloisGroup K => g.separableClosure := by
      have heq : (fun g : Gal(AlgebraicClosure K/K) => g.separableClosure) =
          (fun g : Gal(AlgebraicClosure K/K) =>
            AlgEquiv.restrictNormalHom (SeparableClosure K) g) :=
        funext fun g =>
          AlgEquiv.ext fun x => Subtype.ext (AlgEquiv.restrictNormalHom_apply _ g x).symm
      exact heq.symm ▸ InfiniteGalois.restrictNormalHom_continuous
        (separableClosure K (AlgebraicClosure K))
    have hr := (InfiniteGalois.restrictNormalHom_continuous E).comp hsep
    have he : IsLocallyConstant (frobeniusExponent K E F) :=
      ((IsLocallyConstant.iff_continuous _).mpr hr).comp fun σ => (F.exponents σ).toAdd.val
    exact ((he.comp_continuous continuous_fst).prodMk (he.comp_continuous continuous_snd)).comp
      (fun p => if Module.finrank K E ≤ p.1 + p.2 then
        Additive.ofMul (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom π) else 0)
      |>.continuous
  · intro g a b
    rw [unitsRep_action, primitiveValue]
    split
    · apply Additive.toMul.injective
      apply Units.ext
      exact g.separableClosure.commutes (π : K)
    · exact map_zero _
  · intro a b c
    have : NeZero (Module.finrank K E) := ⟨Module.finrank_pos.ne'⟩
    have mul (x y : Field.absoluteGaloisGroup K) :
        (x * y).separableClosure = x.separableClosure * y.separableClosure := by
      ext z
      rfl
    simp only [primitiveValue, frobeniusExponent, mul, map_mul, toAdd_mul]
    exact carry_assoc _ _ _ _

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
