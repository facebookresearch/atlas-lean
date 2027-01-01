/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerEvaluation
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Etale.Field

/-!
# Finite Galois descent of homogeneous two-cocycles

Precompose each argument with the extension of separable automorphisms.
Compactness is used on the automorphism group of the separable closure.
-/

noncomputable section

open CategoryTheory
open scoped Topology

namespace AlgebraicGeometry.BrauerEvaluation

open BrauerCoefficients

variable (K : Type) [Field K]

private def restrictEquiv : Gal(AlgebraicClosure K/K) ≃* Gal(SeparableClosure K/K) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom (SeparableClosure K))
    ⟨by
      intro a b h
      have eq : a.toRingHom = b.toRingHom := by
        apply IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure K)
        ext x
        exact (a.restrictNormal_commutes (SeparableClosure K) x).symm.trans
          ((congrArg (fun g : Gal(SeparableClosure K/K) =>
            algebraMap (SeparableClosure K) (AlgebraicClosure K) (g x)) h).trans
              (b.restrictNormal_commutes (SeparableClosure K) x))
      exact AlgEquiv.ext fun x =>
        congrArg (fun f : AlgebraicClosure K →+* AlgebraicClosure K => f x) eq,
      AlgEquiv.restrictNormalHom_surjective _⟩

private lemma continuous_extend : Continuous (restrictEquiv K).symm := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨L, hL, h⟩ := hs
  let b := Module.finBasis K L
  let p := ringExpChar (SeparableClosure K)
  choose n y hy using fun i => IsPurelyInseparable.pow_mem (SeparableClosure K) p
    (L.val (b i))
  let E := IntermediateField.adjoin K (Set.range y)
  have fin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  apply (krullTopology_mem_nhds_one_iff _ _ _).mpr
  refine ⟨E, fin, ?_⟩
  intro g hg
  apply h
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  let a := (restrictEquiv K).symm g
  have eq : a.toAlgHom.comp L.val = L.val := by
    apply AlgHom.toLinearMap_injective
    apply b.ext
    intro i
    change a (L.val (b i)) = L.val (b i)
    have hp : ExpChar (AlgebraicClosure K) p :=
      expChar_of_injective_algebraMap (algebraMap (SeparableClosure K)
        (AlgebraicClosure K)).injective p
    apply iterateFrobenius_inj (AlgebraicClosure K) p (n i)
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hy i,
      ← a.restrictNormal_commutes]
    have ha : a.restrictNormal (SeparableClosure K) = g :=
      (restrictEquiv K).apply_symm_apply g
    rw [ha, (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (y i)
      (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))]
  intro x hx
  exact DFunLike.congr_fun eq ⟨x, hx⟩

/-- A finite Galois subextension gives an étale map of spectra by
`Algebra.FormallyEtale.of_isSeparable` and `HasRingHomProperty.Spec_iff`. -/
private lemma etale_chart (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K E))) := by
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.etale_algebraMap.mpr
  have := Algebra.FormallyEtale.of_isSeparable K E
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

local notation "H" => Gal(SeparableClosure K/K)

private lemma finiteTests (f : C(H × H, SepUnits K)) :
    ∃ s : Finset (SeparableClosure K), ∀ a b : H × H,
      (∀ x ∈ s, a.1 x = b.1 x ∧ a.2 x = b.2 x) → f a = f b := by
  let U (x : SeparableClosure K) : Set ((H × H) × H × H) :=
    {p | p.1.1 x ≠ p.2.1 x ∨ p.1.2 x ≠ p.2.2 x}
  have ho (x) : IsOpen (U x) := by
    let : TopologicalSpace (SeparableClosure K) := ⊥
    have : DiscreteTopology (SeparableClosure K) := ⟨rfl⟩
    have : ContinuousSMul H (SeparableClosure K) :=
      continuousSMul_iff_stabilizer_isOpen.mpr (fun _ => stabilizer_isOpen_of_isIntegral _)
    have hx : Continuous fun a : H => a x := continuous_id.smul continuous_const
    exact (isOpen_ne_fun (hx.comp (continuous_fst.fst)) (hx.comp (continuous_snd.fst))).union
      (isOpen_ne_fun (hx.comp continuous_fst.snd) (hx.comp continuous_snd.snd))
  let S : Set ((H × H) × H × H) := {p | f p.1 ≠ f p.2}
  have hc : IsCompact S := by
    apply IsClosed.isCompact
    exact (isOpen_discrete {p : SepUnits K × SepUnits K | p.1 = p.2} |>.preimage
      ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))).isClosed_compl
  have hcov : S ⊆ ⋃ x, U x := by
    rintro ⟨a, b⟩ h
    by_contra hn
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hn
    exact h (congrArg f (Prod.ext (AlgEquiv.ext fun x => (hn x).1)
      (AlgEquiv.ext fun x => (hn x).2)))
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U ho hcov
  refine ⟨s, fun a b h => ?_⟩
  by_contra hn
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (show (a, b) ∈ S from hn))
  obtain ⟨hx, hne⟩ := Set.mem_iUnion.mp hx
  exact hne.elim (fun e => e (h x hx).1) (fun e => e (h x hx).2)

private lemma finiteChart (f : C(H × H, SepUnits K)) :
    ∃ P : GaloisCechChart K, ∃ u : Gal(P.E/K) → Gal(P.E/K) → P.Eˣ, ∀ a b : H,
      P.E.val (u (a.restrictNormal P.E) (b.restrictNormal P.E)).val = (f (a, b)).toMul.val := by
  classical
  obtain ⟨s, hs⟩ := finiteTests K f
  let v := fun z : SepUnits K => z.toMul.val
  let S := (s : Set (SeparableClosure K)) ∪ v '' Set.range f
  have fin : S.Finite := s.finite_toSet.union
    ((isCompact_range f.continuous).finite_of_discrete.image v)
  let L := IntermediateField.adjoin K S
  have : FiniteDimensional K L := by
    have := fin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E := IntermediateField.normalClosure K L (SeparableClosure K)
  have : FiniteDimensional K E := inferInstanceAs
    (FiniteDimensional K (IntermediateField.normalClosure K L (SeparableClosure K)))
  have : Normal K E := inferInstanceAs
    (Normal K (IntermediateField.normalClosure K L (SeparableClosure K)))
  have : IsGalois K E := {}
  have hE : S ⊆ E := fun x hx => L.le_normalClosure (IntermediateField.subset_adjoin K S hx)
  choose r hr using (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E)
    (SeparableClosure K))
  have hres (a : H) (x) (hx : x ∈ s) : r (a.restrictNormal E) x = a x := by
    let y : E := ⟨x, hE (.inl hx)⟩
    exact ((r (a.restrictNormal E)).restrictNormal_commutes E y).symm.trans
      ((congrArg (fun σ : Gal(E/K) => E.val (σ y)) (hr (a.restrictNormal E))).trans
        (a.restrictNormal_commutes E y))
  have hv (a b : H) : (f (a, b)).toMul.val ∈ E := hE (.inr ⟨_, ⟨(a, b), rfl⟩, rfl⟩)
  let u (a b : H) : Eˣ :=
    Units.mk0 ⟨_, hv a b⟩ (fun e => (f (a, b)).toMul.ne_zero (congrArg E.val e))
  refine ⟨{ E := E, etale := etale_chart K E }, fun a b => u (r a) (r b),
    fun a b => ?_⟩
  exact congrArg v (hs (r (a.restrictNormal E), r (b.restrictNormal E)) (a, b)
    (fun x hx => ⟨hres a x hx, hres b x hx⟩))

/-- Every continuous homogeneous two-cocycle over a field has a single finite Galois
étale chart and a table of units on pairs of relative automorphisms. Applying the
first automorphism to the table value recovers the original value on every triple. -/
public theorem finiteCocycleTable (c : TwoCocycles K) :
    ∃ P : GaloisCechChart K, ∃ u : Gal(P.E/K) → Gal(P.E/K) → P.Eˣ,
      ∀ g h i : Field.absoluteGaloisGroup K,
        sepAutomorphism g (P.E.val (u ((sepAutomorphism (g⁻¹ * h)).restrictNormal P.E)
          ((sepAutomorphism (g⁻¹ * i)).restrictNormal P.E)).val) =
        (((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val g h i).toMul.val := by
  let z := (TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c
  let r : C(H, Field.absoluteGaloisGroup K) := ⟨(restrictEquiv K).symm, continuous_extend K⟩
  let f : C(H × H, SepUnits K) :=
    ((r.compRightContinuousMap (SepUnits K)).comp ((z.val 1).comp r)).uncurry
  obtain ⟨P, u, hu⟩ := finiteChart K f
  refine ⟨P, u, fun g h i => ?_⟩
  have hr (a : Field.absoluteGaloisGroup K) : r (sepAutomorphism a) = a := by
    have he : sepAutomorphism a = restrictEquiv K a := by
      ext x
      exact (a.restrictNormal_commutes (SeparableClosure K) x).symm
    rw [he]
    exact (restrictEquiv K).symm_apply_apply _
  rw [hu]
  change sepAutomorphism g (z.val 1 (r (sepAutomorphism (g⁻¹ * h)))
    (r (sepAutomorphism (g⁻¹ * i)))).toMul.val = _
  rw [hr, hr]
  have hinv := z.property g
  have hz := congrArg (fun w : C(Field.absoluteGaloisGroup K,
    C(Field.absoluteGaloisGroup K, C(Field.absoluteGaloisGroup K, SepUnits K))) =>
      w g h i) hinv
  change unitAction K g (z.val (g⁻¹ * g) (g⁻¹ * h) (g⁻¹ * i)) = z.val g h i at hz
  rw [inv_mul_cancel] at hz
  exact congrArg (fun a : SepUnits K => a.toMul.val) hz

end AlgebraicGeometry.BrauerEvaluation
