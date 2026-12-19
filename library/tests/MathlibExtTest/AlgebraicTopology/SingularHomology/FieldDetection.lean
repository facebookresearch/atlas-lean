/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.FieldDetection
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.Topology.Category.TopCat.MappingCone
import Mathlib.Tactic

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open AlgebraicTopology.HomologyFieldDetection

noncomputable section

local macro "Ab₀" : term => `(AddCommGrpCat.{0})
local macro "H " n:term:arg : term => `(singularHomologyFunctor.{0} Ab₀ $n)

-- No tests beyond the primes 2 and 3 are needed for this noncyclic coefficient of order 72.
example {X Y : TopCat.{0}} (f : X ⟶ Y)
    (h₂ : ∀ n, IsIso (((H n).obj (AddCommGrpCat.of (ZMod 2))).map f))
    (h₃ : ∀ n, IsIso (((H n).obj (AddCommGrpCat.of (ZMod 3))).map f)) (n : ℕ) :
    IsIso (((H n).obj (AddCommGrpCat.of (ZMod 4 × ZMod 9 × ZMod 2))).map f) := by
  apply finiteCoefficients
  intro p hp hd
  have h : p ∣ 2 * (2 * (2 * (3 * 3))) := by simpa [Nat.card_prod] using hd
  rcases hp.dvd_mul.mp h with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]
  rcases hp.dvd_mul.mp h with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]
  rcases hp.dvd_mul.mp h with h | h
  · rwa [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]
  rcases hp.dvd_mul.mp h with h | h <;> rwa [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h]

private abbrev pt := TopCat.of PUnit.{1}
private abbrev Cpt := (singularChainComplexFunctor.{0} Ab₀).flip.obj pt
private def times (p : ℕ) : Cpt ⟶ Cpt := Functor.whiskerRight (p • 𝟙 (𝟭 Ab₀)) Cpt

private lemma notZero (G : Ab₀) [Nontrivial G] : ¬IsZero G := by
  intro hz; have he := hz.eq_of_src (𝟙 G) 0
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  exact hx (ConcreteCategory.congr_hom he x)

private lemma scalar_unit (p : ℕ) (K : Type) [Field K] (hp : (p : K) ≠ 0) :
    QuasiIso ((times p).app (AddCommGrpCat.of K)) := by
  let R := AddCommGrpCat.of K
  let k : R ⟶ R := p • 𝟙 R
  have : Mono k := (AddCommGrpCat.mono_iff_injective _).mpr (by
    intro x y h
    change p • (x : K) = p • (y : K) at h
    simpa only [nsmul_eq_mul, mul_right_inj' hp] using h)
  have : Epi k := (AddCommGrpCat.epi_iff_surjective _).mpr (by
    intro y; refine ⟨(p : K)⁻¹ * y, ?_⟩
    change p • ((p : K)⁻¹ * y) = y
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul])
  have := isIso_of_mono_of_epi k
  exact inferInstanceAs (QuasiIso (Cpt.map k))

private lemma scalar_bad (p : ℕ) [Fact p.Prime] :
    ¬QuasiIso ((times p).app (AddCommGrpCat.of (ZMod p))) := by
  let R := AddCommGrpCat.of (ZMod p)
  have he : (p • 𝟙 R : R ⟶ R) = 0 := by
    apply ConcreteCategory.hom_ext; intro x; change p • (x : ZMod p) = 0
    exact ZModModule.char_nsmul_eq_zero p x
  let F := singularChainComplexFunctor.{0} Ab₀ ⋙ (evaluation _ _).obj pt
  have z : (times p).app R = 0 := by change F.map (p • 𝟙 R) = 0; rw [he, F.map_zero]
  intro h
  have hi := (quasiIsoAt_iff_isIso_homologyMap _ 0).mp ((quasiIso_iff _).mp h 0)
  rw [z, homologyMap_zero] at hi
  have hz : IsZero ((F.obj R).homology 0) := (IsZero.iff_id_eq_zero _).mpr (by
    rw [← cancel_mono (0 : (F.obj R).homology 0 ⟶ (F.obj R).homology 0)]; simp)
  exact notZero R (hz.of_iso (singularHomologyZeroIso_of_contractible Ab₀ R PUnit).symm)

-- Sharpness for natural chain comparisons: multiplication by p on the chains of a point passes
-- over ℚ and over every other prime field; failure over the missing prime rules out ℤ. This is
-- a natural chain map, not a continuous self-map of a point inducing multiplication by p.
example (p : ℕ) [Fact p.Prime] : QuasiIso ((times p).app (AddCommGrpCat.of ℚ)) ∧
    (∀ q : ℕ, q.Prime → q ≠ p → QuasiIso ((times p).app (AddCommGrpCat.of (ZMod q)))) ∧
    ¬QuasiIso ((times p).app (AddCommGrpCat.of (ZMod p))) ∧
    ¬QuasiIso ((times p).app (AddCommGrpCat.of ℤ)) := by
  have hp : p.Prime := Fact.out
  refine ⟨scalar_unit p ℚ (by exact_mod_cast hp.ne_zero), ?_, scalar_bad p, ?_⟩
  · intro q hq hqp; have : Fact q.Prime := ⟨hq⟩
    exact scalar_unit p (ZMod q) fun h ↦
      hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff p q).mp h))
  · intro he; exact scalar_bad p (((quasiIso_iff_fields (times p)).mp he).2 p hp)

-- For an empty space the nonnegative reduced groups vanish, although its augmentation on
-- ordinary H₀ is not an isomorphism. No implicit basepoint is allowed in the reduced test.
example :
    let X := TopCat.of PEmpty.{1}
    (∀ n, IsZero (reducedSingularHomology Ab₀ (AddCommGrpCat.of ℤ) n X)) ∧
      ¬IsIso (((H 0).obj (AddCommGrpCat.of ℚ)).map (TopCat.isTerminalPUnit.from X)) := by
  intro X
  have hr (M : Ab₀) (n : ℕ) : IsZero (reducedSingularHomology Ab₀ M n X) :=
    (IsZero.of_mono (kernel.ι ((singularHomologyAugmentation Ab₀ M n).app X))
      ((homologyFunctor Ab₀ (.down ℕ) n).map_isZero
        (isZero_singularChainFunctor_of_isEmpty Ab₀ M X))).of_iso
      (reducedSingularHomologyObjIso Ab₀ M n X)
  refine ⟨(reduced_iff_fields X).mpr ⟨hr _, fun _ _ ↦ hr _⟩, ?_⟩
  let R := AddCommGrpCat.of ℚ
  let f := ((H 0).obj R).map (TopCat.isTerminalPUnit.from X)
  intro h
  have hz := (homologyFunctor Ab₀ (.down ℕ) 0).map_isZero
    (isZero_singularChainFunctor_of_isEmpty Ab₀ R X)
  exact notZero R (hz.of_iso
    ((asIso f) ≪≫ singularHomologyZeroIso_of_contractible Ab₀ R PUnit).symm)

-- For the base circle in its cone the mod-three H₁ map has nonzero source and zero target.
-- The relative obstruction is one degree higher: H₂ of the pair is F₃, not zero.
example :
    let S := TopCat.sphere.{0} 1
    let P := TopPair.of (TopCat.coneBase S) (TopCat.coneBase_isEmbedding S)
    (¬∀ n, IsIso (((H n).obj (AddCommGrpCat.of ℤ)).map P.map)) ∧
      ¬∀ n, IsZero ((relativeSingularHomologyFunctor Ab₀ (AddCommGrpCat.of ℤ) n).obj P) := by
  intro S P
  have : Nonempty S := ⟨ULift.up (northPt 1)⟩
  have hC : ContractibleSpace (TopCat.cone S) := (contractible_iff_id_nullhomotopic _).mpr
    ⟨TopCat.conePoint S PUnit.unit, ⟨TopCat.coneContractingHomotopy S⟩⟩
  let R := AddCommGrpCat.of (ZMod 3)
  have hc : ContractibleSpace P.fst := hC
  constructor
  · intro he
    have hm := ((map_iff_fields P.map).mp he).2 3 Nat.prime_three 1
    let u := ((H 1).obj R).map P.map
    let e : ((H 1).obj R).obj P.snd ≅ ((H 1).obj R).obj P.fst := @asIso _ _ _ _ u hm
    have hz := isZero_singularHomology_of_contractible Ab₀ R 1 (by decide) P.fst
    exact notZero R ((hz.of_iso e).of_iso (sphereHomologyDiagonalIso R 1 (by decide)).symm)
  · intro he
    have hz := ((relative_iff_fields P).mp he).2 3 Nat.prime_three 2
    let e := relativeSingularHomologyReducedIsoOfContractibleAmbient Ab₀ R P 1
    exact notZero R (hz.of_iso (e ≪≫ reducedSphereHomologyIso R 1).symm)

end
