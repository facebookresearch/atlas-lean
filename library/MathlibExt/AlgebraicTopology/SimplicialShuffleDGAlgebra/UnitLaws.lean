/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Associativity
import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Unit

/-!
# The normalized scalar unit

The unit is the degree-zero Moore representative of the algebra unit. Its cochain differential
vanishes because the complex is zero in degree one.
-/

public noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Limits
open HomologicalComplex.NonpositiveTensor AlgebraicTopology.ModuleMooreComplex
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.CategoryTheory.DGModelContracts
open scoped TensorProduct

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] (A : SAlg k)

private def onePoint : normalizedSubmodule (A ⋙ toModules k) 0 :=
  ⟨(1 : A.obj (.op (.mk 0))), trivial⟩

private def oneTerm : (normalizedComplex A).X 0 :=
  (normalizedDegreeIso A 0).inv ((termEquiv (A ⋙ toModules k) 0).symm (onePoint A))

private lemma coeff_oneTerm : coeffAt A (p := 0) (i := 0) rfl (oneTerm A) = 1 := by
  change coefficient A 0 (oneTerm A) = 1
  unfold coefficient oneTerm
  erw [Iso.inv_hom_id_apply, termEquiv_symm_value]
  rfl

/-- The scalar unit as a morphism of integer cochain complexes. -/
def shuffleOne : 𝟙_ (Cochains k) ⟶ normalizedComplex A :=
  mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (oneTerm A)))
    (fun j hj ↦ (CochainComplex.isZero_of_isStrictlyLE (nonpos (normalizedChain A)) 0 j (by
      change 0 + 1 = j at hj
      omega)).eq_of_tgt _ _)

private lemma one_f : (shuffleOne A).f 0 =
    (singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (oneTerm A)) := mkHomFromSingle_f _ _

/-- The unit morphism sends a degree-zero scalar to its prescribed algebra image. -/
lemma coefficient_shuffleOne (x : (𝟙_ (Cochains k)).X 0) :
    coefficient A 0 ((shuffleOne A).f 0 x) = algebraMap k _ (unitScalar x) := by
  rw [one_f]
  change coeffAt A (p := 0) rfl ((unitScalar x) • oneTerm A) = _
  rw [map_smul, coeff_oneTerm, Algebra.smul_def, mul_one]

private lemma prod_oneTerm {i : ℤ} (x : (normalizedComplex A).X i) :
    prodAt A (add_zero i) x (oneTerm A) = x := by
  by_cases hi : 0 < i
  · exact (ModuleCat.subsingleton_of_isZero
      (CochainComplex.isZero_of_isStrictlyLE (nonpos (normalizedChain A)) 0 i hi)).elim _ _
  have hp : -(((-i).toNat : ℕ) : ℤ) = i := by omega
  apply coeffAt_injective A hp
  rw [coeffAt_prodAt A (add_zero i) hp (show -((0 : ℕ) : ℤ) = 0 from rfl) rfl, coeff_oneTerm,
    shuffleAt_rfl, ← map_one (algebraMap k _), rawShuffle_scalar_right, one_smul]

private lemma oneTerm_prod {i : ℤ} (x : (normalizedComplex A).X i) :
    prodAt A (zero_add i) (oneTerm A) x = x := by
  by_cases hi : 0 < i
  · exact (ModuleCat.subsingleton_of_isZero
      (CochainComplex.isZero_of_isStrictlyLE (nonpos (normalizedChain A)) 0 i hi)).elim _ _
  have hp : -(((-i).toNat : ℕ) : ℤ) = i := by omega
  apply coeffAt_injective A hp
  rw [coeffAt_prodAt A (zero_add i) (show -((0 : ℕ) : ℤ) = 0 from rfl) hp (Nat.zero_add _),
    coeff_oneTerm, shuffleAt_comm, Nat.zero_mul, pow_zero, one_smul, shuffleAt_rfl,
    ← map_one (algebraMap k _), rawShuffle_scalar_right, one_smul]

/-- Right multiplication by the cochain unit is the right unitor. -/
lemma shuffleMul_one : normalizedComplex A ◁ shuffleOne A ≫ shuffleMul A = (ρ_ _).hom := by
  let X := normalizedComplex A
  apply (cancel_epi (ρ_ X).inv).mp
  rw [Iso.inv_hom_id]
  ext i : 1
  simp only [comp_f, id_f, rightUnitor_inv_f, rightUnitor'_inv, Category.assoc]
  erw [ι_whiskerLeft_assoc, one_f, ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change prodAt A (add_zero i) x ((1 : k) • oneTerm A) = x
  rw [one_smul, prod_oneTerm]

/-- Left multiplication by the cochain unit is the left unitor. -/
lemma shuffleOne_mul : shuffleOne A ▷ normalizedComplex A ≫ shuffleMul A = (λ_ _).hom := by
  let X := normalizedComplex A
  apply (cancel_epi (λ_ X).inv).mp
  rw [Iso.inv_hom_id]
  ext i : 1
  simp only [comp_f, id_f, leftUnitor_inv_f, leftUnitor'_inv, Category.assoc]
  erw [ι_whiskerRight_assoc, one_f, ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change prodAt A (zero_add i) ((1 : k) • oneTerm A) x = x
  rw [one_smul, oneTerm_prod]

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
