/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Free
public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Length
public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels

/-!
# A cohomology bound for the given Hochschild total

Over a field, insertion on the free coefficient raises length by one and has total
degree minus one. The internal terms cancel. This reduces cycles to length zero
and gives an upper bound from properness. Smoothness then gives an upper bound
for the diagonal by descent from representables.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

open Limits DGCyclicMixedModels DGCyclicHodgeModels

variable {k : Type u} [Field k] {K : Cochains k} {i j r : ℤ}

namespace Columns

variable (P : Columns k) (S : ∀ l, P.term l ⟶ P.term (l + 1))

private def raise (r s : ℤ) (e : s + 1 = r) : P.total.X r →ₗ[k] P.total.X s :=
  DirectSum.toModule k ℕ _ fun l ↦
    (P.inc s (l + 1) (by omega)).comp ((S l).f (r + l)).hom

private lemma raise_inc {s : ℤ} (e : s + 1 = r) (l : ℕ) (h : i = r + l) (x : (P.term l).X i) :
    raise P S r s e (P.inc r l h x) =
      P.inc s (l + 1) (by omega : i = _) (((S l).f i).hom x) := by
  subst i
  change raise P S r s e (DirectSum.lof k ℕ (P.Piece r) l x) = _
  erw [raise, DirectSum.toModule_lof]
  rfl

private lemma reduce_succ (l : ℕ)
    (hs : S (l + 1) ≫ P.lower (l + 1) + P.lower l ≫ S l = 𝟙 _)
    (x : P.Piece r (l + 1)) :
    (P.total.d (r - 1) r).hom (raise P S r (r - 1) (sub_add_cancel _ _) (P.inc r (l + 1) rfl x)) +
      raise P S (r + 1) r rfl ((P.total.d r (r + 1)).hom (P.inc r (l + 1) rfl x)) =
        P.inc r (l + 1) rfl x := by
  have he := LinearMap.congr_fun (congrArg (fun f ↦ (f.f (r + ↑(l + 1))).hom) hs) x
  simp only [add_f_apply, comp_f, id_f, ModuleCat.hom_add, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at he
  have e : (↑(l + 1 + 1) : ℤ).negOnePow = -(↑(l + 1) : ℤ).negOnePow := by
    rw [Nat.cast_succ (l + 1), Int.negOnePow_succ]
  rw [raise_inc, P.d_succ _ _ (sub_add_cancel _ _) rfl, P.d_succ l _ rfl rfl,
    map_add, map_zsmul_unit, raise_inc, raise_inc, Hom.comm_apply, e]
  simp only [Units.smul_def, Units.val_neg, neg_smul]
  rw [add_add_add_comm, neg_add_cancel, zero_add]
  exact (map_add (P.inc r (l + 1) rfl) _ _).symm.trans (congrArg _ he)

variable (ε : P.term 0 ⟶ K) (σ : K ⟶ P.term 0)

private def incl (r : ℤ) : K.X r →ₗ[k] P.total.X r :=
  (P.inc r 0 (by omega : r = _)).comp (σ.f r).hom

include ε in
private lemma injective_incl (h : σ ≫ ε = 𝟙 K) (r : ℤ) :
    Function.Injective (incl P σ r) := by
  have inj (i : ℤ) (e : i = r + ↑(0 : ℕ)) : Function.Injective (P.inc r 0 e) := by
    subst i
    exact fun x y w ↦ by
      have z := congrArg (DirectSum.component k ℕ (P.Piece r) 0)
        (show DirectSum.lof k ℕ (P.Piece r) 0 x = DirectSum.lof k ℕ (P.Piece r) 0 y from w)
      simpa only [DirectSum.component.lof_self] using z
  intro x y e
  have eq := inj r (by omega) e
  have hh : σ.f r ≫ ε.f r = 𝟙 _ := by rw [← comp_f, h, id_f]
  have : Mono (σ.f r) := mono_of_mono_fac hh
  exact (ModuleCat.mono_iff_injective _).mp inferInstance eq

private lemma incl_d (h : i + 1 = j) (x : K.X i) :
    (P.total.d i j).hom (incl P σ i x) = incl P σ j ((K.d i j).hom x) := by
  unfold incl
  erw [LinearMap.comp_apply, LinearMap.comp_apply]
  erw [P.d_zero _ h h, Hom.comm_apply]
  rfl

private lemma reduce_zero (h : S 0 ≫ P.lower 0 + ε ≫ σ = 𝟙 _) (x : (P.term 0).X r) :
    (P.total.d (r - 1) r).hom
        (raise P S r (r - 1) (sub_add_cancel _ _) (P.inc r 0 (by omega : r = _) x)) +
      raise P S (r + 1) r rfl ((P.total.d r (r + 1)).hom (P.inc r 0 (by omega : r = _) x)) +
      incl P σ r ((ε.f r).hom x) = P.inc r 0 (by omega : r = _) x := by
  have he := LinearMap.congr_fun (congrArg (fun f ↦ (f.f r).hom) h) x
  simp only [add_f_apply, comp_f, id_f, ModuleCat.hom_add, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at he
  rw [raise_inc, P.d_succ _ _ (sub_add_cancel _ _) rfl, P.d_zero _ rfl rfl, raise_inc,
    Hom.comm_apply, show (↑(0 + 1 : ℕ) : ℤ).negOnePow = -1 from rfl, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_zsmul, add_right_comm (-_), neg_add_cancel, zero_add]
  exact (map_add (P.inc r 0 (by omega : r = _)) _ _).symm.trans (congrArg _ he)

private lemma reduce
    (hs : ∀ l, S (l + 1) ≫ P.lower (l + 1) + P.lower l ≫ S l = 𝟙 _)
    (h : S 0 ≫ P.lower 0 + ε ≫ σ = 𝟙 _) (x : P.Values r) :
    ∃ z : K.X r, (P.total.d (r - 1) r).hom (raise P S r (r - 1) (sub_add_cancel _ _) x) +
      raise P S (r + 1) r rfl ((P.total.d r (r + 1)).hom x) + incl P σ r z = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of l y =>
    cases l with
    | zero =>
      obtain ⟨x, hx⟩ : ∃ x : (P.term 0).X r,
          P.inc r 0 (by omega : r = _) x = DirectSum.of (P.Piece r) 0 y := by
        have e (i : ℤ) (hi : i = r + ↑(0 : ℕ)) :
            ∃ x : (P.term 0).X i, P.inc r 0 hi x = DirectSum.of (P.Piece r) 0 y := by
          subst i
          exact ⟨y, rfl⟩
        exact e r (by omega)
      rw [← hx]
      exact ⟨_, reduce_zero P S ε σ h x⟩
    | succ l =>
      refine ⟨0, ?_⟩
      rw [map_zero, add_zero]
      exact reduce_succ P S l (hs l) y
  | add x y hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨z + w, ?_⟩
    simp only [map_add]
    rw [add_add_add_comm ((P.total.d (r - 1) r).hom _) _, add_add_add_comm, hz, hw]

/-- Over a field, a horizontal contraction onto a split summand of length zero
transfers vanishing of its cohomology to the total in the same degree. -/
lemma vanish_total
    (hs : ∀ l, S (l + 1) ≫ P.lower (l + 1) + P.lower l ≫ S l = 𝟙 _)
    (h : S 0 ≫ P.lower 0 + ε ≫ σ = 𝟙 _) (he : σ ≫ ε = 𝟙 K)
    (hv : IsZero (K.homology r)) : IsZero (P.total.homology r) := by
  have e := (ComplexShape.up ℤ).prev_eq' (show r - 1 + 1 = r by omega)
  have d := (ComplexShape.up ℤ).next_eq' (show r + 1 = r + 1 by rfl)
  rw [← exactAt_iff_isZero_homology, exactAt_iff_range_eq_ker _ e d] at hv ⊢
  refine le_antisymm (P.total.range_d_le_ker_d _ _ _) ?_
  intro x hx
  change (P.total.d r (r + 1)).hom x = 0 at hx
  obtain ⟨z, hz⟩ := reduce P S ε σ hs h (r := r) x
  rw [hx, map_zero, add_zero] at hz
  have hdz : (K.d r (r + 1)).hom z = 0 := by
    apply injective_incl P ε σ he (r + 1)
    rw [map_zero, ← incl_d P σ rfl, eq_sub_of_add_eq' hz, map_sub, hx,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, d_comp_d, ModuleCat.hom_zero,
      LinearMap.zero_apply, sub_zero]
  have hmem : z ∈ LinearMap.range (K.d (r - 1) r).hom := by
    rw [hv]
    exact hdz
  obtain ⟨w, hw⟩ := hmem
  refine ⟨raise P S r (r - 1) (sub_add_cancel _ _) x + incl P σ (r - 1) w, ?_⟩
  rw [map_add, incl_d P σ (sub_add_cancel _ _), hw, hz]

end Columns

variable (A : DGAlgebra k)

/-- Over a field, the bar total on the free coefficient has zero cohomology
in each degree where the algebra has zero cohomology. -/
lemma vanish_free (h : IsZero (A.X.homology i)) :
    IsZero ((bar A (regular A)).total.homology i) :=
  Columns.vanish_total (bar A (regular A)) (insert A) (augment A) (sectionZero A)
    (insert_boundary A) (insert_boundary_zero A) (section_augment A) h

/-- For a proper DG algebra over a field, smooth with the specified diagonal,
the cohomology of any prescribed Hochschild total is bounded above. -/
lemma bounded_hochschild (hp : IsProperAlgebra A)
    (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hs : IsHomologicallySmooth (algebraCategory A) D) (M : HochschildTotalModel A) :
    ∃ b : ℤ, ∀ i : ℤ, b < i → IsZero (M.complex.homology i) := by
  obtain ⟨_, b, hb⟩ := hp.1
  have h : ∀ x : enveloping (algebraCategory A) (algebraCategory A),
      ∃ a : ℤ, ∀ i : ℤ, a < i →
        IsZero (((traceFunctor A).obj ⟨dgRepresentable k x⟩).homology i) := by
    rintro ⟨⟨⟨⟩⟩, ⟨⟩⟩
    exact ⟨b, fun i hi ↦ vanish_free A (hb i (Or.inr hi))⟩
  obtain ⟨c, hc⟩ := bounded_perfect (traceFunctor A) (trace_quasi A) h D.module hs
  exact ⟨c, fun i hi ↦ (hc i hi).of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat k) (.up ℤ) i).mapIso
      (diagonalTotalIso A D M)).symm⟩

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
