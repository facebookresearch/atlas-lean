/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.RelativeCap
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

/-! # Capping the relative interval class against an endpoint difference -/

open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology SingularCap.Relative
open scoped Simplicial TensorProduct

noncomputable section
namespace RelativeCapTest

private abbrev R := ZMod 4
private abbrev A := ModuleCat.of R R
private abbrev X := TopCat.I.{0}
private abbrev B : Set X := {0, 1}
private abbrev P := TopPair.ofSubset (X := X) B
private abbrev S := TopCat.toSSet.obj X
private abbrev T := TopCat.toSSet.obj P.snd
private abbrev C := S.chainComplex A
private abbrev L := (relativeSingularChainFunctor (ModuleCat R) A).obj P
private abbrev cochains (K : ChainComplex (ModuleCat R) ℕ) :=
  (linearHomCochainComplexFunctor R (ModuleCat R) A).obj (op K)
private abbrev π : C ⟶ L := relativeSingularChainQuotient (ModuleCat R) A P
private abbrev ι : T.chainComplex A ⟶ C :=
  ((singularChainComplexFunctor (ModuleCat R)).obj A).map P.map
private abbrev seq (k : ℕ) := ((singularPairShortComplexFunctor (ModuleCat R) A).obj P).map
  (eval _ _ k)
private lemma exactAt (k : ℕ) : (seq k).ShortExact :=
  (singularPairShortComplex_shortExact (ModuleCat R) A P).map_of_exact _

private def edge : S _⦋1⦌ := TopCat.toSSetObj₁Equiv.symm (𝟙 X)
private abbrev gen {Y : TopCat.{0}} {k : ℕ} (s : (TopCat.toSSet.obj Y) _⦋k⦌) :=
  ((TopCat.toSSet.obj Y).ιChainComplex (R := A) s).hom 1
private abbrev vert {Y : TopCat.{0}} (x : Y) := TopCat.toSSetObj₀Equiv.symm x
private def stop (i : Fin 2) : P.snd := if i = 0 then ⟨0, by simp [B]⟩ else ⟨1, by simp [B]⟩

private lemma d_edge : C.d 1 0 (gen edge) = gen (vert (Y := X) 1) - gen (vert (Y := X) 0) := by
  have h := S.ιChainComplex_d (R := A) edge
  change _ = ∑ i : Fin 2, (-1 : ℤ) ^ i.val • S.ιChainComplex (R := A) (S.δ i edge) at h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, ← sub_eq_add_neg, edge, TopCat.δ_zero_toSSetObj₁Equiv.symm,
    TopCat.δ_one_toSSetObj₁Equiv.symm] at h
  exact ConcreteCategory.congr_hom h (1 : R)

private lemma proj_stop (x : P.snd) : π.f 0 (gen (vert (Y := X) (P.map x))) = 0 := by
  have e := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map P.map) A
    (vert x)) (1 : R)
  have h : ι.f 0 (gen (vert x)) = gen (vert (Y := X) (P.map x)) := e
  exact (congrArg (π.f 0) h.symm).trans ((seq 0).moduleCat_zero_apply _)

private def z : L.cycles 1 := (L.sc 1).moduleCatCyclesIso.inv ⟨π.f 1 (gen edge), by
  change L.d 1 ((ComplexShape.down ℕ).next 1) (π.f 1 (gen edge)) = 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 by simp]
  have h := ConcreteCategory.congr_hom (π.comm 1 0) (gen edge)
  change L.d 1 0 (π.f 1 (gen edge)) = π.f 0 (C.d 1 0 (gen edge)) at h
  rw [h, d_edge]
  erw [(π.f 0).hom.map_sub]
  have e₁ := proj_stop (stop 1)
  have e₀ := proj_stop (stop 0)
  change π.f 0 (gen (vert (Y := X) 1)) = 0 at e₁
  change π.f 0 (gen (vert (Y := X) 0)) = 0 at e₀
  simp [e₁, e₀]⟩

private lemma z_val : L.iCycles 1 z = π.f 1 (gen edge) :=
  ConcreteCategory.congr_hom (L.sc 1).moduleCatCyclesIso_inv_iCycles _

-- The absolute 0-cochain reads 1 at the terminal vertex and 0 at all others.
private def weight (s : S _⦋0⦌) : R := by
  classical
  exact if TopCat.toSSetObj₀Equiv s = 1 then 1 else 0
private def height : C.X 0 ⟶ A := Sigma.desc (fun s : S _⦋0⦌ => weight s • 𝟙 A)
private lemma height_gen (s : S _⦋0⦌) : height (gen s) = weight s := by
  change (S.ιChainComplex (R := A) s ≫ Sigma.desc _).hom 1 = _
  erw [Sigma.ι_comp_desc]; simp

private lemma marked_constant (s : T _⦋1⦌) : T.δ 0 s = T.δ 1 s := by
  have : Finite P.snd := ((Set.finite_singleton (1 : X)).insert 0).to_subtype
  have : T2Space X := TopCat.I.homeomorph.isEmbedding.t2Space
  have : PreconnectedSpace X := TopCat.I.homeomorph.symm.surjective.denseRange.preconnectedSpace
    TopCat.I.homeomorph.symm.continuous
  have : T1Space P.snd := inferInstanceAs (T1Space B)
  let f := TopCat.toSSetObj₁Equiv s
  have h := (isPreconnected_range f.hom.continuous).subsingleton
    (Set.mem_range_self (1 : X)) (Set.mem_range_self (0 : X))
  have hs : TopCat.toSSetObj₁Equiv.symm f = s := TopCat.toSSetObj₁Equiv.symm_apply_apply s
  rw [← hs, TopCat.δ_zero_toSSetObj₁Equiv.symm, TopCat.δ_one_toSSetObj₁Equiv.symm]
  exact congrArg TopCat.toSSetObj₀Equiv.symm h

private lemma kills_marked : ι.f 1 ≫ C.d 1 0 ≫ height = 0 := by
  rw [← Category.assoc, ι.comm, Category.assoc]
  apply SSet.chainComplex_hom_ext (X := T); intro s
  have h := T.ιChainComplex_d (R := A) s
  change _ = ∑ i : Fin 2, (-1 : ℤ) ^ i.val • T.ιChainComplex (R := A) (T.δ i s) at h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, marked_constant, add_neg_cancel] at h
  erw [← Category.assoc, h, zero_comp, comp_zero]

private def difference : L.X 1 ⟶ A :=
  let s := exactAt 1
  let := s.epi_g
  s.exact.desc (C.d 1 0 ≫ height) kills_marked

private lemma diff_π : π.f 1 ≫ difference = C.d 1 0 ≫ height := by
  let s := exactAt 1; let := s.epi_g; exact s.exact.g_desc _ _

private lemma diff_closed : L.d 2 1 ≫ difference = 0 := by
  let _ : Epi (π.f 2) := (exactAt 2).epi_g
  apply (cancel_epi (π.f 2)).mp
  rw [← Category.assoc, π.comm, Category.assoc, diff_π, ← Category.assoc, C.d_comp_d,
    zero_comp, comp_zero]

private def b : (cochains L).cycles 1 := ((cochains L).sc 1).moduleCatCyclesIso.inv
  ⟨difference, by
    change (cochains L).d 1 ((ComplexShape.up ℕ).next 1) difference = 0
    rw [show (ComplexShape.up ℕ).next 1 = 2 by simp]; exact diff_closed⟩
private lemma b_val : (cochains L).iCycles 1 b = difference :=
  ConcreteCategory.congr_hom ((cochains L).sc 1).moduleCatCyclesIso_inv_iCycles _

private lemma diff_edge : difference (π.f 1 (gen edge)) = 1 := by
  have h := ConcreteCategory.congr_hom diff_π (gen edge)
  change difference (π.f 1 (gen edge)) = height (C.d 1 0 (gen edge)) at h
  rw [h, d_edge]; erw [height.hom.map_sub, height_gen, height_gen]
  have hn : (0 : X) ≠ 1 := fun e =>
    zero_ne_one (congrArg (fun x : X => (TopCat.I.homeomorph x : ℝ)) e)
  simp [weight, vert, hn]

private lemma back : AlexanderWhitney.backFace S (p := 1) (q := 0) rfl edge = vert (Y := X) 1 := by
  rw [AlexanderWhitney.backFace, SimplicialObject.δ₀Iter_one]
  exact TopCat.δ_zero_toSSetObj₁Equiv.symm (𝟙 X)

private lemma front : AlexanderWhitney.frontFace S (p := 1) (q := 0) rfl edge = edge := by
  have h : AlexanderWhitney.frontInclusion 1 0 1 rfl = 𝟙 _ := by ext i; rfl
  simp [AlexanderWhitney.frontFace, h]

-- The relative edge is closed only after taking the chain quotient. The relative 1-cocycle
-- evaluates to 1 on it. Their cap has absolute augmentation +1 modulo four; forgetting
-- that the target is absolute would instead erase the retained endpoint.
private lemma absolute_result : S.homology₀ε A (((relativeCochainPairing R P).pairHomology 1 0).hom
    ((cochains L).homologyπ 1 b ⊗ₜ[R] L.homologyπ 1 z)) = 1 := by
  let t := S.ιChainComplex (R := A) (vert (Y := X) 1)
  have ht : t ≫ C.d 0 0 = 0 := (congrArg (t ≫ ·) (C.shape 0 0 (by simp))).trans (Limits.comp_zero)
  let z₁ := C.liftCycles t 0 (by simp) ht
  obtain ⟨w, hw, hv⟩ := (on_cycles P (p := 1) (q := 0) z 0 b).2
  have hb := (on_simplex (R := R) P (p := 1) (q := 0) 0 difference edge).2
  change ((relativeCochainPairing R P).pair 1 0).hom (difference ⊗ₜ[R] π.f 1 (gen edge)) =
    difference (π.f 1 (gen (AlexanderWhitney.frontFace S (p := 1) (q := 0) rfl edge))) •
      gen (AlexanderWhitney.backFace S (p := 1) (q := 0) rfl edge) at hb
  rw [front, back, diff_edge, one_smul] at hb
  rw [b_val, z_val, hb] at hw
  have h : w = z₁ (1 : R) := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 0)).mp inferInstance
    exact hw.trans (ConcreteCategory.congr_hom (C.liftCycles_i t 0 (by simp) ht) (1 : R)).symm
  rw [← hv, h]; exact ConcreteCategory.congr_hom
    (S.liftCycles_ιChainComplex_homologyπ_homology₀ε A (vert (Y := X) 1)) (1 : R)

private def ones : C.X 0 ⟶ A := Sigma.desc (fun _ : S _⦋0⦌ => 𝟙 A)

private lemma ones_gen (v : S _⦋0⦌) : ones (gen v) = 1 :=
  ConcreteCategory.congr_hom (Sigma.ι_comp_desc (fun _ : S _⦋0⦌ => 𝟙 A) v) (1 : R)

private lemma ones_closed : C.d 1 0 ≫ ones = 0 := by
  apply SSet.chainComplex_hom_ext; intro s
  have h := S.ιChainComplex_d (R := A) s
  change _ = ∑ i : Fin 2, (-1 : ℤ) ^ i.val • S.ιChainComplex (R := A) (S.δ i s) at h
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, ← sub_eq_add_neg] at h
  erw [← Category.assoc, h, Preadditive.sub_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc,
    sub_self, comp_zero]

private def oneCocycle : (cochains C).cycles 0 := ((cochains C).sc 0).moduleCatCyclesIso.inv
  ⟨ones, by
    change (cochains C).d 0 ((ComplexShape.up ℕ).next 0) ones = 0
    rw [show (ComplexShape.up ℕ).next 0 = 1 by simp]; exact ones_closed⟩
private lemma oneCocycle_val : (cochains C).iCycles 0 oneCocycle = ones :=
  ConcreteCategory.congr_hom ((cochains C).sc 0).moduleCatCyclesIso_inv_iCycles _

-- The other pairing lives in relative homology: the absolute constant-one cocycle fixes
-- the nonzero relative interval class, whereas capping with b returns a class in absolute H₀.
example : L.homologyπ 1 z ≠ 0 ∧
    ((absoluteCochainPairing R P).pairHomology 0 1).hom
      ((cochains C).homologyπ 0 oneCocycle ⊗ₜ[R] L.homologyπ 1 z) = L.homologyπ 1 z ∧
    S.homology₀ε A (((relativeCochainPairing R P).pairHomology 1 0).hom
      ((cochains L).homologyπ 1 b ⊗ₜ[R] L.homologyπ 1 z)) = 1 := by
  refine ⟨?_, ?_, absolute_result⟩
  · intro h; have hv := absolute_result
    rw [h, TensorProduct.tmul_zero, map_zero] at hv
    exact (by decide : (0 : R) ≠ 1) (((S.homology₀ε A).hom.map_zero).symm.trans hv)
  · obtain ⟨w, hw, hv⟩ := (on_cycles P (p := 0) (q := 1) z oneCocycle 0).1
    have hs := (on_simplex P (p := 0) (q := 1) ones 0 edge).1
    change ((absoluteCochainPairing R P).pair 0 1).hom (ones ⊗ₜ[R] π.f 1 (gen edge)) =
      ones (gen (AlexanderWhitney.frontFace S (p := 0) (q := 1) rfl edge)) •
        π.f 1 (gen (AlexanderWhitney.backFace S (p := 0) (q := 1) rfl edge)) at hs
    rw [ones_gen, one_smul] at hs
    simp only [AlexanderWhitney.backFace, SimplicialObject.δ₀Iter_zero] at hs
    change L.iCycles 1 w = ((absoluteCochainPairing R P).pair 0 1).hom
      ((cochains C).iCycles 0 oneCocycle ⊗ₜ[R] L.iCycles 1 z) at hw
    erw [oneCocycle_val, z_val, hs] at hw
    have eq : w = z := (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (L.iCycles 1))
      (hw.trans z_val.symm)
    exact hv.symm.trans (congrArg (L.homologyπ 1) eq)

-- Use the difference-degree map itself, not just the pairing on natural-degree classes.
example :
    let δ := (relativeCapPairings R X B 1 1).2
    let e : ((1 : ℤ) - 1) = 0 := by decide
    let H := fun i => (singularHomologyIntFunctor (ModuleCat R) A i).obj X
    S.homology₀ε A ((δ ≫ eqToHom (congrArg H e) ≫ ((singularHomologyNatToIntIso _ A 0).app X).hom)
      ((cochains L).homologyπ 1 b ⊗ₜ[R] L.homologyπ 1 z)) = 1 := by
  intro δ e H
  have h := (relativeCapPairings_ofNat R X B 1 0).2
  change δ ≫ eqToHom (congrArg H e) ≫ ((singularHomologyNatToIntIso _ A 0).app X).hom =
    (relativeCochainPairing R P).pairHomology 1 0 at h
  rw [h]; exact absolute_result

-- Both integer-graded outputs vanish below degree zero, not just the relative target.
example : relativeCapPairings R X B 2 1 = (0, 0) := relativeCapPairings_of_lt R X B (by decide)

end RelativeCapTest
