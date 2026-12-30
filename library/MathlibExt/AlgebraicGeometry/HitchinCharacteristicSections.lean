/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HitchinFamilyCoefficients
import MathlibExt.AlgebraicGeometry.HiggsCharpolyCoordinates

/-!
# Characteristic sections of a twisted bundle

Glue in a cover with line generators that remain frames on smaller opens.
Comparison on intersections with an arbitrary affine twisted frame gives the
required normalization, including when the scheme is nonreduced.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.IntegrableHiggsBundles
open MathlibExt.AlgebraicGeometry.HitchinFamilyCoefficients

universe u

open Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.LineSectionScalars

private lemma exists_characteristic_section {X : Scheme.{u}} {L : X.Modules} {r : ℕ}
    (E : TwistedBundle X L r) (i : ℕ) (hi : i ≤ r) :
    ∃ s : Section (power L i), ∀ (V : X.Opens) (G : AffineTwistedFrame E V),
      (G.powerBasis i).repr ((s.val.app (op V)).hom (1 : Γ(X, V))) () =
        (-1 : Γ(X, V)) ^ i * (framedCharpoly E G).coeff (r - i) := by
  choose U hx F ht using E.exists_affine_frame
  let M := power L i
  let S : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  have cover : ⊤ ≤ ⨆ x, U x := fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  obtain ⟨s, hs, -⟩ := S.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cover
    (fun x => (F x).localCoefficient i)
    (fun x y => (F x).localCoefficient_compatible (F y) (ht x) i hi)
  refine ⟨fromTop M s, fun V G => ?_⟩
  have h : ((fromTop M s).val.app (op V)).hom (1 : Γ(X, V)) = G.localCoefficient i := by
    change (M.unitHomEquiv (M.unitHomEquiv.symm (compatibleSections M s))).val (op V) = _
    rw [Equiv.apply_symm_apply]
    change M.presheaf.map (homOfLE le_top).op s = _
    have cov : V ≤ ⨆ x, U x ⊓ V := fun x h => Opens.mem_iSup.mpr ⟨x, hx x, h⟩
    apply S.eq_of_locally_eq' (fun x => U x ⊓ V) V (fun _ => homOfLE inf_le_right) cov
    intro x
    have eq := (F x).localCoefficient_compatible G (ht x) i hi
    rw [← show M.presheaf.map (homOfLE le_top).op s = (F x).localCoefficient i from hs x] at eq
    change M.presheaf.map _ (M.presheaf.map _ s) = _
    rw [← comp_apply, ← Functor.map_comp]
    rw [← comp_apply, ← Functor.map_comp] at eq
    exact eq
  rw [h, AffineTwistedFrame.localCoefficient, ← G.power_normalization,
    map_smul (G.powerBasis i).repr,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Glue the native local characteristic polynomial into the fixed powers. -/
public def characteristicSections (X : Scheme.{u}) (L : X.Modules) (r : ℕ)
    (E : TwistedBundle X L r) : CharacteristicSections E where
  frameCover x := by
    obtain ⟨U, hx, F, -⟩ := E.exists_affine_frame x
    exact ⟨U, hx, ⟨F⟩⟩
  coefficient i := if hi : i ≤ r then (exists_characteristic_section E i hi).choose else 0
  higher_zero i hi := by simp [not_le.mpr hi]
  local_normalization U F i hi := by
    simpa only [dite_eq_left hi] using (exists_characteristic_section E i hi).choose_spec U F
