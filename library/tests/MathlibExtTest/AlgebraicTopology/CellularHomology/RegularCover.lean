/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.RegularCover.Skeletal
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

open CoverCochains MonoidAlgebra CategoryTheory CategoryTheory.Limits HomologicalComplex
open Topology Set

noncomputable section

private abbrev S₃ := Equiv.Perm (Fin 3)
private def a : S₃ := Equiv.swap 0 1
private def b : S₃ := Equiv.swap 1 2
private lemma unequal : a*b ≠ b*a := by decide +kernel

-- Re-marking is a right index shift: changing the order gives the other signed coefficient.
example : let w : FiniteCochains S₃ Unit := Finsupp.single ((),a*b) 7 - Finsupp.single ((),b*a) 11
    transpose (shiftBasis (fun _ : Unit => b)) w ((),a) = 7 ∧
    transpose (shiftBasis (fun _ : Unit => a)) w ((),b) = -11 := by
  intro w; rw [shift_read, shift_read]; simp [w, unequal, Ne.symm unequal]

-- The inverse really is needed for coefficient extraction, not just for the indexing convention.
example : let F : Regular S₃ (Chains S₃ Unit) := Finsupp.lift _ _ _ (fun _ => single (a*b) (7 : ℤ))
    finiteTable F ((),(a*b)⁻¹) = 7 ∧ finiteTable F ((),a*b) = 0 := by
  intro F; rw [table_apply, table_apply]
  have h : a*b ≠ b⁻¹*a⁻¹ := by decide +kernel
  simp [F, Finsupp.lift_apply, h]

-- The one-edge incidence is terminal minus initial; its transpose is the forward difference.
example (g t : Multiplicative ℤ) (w : FiniteCochains (Multiplicative ℤ) Unit) :
    transpose (shiftBasis (fun _ : Unit => t) - LinearMap.id) w ((),g) = w ((),g*t) - w ((),g) := by
  rw [transpose_lifted]; change evaluate w (shiftBasis _ (lifted () g) - lifted () g) = _
  rw [map_sub, shiftBasis_lifted, evaluate_lifted, evaluate_lifted]

-- The inverse recovers a coefficient on a chain with more than one base coordinate.
example {G : Type*} [Group G] (f : orbitDual G (Chains G Bool)) (t h : G) :
    (identityCoeff.symm f (lifted true t - lifted false h)).coeff t =
      f.val (lifted true 1) - f.val (lifted false (t⁻¹*h)) := by
  rw [reconstruct_coeff]; change f.val (unitAt t⁻¹ • (_ - _)) = _
  rw [smul_sub, map_sub]
  have he (i : Bool) (a b : G) : unitAt a • lifted i b = lifted i (a*b) := by
    change translate a (lifted i b) = _
    rw [← translated_basis b i, ← translate_mul]; exact translated_basis ..
  rw [he, he, inv_mul_cancel]

-- Without finite rank downstairs, some cochains have no global finite table, even for the
-- trivial deck group.
example : ∃ F : Regular Unit (Chains Unit ℕ), ¬∃ w : FiniteCochains Unit ℕ,
    ∀ i g, w (i,g) = extract F (lifted i g) := by
  obtain ⟨F,-,h⟩ := infinite_obstruction Unit ℕ; exact ⟨F,h⟩

-- On the actual real-line cover, a compact interval meets only finitely many translates of another.
example : {g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) |
    (((g • ·) '' Icc (0 : ℝ) 1) ∩ Icc (-3 : ℝ) 4).Nonempty}.Finite := by
  apply compact_translates ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _)
    isCompact_Icc isCompact_Icc

-- Marking an arbitrary lifted CW disk at its center determines its full pointwise translate.
example {E X G : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group G] [MulAction G E]
    [CWComplex (univ : Set X)] {p : E → X} (hp : IsQuotientCoveringMap p G) (n : ℕ)
    (i : CW.Label X n) (F : CW.DiskLift p i) (g : G) (t : CWComplex.Characteristic.Disk n) :
    (CW.liftEquiv hp F g).val t = g • F.val t := CW.liftEquiv_apply ..

-- Projection of a compact cohomology class is the ordinary native class map on its cycle.
example {G E X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [RelCWComplex.FiniteType (univ : Set X)] [MulAction G E]
    {p : E → X} (hp : IsQuotientCoveringMap p G) (K : DeckComplex G)
    (b : ∀ n, K.X n ≃ₗ[A G] Chains G (CW.Label X n)) (n : ℕ) (z : (equivariant K).cycles n) :
    ∃ z', (CW.compactCohomology hp K b (fun _ i => CW.reference hp i) n).hom
      ((equivariant K).homologyπ n z) =
        (CW.compactComplex hp K b (fun _ i => CW.reference hp i)).homologyπ n z' :=
  ⟨_, CW.compactCohomology_class ..⟩

-- A group element acts by the deck map on the actual relative homology of successive skeleta.
example {G : Type} [Group G] (E : TopCat) [T2Space E] [CWComplex (univ : Set E)]
    [MulAction G E] [ContinuousConstSMul G E] (h : Skeletal.Preserves (G := G) E)
    (n : ℕ) (g : G) (x : (Skeletal.deckChains h).X n) :
    (Skeletal.action h n).asModuleEquiv (unitAt g • x) =
      (Skeletal.chainAction h g).f n ((Skeletal.action h n).asModuleEquiv x) :=
  Skeletal.deckChains_smul h n g x

-- A native nonzero cohomology class: a table supported at one translate is a zero-cocycle
-- for the zero-boundary complex, and the identity-coefficient comparison does not kill it.
private abbrev ZK := ChainComplex.of (fun _ : ℕ => ModuleCat.of (A S₃) (Chains S₃ Unit))
  (fun _ => 0) (fun _ => zero_comp)
private abbrev mark (n : ℕ) := LinearEquiv.refl (A S₃) (ZK.X n)

example : ∃ z : (finiteComplex ZK mark).homology 0,
    z ≠ 0 ∧ ∃ y : (equivariant ZK).homology 0, (cohomologyIso ZK mark 0).hom y = z := by
  let C := finiteComplex ZK mark
  let w : FiniteCochains S₃ Unit := Finsupp.single ((),a) 7
  have hd : C.d 0 1 = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rw [finite_d]; ext ⟨i,g⟩
    change transpose _ v _ = 0; rw [transpose_lifted]; change evaluate v (ZK.d 1 0 _) = 0
    rw [show ZK.d 1 0 = 0 from ChainComplex.of_d
      (fun _ : ℕ => ModuleCat.of (A S₃) (Chains S₃ Unit)) (fun _ => 0) 0]; exact map_zero _
  have hc := C.isIso_iCycles 0 1 (CochainComplex.next ℕ 0) hd
  have hi := C.isIso_homologyπ 0 0 CochainComplex.prev_nat_zero (C.shape 0 0 (by decide))
  let e := (asIso (C.iCycles 0)).symm ≪≫ asIso (C.homologyπ 0)
  let z := e.hom w
  refine ⟨z, ?_, (cohomologyIso ZK mark 0).inv z, ?_⟩
  · intro he
    have hv : w = 0 := (ModuleCat.mono_iff_injective _).mp (inferInstanceAs (Mono e.hom))
      (he.trans (map_zero _).symm)
    have hh := DFunLike.congr_fun hv ((),a); simp [w] at hh
  · exact ConcreteCategory.congr_hom (cohomologyIso ZK mark 0).inv_hom_id z
