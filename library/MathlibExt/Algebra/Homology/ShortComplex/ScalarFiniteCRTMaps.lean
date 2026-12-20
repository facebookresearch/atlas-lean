/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarFiniteCRT

/-!
# Finite primary coefficient maps and refinement

Native binary biproduct maps assemble the original component maps. The finite
CRT charts commute with arbitrary original coefficient maps and with arbitrary
objectwise scalar refinements. Component-map composition retains its original
order. The construction supplies no kernel-preservation, flatness or abstract
comparison-isomorphism hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {M N P : C}

/-- Native binary biproduct maps assemble the original finite torsion component maps. -/
def scalarFiniteTorsionSupportMap : {n : ℕ} → (t s : Fin n → ℤ) →
    (∀ i, kernel (t i • 𝟙 M) ⟶ kernel (s i • 𝟙 N)) →
      scalarFiniteTorsionFactors M t ⟶ scalarFiniteTorsionFactors N s
  | 0, _, _, _ => 0
  | n + 1, t, s, u => biprod.map (u 0)
      (scalarFiniteTorsionSupportMap (fun i : Fin n => t i.succ)
        (fun i : Fin n => s i.succ) (fun i => u i.succ))

/-- Native binary biproduct maps assemble the original finite quotient component maps. -/
def scalarFiniteCoinvariantSupportMap : {n : ℕ} → (t s : Fin n → ℤ) →
    (∀ i, cokernel (t i • 𝟙 M) ⟶ cokernel (s i • 𝟙 N)) →
      scalarFiniteCoinvariantFactors M t ⟶ scalarFiniteCoinvariantFactors N s
  | 0, _, _, _ => 0
  | n + 1, t, s, u => biprod.map (u 0)
      (scalarFiniteCoinvariantSupportMap (fun i : Fin n => t i.succ)
        (fun i : Fin n => s i.succ) (fun i => u i.succ))

/-- The assembled finite torsion map retains each original summand map. -/
@[reassoc (attr := simp)] theorem scalarFiniteTorsionSupportMap_injection :
    {n : ℕ} → (t s : Fin n → ℤ) →
      (u : ∀ i, kernel (t i • 𝟙 M) ⟶ kernel (s i • 𝟙 N)) → (i : Fin n) →
        scalarFiniteTorsionInjection M t i ≫ scalarFiniteTorsionSupportMap t s u =
          u i ≫ scalarFiniteTorsionInjection N s i
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, t, s, u, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [scalarFiniteTorsionSupportMap, scalarFiniteTorsionInjection]
    · simp [scalarFiniteTorsionSupportMap, scalarFiniteTorsionInjection, Category.assoc,
        scalarFiniteTorsionSupportMap_injection (fun k : Fin n => t k.succ)
          (fun k : Fin n => s k.succ) (fun k => u k.succ) j]

/-- The assembled finite quotient map retains each original coordinate map. -/
@[reassoc (attr := simp)] theorem scalarFiniteCoinvariantSupportMap_projection :
    {n : ℕ} → (t s : Fin n → ℤ) →
      (u : ∀ i, cokernel (t i • 𝟙 M) ⟶ cokernel (s i • 𝟙 N)) → (i : Fin n) →
        scalarFiniteCoinvariantSupportMap t s u ≫ scalarFiniteCoinvariantProjection N s i =
          scalarFiniteCoinvariantProjection M t i ≫ u i
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, t, s, u, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [scalarFiniteCoinvariantSupportMap, scalarFiniteCoinvariantProjection]
    · simp [scalarFiniteCoinvariantSupportMap, scalarFiniteCoinvariantProjection, Category.assoc,
        scalarFiniteCoinvariantSupportMap_projection (fun k : Fin n => t k.succ)
          (fun k : Fin n => s k.succ) (fun k => u k.succ) j]

/-- Identity torsion component maps assemble to the identity. -/
@[simp] theorem scalarFiniteTorsionSupportMap_id {n : ℕ} (t : Fin n → ℤ) :
    scalarFiniteTorsionSupportMap (M := M) t t (fun _ => 𝟙 _) = 𝟙 _ := by
  apply scalarFiniteTorsionFactors_hom_ext M t
  intro i
  simp

/-- Identity quotient component maps assemble to the identity. -/
@[simp] theorem scalarFiniteCoinvariantSupportMap_id {n : ℕ} (t : Fin n → ℤ) :
    scalarFiniteCoinvariantSupportMap (M := M) t t (fun _ => 𝟙 _) = 𝟙 _ := by
  apply scalarFiniteCoinvariantFactors_hom_ext M t
  intro i
  simp

/-- Finite torsion component composition retains its original order. -/
@[reassoc] theorem scalarFiniteTorsionSupportMap_comp {n : ℕ} (t s k : Fin n → ℤ)
    (u : ∀ i, kernel (t i • 𝟙 M) ⟶ kernel (s i • 𝟙 N))
    (v : ∀ i, kernel (s i • 𝟙 N) ⟶ kernel (k i • 𝟙 P)) :
    scalarFiniteTorsionSupportMap t s u ≫ scalarFiniteTorsionSupportMap s k v =
      scalarFiniteTorsionSupportMap t k (fun i => u i ≫ v i) := by
  apply scalarFiniteTorsionFactors_hom_ext M t
  intro i
  simp [Category.assoc]

/-- Finite quotient component composition retains its original order. -/
@[reassoc] theorem scalarFiniteCoinvariantSupportMap_comp {n : ℕ} (t s k : Fin n → ℤ)
    (u : ∀ i, cokernel (t i • 𝟙 M) ⟶ cokernel (s i • 𝟙 N))
    (v : ∀ i, cokernel (s i • 𝟙 N) ⟶ cokernel (k i • 𝟙 P)) :
    scalarFiniteCoinvariantSupportMap t s u ≫ scalarFiniteCoinvariantSupportMap s k v =
      scalarFiniteCoinvariantSupportMap t k (fun i => u i ≫ v i) := by
  apply scalarFiniteCoinvariantFactors_hom_ext P k
  intro i
  simp [Category.assoc]

/-- Original coefficient maps commute with the inverse finite torsion CRT chart. -/
@[reassoc] theorem scalarFiniteTorsionCRT_naturality {n : ℕ} (t : Fin n → ℤ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) (u : M ⟶ N) :
    (scalarFiniteTorsionCRT M t h).inv ≫ scalarTorsionMap (scalarFiniteProduct t) u =
      scalarFiniteTorsionSupportMap t t (fun i => scalarTorsionMap (t i) u) ≫
        (scalarFiniteTorsionCRT N t h).inv := by
  apply scalarFiniteTorsionFactors_hom_ext M t
  intro i
  apply (cancel_mono (kernel.ι (scalarFiniteProduct t • 𝟙 N))).1
  simp [Category.assoc, scalarFiniteTorsionCRT_injection_ι]

/-- Original coefficient maps commute with the forward finite quotient CRT chart. -/
@[reassoc] theorem scalarFiniteCoinvariantCRT_naturality {n : ℕ} (t : Fin n → ℤ)
    (h : Pairwise (fun i j => IsCoprime (t i) (t j))) (u : M ⟶ N) :
    scalarCoinvariantMap (scalarFiniteProduct t) u ≫ (scalarFiniteCoinvariantCRT N t h).hom =
      (scalarFiniteCoinvariantCRT M t h).hom ≫
        scalarFiniteCoinvariantSupportMap t t (fun i => scalarCoinvariantMap (t i) u) := by
  apply scalarFiniteCoinvariantFactors_hom_ext N t
  intro i
  apply (cancel_epi (cokernel.π (scalarFiniteProduct t • 𝟙 M))).1
  simp [Category.assoc, scalarFiniteCoinvariantCRT_π_projection]

/-- Objectwise original divisibility commutes with the inverse finite torsion CRT chart. -/
@[reassoc] theorem scalarFiniteTorsionCRT_refinement {n : ℕ} (t s : Fin n → ℤ)
    (ht : Pairwise (fun i j => IsCoprime (t i) (t j)))
    (hs : Pairwise (fun i j => IsCoprime (s i) (s j))) (h : ∀ i, t i ∣ s i) :
    (scalarFiniteTorsionCRT M t ht).inv ≫ scalarTorsionInclusion M (scalarFiniteProduct_dvd t s h) =
      scalarFiniteTorsionSupportMap t s (fun i => scalarTorsionInclusion M (h i)) ≫
        (scalarFiniteTorsionCRT M s hs).inv := by
  apply scalarFiniteTorsionFactors_hom_ext M t
  intro i
  apply (cancel_mono (kernel.ι (scalarFiniteProduct s • 𝟙 M))).1
  simp [Category.assoc, scalarFiniteTorsionCRT_injection_ι]

/-- Objectwise original divisibility commutes with the forward finite quotient CRT chart. -/
@[reassoc] theorem scalarFiniteCoinvariantCRT_refinement {n : ℕ} (t s : Fin n → ℤ)
    (ht : Pairwise (fun i j => IsCoprime (t i) (t j)))
    (hs : Pairwise (fun i j => IsCoprime (s i) (s j))) (h : ∀ i, t i ∣ s i) :
    scalarCoinvariantReduction M (scalarFiniteProduct_dvd t s h) ≫
        (scalarFiniteCoinvariantCRT M t ht).hom =
      (scalarFiniteCoinvariantCRT M s hs).hom ≫
        scalarFiniteCoinvariantSupportMap s t (fun i => scalarCoinvariantReduction M (h i)) := by
  apply scalarFiniteCoinvariantFactors_hom_ext M t
  intro i
  apply (cancel_epi (cokernel.π (scalarFiniteProduct s • 𝟙 M))).1
  simp [Category.assoc, scalarFiniteCoinvariantCRT_π_projection]

end CategoryTheory.ShortComplex
