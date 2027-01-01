/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

/-!
# Actual maps of finite negative columns

A normalized map of the actual full negative-cyclic models has the
original mixed coefficient map on every product coordinate. That formula
earns its finite-column factorization and the finite map's differential
compatibility. The output finite cochain map and its factorization are
constructed; neither is supplied as an outcome hypothesis.

Coefficient maps commute with the same actual bonding maps. Their identity
and composite fields retain the original coefficient maps and full-model
map witnesses.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnMaps

variable {R : Type u} [CommRing R] {G H : GradedMixed R}
    (f : MixedMap G H) (p n : ℤ)

/-- Finite coefficients use exactly the original mixed map on each retained factor. -/
def termMap (k : ℕ) : FiniteColumns.term G p n k ⟶ FiniteColumns.term H p n k := ModuleCat.ofHom
  { toFun x i := (f.map (p + (i.val : ℤ))).f (n - 2 * (i.val : ℤ)) (x i)
    map_add' := by intro x y; funext i; exact map_add _ _ _
    map_smul' := by intro r x; funext i; exact map_smul _ _ _ }

/-- The actual coefficient map has its prescribed finite product factorization. -/
@[reassoc]
theorem termMap_restrict (k : ℕ) :
    GradedMixedCochainModels.termMap f p n ≫ FiniteColumns.restrict H p n k =
      FiniteColumns.restrict G p n k ≫ termMap f p n k := by
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ fun _ => rfl

/-- Original coefficient maps commute with forgetting any set of higher columns. -/
@[reassoc]
theorem termMap_cut {k l : ℕ} (h : k ≤ l) :
    termMap f p n l ≫ cut H p n h = cut G p n h ≫ termMap f p n k := by
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ fun _ => rfl

variable {p} (M : NegativeCyclicModel G p) (N : NegativeCyclicModel H p)
    (g : M.complex ⟶ N.complex) (hg : IsNegativeCyclicMap f p M N g)

include hg in
/-- The original full-model map factors degreewise through the constructed finite coefficient map. -/
@[reassoc]
theorem projection_component (k : ℕ) (n : ℤ) :
    (projection M k).f n ≫ termMap f p n k = g.f n ≫ (projection N k).f n := by
  change ((M.termIso n).hom ≫ FiniteColumns.restrict G p n k) ≫ termMap f p n k =
    g.f n ≫ (N.termIso n).hom ≫ FiniteColumns.restrict H p n k
  rw [Category.assoc, ← termMap_restrict, ← Category.assoc, ← hg n, Category.assoc]

include g hg in
/-- A normalized actual full-model map induces its earned finite-column cochain map. -/
def map (k : ℕ) : complex M k ⟶ complex N k :=
  CochainComplex.ofHom (fun n => termMap f p n k) (fun n => by
    let a₀ : (complex M k).X n ⟶ (complex N k).X n := termMap f p n k
    let a₁ : (complex M k).X (n + 1) ⟶ (complex N k).X (n + 1) :=
      termMap f p (n + 1) k
    let πM₀ := (projection M k).f n
    let πM₁ := (projection M k).f (n + 1)
    let πN₀ := (projection N k).f n
    let πN₁ := (projection N k).f (n + 1)
    let dM := (complex M k).d n (n + 1)
    let dN := (complex N k).d n (n + 1)
    have h₀ : πM₀ ≫ a₀ = g.f n ≫ πN₀ := projection_component f M N g hg k n
    have h₁ : πM₁ ≫ a₁ = g.f (n + 1) ≫ πN₁ := projection_component f M N g hg k (n + 1)
    have hM : πM₀ ≫ dM = M.complex.d n (n + 1) ≫ πM₁ :=
      (projection M k).comm n (n + 1)
    have hN : πN₀ ≫ dN = N.complex.d n (n + 1) ≫ πN₁ :=
      (projection N k).comm n (n + 1)
    have hLeft : πM₀ ≫ (a₀ ≫ dN) = (M.complex.d n (n + 1) ≫ g.f (n + 1)) ≫ πN₁ := by
      rw [← Category.assoc, h₀, Category.assoc, hN, ← Category.assoc, g.comm n (n + 1)]
    have hRight : (M.complex.d n (n + 1) ≫ g.f (n + 1)) ≫ πN₁ = πM₀ ≫ (dM ≫ a₁) := by
      rw [Category.assoc, ← h₁, ← Category.assoc, ← hM, Category.assoc]
    apply (cancel_epi ((projection M k).f n)).1
    exact Eq.trans hLeft hRight)

/-- The finite cochain map has precisely its original coefficient components. -/
@[simp]
theorem map_f (k : ℕ) (n : ℤ) : (map f M N g hg k).f n = termMap f p n k := rfl

/-- The constructed finite cochain map is the actual quotient of the original full-model map. -/
@[reassoc]
theorem projection_map (k : ℕ) :
    projection M k ≫ map f M N g hg k = g ≫ projection N k := by
  apply HomologicalComplex.hom_ext
  intro n
  exact projection_component f M N g hg k n

/-- The actual coefficient maps and the actual column bonding maps form a commuting square. -/
@[reassoc]
theorem map_bonding {k l : ℕ} (h : k ≤ l) :
    map f M N g hg l ≫ bonding N h = bonding M h ≫ map f M N g hg k := by
  apply HomologicalComplex.hom_ext
  intro n
  exact termMap_cut f p n h

section Identity

variable {M}

/-- Any normalized identity witness induces the identity finite-column map. -/
theorem map_id (h : IsNegativeCyclicMap (𝟙 G) p M M (𝟙 M.complex)) (k : ℕ) :
    map (𝟙 G) M M (𝟙 M.complex) h k = 𝟙 (complex M k) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ fun _ => rfl

end Identity

section Composition

variable {K : GradedMixed R} (P : NegativeCyclicModel K p)
    (f' : MixedMap H K) (g' : N.complex ⟶ P.complex)
    (hg' : IsNegativeCyclicMap f' p N P g')

/-- The full product coefficient maps retain the original composite mixed map. -/
theorem fullTermMap_comp :
    GradedMixedCochainModels.termMap f p n ≫ GradedMixedCochainModels.termMap f' p n =
      GradedMixedCochainModels.termMap (mixedComp f f') p n := by
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ fun _ => rfl

include hg hg' in
/-- Composite normalized full-model witnesses retain their literal product normalization. -/
theorem normalized_comp : IsNegativeCyclicMap (mixedComp f f') p M P (g ≫ g') := by
  intro n
  change (g.f n ≫ g'.f n) ≫ (P.termIso n).hom =
    (M.termIso n).hom ≫ GradedMixedCochainModels.termMap (mixedComp f f') p n
  rw [Category.assoc, hg' n, ← Category.assoc, hg n, Category.assoc, fullTermMap_comp]

/-- Iterating coefficient maps gives the original composite finite map at every width. -/
theorem map_comp (k : ℕ) :
    map f M N g hg k ≫ map f' N P g' hg' k =
      map (mixedComp f f') M P (g ≫ g') (normalized_comp f M N g hg P f' g' hg') k := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  exact DFunLike.ext _ _ fun _ => rfl

end Composition

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnMaps
