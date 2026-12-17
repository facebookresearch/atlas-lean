/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeCycleBoundaryStages

/-!
# Morphisms of cycle and boundary stages

A morphism of spectral sequences induces maps on the cycle and boundary
stages. These maps commute with the inclusions into the initial page and the
projections to the successive pages. The stage maps preserve identities and
composition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E F G : SpectralSequence C c r₀}

/-- A native stage map preserves both the original initial-page inclusion and
the original projection to the actual finite page. -/
structure NativeStageMap (φ : E ⟶ F) (pq : κ) (k : ℕ) where
  hom : (nativeStage E pq k).Z ⟶ (nativeStage F pq k).Z
  inclusion_comm : hom ≫ (nativeStage F pq k).inclusion =
    (nativeStage E pq k).inclusion ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq
  projection_comm : hom ≫ (nativeStage F pq k).projection =
    (nativeStage E pq k).projection ≫ (φ.hom (r₀ + (k : ℤ)) (by omega)).f pq

/-- Native page maps and their actual successor compatibility determine the
map on every finite cycle stage. -/
def nativeStageMap (φ : E ⟶ F) (pq : κ) : ∀ k, NativeStageMap φ pq k
  | 0 =>
    { hom := (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq
      inclusion_comm := by simp only [nativeStage, Category.comp_id, Category.id_comp]
      projection_comm := by simp only [nativeStage, Category.comp_id, Category.id_comp] }
  | k + 1 =>
    let s := nativeStageMap φ pq k
    let K := E.page (r₀ + (k : ℤ)) (by omega)
    let L := F.page (r₀ + (k : ℤ)) (by omega)
    let a := φ.hom (r₀ + (k : ℤ)) (by omega)
    let u := pullback.map (nativeStage E pq k).projection (K.iCycles pq)
      (nativeStage F pq k).projection (L.iCycles pq)
      s.hom (HomologicalComplex.cyclesMap a pq) (a.f pq)
      s.projection_comm.symm (HomologicalComplex.cyclesMap_i a pq).symm
    { hom := u
      inclusion_comm := by
        change u ≫ (pullback.fst _ _ ≫ (nativeStage F pq k).inclusion) =
          (pullback.fst _ _ ≫ (nativeStage E pq k).inclusion) ≫
            (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq
        simp only [u, pullback.map, pullback.lift_fst_assoc, Category.assoc,
          s.inclusion_comm]
      projection_comm := by
        change u ≫ (pullback.snd _ _ ≫ L.homologyπ pq ≫
            (F.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) pq
              (by omega) (by omega)).hom) =
          (pullback.snd _ _ ≫ K.homologyπ pq ≫
            (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) pq
              (by omega) (by omega)).hom) ≫
                (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f pq
        simp only [u, pullback.map, pullback.lift_snd_assoc, Category.assoc]
        rw [← HomologicalComplex.homologyπ_naturality_assoc]
        rw [φ.comm (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) pq
          (by omega) (by omega)] }

/-- The induced map of cycle stages commutes with the inclusions into the initial pages. -/
@[reassoc (attr := simp)]
theorem nativeStageMap_inclusion (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    (nativeStageMap φ pq k).hom ≫ (nativeStage F pq k).inclusion =
      (nativeStage E pq k).inclusion ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq :=
  (nativeStageMap φ pq k).inclusion_comm

/-- The induced map of cycle stages commutes with the projections to the pages at offset `k`. -/
@[reassoc (attr := simp)]
theorem nativeStageMap_projection (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    (nativeStageMap φ pq k).hom ≫ (nativeStage F pq k).projection =
      (nativeStage E pq k).projection ≫ (φ.hom (r₀ + (k : ℤ)) (by omega)).f pq :=
  (nativeStageMap φ pq k).projection_comm

/-- Stage maps preserve the original native identity page maps. -/
@[simp]
theorem nativeStageMap_id (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeStageMap (𝟙 E) pq k).hom = 𝟙 _ := by
  apply (cancel_mono (nativeStage E pq k).inclusion).1
  simp only [nativeStageMap_inclusion, SpectralSequence.id_hom, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- Stage maps preserve ordered composition of original native spectral-sequence maps. -/
@[simp]
theorem nativeStageMap_comp (φ : E ⟶ F) (ψ : F ⟶ G) (pq : κ) (k : ℕ) :
    (nativeStageMap (φ ≫ ψ) pq k).hom =
      (nativeStageMap φ pq k).hom ≫ (nativeStageMap ψ pq k).hom := by
  apply (cancel_mono (nativeStage G pq k).inclusion).1
  simp only [Category.assoc, nativeStageMap_inclusion, SpectralSequence.comp_hom,
    HomologicalComplex.comp_f]
  exact (nativeStageMap_inclusion_assoc φ pq k
    ((ψ.hom (r₀ + (0 : ℕ)) (by omega)).f pq)).symm

/-- The actual finite-boundary map is the native kernel map of the original stage projections. -/
def nativeBoundaryMap (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    kernel (nativeStage E pq k).projection ⟶ kernel (nativeStage F pq k).projection :=
  kernel.map _ _ (nativeStageMap φ pq k).hom
    ((φ.hom (r₀ + (k : ℤ)) (by omega)).f pq) (nativeStageMap_projection φ pq k).symm

/-- The induced map of boundary kernels commutes with the inclusions into the initial pages. -/
@[reassoc (attr := simp)]
theorem nativeBoundaryMap_inclusion (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeBoundaryMap φ pq k ≫ kernel.ι (nativeStage F pq k).projection ≫
        (nativeStage F pq k).inclusion =
      (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion) ≫
        (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq := by
  have hKernel : nativeBoundaryMap φ pq k ≫ kernel.ι (nativeStage F pq k).projection =
      kernel.ι (nativeStage E pq k).projection ≫ (nativeStageMap φ pq k).hom := by
    have hZero : (kernel.ι (nativeStage E pq k).projection ≫ (nativeStageMap φ pq k).hom) ≫
        (nativeStage F pq k).projection = 0 := by
      rw [Category.assoc, nativeStageMap_projection, ← Category.assoc, kernel.condition, zero_comp]
    change kernel.lift (nativeStage F pq k).projection
        (kernel.ι (nativeStage E pq k).projection ≫ (nativeStageMap φ pq k).hom) hZero ≫
        kernel.ι (nativeStage F pq k).projection = _
    exact kernel.lift_ι _ _ hZero
  rw [← Category.assoc (nativeBoundaryMap φ pq k)
    (kernel.ι (nativeStage F pq k).projection) (nativeStage F pq k).inclusion, hKernel]
  simp only [Category.assoc, nativeStageMap_inclusion]

/-- A native stage map gives the actual map of the cycle subobjects' underlying objects. -/
def nativeCyclesMap (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    (nativeCycles E pq k : C) ⟶ (nativeCycles F pq k : C) :=
  (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
    (nativeStageMap φ pq k).hom ≫
      (Subobject.underlyingIso (nativeStage F pq k).inclusion).inv

/-- The induced map of cycle subobjects commutes with the inclusions into the initial pages. -/
@[reassoc (attr := simp)]
theorem nativeCyclesMap_arrow (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeCyclesMap φ pq k ≫ (nativeCycles F pq k).arrow =
      (nativeCycles E pq k).arrow ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq := by
  let jF := (nativeStage F pq k).inclusion
  have hCancel : (Subobject.underlyingIso jF).inv ≫
      (Subobject.underlyingIso jF).hom ≫ jF = jF :=
    Iso.inv_hom_id_assoc (Subobject.underlyingIso jF) jF
  simp only [nativeCyclesMap, nativeCycles, Category.assoc,
    ← Subobject.underlyingIso_hom_comp_eq_mk]
  rw [hCancel, nativeStageMap_inclusion]

/-- The original native boundary kernel map gives the underlying finite-boundary map. -/
def nativeBoundariesMap (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    (nativeBoundaries E pq k : C) ⟶ (nativeBoundaries F pq k : C) :=
  (Subobject.underlyingIso
    (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion)).hom ≫
      nativeBoundaryMap φ pq k ≫
        (Subobject.underlyingIso
          (kernel.ι (nativeStage F pq k).projection ≫ (nativeStage F pq k).inclusion)).inv

/-- The induced map of boundary subobjects commutes with the inclusions into the initial pages. -/
@[reassoc (attr := simp)]
theorem nativeBoundariesMap_arrow (φ : E ⟶ F) (pq : κ) (k : ℕ) :
    nativeBoundariesMap φ pq k ≫ (nativeBoundaries F pq k).arrow =
      (nativeBoundaries E pq k).arrow ≫ (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq := by
  let jF := kernel.ι (nativeStage F pq k).projection ≫ (nativeStage F pq k).inclusion
  have hCancel : (Subobject.underlyingIso jF).inv ≫
      (Subobject.underlyingIso jF).hom ≫ jF = jF :=
    Iso.inv_hom_id_assoc (Subobject.underlyingIso jF) jF
  simp only [nativeBoundariesMap, nativeBoundaries, Category.assoc,
    ← Subobject.underlyingIso_hom_comp_eq_mk]
  rw [hCancel, nativeBoundaryMap_inclusion]
  simp only [Category.assoc]

end CategoryTheory.SpectralSequence
