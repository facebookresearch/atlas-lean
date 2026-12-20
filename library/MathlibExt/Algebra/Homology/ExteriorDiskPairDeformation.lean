/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairSingle
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Deformation onto the mixed tensor complex

The first exterior inclusion and second exterior projection give a chain homotopy between
the identity of the exterior disk pair and its mixed projector. The extreme degrees retract
directly, while the product decomposition supplies the middle homotopy equation.

\(h_0=\Lambda^2(\mathrm{inl}),\quad h_1=\Lambda^2(\mathrm{snd}),
  \quad dh+hd=1-Q\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

local notation "E" => exteriorDiskPair R M N

/-- The exterior section retracts the outgoing differential.

\(\Lambda^2(\mathrm{fst})\circ\Lambda^2(\mathrm{inl})=1\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairOutgoingSection_d :
    exteriorDiskPairOutgoingSection R M N ≫ E.d 1 0 = 𝟙 (E.X 0) := by
  ext x
  apply ULift.ext
  change (map 2 (LinearMap.fst R M N)) ((map 2 (LinearMap.inl R M N)) x.down) = x.down
  rw [← LinearMap.comp_apply, ← map_comp]
  have h : (LinearMap.fst R M N).comp (LinearMap.inl R M N) = LinearMap.id := by
    ext m
    rfl
  rw [h, map_id, LinearMap.id_apply]

/-- The boundary differential is retracted by the second exterior projection.

\(\Lambda^2(\mathrm{snd})\circ\Lambda^2(\mathrm{inr})=1\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPair_d_boundaryRetraction :
    E.d 2 1 ≫ exteriorDiskPairBoundaryRetraction R M N = 𝟙 (E.X 2) := by
  ext x
  apply ULift.ext
  change (map 2 (LinearMap.snd R M N)) ((map 2 (LinearMap.inr R M N)) x.down) = x.down
  rw [← LinearMap.comp_apply, ← map_comp]
  have h : (LinearMap.snd R M N).comp (LinearMap.inr R M N) = LinearMap.id := by
    ext n
    rfl
  rw [h, map_id, LinearMap.id_apply]

private theorem exteriorPower_zero_module_subsingleton :
    Subsingleton (⋀[R]^2 (Fin 0 → M)) := by
  let Z := Fin 0 → M
  let Q := ⋀[R]^2 Z
  have hgen (v : Fin 2 → Z) : ιMulti R 2 v = 0 := by
    apply (ιMulti R 2).map_coord_zero (m := v) (0 : Fin 2)
    funext j
    exact Fin.elim0 j
  have hspan : Submodule.span R (Set.range (ιMulti R 2 : (Fin 2 → Z) → Q)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro x ⟨v, rfl⟩
    exact Submodule.mem_bot.mpr (hgen v)
  have htop : (⊤ : Submodule R Q) ≤ ⊥ := by
    simpa only [ιMulti_span] using hspan
  have hz (x : Q) : x = 0 := Submodule.mem_bot.mp (htop (by trivial))
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- All degrees above the three-term exterior disk pair are zero objects.

\(E_{n+3}=0\).

Source: derived here. -/
theorem exteriorDiskPair_isZero_high (n : ℕ) : IsZero (E.X (n + 3)) := by
  letI := exteriorPower_zero_module_subsingleton R M
  change IsZero (ModuleCat.of R (ULift.{uR} (⋀[R]^2 (Fin 0 → M))))
  exact ModuleCat.isZero_of_subsingleton _

private def exteriorDiskPairDeformationComponent (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel j i) : E.X i ⟶ E.X j := by
  change i + 1 = j at hij
  subst j
  cases i with
  | zero => exact exteriorDiskPairOutgoingSection R M N
  | succ i =>
    cases i with
    | zero => exact exteriorDiskPairBoundaryRetraction R M N
    | succ i => exact 0

private theorem exteriorDiskPair_nullHomotopicMap_eq :
    Homotopy.nullHomotopicMap' (exteriorDiskPairDeformationComponent R M N) =
      𝟙 E - exteriorDiskPairChainProjector R M N := by
  apply HomologicalComplex.hom_ext
  intro i
  change (Homotopy.nullHomotopicMap' (exteriorDiskPairDeformationComponent R M N)).f i =
    𝟙 (E.X i) - (exteriorDiskPairChainProjector R M N).f i
  cases i with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
      (by intro l h; change l + 1 = 0 at h; omega),
      exteriorDiskPairChainProjector_f_of_ne R M N 0 (by decide)]
    simpa only [exteriorDiskPairDeformationComponent, sub_zero] using
      exteriorDiskPairOutgoingSection_d R M N
  | succ i =>
    cases i with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f
        (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
        (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
        exteriorDiskPairChainProjector_f_one]
      change E.d 1 0 ≫ exteriorDiskPairOutgoingSection R M N +
          exteriorDiskPairBoundaryRetraction R M N ≫ E.d 2 1 =
        𝟙 (E.X 1) -
          (exteriorDiskPairMixedReadout R M N ≫ exteriorDiskPairMixedPoint R M N)
      apply (eq_sub_iff_add_eq).2
      exact exteriorDiskPair_middle_decomposition R M N
    | succ i =>
      cases i with
      | zero =>
        rw [Homotopy.nullHomotopicMap'_f
          (show (ComplexShape.down ℕ).Rel 3 2 from rfl)
          (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
          exteriorDiskPairChainProjector_f_of_ne R M N 2 (by decide)]
        simpa only [exteriorDiskPairDeformationComponent, zero_comp, add_zero, sub_zero] using
          exteriorDiskPair_d_boundaryRetraction R M N
      | succ n =>
        rw [Homotopy.nullHomotopicMap'_f
          (show (ComplexShape.down ℕ).Rel (n + 4) (n + 3) from rfl)
          (show (ComplexShape.down ℕ).Rel (n + 3) (n + 2) from rfl),
          exteriorDiskPairChainProjector_f_of_ne R M N (n + 3) (by omega)]
        simp only [exteriorDiskPairDeformationComponent, comp_zero, zero_comp,
          add_zero, sub_zero]
        exact (exteriorDiskPair_isZero_high R M N n).eq_of_src _ _

/-- The exterior disk-pair identity is homotopic to the mixed chain projector.

\(\mathrm{id}_{E(K)}\simeq Q\).

Source: derived here. -/
def exteriorDiskPairDeformation : Homotopy (𝟙 E) (exteriorDiskPairChainProjector R M N) :=
  (Homotopy.equivSubZero).symm (by
    rw [← exteriorDiskPair_nullHomotopicMap_eq R M N]
    exact Homotopy.nullHomotopy' (exteriorDiskPairDeformationComponent R M N))

/-- The exterior disk pair is chain-homotopy equivalent to its mixed tensor module in
degree one.

\(E(K)\simeq T_{11}[1]\).

Source: derived here. -/
def exteriorDiskPairDeformationEquiv :
    HomotopyEquiv E (exteriorDiskPairSingle R M N) where
  hom := exteriorDiskPairToSingle R M N
  inv := exteriorDiskPairFromSingle R M N
  homotopyHomInvId := (exteriorDiskPairDeformation R M N).symm
  homotopyInvHomId := Homotopy.ofEq (exteriorDiskPairFromSingle_toSingle R M N)

end exteriorPower
