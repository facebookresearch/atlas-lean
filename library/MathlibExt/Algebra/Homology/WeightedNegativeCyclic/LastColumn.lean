/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteExtensions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Pi

/-!
# The actual new weight in an adjacent finite-column extension

Passing from width k to width k+1 adds the original weight p+k in
degree n-2k. Its complex has the original internal differential. Its
last-column injection is a chain map because the incoming mixed term
has zero predecessor and its outgoing mixed term lies outside the
retained width. The native finite bonding kernel is therefore genuinely
isomorphic to this degree-reindexed weight complex.

The short exact sequence and kernel comparison are earned from the
actual single-coordinate injection and finite projection. No associated
graded homology outcome or splitting of the cochain extension is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.LastColumn

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ) (k : ℕ)

/-- The original new weight cell in the actual negative-column degree convention. -/
abbrev cell : ModuleCat.{u} R := (G.weight (p + (k : ℤ))).X (n - 2 * (k : ℤ))

/-- Inject the actual new weight cell into the last retained finite coordinate. -/
def inject : cell G p n k ⟶ FiniteColumns.term G p n (k + 1) := ModuleCat.ofHom
  (LinearMap.single R (fun i : Fin (k + 1) =>
    (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ))) (Fin.last k))

/-- Read the actual last finite coordinate. This is only a map of terms. -/
def read : FiniteColumns.term G p n (k + 1) ⟶ cell G p n k :=
  ModuleCat.ofHom (LinearMap.proj (Fin.last k) :
    FiniteColumns.Coefficients G p n (k + 1) →ₗ[R] cell G p n k)

/-- The new-cell injection has its actual degreewise last-coordinate retraction. -/
@[reassoc (attr := simp)]
theorem inject_read : inject G p n k ≫ read G p n k = 𝟙 _ := by
  apply ModuleCat.hom_ext
  let F (i : Fin (k + 1)) : Type u := cell G p n i.val
  exact LinearMap.proj_comp_single_same R F (Fin.last k)

/-- The new cell is killed by the original finite bonding projection. -/
@[reassoc (attr := simp)]
theorem inject_cut : inject G p n k ≫ cut G p n (Nat.le_succ k) = 0 := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  refine funext fun (i : Fin k) => ?_
  let j : Fin (k + 1) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_succ k)⟩
  have hj : j ≠ Fin.last k := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = k at hv
    exact (Nat.ne_of_lt i.isLt) hv
  let F (i : Fin (k + 1)) : Type u := cell G p n i.val
  change Pi.single (M := F) (Fin.last k) x j = 0
  exact Pi.single_eq_of_ne (M := F) hj x

/-- An actual finite vector killed by bonding is exactly its new last coordinate. -/
theorem reconstruct (x : FiniteColumns.Coefficients G p n (k + 1))
    (hx : cut G p n (Nat.le_succ k) x = 0) : inject G p n k (read G p n k x) = x := by
  let F (i : Fin (k + 1)) : Type u := cell G p n i.val
  let y : F (Fin.last k) := (read G p n k).hom x
  funext i
  change Pi.single (M := F) (Fin.last k) y i = x i
  by_cases hi : i = Fin.last k
  · subst i
    exact Eq.trans (Pi.single_eq_same (M := F) (Fin.last k) y) (show y = x (Fin.last k) from rfl)
  · have hval : i.val ≠ k := fun hv => hi (Fin.ext hv)
    have hlt : i.val < k := by have := i.isLt; omega
    have hzero := congrArg
      (fun z : FiniteColumns.Coefficients G p n k => z ⟨i.val, hlt⟩) hx
    change x i = 0 at hzero
    exact Eq.trans (Pi.single_eq_of_ne (M := F) hi y) hzero.symm

/-- The actual single-cell/large-prefix/small-prefix term short complex. -/
def termSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (inject G p n k) (cut G p n (Nat.le_succ k)) (inject_cut G p n k)

/-- The original last-coordinate map and finite bonding projection form an earned term SES. -/
theorem termSequence_shortExact : (termSequence G p n k).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (inject G p n k) (cut G p n (Nat.le_succ k))
    intro x
    constructor
    · intro hx
      exact ⟨read G p n k x, reconstruct G p n k x hx⟩
    · rintro ⟨y, rfl⟩
      have hzero := congrArg (fun a : cell G p n k ⟶ FiniteColumns.term G p n k => a.hom y)
        (inject_cut G p n k)
      exact hzero.trans (by simp only [ModuleCat.hom_zero, LinearMap.zero_apply])
  mono_f := by
    change Mono (inject G p n k)
    apply (ModuleCat.mono_iff_injective _).2
    intro x y hxy
    have hread (z : cell G p n k) : (read G p n k).hom ((inject G p n k).hom z) = z :=
      congrArg (fun a : cell G p n k ⟶ cell G p n k => a.hom z) (inject_read G p n k)
    have h := congrArg (fun z : FiniteColumns.term G p n (k + 1) => (read G p n k).hom z) hxy
    exact (hread x).symm.trans (h.trans (hread y))
  epi_g := inferInstanceAs (Epi (cut G p n (Nat.le_succ k)))

/-- The new-weight cochain complex has its original internal differential in degrees n-2k. -/
def layer : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => cell G p n k)
    (fun n => (G.weight (p + (k : ℤ))).d (n - 2 * (k : ℤ)) (n + 1 - 2 * (k : ℤ)))
    (fun _ => HomologicalComplex.d_comp_d _ _ _ _)

/-- The new last-column injection commutes with the original finite mixed differential. -/
theorem inject_differential :
    inject G p n k ≫ FiniteColumns.differential G p n (k + 1) =
      (G.weight (p + (k : ℤ))).d (n - 2 * (k : ℤ)) (n + 1 - 2 * (k : ℤ)) ≫
        inject G p (n + 1) k := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let F₀ (i : Fin (k + 1)) : Type u := cell G p n i.val
  let F₁ (i : Fin (k + 1)) : Type u := cell G p (n + 1) i.val
  let y : GradedMixedCochainModels.Coefficients G p n :=
    (FiniteColumns.extend G p n (k + 1)).hom ((inject G p n k).hom x)
  have hy (i : Fin (k + 1)) : y i.val = Pi.single (M := F₀) (Fin.last k) x i := by
    change (if h : i.val < k + 1 then Pi.single (M := F₀) (Fin.last k) x ⟨i.val, h⟩ else 0) =
      Pi.single (M := F₀) (Fin.last k) x i
    simp only [dite_eq_left i.isLt]
  have hIncoming (i : ℕ) (hi : i < k + 1) : incoming G p n i y = 0 := by
    cases i with
    | zero =>
      change (0 : GradedMixedCochainModels.Coefficients G p n →ₗ[R]
        (G.weight (p + (0 : ℤ))).X (n + 1 - 2 * 0)) y = 0
      exact LinearMap.zero_apply y
    | succ j =>
      have hj : j < k := by omega
      let j' : Fin (k + 1) := ⟨j, by omega⟩
      have hj' : j' ≠ Fin.last k := by
        intro h
        have hval := congrArg Fin.val h
        change j = k at hval
        exact (Nat.ne_of_lt hj) hval
      have hzero : y j = 0 := Eq.trans (hy j') (Pi.single_eq_of_ne (M := F₀) hj' x)
      let t := (G.epsilon (p + (j : ℤ))).v
        (n - 2 * (j : ℤ)) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)
      let c : (G.weight ((p + (j : ℤ)) + 1)).X
          (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) ⟶
          (G.weight (p + ((j + 1 : ℕ) : ℤ))).X
          (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) :=
        eqToHom (by congr 2; omega)
      change c.hom (t.hom (y j)) = 0
      simp only [hzero, map_zero]
  let d (i : Fin (k + 1)) : F₀ i →ₗ[R] F₁ i :=
    ((G.weight (p + (i.val : ℤ))).d (n - 2 * (i.val : ℤ)) (n + 1 - 2 * (i.val : ℤ))).hom
  refine funext fun (i : Fin (k + 1)) => ?_
  change d i (y i.val) + incoming G p n i.val y =
    Pi.single (M := F₁) (Fin.last k) (d (Fin.last k) x) i
  rw [hIncoming i.val i.isLt, add_zero, hy i]
  exact Pi.apply_single (M := F₀) (N := F₁) (fun j z => d j z)
    (fun j => (d j).map_zero) (Fin.last k) x i

variable {G p} (M : NegativeCyclicModel G p)

/-- The actual new-weight complex injects as a cochain map into the next finite stage. -/
def injection (k : ℕ) : layer G p k ⟶ complex M (k + 1) :=
  CochainComplex.ofHom (fun n => inject G p n k) (fun n => by
    simp only [FiniteColumns.complex, layer, CochainComplex.of_d]
    exact inject_differential G p n k)

/-- The actual new-weight injection is killed by the original cochain bonding map. -/
@[reassoc]
theorem injection_bonding (k : ℕ) : injection M k ≫ bonding M (Nat.le_succ k) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  exact inject_cut G p n k

/-- The original new-weight/next-stage/current-stage cochain extension. -/
def sequence (k : ℕ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (injection M k) (bonding M (Nat.le_succ k)) (injection_bonding M k)

/-- The actual adjacent cochain extension is short exact in every original degree. -/
theorem sequence_shortExact (k : ℕ) : (sequence M k).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  exact termSequence_shortExact G p n k

/-- The adjacent finite bonding kernel is the new weight with its original degree shift. -/
def kernelIso (k : ℕ) : layer G p k ≅ FiniteExtensions.interval M (Nat.le_succ k) :=
  (sequence_shortExact M k).fIsKernel.conePointUniqueUpToIso
    (limit.isLimit (parallelPair (bonding M (Nat.le_succ k)) 0))

/-- The earned kernel comparison has the actual new-weight injection into the next finite stage. -/
@[reassoc]
theorem kernelIso_inclusion (k : ℕ) :
    (kernelIso M k).hom ≫ FiniteExtensions.inclusion M (Nat.le_succ k) = injection M k :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.LastColumn
