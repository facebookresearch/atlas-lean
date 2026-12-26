/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- AI-assisted original formalization; responsible human author: @toskua.
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import MathlibExt.RepresentationTheory.Continuous.DiscreteTopFunctor
public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Topology.CompactOpen
public import Mathlib.Data.List.OfFn

/-!
# Homogeneous and inhomogeneous cochains in arbitrary degree

For a discrete group and a discretely realized coefficient
representation, this file constructs the standard arbitrary-degree
homogenization and inhomogenization equivalence.  The homogeneous coordinates
are related to inhomogeneous coordinates by consecutive quotients; the inverse
uses ordered prefix products.  In degree one the comparison is also natural
for a simultaneous group homomorphism and equivariant coefficient map.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory Representation ContRepresentation

namespace groupCohomology

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable [Group G] [TopologicalSpace G] [DiscreteTopology G]


/-! ### Iterated continuous functions -/

/-- Curry an `n`-variable function into the iterated continuous-map carrier
of the continuous standard resolution. -/
noncomputable def finiteDiscreteResolutionCurry (A : Rep k G) :
    (n : ℕ) → ((Fin n → G) → A) →
      ↥(TopRep.resolutionX A.discreteTopRep n)
  | 0, f => f Fin.elim0
  | n + 1, f =>
      ⟨fun g => finiteDiscreteResolutionCurry A n (fun v => f (Fin.cons g v)),
        continuous_of_discreteTopology⟩

/-- Evaluate an iterated continuous-map carrier on an `n`-tuple. -/
def finiteDiscreteResolutionUncurry (A : Rep k G) :
    (n : ℕ) → ↥(TopRep.resolutionX A.discreteTopRep n) →
      ((Fin n → G) → A)
  | 0, a, _ => a
  | n + 1, f, v => finiteDiscreteResolutionUncurry A n (f (v 0)) (Fin.tail v)

@[simp]
theorem finiteDiscreteResolutionUncurry_curry (A : Rep k G) :
    ∀ (n : ℕ) (f : (Fin n → G) → A),
      finiteDiscreteResolutionUncurry A n
        (finiteDiscreteResolutionCurry A n f) = f
  | 0, f => by
      funext v
      exact congrArg f (Subsingleton.elim _ _)
  | n + 1, f => by
      funext v
      change finiteDiscreteResolutionUncurry A n
          (finiteDiscreteResolutionCurry A n (fun w => f (Fin.cons (v 0) w)))
            (Fin.tail v) = f v
      rw [finiteDiscreteResolutionUncurry_curry]
      exact congrArg f (Fin.cons_self_tail v)

@[simp]
theorem finiteDiscreteResolutionCurry_uncurry (A : Rep k G) :
    ∀ (n : ℕ) (f : ↥(TopRep.resolutionX A.discreteTopRep n)),
      finiteDiscreteResolutionCurry A n
        (finiteDiscreteResolutionUncurry A n f) = f
  | 0, f => rfl
  | n + 1, f => by
      apply ContinuousMap.ext
      intro g
      exact finiteDiscreteResolutionCurry_uncurry A n (f g)

theorem finiteDiscreteResolutionCurry_add (A : Rep k G) :
    ∀ (n : ℕ) (f g : (Fin n → G) → A),
      finiteDiscreteResolutionCurry A n (f + g) =
        finiteDiscreteResolutionCurry A n f + finiteDiscreteResolutionCurry A n g
  | 0, f, g => rfl
  | n + 1, f, g => by
      apply ContinuousMap.ext
      intro x
      exact finiteDiscreteResolutionCurry_add A n
        (fun v => f (Fin.cons x v)) (fun v => g (Fin.cons x v))

theorem finiteDiscreteResolutionCurry_smul (A : Rep k G) :
    ∀ (n : ℕ) (r : k) (f : (Fin n → G) → A),
      finiteDiscreteResolutionCurry A n (r • f) =
        r • finiteDiscreteResolutionCurry A n f
  | 0, r, f => rfl
  | n + 1, r, f => by
      apply ContinuousMap.ext
      intro x
      exact finiteDiscreteResolutionCurry_smul A n r (fun v => f (Fin.cons x v))

/-- Currying and evaluation give a linear equivalence with the iterated
continuous-map carrier. -/
noncomputable def finiteDiscreteResolutionLinearEquiv (A : Rep k G) (n : ℕ) :
    ((Fin n → G) → A) ≃ₗ[k]
      ↥(TopRep.resolutionX A.discreteTopRep n) where
  toFun := finiteDiscreteResolutionCurry A n
  invFun := finiteDiscreteResolutionUncurry A n
  left_inv := finiteDiscreteResolutionUncurry_curry A n
  right_inv := finiteDiscreteResolutionCurry_uncurry A n
  map_add' := finiteDiscreteResolutionCurry_add A n
  map_smul' := finiteDiscreteResolutionCurry_smul A n

@[simp]
theorem finiteDiscreteResolutionUncurry_sub (A : Rep k G) (n : ℕ)
    (f g : ↥(TopRep.resolutionX A.discreteTopRep n)) :
    finiteDiscreteResolutionUncurry A n (f - g) =
      finiteDiscreteResolutionUncurry A n f -
        finiteDiscreteResolutionUncurry A n g :=
  (finiteDiscreteResolutionLinearEquiv A n).symm.map_sub f g

/-- Evaluation of the diagonal action on an iterated continuous function. -/
theorem finiteDiscreteResolutionUncurry_action (A : Rep k G) :
    ∀ (n : ℕ) (g : G)
      (f : ↥(TopRep.resolutionX A.discreteTopRep n))
      (v : Fin n → G),
      finiteDiscreteResolutionUncurry A n
          ((TopRep.resolutionX A.discreteTopRep n).ρ g f) v =
        A.ρ g (finiteDiscreteResolutionUncurry A n f (fun i => g⁻¹ * v i))
  | 0, g, f, v => by
      change A.ρ g f = A.ρ g f
      rfl
  | n + 1, g, f, v => by
      change finiteDiscreteResolutionUncurry A n
          ((TopRep.resolutionX A.discreteTopRep n).ρ g
            (f (g⁻¹ * v 0))) (Fin.tail v) = _
      rw [finiteDiscreteResolutionUncurry_action]
      rfl

/-- Evaluation of the homogeneous differential as the alternating sum of
coordinate deletions. -/
theorem finiteDiscreteResolutionUncurry_d (A : Rep k G) :
    ∀ (n : ℕ) (f : ↥(TopRep.resolution'X A.discreteTopRep n))
      (x : Fin (n + 2) → G),
      finiteDiscreteResolutionUncurry A (n + 2)
          ((TopRep.d A.discreteTopRep (n + 1)).hom f) x =
        ∑ j : Fin (n + 2),
          (-1 : k) ^ (j : ℕ) •
            finiteDiscreteResolutionUncurry A (n + 1) f
              (fun i => x (j.succAbove i))
  | 0, f, x => by
      rw [TopRep.hom_d_succ]
      change f (x 1) - f (x 0) = _
      rw [Fin.sum_univ_two]
      simp only [finiteDiscreteResolutionUncurry]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        Fin.zero_succAbove, Fin.one_succAbove_zero]
      change f (x 1) - f (x 0) =
        (1 : k) • f (x 1) + (-1 : k) • f (x 0)
      rw [one_smul k, neg_one_smul k, sub_eq_add_neg]
  | n + 1, f, x => by
      rw [TopRep.hom_d_succ]
      simp only [ContIntertwiningMap.sub_apply,
        ContRepresentation.coind₁ι_toFun,
        ContRepresentation.coind₁Map_toFun]
      rw [finiteDiscreteResolutionUncurry_sub]
      change finiteDiscreteResolutionUncurry A (n + 2) f (Fin.tail x) -
          finiteDiscreteResolutionUncurry A (n + 2)
            ((TopRep.d A.discreteTopRep (n + 1)).hom (f (x 0)))
            (Fin.tail x) = _
      rw [finiteDiscreteResolutionUncurry_d]
      have hhead :
          (-1 : k) ^ ((0 : Fin (n + 3)) : ℕ) •
              finiteDiscreteResolutionUncurry A (n + 2) f
                (fun i => x ((0 : Fin (n + 3)).succAbove i)) =
            finiteDiscreteResolutionUncurry A (n + 2) f (Fin.tail x) := by
        simp
        congr 1
      have hterm (j : Fin (n + 2)) :
          finiteDiscreteResolutionUncurry A (n + 2) f
              (fun i => x (j.succ.succAbove i)) =
            finiteDiscreteResolutionUncurry A (n + 1) (f (x 0))
              (fun i => Fin.tail x (j.succAbove i)) := by
        change finiteDiscreteResolutionUncurry A (n + 1)
            (f (x (j.succ.succAbove 0)))
            (Fin.tail (fun i => x (j.succ.succAbove i))) = _
        congr 1
        funext i
        exact congrArg x (Fin.succ_succAbove_succ j i)
      have hsum :
          -(∑ j : Fin (n + 2),
              (-1 : k) ^ (j : ℕ) •
                finiteDiscreteResolutionUncurry A (n + 1) (f (x 0))
                  (fun i => Fin.tail x (j.succAbove i))) =
            ∑ j : Fin (n + 2),
              (-1 : k) ^ (j.succ : ℕ) •
                finiteDiscreteResolutionUncurry A (n + 2) f
                  (fun i => x (j.succ.succAbove i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hterm]
        simp [pow_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [hhead, ← hsum]
      exact sub_eq_add_neg _ _

/-! ### Coordinate changes -/

/-- Consecutive quotients of a homogeneous `(n+1)`-tuple. -/
def homogeneousDifferences {n : ℕ} (x : Fin (n + 1) → G) : Fin n → G :=
  fun i => (x i.castSucc)⁻¹ * x i.succ

/-- The ordered prefix product giving homogeneous vertices from an
inhomogeneous tuple. -/
def inhomogeneousVertices {n : ℕ} (g : Fin n → G) : Fin (n + 1) → G :=
  fun i =>
    (List.ofFn fun j : Fin i.val =>
      g ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ i.isLt)⟩).prod

omit [TopologicalSpace G] [DiscreteTopology G] in
@[simp]
theorem inhomogeneousVertices_zero {n : ℕ} (g : Fin n → G) :
    inhomogeneousVertices g 0 = 1 := by
  simp [inhomogeneousVertices]

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem inhomogeneousVertices_succ {n : ℕ} (g : Fin n → G)
    (i : Fin n) :
    inhomogeneousVertices g i.succ =
      inhomogeneousVertices g i.castSucc * g i := by
  simp only [inhomogeneousVertices]
  rw [List.ofFn_succ', List.prod_concat]
  congr 1

omit [TopologicalSpace G] [DiscreteTopology G] in
@[simp]
theorem homogeneousDifferences_inhomogeneousVertices {n : ℕ}
    (g : Fin n → G) :
    homogeneousDifferences (inhomogeneousVertices g) = g := by
  funext i
  rw [homogeneousDifferences, inhomogeneousVertices_succ]
  simp

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Prefix products of consecutive quotients reconstruct a homogeneous tuple
after normalizing its first vertex to one. -/
theorem inhomogeneousVertices_homogeneousDifferences {n : ℕ}
    (x : Fin (n + 1) → G) (i : Fin (n + 1)) :
    x 0 * inhomogeneousVertices (homogeneousDifferences x) i = x i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
      rw [inhomogeneousVertices_succ, ← mul_assoc, ih]
      simp [homogeneousDifferences]

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem homogeneousDifferences_delete_zero {n : ℕ}
    (x : Fin (n + 2) → G) :
    homogeneousDifferences (fun i => x ((0 : Fin (n + 2)).succAbove i)) =
      Fin.tail (homogeneousDifferences x) := by
  funext i
  rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem homogeneousDifferences_delete_succ {n : ℕ}
    (x : Fin (n + 2) → G) (j : Fin (n + 1)) :
    homogeneousDifferences (fun i => x (j.succ.succAbove i)) =
      Fin.contractNth j (fun a b : G => a * b)
        (homogeneousDifferences x) := by
  funext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hij]
    simp only [homogeneousDifferences]
    have hle₀ : i.castSucc ≤ j :=
      Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hij)
    have hle₁ : i.succ ≤ j :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
    rw [Fin.succAbove_succ_of_le j i.castSucc hle₀,
      Fin.succAbove_succ_of_le j i.succ hle₁]
    rfl
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ hij]
    simp only [homogeneousDifferences]
    have hle : i.castSucc ≤ j :=
      Fin.le_iff_val_le_val.mpr (Nat.le_of_eq hij)
    have hlt : j < i.succ :=
      Fin.lt_def.mpr (by rw [← hij]; exact Nat.lt_succ_self _)
    rw [Fin.succAbove_succ_of_le j i.castSucc hle,
      Fin.succAbove_succ_of_lt j i.succ hlt]
    rw [Fin.succ_castSucc]
    group
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hij]
    simp only [homogeneousDifferences]
    have hlt₀ : j < i.castSucc :=
      Fin.lt_def.mpr hij
    have hlt₁ : j < i.succ :=
      Fin.lt_def.mpr (lt_trans hij (Nat.lt_succ_self _))
    rw [Fin.succAbove_succ_of_lt j i.castSucc hlt₀,
      Fin.succAbove_succ_of_lt j i.succ hlt₁]
    rfl

/-! ### Arbitrary-degree cochain equivalence -/

/-- Homogenization of an arbitrary inhomogeneous cochain. -/
noncomputable def homogenize (A : Rep k G) (n : ℕ)
    (c : (Fin n → G) → A) :
    (TopRep.homogeneousCochains A.discreteTopRep).X n := by
  let h : ↥(TopRep.resolution'X A.discreteTopRep n) :=
    finiteDiscreteResolutionCurry A (n + 1) fun x =>
      A.ρ (x 0) (c (homogeneousDifferences x))
  refine ⟨h, ?_⟩
  intro g
  apply (finiteDiscreteResolutionLinearEquiv A (n + 1)).symm.injective
  change finiteDiscreteResolutionUncurry A (n + 1)
      ((A.discreteTopRep.resolution'X n).ρ g h) =
    finiteDiscreteResolutionUncurry A (n + 1) h
  funext x
  rw [finiteDiscreteResolutionUncurry_action]
  dsimp only [h]
  simp only [finiteDiscreteResolutionUncurry_curry]
  have hhead : g * (g⁻¹ * x 0) = x 0 := by group
  calc
    A.ρ g
        (A.ρ (g⁻¹ * x 0)
          (c (homogeneousDifferences (fun i => g⁻¹ * x i)))) =
      A.ρ (g * (g⁻¹ * x 0))
        (c (homogeneousDifferences (fun i => g⁻¹ * x i))) :=
        (DFunLike.congr_fun (map_mul A.ρ g (g⁻¹ * x 0)) _).symm
    _ = A.ρ (x 0)
        (c (homogeneousDifferences (fun i => g⁻¹ * x i))) := by rw [hhead]
    _ = A.ρ (x 0) (c (homogeneousDifferences x)) := by
      congr 2
      funext i
      simp [homogeneousDifferences]

/-- Evaluation formula for arbitrary-degree homogenization. -/
@[simp]
theorem finiteDiscreteResolutionUncurry_homogenize (A : Rep k G) (n : ℕ)
    (c : (Fin n → G) → A) (x : Fin (n + 1) → G) :
    finiteDiscreteResolutionUncurry A (n + 1) (homogenize A n c).val x =
      A.ρ (x 0) (c (homogeneousDifferences x)) := by
  unfold homogenize
  dsimp only
  rw [finiteDiscreteResolutionUncurry_curry]

/-- Inhomogenization by evaluation on ordered prefix products. -/
def inhomogenize (A : Rep k G) (n : ℕ)
    (f : (TopRep.homogeneousCochains A.discreteTopRep).X n)
    (g : Fin n → G) : A :=
  finiteDiscreteResolutionUncurry A (n + 1) f.val (inhomogeneousVertices g)

@[simp]
theorem inhomogenize_homogenize (A : Rep k G) (n : ℕ)
    (c : (Fin n → G) → A) :
    inhomogenize A n (homogenize A n c) = c := by
  funext g
  simp [inhomogenize]

@[simp]
theorem homogenize_inhomogenize (A : Rep k G) (n : ℕ)
    (f : (TopRep.homogeneousCochains A.discreteTopRep).X n) :
    homogenize A n (inhomogenize A n f) = f := by
  apply Subtype.ext
  apply (finiteDiscreteResolutionLinearEquiv A (n + 1)).symm.injective
  funext x
  change finiteDiscreteResolutionUncurry A (n + 1)
      (homogenize A n (inhomogenize A n f)).val x =
    finiteDiscreteResolutionUncurry A (n + 1) f.val x
  rw [finiteDiscreteResolutionUncurry_homogenize]
  change A.ρ (x 0)
      (finiteDiscreteResolutionUncurry A (n + 1) f.val
        (inhomogeneousVertices (homogeneousDifferences x))) = _
  have hinv := (ContRepresentation.mem_invariants
    (π := (A.discreteTopRep.resolution'X n).ρ) f.val).mp f.property (x 0)
  have hvalue := congrArg
    (fun q => finiteDiscreteResolutionUncurry A (n + 1) q x) hinv
  rw [finiteDiscreteResolutionUncurry_action] at hvalue
  rw [← hvalue]
  congr 2
  funext i
  have hrec := inhomogeneousVertices_homogeneousDifferences x i
  exact (eq_inv_mul_iff_mul_eq.mpr hrec)

/-- The arbitrary-degree homogenization/inhomogenization linear equivalence. -/
noncomputable def homogeneousLinearEquiv (A : Rep k G) (n : ℕ) :
    ((Fin n → G) → A) ≃ₗ[k]
      (TopRep.homogeneousCochains A.discreteTopRep).X n where
  toFun := homogenize A n
  invFun := inhomogenize A n
  left_inv := inhomogenize_homogenize A n
  right_inv := homogenize_inhomogenize A n
  map_add' c d := by
    apply Subtype.ext
    unfold homogenize
    dsimp only
    change finiteDiscreteResolutionCurry A (n + 1)
        (fun x => A.ρ (x 0) ((c + d) (homogeneousDifferences x))) =
      finiteDiscreteResolutionCurry A (n + 1)
          (fun x => A.ρ (x 0) (c (homogeneousDifferences x))) +
        finiteDiscreteResolutionCurry A (n + 1)
          (fun x => A.ρ (x 0) (d (homogeneousDifferences x)))
    rw [← finiteDiscreteResolutionCurry_add]
    congr 1
    funext x
    simp
  map_smul' r c := by
    apply Subtype.ext
    unfold homogenize
    dsimp only
    change finiteDiscreteResolutionCurry A (n + 1)
        (fun x => A.ρ (x 0) ((r • c) (homogeneousDifferences x))) =
      r • finiteDiscreteResolutionCurry A (n + 1)
        (fun x => A.ρ (x 0) (c (homogeneousDifferences x)))
    rw [← finiteDiscreteResolutionCurry_smul]
    congr 1
    funext x
    simp

/-! ### Differential compatibility -/

/-- Arbitrary-degree homogenization intertwines the inhomogeneous and
homogeneous differentials. -/
theorem homogenize_d (A : Rep k G) (n : ℕ)
    (c : (Fin n → G) → A) :
    ((TopRep.homogeneousCochains A.discreteTopRep).d n (n + 1)).hom
        (homogenize A n c) =
      homogenize A (n + 1)
        (((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom c) := by
  apply Subtype.ext
  apply (finiteDiscreteResolutionLinearEquiv A (n + 2)).symm.injective
  funext x
  change finiteDiscreteResolutionUncurry A (n + 2)
      (((TopRep.homogeneousCochains A.discreteTopRep).d n (n + 1)).hom
        (homogenize A n c)).val x =
    finiteDiscreteResolutionUncurry A (n + 2)
      (homogenize A (n + 1)
        (((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom c)).val x
  rw [TopRep.homogeneousCochains.d_apply,
    finiteDiscreteResolutionUncurry_d,
    finiteDiscreteResolutionUncurry_homogenize,
    groupCohomology.inhomogeneousCochains.d_def,
    inhomogeneousCochains.d_hom_apply]
  simp_rw [finiteDiscreteResolutionUncurry_homogenize]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul,
    homogeneousDifferences_delete_zero,
    homogeneousDifferences_delete_succ]
  rw [map_add, map_sum]
  simp_rw [map_smul]
  congr 1
  calc
    A.ρ (x ((0 : Fin (n + 2)).succAbove 0))
          (c (Fin.tail (homogeneousDifferences x))) =
        A.ρ (x 1) (c (Fin.tail (homogeneousDifferences x))) := by rfl
    _ = A.ρ (x 0 * homogeneousDifferences x 0)
          (c (Fin.tail (homogeneousDifferences x))) := by
      congr 2
      simp [homogeneousDifferences]
    _ = A.ρ (x 0)
          (A.ρ (homogeneousDifferences x 0)
            (c (Fin.tail (homogeneousDifferences x)))) :=
      DFunLike.congr_fun
        (map_mul A.ρ (x 0) (homogeneousDifferences x 0)) _
    _ = A.ρ (x 0)
          (A.ρ (homogeneousDifferences x 0)
            (c (fun i => homogeneousDifferences x i.succ))) := rfl

/-! ### Cycle-level comparison -/

/-- Homogenization on arbitrary-degree cycle objects. -/
noncomputable def homogenizeCycles (A : Rep k G) (n : ℕ)
    (c : groupCohomology.cocycles A n) :
    ContinuousCohomology.cocycles A.discreteTopRep n := by
  let K := TopRep.homogeneousCochains A.discreteTopRep
  let y := homogenize A n ((groupCohomology.inhomogeneousCochains A).iCycles n c)
  let z : TopModuleCat.of k k ⟶ K.X n :=
    TopModuleCat.ofHom (ContinuousLinearMap.toSpanSingleton k y)
  have hy : (K.d n (n + 1)).hom y = 0 := by
    rw [homogenize_d]
    have hc := ConcreteCategory.congr_hom
      ((groupCohomology.inhomogeneousCochains A).iCycles_d n (n + 1)) c
    change ((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom
      (((groupCohomology.inhomogeneousCochains A).iCycles n).hom c) = 0 at hc
    rw [hc]
    change homogeneousLinearEquiv A (n + 1) 0 = 0
    exact map_zero _
  have hz : z ≫ K.d n (n + 1) = 0 := by
    apply ConcreteCategory.hom_ext
    intro r
    change (K.d n (n + 1)).hom (r • y) = 0
    rw [map_smul, hy, smul_zero]
  exact (K.liftCycles z (n + 1) (by simp) hz).hom 1

@[simp]
theorem iCycles_homogenizeCycles (A : Rep k G) (n : ℕ)
    (c : groupCohomology.cocycles A n) :
    (show ContinuousCohomology.cocycles A.discreteTopRep n →L[k]
        (TopRep.resolutionX A.discreteTopRep n).ρ.coind₁.invariants from
      ((TopRep.homogeneousCochains A.discreteTopRep).iCycles n).hom)
        (homogenizeCycles A n c) =
      homogenize A n
        ((groupCohomology.inhomogeneousCochains A).iCycles n c) := by
  unfold homogenizeCycles
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  simp only [TopModuleCat.hom_ofHom,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

omit [DiscreteTopology k] in
set_option backward.isDefEq.respectTransparency false in
private theorem forget_mapCyclesIso_homologyπ
    (K : CochainComplex (TopModuleCat k) ℕ) (n : ℕ) :
    ((K.sc n).mapCyclesIso
        (forget₂ (TopModuleCat k) (ModuleCat k))).hom ≫
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (K.homologyπ n) =
    (((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).homologyπ n ≫
      ((HomologicalComplex.mapHomologyFunctorIso n
        (forget₂ (TopModuleCat k) (ModuleCat k))).app K).hom := by
  let S := K.sc n
  let F := forget₂ (TopModuleCat k) (ModuleCat k)
  let h := S.homologyData.left
  change (S.mapCyclesIso F).hom ≫ F.map S.homologyπ =
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom
  rw [h.mapCyclesIso_eq F, h.mapHomologyIso_eq F]
  simp only [Iso.trans_hom]
  change (h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv ≫
      F.map S.homologyπ =
    (S.map F).homologyπ ≫ (h.map F).homologyIso.hom ≫
      F.map h.homologyIso.inv
  rw [← F.map_comp, ← h.π_comp_homologyIso_inv, F.map_comp]
  conv_rhs =>
    rw [← Category.assoc,
      (h.map F).homologyπ_comp_homologyIso_hom]
  rfl

/-- The homogeneous continuous cochain complex after forgetting topology. -/
noncomputable abbrev finiteDiscreteHomogeneousCochains (A : Rep k G) :
    CochainComplex (ModuleCat k) ℕ :=
  ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
      (TopRep.homogeneousCochains A.discreteTopRep)

/-- The arbitrary-degree isomorphism between ordinary inhomogeneous cochains
and continuous homogeneous cochains after forgetting topology. -/
noncomputable def finiteDiscreteCochainComplexIso (A : Rep k G) :
    groupCohomology.inhomogeneousCochains A ≅
      finiteDiscreteHomogeneousCochains A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (homogeneousLinearEquiv A n).toModuleIso) (by
      rintro i j (hij : i + 1 = j)
      subst hij
      ext c
      exact homogenize_d A i c)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem mapCyclesIso_homogenizeCycles (A : Rep k G)
    (n : ℕ) (c : groupCohomology.cocycles A n) :
    (((TopRep.homogeneousCochains A.discreteTopRep).sc n).mapCyclesIso
      (forget₂ (TopModuleCat k) (ModuleCat k))).hom
        ((HomologicalComplex.cyclesMap
          (finiteDiscreteCochainComplexIso A).hom n).hom c) =
      homogenizeCycles A n c := by
  let K := TopRep.homogeneousCochains A.discreteTopRep
  let F := forget₂ (TopModuleCat k) (ModuleCat k)
  let z : ((K.sc n).map F).cycles :=
    (HomologicalComplex.cyclesMap
      (finiteDiscreteCochainComplexIso A).hom n).hom c
  change ((K.sc n).mapCyclesIso F).hom z = homogenizeCycles A n c
  apply (ModuleCat.mono_iff_injective (F.map (K.iCycles n))).mp inferInstance
  change (F.map (K.iCycles n)).hom (((K.sc n).mapCyclesIso F).hom z) =
    (F.map (K.iCycles n)).hom (homogenizeCycles A n c)
  calc
    (F.map (K.iCycles n)).hom (((K.sc n).mapCyclesIso F).hom z) =
        (((K.sc n).map F).iCycles).hom z := by
      change (F.map ((K.sc n).iCycles)).hom
          (((K.sc n).mapCyclesIso F).hom z) =
        (((K.sc n).map F).iCycles).hom z
      have h := ConcreteCategory.congr_hom
        (ShortComplex.mapCyclesIso_hom_iCycles (S := K.sc n) F) z
      exact h
    _ = ((finiteDiscreteCochainComplexIso A).hom.f n).hom
        ((groupCohomology.inhomogeneousCochains A).iCycles n c) := by
      change ((finiteDiscreteHomogeneousCochains A).iCycles n).hom
          ((HomologicalComplex.cyclesMap
            (finiteDiscreteCochainComplexIso A).hom n).hom c) =
        ((finiteDiscreteCochainComplexIso A).hom.f n).hom
          ((groupCohomology.inhomogeneousCochains A).iCycles n c)
      have h := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i
          (finiteDiscreteCochainComplexIso A).hom n) c
      exact h
    _ = homogenize A n
        ((groupCohomology.inhomogeneousCochains A).iCycles n c) := rfl
    _ = (F.map (K.iCycles n)).hom (homogenizeCycles A n c) := by
      change homogenize A n
          ((groupCohomology.inhomogeneousCochains A).iCycles n c) =
        (K.iCycles n).hom (homogenizeCycles A n c)
      exact (iCycles_homogenizeCycles A n c).symm

/-- The homology isomorphism induced by the all-degree cochain-complex
comparison, followed by the canonical comparison for forgetting topology. -/
noncomputable def finiteDiscreteCohomologyModuleIso
    (A : Rep k G) (n : ℕ) :
    groupCohomology A n ≅
      (forget₂ (TopModuleCat k) (ModuleCat k)).obj
        (continuousCohomology n A.discreteTopRep) :=
  HomologicalComplex.homologyMapIso (finiteDiscreteCochainComplexIso A) n ≪≫
    ((HomologicalComplex.mapHomologyFunctorIso n
      (forget₂ (TopModuleCat k) (ModuleCat k))).app
        (TopRep.homogeneousCochains A.discreteTopRep))

/-! ### Naturality in coefficients -/

theorem finiteDiscreteResolutionUncurry_map
    {A B : Rep k G} (f : A ⟶ B) :
    ∀ (n : ℕ) (c : ↥(TopRep.resolutionX A.discreteTopRep n))
      (x : Fin n → G),
      finiteDiscreteResolutionUncurry B n
          ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
            (Rep.discreteTopHom f) n).hom c) x =
        f.hom (finiteDiscreteResolutionUncurry A n c x)
  | 0, c, x => rfl
  | n + 1, c, x => by
      change finiteDiscreteResolutionUncurry B n
          ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
            (Rep.discreteTopHom f) n).hom (c (x 0))) (Fin.tail x) = _
      rw [finiteDiscreteResolutionUncurry_map]
      rfl

/-- Homogenization is natural in the coefficient representation. -/
theorem cochainsMap_homogenize {A B : Rep k G} (f : A ⟶ B)
    (n : ℕ) (c : (Fin n → G) → A) :
    ((ContinuousCohomology.cochainsMap
      (ContinuousMonoidHom.id G) (Rep.discreteTopHom f)).f n).hom
        (homogenize A n c) =
      homogenize B n
        (((groupCohomology.cochainsMap (MonoidHom.id G) f).f n).hom c) := by
  apply Subtype.ext
  apply (finiteDiscreteResolutionLinearEquiv B (n + 1)).symm.injective
  funext x
  change finiteDiscreteResolutionUncurry B (n + 1)
      ((ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G)
        (Rep.discreteTopHom f) (n + 1)).hom (homogenize A n c).val) x =
    finiteDiscreteResolutionUncurry B (n + 1)
      (homogenize B n
        (((groupCohomology.cochainsMap (MonoidHom.id G) f).f n).hom c)).val x
  rw [finiteDiscreteResolutionUncurry_map,
    finiteDiscreteResolutionUncurry_homogenize,
    finiteDiscreteResolutionUncurry_homogenize]
  change f.hom (A.ρ (x 0) (c (homogeneousDifferences x))) =
    B.ρ (x 0) (f.hom (c (homogeneousDifferences x)))
  exact Rep.hom_comm_apply f (x 0) _

/-- Homogeneous continuous cochains as a functor of a fixed-group topological
coefficient representation. -/
noncomputable def finiteDiscreteTopCochainsFunctor :
    TopRep k G ⥤ CochainComplex (TopModuleCat k) ℕ where
  obj X := TopRep.homogeneousCochains X
  map f := ContinuousCohomology.cochainsMap
    (ContinuousMonoidHom.id G) f
  map_id X := ContinuousCohomology.cochainsMap_id X
  map_comp f g := by
    convert ContinuousCohomology.cochainsMap_comp
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g using 1
    all_goals rfl

/-- Homogeneous cochains of the discrete realization, as a functor of the
ordinary coefficient representation, after forgetting topology. -/
noncomputable def finiteDiscreteHomogeneousCochainsFunctor :
    Rep k G ⥤ CochainComplex (ModuleCat k) ℕ :=
  Rep.discreteTopFunctor k G ⋙
    finiteDiscreteTopCochainsFunctor (k := k) (G := G) ⋙
      (forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex
        (ComplexShape.up ℕ)

/-- The all-degree cochain comparison is natural in the coefficient
representation. -/
noncomputable def finiteDiscreteCochainComplexNatIso :
    groupCohomology.cochainsFunctor k G ≅
      finiteDiscreteHomogeneousCochainsFunctor (k := k) (G := G) :=
  NatIso.ofComponents (fun A => finiteDiscreteCochainComplexIso A)
    (fun {A B} f => by
      ext n c
      exact (cochainsMap_homogenize f n c).symm)

-- Definitional reduction of the composed homology functors is expensive.
/-- The explicit homogeneous cochain functor followed by homology is the
standard continuous-cohomology functor. -/
noncomputable def finiteDiscreteTopCohomologyFunctorIso (n : ℕ) :
    finiteDiscreteTopCochainsFunctor (k := k) (G := G) ⋙
        HomologicalComplex.homologyFunctor (TopModuleCat k)
          (ComplexShape.up ℕ) n ≅
      ContinuousCohomology.functor k G n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

-- Definitional reduction of the composed homology functors is expensive.
/-- The explicit inhomogeneous cochain functor followed by homology is the
standard ordinary group-cohomology functor. -/
noncomputable def finiteDiscreteOrdinaryCohomologyFunctorIso (n : ℕ) :
    groupCohomology.cochainsFunctor k G ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k)
          (ComplexShape.up ℕ) n ≅
      groupCohomology.functor k G n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

-- Reassociating the topology-forgetting homology comparison is expensive.
/-- Homology of the topology-forgotten homogeneous complex agrees naturally
with topology-forgotten continuous cohomology. -/
noncomputable def finiteDiscreteForgetHomologyNatIso (n : ℕ) :
    finiteDiscreteHomogeneousCochainsFunctor (k := k) (G := G) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k)
          (ComplexShape.up ℕ) n ≅
      ContinuousCohomology.discreteFunctor k G n := by
  let D := Rep.discreteTopFunctor k G
  let Q := finiteDiscreteTopCochainsFunctor (k := k) (G := G)
  let F := forget₂ (TopModuleCat k) (ModuleCat k)
  let FM := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let HM := HomologicalComplex.homologyFunctor (ModuleCat k)
    (ComplexShape.up ℕ) n
  let HT := HomologicalComplex.homologyFunctor (TopModuleCat k)
    (ComplexShape.up ℕ) n
  let C := ContinuousCohomology.functor k G n
  change (D ⋙ (Q ⋙ FM)) ⋙ HM ≅ D ⋙ (C ⋙ F)
  exact (Functor.associator D (Q ⋙ FM) HM).trans
    ((Functor.isoWhiskerLeft D (Functor.associator Q FM HM)).trans
    ((Functor.associator D Q (FM ⋙ HM)).symm.trans
    ((Functor.isoWhiskerLeft (D ⋙ Q)
      (HomologicalComplex.mapHomologyFunctorIso n F)).trans
    ((Functor.associator D Q (HT ⋙ F)).trans
    ((Functor.isoWhiskerLeft D (Functor.associator Q HT F).symm).trans
    ((Functor.associator D (Q ⋙ HT) F).symm.trans
    ((Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft D
        (finiteDiscreteTopCohomologyFunctorIso (k := k) (G := G) n)) F).trans
      (Functor.associator D C F))))))))

-- Reassociating the all-degree natural isomorphisms is expensive.
/-- The arbitrary-degree ordinary/continuous comparison, naturally in the
coefficient representation. -/
noncomputable def finiteDiscreteCohomologyNatIso (n : ℕ) :
    groupCohomology.functor k G n ≅
      ContinuousCohomology.discreteFunctor k G n :=
  (finiteDiscreteOrdinaryCohomologyFunctorIso (k := k) (G := G) n).symm.trans
    ((Functor.isoWhiskerRight
      (finiteDiscreteCochainComplexNatIso (k := k) (G := G))
      (HomologicalComplex.homologyFunctor (ModuleCat k)
        (ComplexShape.up ℕ) n)).trans
      (finiteDiscreteForgetHomologyNatIso (k := k) (G := G) n))

/-- Ordinary and continuous cohomology agree in every degree for a
discrete group and discretely realized coefficients. -/
noncomputable def finiteDiscreteCohomologyLinearEquiv
    (A : Rep k G) (n : ℕ) :
    groupCohomology A n ≃ₗ[k]
      continuousCohomology n A.discreteTopRep :=
  ((finiteDiscreteCohomologyNatIso (k := k) (G := G) n).app A).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The all-degree comparison sends an ordinary class represented by a cycle
to the continuous class represented by its homogenization. -/
@[simp]
theorem finiteDiscreteCohomologyLinearEquiv_π
    (A : Rep k G) (n : ℕ)
    (c : groupCohomology.cocycles A n) :
    finiteDiscreteCohomologyLinearEquiv A n
        (groupCohomology.π A n c) =
      ContinuousCohomology.π A.discreteTopRep n
        (homogenizeCycles A n c) := by
  change (finiteDiscreteCohomologyModuleIso A n).hom
      (groupCohomology.π A n c) = _
  unfold finiteDiscreteCohomologyModuleIso
  let K := TopRep.homogeneousCochains A.discreteTopRep
  let F := forget₂ (TopModuleCat k) (ModuleCat k)
  let e := finiteDiscreteCochainComplexIso A
  let z : ((K.sc n).map F).cycles :=
    (HomologicalComplex.cyclesMap e.hom n).hom c
  change ((HomologicalComplex.mapHomologyFunctorIso n
      F).app K).hom
        ((HomologicalComplex.homologyMapIso e n).hom
          (groupCohomology.π A n c)) = _
  have hmap := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (e.hom) n) c
  change (HomologicalComplex.homologyMapIso e n).hom
      (groupCohomology.π A n c) =
    ((K.sc n).map F).homologyπ z at hmap
  rw [hmap]
  have hπ :
      ((HomologicalComplex.mapHomologyFunctorIso n F).app K).hom
          (((K.sc n).map F).homologyπ z) =
        (F.map (K.homologyπ n)).hom (((K.sc n).mapCyclesIso F).hom z) := by
    change ((HomologicalComplex.mapHomologyFunctorIso n
        (forget₂ (TopModuleCat k) (ModuleCat k))).app K).hom
          (((((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj K).homologyπ n) z) =
      ((forget₂ (TopModuleCat k) (ModuleCat k)).map
          (K.homologyπ n)).hom
        (((K.sc n).mapCyclesIso
          (forget₂ (TopModuleCat k) (ModuleCat k))).hom z)
    have h := ConcreteCategory.congr_hom
      (forget_mapCyclesIso_homologyπ K n) z
    convert h.symm using 1
  rw [hπ, mapCyclesIso_homogenizeCycles]
  rfl

/-- The all-degree ordinary/continuous comparison is natural in the
coefficient representation. -/
theorem finiteDiscreteCohomologyLinearEquiv_naturality
    {A B : Rep k G} (f : A ⟶ B) (n : ℕ)
    (x : groupCohomology A n) :
    finiteDiscreteCohomologyLinearEquiv B n
        (groupCohomology.map (MonoidHom.id G) f n x) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G)
        (Rep.discreteTopHom f) n
        (finiteDiscreteCohomologyLinearEquiv A n x) := by
  exact ConcreteCategory.congr_hom
    ((finiteDiscreteCohomologyNatIso (k := k) (G := G) n).hom.naturality f) x

private theorem finiteDiscreteH1MappedCycle_eq
    {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    {A : Rep k H} {B : Rep k G}
    (f : G →* H) (φ : Rep.res f A ⟶ B)
    (z : groupCohomology.cocycles₁ A) :
    ContinuousCohomology.cocyclesMap
        (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1
        (homogenizeCycles A 1 ((isoCocycles₁ A).inv z)) =
      homogenizeCycles B 1
        ((isoCocycles₁ B).inv (mapCocycles₁ f φ z)) := by
  let X := B.discreteTopRep
  let K := TopRep.homogeneousCochains X
  apply (ModuleCat.mono_iff_injective
    ((forget₂ (TopModuleCat k) (ModuleCat k)).map (K.iCycles 1))).mp
      inferInstance
  change (K.iCycles 1).hom
      (ContinuousCohomology.cocyclesMap
        (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1
        (homogenizeCycles A 1 ((isoCocycles₁ A).inv z))) =
    (K.iCycles 1).hom
      (homogenizeCycles B 1
        ((isoCocycles₁ B).inv (mapCocycles₁ f φ z)))
  rw [← ConcreteCategory.comp_apply,
    HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    iCycles_homogenizeCycles, iCycles_homogenizeCycles]
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  have hzA := isoCocycles₁_inv_comp_iCocycles_apply A z
  have hzB := isoCocycles₁_inv_comp_iCocycles_apply B (mapCocycles₁ f φ z)
  change φ.hom
      ((homogenize A 1
        (((inhomogeneousCochains A).iCycles 1).hom
          ((isoCocycles₁ A).inv z))).val (f x) (f y)) =
    (homogenize B 1
      (((inhomogeneousCochains B).iCycles 1).hom
        ((isoCocycles₁ B).inv (mapCocycles₁ f φ z)))).val x y
  rw [hzA, hzB]
  simp only [cochainsIso₁]
  change φ.hom (A.ρ (f x) (z ((f x)⁻¹ * f y))) =
    B.ρ x (φ.hom (z (f (x⁻¹ * y))))
  calc
    _ = B.ρ x (φ.hom (z ((f x)⁻¹ * f y))) :=
      Rep.hom_comm_apply φ x _
    _ = _ := by congr 2; simp

/-- The ordinary/continuous degree-one comparison is natural for a
simultaneous homomorphism of discrete groups and equivariant coefficient
map. -/
theorem finiteDiscreteH1LinearEquiv_naturality
    {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    {A : Rep k H} {B : Rep k G}
    (f : G →* H) (φ : Rep.res f A ⟶ B)
    (x : groupCohomology.H1 A) :
    finiteDiscreteCohomologyLinearEquiv B 1
        (groupCohomology.map f φ 1 x) =
      ContinuousCohomology.map
        (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1
        (finiteDiscreteCohomologyLinearEquiv A 1 x) := by
  apply finiteDiscreteComparison_naturality_of_surjective
    (H1π A) ((ModuleCat.epi_iff_surjective (H1π A)).mp inferInstance)
  intro z
  rw [← ConcreteCategory.comp_apply, H1π_comp_map,
    ConcreteCategory.comp_apply]
  change finiteDiscreteCohomologyLinearEquiv B 1
      (groupCohomology.π B 1
        ((isoCocycles₁ B).inv (mapCocycles₁ f φ z))) = _
  rw [finiteDiscreteCohomologyLinearEquiv_π]
  change _ = ContinuousCohomology.map
      (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1
      (finiteDiscreteCohomologyLinearEquiv A 1
        (groupCohomology.π A 1 ((isoCocycles₁ A).inv z)))
  rw [finiteDiscreteCohomologyLinearEquiv_π]
  have hπ := ConcreteCategory.congr_hom
    (ContinuousCohomology.π_map
      (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1)
    (homogenizeCycles A 1 ((isoCocycles₁ A).inv z))
  change ContinuousCohomology.map
      (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1
        (ContinuousCohomology.π A.discreteTopRep 1
          (homogenizeCycles A 1 ((isoCocycles₁ A).inv z))) =
    ContinuousCohomology.π B.discreteTopRep 1
      (ContinuousCohomology.cocyclesMap
        (discreteContinuousMonoidHom f) (discreteTopRepHom f φ) 1
        (homogenizeCycles A 1 ((isoCocycles₁ A).inv z))) at hπ
  rw [finiteDiscreteH1MappedCycle_eq] at hπ
  exact hπ.symm

end groupCohomology
