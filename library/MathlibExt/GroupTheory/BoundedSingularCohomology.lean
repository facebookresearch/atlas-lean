/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded singular cohomology

Bounded real cochains are bounded functions on the discrete set of singular simplices. The
differential is the alternating sum of face pullbacks. Cohomology carries the quotient seminorm,
with no closure taken in forming the quotient.

## References

* [R. Frigerio, *Bounded cohomology of discrete groups* (Chapter 5, §5.1)][frigerio2016bounded].
* [M. Gromov, *Volume and bounded cohomology* (§1.1)][gromov1982volume] (not read; unverified).
-/

universe u

namespace MathlibExt.GroupTheory.BoundedSingularCohomology

@[expose] public noncomputable section

open CategoryTheory Convexity

/-- Continuous singular simplices in degree `n`. -/
abbrev SingularSimplex (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  C(StdSimplex ℝ (Fin (n + 1)), X)

/-- All real singular cochains, with no continuity or finite support condition. -/
abbrev SingularCochain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  SingularSimplex X n → ℝ

/-- Bounded real singular `n`-cochains on `X`: bounded real-valued functions on the singular
`n`-simplices of `X`, with the supremum norm `‖c‖ = sup_σ |c σ|`. The discrete topology on the
simplices imposes no continuity condition. -/
abbrev BoundedCochain (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  BoundedContinuousFunction (WithDiscreteTopology (SingularSimplex X n)) ℝ

instance instNormedAddCommGroupBoundedCochain (X : Type u) [TopologicalSpace X] (n : ℕ) :
    NormedAddCommGroup (BoundedCochain X n) :=
  inferInstanceAs (NormedAddCommGroup
    (BoundedContinuousFunction (WithDiscreteTopology (SingularSimplex X n)) ℝ))

def cochain (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : BoundedCochain X n) : SingularCochain X n :=
  fun σ => c (WithTopology.toTopology ⊥ σ)

def IsBounded (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : SingularCochain X n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ, |c σ| ≤ C

noncomputable def face (X : Type u) [TopologicalSpace X] (n : ℕ)
    (i : Fin (n + 2)) (σ : SingularSimplex X (n + 1)) : SingularSimplex X n :=
  σ.comp (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

noncomputable def coboundary (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : SingularCochain X n) : SingularCochain X (n + 1) :=
  fun σ => ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * c (face X n i σ)

/-- The bounded subcomplex, with its differential fixed by the singular face formula. -/
structure BoundedSingularComplex (X : Type u) [TopologicalSpace X] where
  d : ∀ n : ℕ, BoundedCochain X n →L[ℝ] BoundedCochain X (n + 1)
  cochain_d : ∀ (n : ℕ) (c : BoundedCochain X n),
    cochain X (n + 1) (d n c) = coboundary X n (cochain X n c)
  d_squared : ∀ (n : ℕ) (c : BoundedCochain X n), d (n + 1) (d n c) = 0

abbrev cocycles (X : Type u) [TopologicalSpace X] (D : BoundedSingularComplex X)
    (n : ℕ) : Submodule ℝ (BoundedCochain X n) :=
  (D.d n).toLinearMap.ker

/-- In degree zero the incoming image is zero; in positive degrees it is the actual image. -/
def coboundaries (X : Type u) [TopologicalSpace X] (D : BoundedSingularComplex X) :
    (n : ℕ) → Submodule ℝ (cocycles X D n)
  | 0 => ⊥
  | n + 1 => (D.d n).toLinearMap.range.comap (cocycles X D (n + 1)).subtype

/-- Bounded cocycles modulo bounded coboundaries, with Mathlib's quotient seminorm. -/
abbrev Cohomology (X : Type u) [TopologicalSpace X] (D : BoundedSingularComplex X)
    (n : ℕ) :=
  cocycles X D n ⧸ coboundaries X D n

noncomputable def cochainPullback {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    BoundedCochain Y n →L[ℝ] BoundedCochain X n :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun σ => WithTopology.toTopology ⊥ (f.comp σ.ofTopology),
      continuous_of_discreteTopology⟩

/-- Bounded real singular cohomology for all spaces `X : Type u`: for each `X`, a bounded singular
cochain complex `complex X`; the facts that a real singular cochain is bounded exactly when it comes
from a bounded cochain, that the norm of a bounded cochain is the infimum of its nonnegative uniform
bounds, and that the seminorm of a class in `Cohomology X (complex X) n` is the infimum of the norms
of its representing cocycles; and, for every continuous map `f : C(X, Y)` and degree `n`, a linear
map `pullback f n : Cohomology Y (complex Y) n →ₗ[ℝ] Cohomology X (complex X) n` sending the class
of a bounded cocycle `c` to the class of its pullback `σ ↦ c (f ∘ σ)` (again a cocycle), with
`‖pullback f n α‖ ≤ ‖α‖`. -/
structure BoundedSingularCohomologyTheory where
  complex : ∀ (X : Type u) [TopologicalSpace X], BoundedSingularComplex X
  bounded_iff : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ) (c : SingularCochain X n),
    IsBounded X n c ↔ ∃ b : BoundedCochain X n, cochain X n b = c
  cochain_norm : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ) (c : BoundedCochain X n),
    ‖c‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ σ, |cochain X n c σ| ≤ C}
  quotient_norm : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ)
      (α : Cohomology X (complex X) n),
    ‖α‖ = sInf {r : ℝ | ∃ c : cocycles X (complex X) n,
      (Submodule.Quotient.mk c : Cohomology X (complex X) n) = α ∧
        ‖(c : BoundedCochain X n)‖ = r}
  pullback_cocycles : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ) (c : cocycles Y (complex Y) n),
    cochainPullback f n (c : BoundedCochain Y n) ∈ cocycles X (complex X) n
  pullback : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (_f : C(X, Y)) (n : ℕ),
    Cohomology Y (complex Y) n →ₗ[ℝ] Cohomology X (complex X) n
  pullback_mk : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ) (c : cocycles Y (complex Y) n),
    pullback f n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨cochainPullback f n c, pullback_cocycles f n c⟩
  pullback_nonincreasing : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (f : C(X, Y)) (n : ℕ) (α : Cohomology Y (complex Y) n),
    ‖pullback f n α‖ ≤ ‖α‖

open AlgebraicTopology Opposite

variable (X : Type u) [TopologicalSpace X]

private def restrictSimplex {a b : SimplexCategory} (θ : a ⟶ b) :
    BoundedCochain X a.len →L[ℝ] BoundedCochain X b.len :=
  let Y := TopCat.of X
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun σ => WithTopology.toTopology ⊥ (Y.toSSetObjEquiv (op a)
      ((TopCat.toSSet.obj Y).map θ.op ((Y.toSSetObjEquiv (op b)).symm σ.ofTopology))),
      continuous_of_discreteTopology⟩

private def cosimplicial : CosimplicialObject (ModuleCat.{u} ℝ) where
  obj a := ModuleCat.of ℝ (BoundedCochain X a.len)
  map θ := ModuleCat.ofHom (restrictSimplex X θ).toLinearMap
  map_id a := by
    ext c σ
    simp [restrictSimplex]
  map_comp θ η := by
    ext c σ
    simp [restrictSimplex]

private def differential (n : ℕ) : BoundedCochain X n →L[ℝ] BoundedCochain X (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • restrictSimplex X (SimplexCategory.δ i)

private lemma differential_eq (n : ℕ) :
    (differential X n).toLinearMap =
      (AlternatingCofaceMapComplex.objD (cosimplicial X) n).hom := by
  simp only [differential, ContinuousLinearMap.toLinearMap_sum,
    AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  rfl

private def boundedComplex : BoundedSingularComplex X where
  d := differential X
  cochain_d n c := by
    funext σ
    simp only [cochain, differential, sum_apply, smul_apply, zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, coboundary]
    rfl
  d_squared n c := by
    change (differential X (n + 1)).toLinearMap ((differential X n).toLinearMap c) = 0
    rw [differential_eq, differential_eq]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (AlternatingCofaceMapComplex.d_squared (cosimplicial X) n)) c

private lemma bounded_iff (n : ℕ) (c : SingularCochain X n) :
    IsBounded X n c ↔ ∃ b : BoundedCochain X n, cochain X n b = c := by
  constructor
  · rintro ⟨C, -, h⟩
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun σ => c σ.ofTopology) C (fun σ => h σ.ofTopology), rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨‖b‖, norm_nonneg _, fun σ => b.norm_coe_le_norm (WithTopology.toTopology ⊥ σ)⟩

private lemma cochain_norm (n : ℕ) (c : BoundedCochain X n) :
    ‖c‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ σ, |cochain X n c σ| ≤ C} := by
  refine IsLeast.csInf_eq ?_ |>.symm
  exact ⟨⟨norm_nonneg _, fun σ => c.norm_coe_le_norm (WithTopology.toTopology ⊥ σ)⟩,
    fun _ h => (BoundedContinuousFunction.norm_le h.1).2 fun σ => h.2 σ.ofTopology⟩

private lemma quotient_norm (n : ℕ) (α : Cohomology X (boundedComplex X) n) :
    ‖α‖ = sInf {r : ℝ | ∃ c : cocycles X (boundedComplex X) n,
      (Submodule.Quotient.mk c : Cohomology X (boundedComplex X) n) = α ∧
        ‖(c : BoundedCochain X n)‖ = r} := by
  refine (IsGLB.csInf_eq ?_ ?_).symm
  · constructor
    · rintro _ ⟨c, rfl, rfl⟩
      exact Submodule.Quotient.norm_mk_le _ c
    · intro r hr
      exact (QuotientAddGroup.le_norm_iff (x := α)
        (S := (coboundaries X (boundedComplex X) n).toAddSubgroup)).mpr fun c hc => hr ⟨c, hc, rfl⟩
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ α
    exact ⟨_, c, rfl, rfl⟩

variable {X} {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

private lemma pullback_comm (f : C(X, Y)) (n : ℕ) (c : BoundedCochain Y n) :
    (boundedComplex X).d n (cochainPullback f n c) =
      cochainPullback f (n + 1) ((boundedComplex Y).d n c) := by
  ext σ
  change cochain X _ ((boundedComplex X).d n _) σ.ofTopology =
    cochain Y _ ((boundedComplex Y).d n c) (f.comp σ.ofTopology)
  rw [BoundedSingularComplex.cochain_d, BoundedSingularComplex.cochain_d]
  rfl

private lemma pullback_cocycles (f : C(X, Y)) (n : ℕ) (c : cocycles Y (boundedComplex Y) n) :
    cochainPullback f n c ∈ cocycles X (boundedComplex X) n := by
  change (boundedComplex X).d n _ = 0
  have hc : (boundedComplex Y).d n c = 0 := c.property
  rw [pullback_comm, hc, map_zero]

private def pullbackCycles (f : C(X, Y)) (n : ℕ) :
    cocycles Y (boundedComplex Y) n →ₗ[ℝ] cocycles X (boundedComplex X) n :=
  ((cochainPullback f n).toLinearMap.comp (cocycles Y (boundedComplex Y) n).subtype).codRestrict
    _ (pullback_cocycles f n)

private def pullback (f : C(X, Y)) (n : ℕ) :
    Cohomology Y (boundedComplex Y) n →ₗ[ℝ] Cohomology X (boundedComplex X) n :=
  Submodule.mapQ _ _ (pullbackCycles f n) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      intro c hc
      obtain ⟨b, hb⟩ := (show ∃ b, (boundedComplex Y).d n b = c.val from hc)
      exact ⟨cochainPullback f n b, (pullback_comm f n b).trans (congrArg _ hb)⟩)

lemma IsBounded.coboundary {n : ℕ} {c : SingularCochain X n} (hc : IsBounded X n c) :
    IsBounded X (n + 1) (coboundary X n c) := by
  obtain ⟨b, rfl⟩ := (bounded_iff X n c).mp hc
  exact (bounded_iff X _ _).mpr ⟨_, (boundedComplex X).cochain_d n b⟩

variable (T : BoundedSingularCohomologyTheory.{u})

@[simp] lemma BoundedSingularCohomologyTheory.pullback_id (n : ℕ)
    (α : Cohomology X (T.complex X) n) : T.pullback (ContinuousMap.id X) n α = α := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  rw [T.pullback_mk]
  rfl

lemma BoundedSingularCohomologyTheory.pullback_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ)
    (α : Cohomology Z (T.complex Z) n) :
    T.pullback (g.comp f) n α = T.pullback f n (T.pullback g n α) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  rw [T.pullback_mk, T.pullback_mk, T.pullback_mk]
  rfl

end

public noncomputable section

/-- **Bounded singular cohomology of a topological space.** Construct the bounded subcomplex of
all real singular cochains, its cohomology with the quotient ℓ∞-seminorm, and the canonical
seminorm non-increasing pullback for every continuous map. Degrees are natural numbers; there
are no incoming coboundaries in degree zero. Empty spaces are allowed, with cochain sup norm
zero on an empty simplex set, expressed as the infimum of nonnegative uniform bounds.
Coboundaries are not replaced by their closure, so the quotient is only seminormed in general.

Sources: Roberto Frigerio, *Bounded Cohomology of Discrete Groups* (2017), Chapter 5, §5.1,
<https://doi.org/10.1090/surv/227>, <https://arxiv.org/abs/1610.08339v2>;
Mikhail Gromov, *Volume and bounded cohomology* (1982), §1.1,
<https://doi.org/10.5802/pmihes.3>. -/
def boundedSingularCohomology : BoundedSingularCohomologyTheory.{u} where
  complex := boundedComplex
  bounded_iff := bounded_iff
  cochain_norm := cochain_norm
  quotient_norm := quotient_norm
  pullback_cocycles := pullback_cocycles
  pullback := pullback
  pullback_mk _ _ _ := rfl
  pullback_nonincreasing {X Y} _ _ f n α := by
    apply (QuotientAddGroup.le_norm_iff (x := α)
      (S := (coboundaries Y (boundedComplex Y) n).toAddSubgroup)).mpr
    rintro c rfl
    exact (Submodule.Quotient.norm_mk_le _ (pullbackCycles f n c)).trans
      (BoundedContinuousFunction.norm_compContinuous_le c.val _)

end

end MathlibExt.GroupTheory.BoundedSingularCohomology
