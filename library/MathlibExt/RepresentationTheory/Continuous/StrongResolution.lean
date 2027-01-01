/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Exact.Basic
public import MathlibExt.RepresentationTheory.Continuous.BanachGModule

/-!
# Relative injectivity and strong resolutions of Banach modules

The definitions for continuous bounded cohomology of a locally compact second countable
Hausdorff group use only a topology on the group to specify continuity. Index zero of an
augmented sequence is the module being resolved, and index one is cochain degree zero.

## References

* [Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*][monod2001continuous]
  (not read; unverified).
* [Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity
  theory*][burgerMonod2002continuous] (not read; unverified).
* [Roberto Frigerio, *Bounded Cohomology of Discrete Groups* (Chapter 4, Definition 4.9 and
  §4.7)][frigerio2017bounded] (not read; unverified).
-/

public section

namespace BanachGModule

universe u

variable {G : Type*} [Group G] {A B : BanachGModule.{u} G}

/-- An equivariant bounded linear map `f` between Banach `G`-modules is admissible if
there is a continuous linear map `s` in the opposite direction, not necessarily equivariant,
with operator norm at most one and `f (s (f x)) = f x` for every `x`.

Source: [Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact
Groups*][monod2001continuous] (not read; unverified). -/
structure IsAdmissible (f : ContIntertwiningMap A.ρ B.ρ) : Prop where
  /-- A contraction that is a right inverse on the image. -/
  exists_contraction : ∃ s : B.space →L[ℝ] A.space, ‖s‖ ≤ 1 ∧ ∀ x, f (s (f x)) = f x

/-- An injective bounded equivariant linear map between Banach `G`-modules is admissible
exactly when it has a continuous linear left inverse of norm at most one, with no
equivariance condition on the inverse.

Source: [Roberto Frigerio, *Bounded Cohomology of Discrete Groups* (Chapter 4, Definition 4.9
and §4.7)][frigerio2017bounded] (not read; unverified). -/
theorem isAdmissible_iff_exists_leftInverse {f : ContIntertwiningMap A.ρ B.ρ}
    (hf : Function.Injective f) :
    IsAdmissible f ↔ ∃ s : B.space →L[ℝ] A.space, ‖s‖ ≤ 1 ∧ Function.LeftInverse s f := by
  constructor
  · rintro ⟨⟨s, hs, h⟩⟩
    exact ⟨s, hs, fun x => hf (h x)⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs, fun x => congrArg f (h x)⟩⟩

variable [TopologicalSpace G]

/-- A Banach `G`-module `E` is relatively injective if every bounded equivariant linear map
from a continuous Banach `G`-module `A` to `E` extends across every injective admissible
morphism from `A` to a continuous Banach `G`-module `B`, by a bounded equivariant linear map
of no larger norm. The action on `E` need not be jointly continuous.

Source: [Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to
rigidity theory*][burgerMonod2002continuous] (not read; unverified). -/
structure IsRelativelyInjective (E : BanachGModule.{u} G) : Prop where
  /-- The norm-controlled extension property. -/
  exists_extension {A B : BanachGModule.{u} G} (hA : A.IsContinuous) (hB : B.IsContinuous)
      (i : ContIntertwiningMap A.ρ B.ρ) (hi : Function.Injective i) (ha : IsAdmissible i)
      (α : ContIntertwiningMap A.ρ E.ρ) : ∃ β : ContIntertwiningMap B.ρ E.ρ,
        β.comp i = α ∧ ‖β.toContinuousLinearMap‖ ≤ ‖α.toContinuousLinearMap‖

/-- The continuous vectors of a Banach `G`-module are those whose orbit maps from `G` to
the module are continuous in the norm topology. -/
def continuousVectors (E : BanachGModule G) : Submodule ℝ E.space where
  carrier := {x | Continuous fun g => E.ρ g x}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact continuous_const
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact hx.add hy
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at *
    exact continuous_const.smul hx

@[simp]
theorem mem_continuousVectors {x : A.space} :
    x ∈ A.continuousVectors ↔ Continuous fun g => A.ρ g x := Iff.rfl

/-- A continuous equivariant linear map of Banach `G`-modules restricted to the continuous
vectors of its source and target. -/
def mapContinuousVectors (f : ContIntertwiningMap A.ρ B.ρ) :
    A.continuousVectors →L[ℝ] B.continuousVectors :=
  f.toContinuousLinearMap.restrict <| by
    intro x hx
    change Continuous fun g => B.ρ g (f x)
    simp only [← f.isIntertwining]
    exact f.continuous.comp (show Continuous (fun g => A.ρ g x) from hx)

@[simp]
theorem mapContinuousVectors_apply (f : ContIntertwiningMap A.ρ B.ρ) (x : A.continuousVectors) :
    (mapContinuousVectors f x : B.space) = f x := by
  exact f.toContinuousLinearMap_apply x

section

variable {X : ℕ → Type u} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    (d : ∀ n, X n →L[ℝ] X (n + 1))

/-- A sequence of bounded linear maps between real normed spaces resolves the initial space
if the first map is injective and at each subsequent space the kernel of the outgoing map
is the image of the incoming map. The initial map is the augmentation. -/
structure IsResolution : Prop where
  /-- Exactness at the initial space. -/
  injective : Function.Injective (d 0)
  /-- Exactness in cochain degree `n`. -/
  exact (n : ℕ) : Function.Exact (d n) (d (n + 1))

/-- An admissible resolution of the initial real normed space is an exact augmented sequence
with continuous linear maps `k n` backwards along `d n`, all of norm at most one. The first
backward map is a left inverse to the augmentation. At each subsequent space the two
composites, going back then forward and forward then back, sum to the identity. No group
equivariance is required of the backward maps.

Source: [Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact
Groups*][monod2001continuous] (not read; unverified). -/
structure IsAdmissibleResolution : Prop where
  /-- The full augmented sequence is exact. -/
  resolution : IsResolution d
  /-- A contracting homotopy with norm bound one in every degree. -/
  exists_homotopy : ∃ k : ∀ n, X (n + 1) →L[ℝ] X n, (∀ n, ‖k n‖ ≤ 1) ∧
    Function.LeftInverse (k 0) (d 0) ∧
    ∀ n x, d n (k n x) + k (n + 1) (d (n + 1) x) = x

end

variable {V : ℕ → BanachGModule.{u} G}
    (d : ∀ n, ContIntertwiningMap (V n).ρ (V (n + 1)).ρ)

/-- A sequence of bounded equivariant linear maps of Banach `G`-modules is a strong resolution
of the initial module if it resolves that module and its restriction to the continuous vectors
is an admissible resolution, including at the augmentation.

Source: [Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to
rigidity theory*][burgerMonod2002continuous] (not read; unverified). -/
structure IsStrongResolution : Prop where
  /-- Exactness before restriction. -/
  resolution : IsResolution (X := fun n => (V n).space) (fun n => (d n).toContinuousLinearMap)
  /-- Admissibility after restriction. -/
  continuous : IsAdmissibleResolution (X := fun n => (V n).continuousVectors)
    (fun n => mapContinuousVectors (d n))

/-- A relatively injective strong resolution of a Banach `G`-module is an exact augmented
sequence of `G`-morphisms (bounded equivariant linear maps) admitting a linear contracting
homotopy of norm at most one on continuous vectors. Here `V 0` is the module being resolved,
`V (n + 1)` is the term in cochain degree `n`, and `d 0` is the augmentation. Relative
injectivity is required of every `V (n + 1)` but not of `V 0`.

Source: [Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to
rigidity theory*][burgerMonod2002continuous] (not read; unverified). -/
structure IsRelativelyInjectiveStrongResolution : Prop where
  /-- The strong resolution condition. -/
  strong : IsStrongResolution d
  /-- Relative injectivity in each nonnegative cochain degree. -/
  relativelyInjective (n : ℕ) : (V (n + 1)).IsRelativelyInjective

end BanachGModule
