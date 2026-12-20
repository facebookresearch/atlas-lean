/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.ENNReal.Real

/-!
# Dissimilarities

A dissimilarity on a type `X` is a nonnegative function `ℓ : X → X → ℝ` that vanishes on the
diagonal: `ℓ x x = 0`. It need not be symmetric, vanish only on the diagonal, or satisfy the
triangle inequality. The diameter of a set `A` for `ℓ` is `⨆ x ∈ A, ⨆ y ∈ A, ℓ x y`, taken in
`ℝ≥0∞` as it may be infinite, and the open ball of radius `ε` centered at `x` is
`{y | ℓ x y < ε}`; it contains `x` when `ε > 0`. The references below use dissimilarities to state
the smoothness of the mean-payoff function in the hierarchical optimistic optimization of
`X`-armed bandits.

## Main definitions

* `Dissimilarity X`: a dissimilarity on `X`, applied as a function, `ℓ x y`.
* `Dissimilarity.ediam ℓ A`: the diameter of `A`, in `ℝ≥0∞`.
* `Dissimilarity.ball ℓ x ε`: the open ball `{y | ℓ x y < ε}`.

## Main statements

* `Dissimilarity.nonneg`, `Dissimilarity.apply_self`: the axioms of a dissimilarity.
* `Dissimilarity.ofReal_le_ediam_of_mem`, `Dissimilarity.ediam_le_iff`: the diameter is the
  least upper bound of the values of `ℓ` on pairs of points of the set.
* `Dissimilarity.mem_ball_self`: for `ε > 0`, the open ball of radius `ε` centered at `x` contains
  `x`.

## Implementation notes

The structure is bundled as Mathlib's `PseudoMetric` is, but does not reuse it: a `PseudoMetric`
is symmetric and satisfies the triangle inequality, while a dissimilarity need be neither. The
diameter is the source's `sup_{x, y ∈ A} ℓ(x, y)` for every set `A`, with the supremum taken in
`ℝ≥0∞ = [0, +∞]`: so it may be `∞`, and it is `0` for the empty set (`ediam_empty`).
The name `ediam` and the names of its lemmas follow Mathlib's `ℝ≥0∞`-valued `Metric.ediam`.
`Cslib.MachineLearning.Clustering.Dissimilarity` is a different notion, on a finite type
`Fin n`, symmetric and positive off the diagonal.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.1, Definition 2.
-/

@[expose] public section

open scoped ENNReal

/-- **Dissimilarity.** A dissimilarity on a type `X`: a function `ℓ : X → X → ℝ` such that
`0 ≤ ℓ x y` for all `x y : X` and `ℓ x x = 0` for all `x : X`. It need not be symmetric, vanish
only on the diagonal, or satisfy the triangle inequality. A dissimilarity `ℓ` is applied as a
function, `ℓ x y`.

This structure gives only the function and its two laws. `Dissimilarity.ediam` separately
defines the diameter of a set and `Dissimilarity.ball` the open ball. -/
structure Dissimilarity (X : Type*) where
  /-- The value of the dissimilarity at a pair of points. -/
  toFun : X → X → ℝ
  /-- The dissimilarity is nonnegative. -/
  nonneg' (x y : X) : 0 ≤ toFun x y
  /-- The dissimilarity vanishes on the diagonal. -/
  apply_self' (x : X) : toFun x x = 0

namespace Dissimilarity

variable {X : Type*}

instance : FunLike (Dissimilarity X) X (X → ℝ) where
  coe := toFun
  coe_injective ℓ ℓ' h := by cases ℓ; cases ℓ'; congr

@[simp, norm_cast]
theorem coe_mk (f : X → X → ℝ) (nonneg apply_self) :
    ⇑(mk f nonneg apply_self : Dissimilarity X) = f :=
  rfl

theorem mk_apply (f : X → X → ℝ) (nonneg apply_self) (x y : X) :
    mk f nonneg apply_self x y = f x y :=
  rfl

@[ext]
theorem ext {ℓ ℓ' : Dissimilarity X} (h : ∀ x y, ℓ x y = ℓ' x y) : ℓ = ℓ' :=
  DFunLike.ext _ _ fun x ↦ funext (h x)

variable (ℓ : Dissimilarity X)

@[simp]
theorem toFun_eq_coe : ℓ.toFun = ℓ := rfl

protected theorem nonneg (x y : X) : 0 ≤ ℓ x y := ℓ.nonneg' x y

@[simp]
theorem apply_self (x : X) : ℓ x x = 0 := ℓ.apply_self' x

/-- **Diameter of a set for a dissimilarity.** The diameter of a set `A` for a dissimilarity `ℓ`:
`ediam A = ⨆ x ∈ A, ⨆ y ∈ A, ℓ x y`, the supremum of the values of `ℓ` on pairs of points of `A`.

The supremum is taken in `ℝ≥0∞ = [0, +∞]` (through `ENNReal.ofReal`, which is exact as `ℓ` is
nonnegative). So the diameter may be `∞`, and it is `0` for the empty set. -/
noncomputable def ediam (A : Set X) : ℝ≥0∞ := ⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (ℓ x y)

theorem ofReal_le_ediam_of_mem {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ENNReal.ofReal (ℓ x y) ≤ ℓ.ediam A :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

theorem ediam_le_iff {A : Set X} {c : ℝ≥0∞} :
    ℓ.ediam A ≤ c ↔ ∀ x ∈ A, ∀ y ∈ A, ENNReal.ofReal (ℓ x y) ≤ c := by
  simp only [ediam, iSup_le_iff]

theorem ediam_mono {A B : Set X} (h : A ⊆ B) : ℓ.ediam A ≤ ℓ.ediam B :=
  ℓ.ediam_le_iff.2 fun _ hx _ hy ↦ ℓ.ofReal_le_ediam_of_mem (h hx) (h hy)

@[simp]
theorem ediam_empty : ℓ.ediam ∅ = 0 :=
  nonpos_iff_eq_zero.1 (ℓ.ediam_le_iff.2 fun _ hx ↦ hx.elim)

@[simp]
theorem ediam_singleton (x : X) : ℓ.ediam {x} = 0 := by
  simp [ediam]

/-- **Open ball of a dissimilarity.** The open ball `{y | ℓ x y < ε}` of radius `ε` centered at
`x` for a dissimilarity `ℓ`, defined for every `ε : ℝ`. `ball_eq_empty` separately proves that it
is empty exactly when `ε ≤ 0`. -/
def ball (x : X) (ε : ℝ) : Set X := {y | ℓ x y < ε}

@[simp]
theorem mem_ball {x y : X} {ε : ℝ} : y ∈ ℓ.ball x ε ↔ ℓ x y < ε := Iff.rfl

/-- **An open ball of a dissimilarity contains its center.** For a dissimilarity `ℓ`, a point
`x` and `0 < ε`, the open ball `ℓ.ball x ε` contains `x`, as `ℓ x x = 0 < ε`. -/
theorem mem_ball_self {x : X} {ε : ℝ} (hε : 0 < ε) : x ∈ ℓ.ball x ε := by
  simpa using hε

theorem ball_eq_empty {x : X} {ε : ℝ} : ℓ.ball x ε = ∅ ↔ ε ≤ 0 := by
  refine ⟨fun h ↦ not_lt.1 fun hε ↦ (h ▸ ℓ.mem_ball_self hε : x ∈ (∅ : Set X)), fun hε ↦ ?_⟩
  exact Set.eq_empty_of_forall_notMem fun y hy ↦ (hε.trans (ℓ.nonneg x y)).not_gt hy

end Dissimilarity
