/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Classical, Galilean and Aristotelian spacetime

A classical spacetime has a clock one-form and a spatial cometric, not a Lorentzian metric.

## i. Overview

Write the cometric as a map `sharp` from covectors to vectors, so that
$h(α, β) = α(h^♯ β)$. We express its parallelism using just the given connection on vectors:
$D_v h(α, β) = α(∇_v(h^♯ β)) + β(∇_v(h^♯ α))$. Indeed, applying the product rule to
$α(h^♯ β)$ cancels the first term, leaving $(∇_v α)(h^♯ β) = β(∇_v(h^♯ α))$.

## ii. Key results

* `ClassicalSpacetime.clock_closed` derives closedness from parallelism and zero torsion.
* `GalileanSpacetime` uses displacement from any origin to specify the canonical connection.
* `AristotelianSpacetime` chooses a parallel field of absolute rest.

## iii. Table of contents

* A. Classical spacetime and its clock
* B. Affine spacetime and absolute rest

## iv. References

The definitions follow the ATLAS page *Aristotelian and Galilean spacetime*. Its credits are:

* [D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation
  Theory* (Chapter 4) (not read; unverified)][malament2012topics].
* [R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*
  (§§17.1–17.2) (not read; unverified)][penrose2004road].
-/

@[expose] public noncomputable section

open Bundle
open scoped Manifold ContDiff

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "T" => TangentSpace I

/-! ## A. Classical spacetime and its clock -/

/-- A **classical spacetime** on a connected smooth Hausdorff second-countable real manifold
of dimension four consists of a smooth nowhere-zero clock one-form $t$, a smooth symmetric
positive semidefinite spatial cometric $h$ of rank three with $h^♯t = 0$, and a smooth
torsion-free connection preserving both. The clock is closed (`ClassicalSpacetime.clock_closed`).
No flatness condition is imposed.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Classical spacetime). The page credits
[D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation
Theory* (Chapter 4) (not read; unverified)][malament2012topics]. -/
structure ClassicalSpacetime [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] where
  /-- The real dimension of the model space. -/
  dim : Module.finrank ℝ E = 4
  /-- The temporal one-form. -/
  clock (x : M) : T x →L[ℝ] ℝ
  /-- The clock is smooth as a section of the cotangent bundle. -/
  clock_smooth : ContMDiff I ((I).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (clock x))
  /-- The clock vanishes nowhere. -/
  clock_ne_zero (x : M) : clock x ≠ 0
  /-- Index raising by the spatial cometric. -/
  sharp (x : M) : (T x →L[ℝ] ℝ) →L[ℝ] T x
  /-- Smoothness of the bundle map from covectors to vectors. -/
  sharp_smooth : ContMDiff I ((I).prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E) x (sharp x))
  /-- Symmetry of the spatial cometric. -/
  sharp_symm (x : M) (α β : T x →L[ℝ] ℝ) : α (sharp x β) = β (sharp x α)
  /-- Positive semidefiniteness on covectors. -/
  sharp_nonneg (x : M) (α : T x →L[ℝ] ℝ) : 0 ≤ α (sharp x α)
  /-- Three independent spatial directions. -/
  rank_sharp (x : M) : Module.finrank ℝ (LinearMap.range (sharp x).toLinearMap) = 3
  /-- Raising the clock gives zero. -/
  sharp_clock (x : M) : sharp x (clock x) = 0
  /-- The affine connection, with `connection Y x v` denoting $∇_v Y$ at `x`. -/
  connection : CovariantDerivative I E (T : M → Type _)
  /-- The connection is smooth. -/
  connection_smooth : CovariantDerivative.ContMDiffCovariantDerivative connection ∞
  /-- The connection has zero torsion. -/
  torsion_eq_zero : connection.torsion = 0
  /-- The clock is parallel, evaluated against a differentiable vector field. -/
  clock_parallel (Y : Π y : M, T y) (x : M) : MDiffAt (T% Y) x → ∀ v : T x,
    mvfderiv I (fun y ↦ clock y (Y y)) x v = clock x (connection Y x v)
  /-- The cometric is parallel, evaluated on two differentiable one-forms. -/
  sharp_parallel (α β : Π y : M, T y →L[ℝ] ℝ) (x : M) :
    MDifferentiableAt I ((I).prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x →
    MDifferentiableAt I ((I).prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (β y)) x → ∀ v : T x,
    mvfderiv I (fun y ↦ α y (sharp y (β y))) x v =
      α x (connection (fun y ↦ sharp y (β y)) x v) + β x (connection (fun y ↦ sharp y (α y)) x v)

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]

namespace ClassicalSpacetime

variable {E M} (S : ClassicalSpacetime E M)

/-- The temporal metric is the tensor square of the clock.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Classical spacetime, item 1). -/
def temporalMetric (x : M) : T x →L[ℝ] T x →L[ℝ] ℝ :=
  (S.clock x).smulRight (S.clock x)

/-- Timelike vectors have nonzero clock component.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Classical spacetime). -/
def IsTimelike (x : M) (v : T x) : Prop := S.clock x v ≠ 0

/-- Future-directed vectors have positive clock component.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Classical spacetime). -/
def IsFutureDirected (x : M) (v : T x) : Prop := 0 < S.clock x v

/-- Spacelike vectors lie in the kernel of the clock, including the zero vector.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Classical spacetime). -/
def IsSpacelike (x : M) (v : T x) : Prop := S.clock x v = 0

/-- The clock is closed: $X(t(Y)) - Y(t(X)) = t([X,Y])$ for vector fields differentiable
at the given point. Derived here from compatibility and absence of torsion. -/
lemma clock_closed (X Y : Π y : M, T y) (x : M) (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.clock y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.clock y (X y)) x (Y x) =
        S.clock x (VectorField.mlieBracket I X Y x) := by
  rw [S.clock_parallel Y x hY, S.clock_parallel X x hX, ← map_sub,
    S.connection.torsion_eq_zero_iff.mp S.torsion_eq_zero hX hY]

/-- The image of the cometric is exactly the spacelike subspace. Derived here by rank-nullity. -/
lemma range_sharp (x : M) :
    LinearMap.range (S.sharp x).toLinearMap = LinearMap.ker (S.clock x).toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨α, rfl⟩
    change S.clock x (S.sharp x α) = 0
    rw [S.sharp_symm, S.sharp_clock, map_zero]
  · have ht : (S.clock x).toLinearMap ≠ 0 := fun h ↦
      S.clock_ne_zero x (ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun h v)
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero ht
    have hd : Module.finrank ℝ (T x) = 4 := S.dim
    rw [S.rank_sharp]
    omega

/-- Pair two spacelike vectors by evaluating a covector representative of the first on the
second. `spatialPairing_eq` gives the formula for any representatives.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Classical spacetime). -/
def spatialPairing (x : M) (v w : LinearMap.ker (S.clock x).toLinearMap) : ℝ :=
  have hv : v.val ∈ LinearMap.range (S.sharp x).toLinearMap := by
    rw [S.range_sharp]
    exact v.property
  (Classical.choose hv) w.val

/-- For any lifts $h^♯α = v$ and $h^♯β = w$, the spatial pairing is $α(h^♯β)$. Derived here
from symmetry, so neither lift needs to be chosen canonically. -/
lemma spatialPairing_eq (x : M) (v w : LinearMap.ker (S.clock x).toLinearMap)
    (α β : T x →L[ℝ] ℝ) (hv : S.sharp x α = v.val) (hw : S.sharp x β = w.val) :
    S.spatialPairing x v w = α (S.sharp x β) := by
  have h : v.val ∈ LinearMap.range (S.sharp x).toLinearMap := ⟨α, hv⟩
  have hh : S.sharp x (Classical.choose h) = v.val := Classical.choose_spec h
  change (Classical.choose h) w.val = _
  rw [← hw, S.sharp_symm, hh, S.sharp_symm x α, hv]

end ClassicalSpacetime

/-! ## B. Affine spacetime and absolute rest -/

variable [AddTorsor E M]

/-- A **Galilean spacetime** is a classical spacetime on a real affine four-space with its
canonical flat connection. For every origin `o`, displacement $p ↦ p - o$ and its inverse are
smooth, and in this identification of tangent vectors with translations the connection is
ordinary differentiation. There is no distinguished origin or rest field.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Definition). The page credits
[D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation
Theory* (Chapter 4) (not read; unverified)][malament2012topics] and
[R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*
(§§17.1–17.2) (not read; unverified)][penrose2004road]. -/
structure GalileanSpacetime extends ClassicalSpacetime E M where
  /-- Displacement from each origin is smooth. -/
  vsub_smooth (o : M) : ContMDiff I I ∞ (fun x : M ↦ x -ᵥ o : M → E)
  /-- The inverse affine chart is smooth. -/
  vadd_smooth (o : M) : ContMDiff I I ∞ (fun v : E ↦ v +ᵥ o)
  /-- In affine coordinates, differentiate the components of the vector field. -/
  canonical (o : M) (Y : Π y : M, T y) (x : M) : MDiffAt (T% Y) x → ∀ v : T x,
    let φ : M → E := fun y ↦ y -ᵥ o
    mvfderiv I φ x (connection Y x v) = mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v

/-- An **Aristotelian spacetime** equips a Galilean spacetime with a smooth parallel field
of rest vectors $ξ$, normalized by $t(ξ) = 1$ everywhere.

Source: ATLAS, *Aristotelian and Galilean spacetime* (Definition). The page credits
[D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation
Theory* (Chapter 4) (not read; unverified)][malament2012topics] and
[R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*
(§§17.1–17.2) (not read; unverified)][penrose2004road]. -/
structure AristotelianSpacetime extends GalileanSpacetime E M where
  /-- The distinguished field of absolute rest. -/
  rest (x : M) : T x
  /-- The rest field is smooth. -/
  rest_smooth : CMDiff ∞ (T% rest)
  /-- Unit elapsed time along the rest field. -/
  clock_rest (x : M) : clock x (rest x) = 1
  /-- The rest field is parallel. -/
  rest_parallel : connection rest = 0
