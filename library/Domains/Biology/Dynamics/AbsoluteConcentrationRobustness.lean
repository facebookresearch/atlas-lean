/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Static and dynamic absolute concentration robustness

Static robustness concerns the positive zeros of a vector field. Dynamic robustness instead
asks about one component of a trajectory, even when other components blow up in finite time.
The compatibility relation uses the image of the field on the nonnegative orthant, not the
span of the reaction vectors of a particular presentation.

## References

* [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
  Robustness* (§2)][joshi2022foundations]
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace Domains.Biology.Dynamics

/-- A smooth concentration field on a finite set of species, represented by a function smooth
at every nonnegative point. Every solution from the closed orthant stays there for as long as
it exists; forward invariance does not require global existence.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (§2, p. 7)][joshi2022foundations]. -/
structure ConcentrationSystem (ι : Type*) [Fintype ι] where
  /-- The autonomous right-hand side. -/
  field : (ι → ℝ) → ι → ℝ
  /-- Smoothness up to the boundary. -/
  smooth : ∀ x, 0 ≤ x → ContDiffAt ℝ ∞ field x
  /-- Forward invariance, tested at the end of each finite solution segment. -/
  invariant : ∀ T : ℝ, 0 ≤ T → ∀ γ : ℝ → ι → ℝ, 0 ≤ γ 0 →
    IsIntegralCurveOn γ (fun _ => field) (Icc 0 T) → 0 ≤ γ T

namespace ConcentrationSystem

variable {ι : Type*} [Fintype ι] (D : ConcentrationSystem ι)

/-- The real span of all velocities at nonnegative states, including boundary states.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.1)][joshi2022foundations]. -/
noncomputable def kineticSubspace : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (D.field '' Ici 0)

/-- Two states are compatible if both are nonnegative and their difference belongs to the
kinetic subspace.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.1)][joshi2022foundations]. -/
def Compatible (x y : ι → ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ y - x ∈ D.kineticSubspace

/-- Two sets are compatible if they contain a compatible pair, one state from each set.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.1)][joshi2022foundations]. -/
def CompatibleSets (A B : Set (ι → ℝ)) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, D.Compatible x y

/-- Compatibility of `x` with the strictly positive part of the level set `y i = a`.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definitions 2.1 and 2.3)][joshi2022foundations]. -/
def CompatibleWithLevel (x : ι → ℝ) (i : ι) (a : ℝ) : Prop :=
  D.CompatibleSets {x} {y | (∀ j, 0 < y j) ∧ y i = a}

/-- The zeros of the field with every coordinate strictly positive.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (§2, p. 7)][joshi2022foundations]. -/
def positiveSteadyStates : Set (ι → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ D.field x = 0}

/-- Coordinate `i` has static ACR at the positive value `a` if there is at least one positive
steady state and every such state has `i`-th coordinate `a`.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.2)][joshi2022foundations]. -/
def IsStaticACR (i : ι) (a : ℝ) : Prop :=
  0 < a ∧ D.positiveSteadyStates.Nonempty ∧ ∀ x ∈ D.positiveSteadyStates, x i = a

/-- A static ACR system has at least one coordinate with a static ACR value.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.2)][joshi2022foundations]. -/
def HasStaticACR : Prop := ∃ i a, D.IsStaticACR i a

/-- A nonnegative trajectory from `x` solving the ODE on `[0,T)` for `0 < T ≤ ∞`.
The derivative at zero is taken from the right. Values outside `I` are immaterial.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.3)][joshi2022foundations]. -/
def IsForwardSolution (x : ι → ℝ) (I : Set ℝ) (γ : ℝ → ι → ℝ) : Prop :=
  (I = Ici 0 ∨ ∃ T > 0, I = Ico 0 T) ∧ γ 0 = x ∧ MapsTo γ I (Ici 0) ∧
    IsIntegralCurveOn γ (fun _ => D.field) I

/-- `γ` solves the system from `x` on `I` and every forward solution from `x` is its restriction,
with equality required only on the competing solution's time interval.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.3)][joshi2022foundations]. -/
def IsUniqueMaximalSolution (x : ι → ℝ) (I : Set ℝ) (γ : ℝ → ι → ℝ) : Prop :=
  D.IsForwardSolution x I γ ∧ ∀ J δ, D.IsForwardSolution x J δ → J ⊆ I ∧ EqOn δ γ J

/-- Coordinate `i` has dynamic ACR at `a > 0` if its velocity is not identically zero on the
closed orthant and each strictly positive initial state compatible with the positive level set
has a unique maximal solution along which coordinate `i` tends to `a`. The upper-end filter
on the time interval itself gives the limit from below at a finite endpoint, or at infinity.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.3)][joshi2022foundations]. -/
def IsDynamicACR (i : ι) (a : ℝ) : Prop :=
  0 < a ∧ (∃ z, 0 ≤ z ∧ D.field z i ≠ 0) ∧
    ∀ x, (∀ j, 0 < x j) → D.CompatibleWithLevel x i a →
      ∃ I γ, D.IsUniqueMaximalSolution x I γ ∧ Tendsto (fun t : I => γ t i) atTop (𝓝 a)

/-- A dynamic ACR system has at least one coordinate with a dynamic ACR value.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.3)][joshi2022foundations]. -/
def HasDynamicACR : Prop := ∃ i a, D.IsDynamicACR i a

/-- The `i`-th coordinates of positive states incompatible with the positive level set `x i = a`.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.5)][joshi2022foundations]. -/
def incompatibleCoordinates (i : ι) (a : ℝ) : Set ℝ :=
  (fun x => x i) '' {x | (∀ j, 0 < x j) ∧ ¬ D.CompatibleWithLevel x i a}

/-- Full basin dynamic ACR at `a`: dynamic ACR with no incompatible positive initial state.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.5)][joshi2022foundations]. -/
def IsFullBasinACR (i : ι) (a : ℝ) : Prop :=
  D.IsDynamicACR i a ∧ D.incompatibleCoordinates i a = ∅

/-- Wide basin dynamic ACR at `a`: dynamic ACR with the incompatible initial values of coordinate
`i` bounded above, allowing the empty set.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.5)][joshi2022foundations]. -/
def IsWideBasinACR (i : ι) (a : ℝ) : Prop :=
  D.IsDynamicACR i a ∧ BddAbove (D.incompatibleCoordinates i a)

/-- Narrow basin dynamic ACR at `a`: dynamic ACR with the incompatible initial values of
coordinate `i` unbounded above.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Definition 2.5)][joshi2022foundations]. -/
def IsNarrowBasinACR (i : ι) (a : ℝ) : Prop :=
  D.IsDynamicACR i a ∧ ¬ BddAbove (D.incompatibleCoordinates i a)

/-- `a` is a positive steady state attracting the entire positive orthant: from every strictly
positive state the unique maximal solution exists for all forward times and tends to `a`.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.6)][joshi2022foundations]. -/
def IsGloballyAttracting (a : ι → ℝ) : Prop :=
  a ∈ D.positiveSteadyStates ∧ ∀ x, (∀ j, 0 < x j) →
    ∃ γ, D.IsUniqueMaximalSolution x (Ici 0) γ ∧ Tendsto γ atTop (𝓝 a)

variable {D} {i : ι} {a b : ℝ}

/-- Two static ACR values of the same coordinate coincide.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.4)][joshi2022foundations]. -/
theorem IsStaticACR.unique (ha : D.IsStaticACR i a) (hb : D.IsStaticACR i b) : a = b := by
  obtain ⟨x, hx⟩ := ha.2.1
  exact (ha.2.2 x hx).symm.trans (hb.2.2 x hx)

/-- Two dynamic ACR values of the same coordinate coincide.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.4)][joshi2022foundations]. -/
theorem IsDynamicACR.unique (ha : D.IsDynamicACR i a) (hb : D.IsDynamicACR i b) : a = b := by
  classical
  obtain ⟨z, hz, hzi⟩ := ha.2.1
  -- Choose a kinetic displacement between the levels, then raise the other coordinates
  -- far enough that both endpoints are strictly positive.
  let v := ((b - a) / D.field z i) • D.field z
  have hv : v ∈ D.kineticSubspace :=
    D.kineticSubspace.smul_mem _ (Submodule.subset_span ⟨z, hz, rfl⟩)
  have hvi : v i = b - a := div_mul_cancel₀ _ hzi
  let x := fun j => if j = i then a else |v j| + 1
  have hxi : x i = a := by simp [x]
  have hyi : (x + v) i = b := by rw [Pi.add_apply, hxi, hvi, add_sub_cancel]
  have hx : ∀ j, 0 < x j := by
    intro j
    by_cases h : j = i
    · rw [h, hxi]
      exact ha.1
    · simp only [x, ite_eq_right h]
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hy : ∀ j, 0 < (x + v) j := by
    intro j
    by_cases h : j = i
    · rw [h, hyi]
      exact hb.1
    · simp only [Pi.add_apply, x, ite_eq_right h]
      exact neg_lt_iff_pos_add.mp ((neg_le_abs (v j)).trans_lt (lt_add_one _))
  have hx₀ : 0 ≤ x := fun j => (hx j).le
  obtain ⟨I, γ, ⟨hγ, hmax⟩, hlim⟩ := ha.2.2 x hx
    ⟨x, rfl, x, ⟨hx, hxi⟩, hx₀, hx₀, by simp⟩
  obtain ⟨J, δ, ⟨hδ, hmax'⟩, hlim'⟩ := hb.2.2 x hx
    ⟨x, rfl, x + v, ⟨hy, hyi⟩, hx₀, fun j => (hy j).le, by simpa using hv⟩
  have hIJ := Subset.antisymm (hmax' I γ hγ).1 (hmax J δ hδ).1
  subst J
  have hI : 0 ∈ I := by
    rcases hγ.1 with rfl | ⟨T, hT, rfl⟩
    · exact le_rfl
    · exact ⟨le_rfl, hT⟩
  have : Nonempty I := ⟨⟨0, hI⟩⟩
  exact tendsto_nhds_unique_of_forall hlim hlim' fun t =>
    congrFun ((hmax' I γ hγ).2 t.property) i

/-- Exactly one strictly positive equilibrium exists if and only if each coordinate admits a
static ACR value. With no species the unique state is vacuously positive and stationary.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.6(1))][joshi2022foundations]. -/
theorem existsUnique_positiveSteadyState_iff (D : ConcentrationSystem ι) :
    (∃! x, x ∈ D.positiveSteadyStates) ↔ ∀ i, ∃ a, D.IsStaticACR i a := by
  constructor
  · rintro ⟨x, hx, hu⟩ i
    exact ⟨x i, hx.1 i, ⟨x, hx⟩, fun y hy => congrFun (hu y hy) i⟩
  intro h
  rcases isEmpty_or_nonempty ι with he | hn
  · exact ⟨0, ⟨fun j => isEmptyElim j, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  obtain ⟨i⟩ := hn
  obtain ⟨a, ha⟩ := h i
  obtain ⟨x, hx⟩ := ha.2.1
  refine ⟨x, hx, fun y hy => funext fun j => ?_⟩
  obtain ⟨b, hb⟩ := h j
  exact (hb.2.2 y hy).trans (hb.2.2 x hx).symm

/-- For a dynamic ACR coordinate with value `a`, static ACR at that same value is equivalent to
existence of a positive steady state and compatibility of every positive steady state with the
positive level set at `a`.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.8)][joshi2022foundations]. -/
theorem IsDynamicACR.static_iff (h : D.IsDynamicACR i a) :
    D.IsStaticACR i a ↔ D.positiveSteadyStates.Nonempty ∧
      ∀ x ∈ D.positiveSteadyStates, D.CompatibleWithLevel x i a := by
  constructor
  · refine fun hs => ⟨hs.2.1, fun x hx => ?_⟩
    have hx₀ : 0 ≤ x := fun j => (hx.1 j).le
    exact ⟨x, rfl, x, ⟨hx.1, hs.2.2 x hx⟩, hx₀, hx₀, by simp⟩
  rintro ⟨hne, hc⟩
  refine ⟨h.1, hne, fun x hx => ?_⟩
  obtain ⟨I, γ, ⟨hγ, hmax⟩, ht⟩ := h.2.2 x hx.1 (hc x hx)
  have hconst : D.IsForwardSolution x (Ici 0) (fun _ => x) := by
    refine ⟨Or.inl rfl, rfl, fun _ _ j => (hx.1 j).le, fun t _ => ?_⟩
    simpa only [hx.2] using hasDerivWithinAt_const t (Ici (0 : ℝ)) x
  obtain ⟨hsub, heq⟩ := hmax _ _ hconst
  have hI : I ⊆ Ici 0 := by
    rcases hγ.1 with rfl | ⟨T, _, rfl⟩
    · exact Subset.rfl
    · exact Ico_subset_Ici_self
  have : Nonempty I := ⟨⟨0, hsub le_rfl⟩⟩
  exact tendsto_nhds_unique_of_forall tendsto_const_nhds ht fun t =>
    congrFun (heq (hI t.property)) i

end ConcentrationSystem
end Domains.Biology.Dynamics
