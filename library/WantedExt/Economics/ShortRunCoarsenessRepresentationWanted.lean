/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.MenuSupportFunctions
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Closeds

@[expose] public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped NNReal
open MathlibExt.Economics.MenuSupportFunctionsWanted (menuMixture)

namespace MathlibExt.Economics.MenuPreferenceRepresentationWanted

def lotteries (B : Type*) : Set (B → ℝ) :=
  Set.range (fun q : Convexity.StdSimplex ℝ B => fun b => q.weights b)

abbrev Menu (B : Type*) :=
  {x : NonemptyCompacts (B → ℝ) // (x : Set (B → ℝ)) ⊆ lotteries B}

instance (B : Type*) : Coe (Menu B) (Set (B → ℝ)) :=
  ⟨fun x => (x.val : Set (B → ℝ))⟩

def reference (B : Type*) [DecidableEq B] (bStar : B) (p : ℝ) : Set (B → ℝ) :=
  menuMixture B (lotteries B) {fun b => (Convexity.StdSimplex.single bStar).weights b} p

def lotteryDominates (B : Type*) (bStar : B) (β γ : B → ℝ) : Prop :=
  β bStar ≤ γ bStar ∧ ∀ b, b ≠ bStar → γ b ≤ β b

def menuDominates (B : Type*) (bStar : B) (x y : Set (B → ℝ)) : Prop :=
  ∀ γ ∈ y, ∃ β ∈ x, lotteryDominates B bStar β γ

abbrev State (B : Type*) (bStar : B) :=
  {u : B → ℝ // (∀ b, 0 ≤ u b) ∧ u bStar = 0 ∧ IsGreatest (Set.range u) 1}

def support (B : Type*) [Fintype B] (bStar : B) (x : Menu B)
    (u : State B bStar) : ℝ :=
  sSup ((fun β : B → ℝ => ∑ b, β b * u.val b) '' (x : Set (B → ℝ)))

def score (B : Type*) [Fintype B] (bStar : B)
    (π : ProbabilityMeasure (State B bStar)) (x : Menu B) : ℝ :=
  ∫ u, support B bStar x u ∂(π : Measure (State B bStar))

def value (B : Type*) [Fintype B] (bStar : B)
    (priors : Set (ProbabilityMeasure (State B bStar))) (x : Menu B) : ℝ :=
  sInf ((fun π => score B bStar π x) '' priors)

structure MenuAxioms (B : Type*) [DecidableEq B] (bStar : B)
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) : Prop where
  order : (∀ x y : Menu B, R x y ∨ R y x) ∧
    ∀ x y z : Menu B, R x y → R y z → R x z
  monotonicity : ∀ x y : Menu B, (x : Set (B → ℝ)) ⊆ y → R y x
  randomization : ∀ x : Menu B,
    R x (convexHull ℝ (x : Set (B → ℝ))) ∧ R (convexHull ℝ (x : Set (B → ℝ))) x
  nondegeneracy : ∃ x y : Menu B, R y x ∧ ¬ R x y
  preferenceConvexity : ∀ x y : Menu B, R y x →
    ∀ α ∈ Set.Icc (0 : ℝ) 1, R (menuMixture B y x α) x
  worst : ∀ x y : Menu B, menuDominates B bStar x y →
    R x ((x : Set (B → ℝ)) ∪ y) ∧ R ((x : Set (B → ℝ)) ∪ y) x
  certaintyIndependence : ∀ x y : Menu B, ∀ p ∈ Set.Icc (0 : ℝ) 1,
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      R y x ↔ R (menuMixture B y (reference B bStar p) α) (menuMixture B x (reference B bStar p) α)
  mildContinuity : ∀ x : Menu B,
    IsClosed {p : Set.Icc (0 : ℝ) 1 | R (reference B bStar p.val) x} ∧
    IsClosed {p : Set.Icc (0 : ℝ) 1 | R x (reference B bStar p.val)}

structure IsRepresentation (B : Type*) [Fintype B] (bStar : B)
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop)
    (priors : Set (ProbabilityMeasure (State B bStar))) : Prop where
  nonempty : priors.Nonempty
  convex : Convex ℝ≥0 ((fun π : ProbabilityMeasure (State B bStar) =>
    (π : Measure (State B bStar))) '' priors)
  weakStarCompact : IsCompact priors
  maximum : ∀ (x : Menu B) (u : State B bStar),
    IsGreatest ((fun β : B → ℝ => ∑ b, β b * u.val b) '' (x : Set (B → ℝ)))
      (support B bStar x u)
  integrable : ∀ π ∈ priors, ∀ x : Menu B,
    Integrable (support B bStar x) (π : Measure (State B bStar))
  minimum : ∀ x : Menu B,
    IsLeast ((fun π => score B bStar π x) '' priors) (value B bStar priors x)
  represents : ∀ x y : Menu B, R x y ↔ value B bStar priors y ≤ value B bStar priors x

/-- **Representation of preferences over menus under short-run coarseness.** For a finite
set of at least two actions and a fixed worst action, order, monotonicity, indifference to
randomization, nondegeneracy, preference convexity, worst, certainty independence and mild
continuity are equivalent to representation by
`W(x) = min {∫ u, max {∑ b, β b * u b | β ∈ x} dπ(u) | π ∈ Π}`,
where `Π` is a nonempty convex weak*-compact set of Borel probability measures on the
nonnegative utility vectors with `u(bStar) = 0` and `max u = 1`. A smallest representing
`Π` exists under inclusion, and it is a singleton exactly when mixing indifferent menus
never improves on either menu.

Lotteries are the vectors of Mathlib's finite standard simplex, with the pointwise topology
(which equals weak convergence here); menus are nonempty compact subsets of that simplex
(equivalently nonempty closed subsets), with the inherited Hausdorff metric. The ambient
set relation `R` is restricted to these menus; all sets in the axioms are also menus.
Utility states carry the induced topology and Borel sigma algebra. Probability measures
carry Mathlib's topology of weak convergence, which is the weak* topology on this compact
state space. Convexity is expressed after inclusion into measures, over nonnegative real
scalars. `maximum` and `minimum` require attainment, and `integrable` makes the real-valued
integrals explicit. Mild continuity is relative to `[0,1]`.

Source: L. G. Epstein, M. Marinacci and K. Seo, "Coarse contingencies and ambiguity",
*Theoretical Economics* 2 (2007), 355–394, Sections 2–3, pp. 360–365, equation (5) and
Theorem 1:
https://www.econometricsociety.org/publications/theoretical-economics/2007/12/13/Coarse-contingencies-and-ambiguity. -/
theorem_wanted menuPreferenceRepresentation
    (B : Type*) [Fintype B] [DecidableEq B] (hCard : 2 ≤ Fintype.card B) (bStar : B)
    (R : Set (B → ℝ) → Set (B → ℝ) → Prop) :
    (MenuAxioms B bStar R ↔
      ∃ priors : Set (ProbabilityMeasure (State B bStar)), IsRepresentation B bStar R priors) ∧
    (MenuAxioms B bStar R →
      ∃ priors : Set (ProbabilityMeasure (State B bStar)),
        IsRepresentation B bStar R priors ∧
        (∀ priors' : Set (ProbabilityMeasure (State B bStar)),
          IsRepresentation B bStar R priors' → priors ⊆ priors') ∧
        ((∃ π : ProbabilityMeasure (State B bStar), priors = {π}) ↔
          ∀ x y : Menu B, R x y ∧ R y x →
            ∀ α ∈ Set.Icc (0 : ℝ) 1, R x (menuMixture B x y α)))

end MathlibExt.Economics.MenuPreferenceRepresentationWanted
