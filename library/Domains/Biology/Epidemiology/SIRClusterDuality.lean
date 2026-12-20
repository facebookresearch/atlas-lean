/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Cluster duality for the one-dimensional stochastic SIR model

`cluster_duality` proves duality in expectation with the two-layer cluster walk and
derives the cluster series and the translation-invariant evolution equation.
-/

@[expose] public section

namespace WantedExt.Biology.SIRClusterDualityWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The three possible states at a lattice site. -/
inductive SiteState
  | susceptible
  | infectious
  | recovered
  deriving DecidableEq

instance : MeasurableSpace SiteState := ⊤

instance : MeasurableSingletonClass SiteState := ⟨fun _ => trivial⟩

/-- Spatial SIR configurations, with the product sigma-algebra. -/
abbrev Configuration := ℤ → SiteState

/-- The infectious-left and recovered-left cluster layers. -/
inductive Layer
  | G
  | J
  deriving DecidableEq

instance : MeasurableSpace Layer := ⊤

instance : MeasurableSingletonClass Layer := ⟨fun _ => trivial⟩

/-- `none` is the trap; `some (r,n,i)` has strictly positive cluster length `n`. -/
abbrev DualState := Option (ℤ × ℕ+ × Layer)

instance : MeasurableSpace DualState := ⊤

instance : MeasurableSingletonClass DualState := ⟨fun _ => trivial⟩

/-- Increase a positive cluster length by a nonnegative integer. -/
def extendLength (n : ℕ+) (k : ℕ) : ℕ+ :=
  ⟨(n : ℕ) + k, lt_of_lt_of_le n.pos (Nat.le_add_right _ _)⟩

/-- The site-state indicator `ηˣᵃ`. -/
def siteIndicator (η : Configuration) (x : ℤ) (a : SiteState) : ℝ :=
  if η x = a then 1 else 0

/-- The cluster duality function: `I Sⁿ I` on `G`, `R Sⁿ I` on `J`, and zero at the trap. -/
def dualityFunction (η : Configuration) : DualState → ℝ
  | none => 0
  | some (r, n, i) =>
      siteIndicator η (r - 1) (match i with | .G => .infectious | .J => .recovered) *
        (∏ j ∈ Finset.range (n : ℕ), siteIndicator η (r + (j : ℤ)) .susceptible) *
        siteIndicator η (r + ((n : ℕ) : ℤ)) .infectious

/-- A cylinder observable depending only on the sites of `Λ`. -/
def cylinder (Λ : Finset ℤ) (f : (Λ → SiteState) → ℝ) (η : Configuration) : ℝ :=
  f (fun x => η x)

/-- The nearest-neighbour SIR generator on cylinder observables. Each infectious neighbour
infects a susceptible site at rate `β`; infectious sites recover at rate `γ`.
Franceschini, Saada, Schütz and Velasco define this generator, (4.3), for rates `β > 0` and
`γ > 0`. -/
def sirGenerator (β γ : ℝ) (Λ : Finset ℤ) (f : (Λ → SiteState) → ℝ)
    (η : Configuration) : ℝ :=
  ∑ x ∈ Λ,
    (β * siteIndicator η x .susceptible *
      (siteIndicator η (x - 1) .infectious + siteIndicator η (x + 1) .infectious) *
      (cylinder Λ f (Function.update η x .infectious) - cylinder Λ f η) +
    γ * siteIndicator η x .infectious *
      (cylinder Λ f (Function.update η x .recovered) - cylinder Λ f η))

/-- The dual walk generator, including all four transitions and the absorbing trap.
Franceschini, Saada, Schütz and Velasco's dual walk, (4.13)–(4.14), has `β > 0` and `γ > 0`. -/
def dualGenerator (β γ : ℝ) (f : DualState → ℝ) : DualState → ℝ
  | none => 0
  | some (r, n, i) =>
      β * (f (some (r, extendLength n 1, i)) - f (some (r, n, i))) +
        match i with
        | .G => β * (f (some (r - 1, extendLength n 1, .G)) - f (some (r, n, .G))) +
            2 * γ * (f none - f (some (r, n, .G)))
        | .J => γ * (f (some (r, n, .G)) - f (some (r, n, .J)))

/-- Probability transition kernels with the initial condition and Chapman–Kolmogorov law. -/
def IsTransitionSemigroup {X : Type*} [MeasurableSpace X]
    (P : ℝ≥0 → Kernel X X) : Prop :=
  (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
    ∀ s t, P (s + t) = (P t) ∘ₖ (P s)

/-- The spatial SIR transition semigroup, characterized by its forward generator equation
for every cylinder observable. At zero the time derivative is a right derivative.
In Franceschini, Saada, Schütz and Velasco, `β > 0` and `γ > 0`. -/
def IsSIRSemigroup (β γ : ℝ) (P : ℝ≥0 → Kernel Configuration Configuration) : Prop :=
  IsTransitionSemigroup P ∧
    ∀ (Λ : Finset ℤ) (f : (Λ → SiteState) → ℝ) (η : Configuration) (t : ℝ≥0),
      HasDerivWithinAt (fun s : ℝ => ∫ ζ, cylinder Λ f ζ ∂P s.toNNReal η)
        (∫ ζ, sirGenerator β γ Λ f ζ ∂P t η) (Set.Ici 0) (t : ℝ)

/-- The dual transition semigroup, characterized by the forward generator equation on all
bounded observables. Its exit rates are uniformly bounded.
In Franceschini, Saada, Schütz and Velasco, `β > 0` and `γ > 0`. -/
def IsDualSemigroup (β γ : ℝ) (Q : ℝ≥0 → Kernel DualState DualState) : Prop :=
  IsTransitionSemigroup Q ∧
    ∀ (f : DualState → ℝ), (∃ C : ℝ, ∀ ξ, |f ξ| ≤ C) →
      ∀ (ξ : DualState) (t : ℝ≥0),
        HasDerivWithinAt (fun s : ℝ => ∫ ξ', f ξ' ∂Q s.toNNReal ξ)
          (∫ ξ', dualGenerator β γ f ξ' ∂Q t ξ) (Set.Ici 0) (t : ℝ)

/-- A cluster expectation for a fixed initial configuration. Negative times are evaluated
at zero; the result concerns nonnegative times. For the SIR semigroup and `t ≥ 0` this is
Franceschini, Saada, Schütz and Velasco's `G^η(r,n,t)` (layer `G`) or `J^η(r,n,t)` (layer
`J`). -/
noncomputable def clusterFrom (P : ℝ≥0 → Kernel Configuration Configuration)
    (η : Configuration) (r : ℤ) (n : ℕ+) (i : Layer) (t : ℝ) : ℝ :=
  ∫ ζ, dualityFunction ζ (some (r, n, i)) ∂P t.toNNReal η

/-- The cluster expectation `clusterFrom` averaged over the initial law `ν`. For the SIR
semigroup, a probability law `ν` and `t ≥ 0` this is Franceschini, Saada, Schütz and Velasco's
`G^ν(r,n,t)` or `J^ν(r,n,t)` according to the layer, (4.6) and (4.8); negative times are
evaluated at zero. -/
noncomputable def cluster (P : ℝ≥0 → Kernel Configuration Configuration)
    (ν : Measure Configuration) (r : ℤ) (n : ℕ+) (i : Layer) (t : ℝ) : ℝ :=
  ∫ η, clusterFrom P η r n i t ∂ν

/-- Invariance of the initial law under every integer translation of the lattice. -/
def IsTranslationInvariant (ν : Measure Configuration) : Prop :=
  ∀ k : ℤ, MeasurePreserving (fun η : Configuration => fun x : ℤ => η (x + k)) ν ν

section Helpers

open Set Filter
open scoped Topology

private def leftState : Layer → SiteState
  | .G => .infectious
  | .J => .recovered

private def sites (l u : ℤ) : Finset ℤ := Finset.Icc l u

private def required (l u : ℤ) (i : Layer) (x : ℤ) : SiteState :=
  if x = l then leftState i else if x = u then .infectious else .susceptible

private def fits (l u : ℤ) (i : Layer) (η : Configuration) : Prop :=
  ∀ x ∈ sites l u, η x = required l u i x

private def fitsExcept (l u : ℤ) (i : Layer) (η : Configuration) (x : ℤ) : Prop :=
  ∀ y ∈ sites l u, y ≠ x → η y = required l u i y

private noncomputable def observable (l u : ℤ) (i : Layer) (η : Configuration) : ℝ :=
  ∏ x ∈ sites l u, siteIndicator η x (required l u i x)

private noncomputable def observableOn (l u : ℤ) (i : Layer) (f : sites l u → SiteState) : ℝ :=
  observable l u i (fun x => if h : x ∈ sites l u then f ⟨x, h⟩ else .susceptible)

private theorem cylinder_observableOn (l u : ℤ) (i : Layer) (η : Configuration) :
    cylinder (sites l u) (observableOn l u i) η = observable l u i η := by
  unfold cylinder observableOn observable
  exact Finset.prod_congr rfl (fun x hx => by simp [siteIndicator, hx])

open scoped Classical in
private theorem prod_indicator {α : Type*} (s : Finset α) (f g : α → SiteState) :
    ∏ x ∈ s, (if f x = g x then (1 : ℝ) else 0) =
      if ∀ x ∈ s, f x = g x then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one (fun x hx => ite_eq_left (h x hx))
  · push Not at h
    obtain ⟨x, hx, hne⟩ := h
    exact Finset.prod_eq_zero hx (ite_eq_right hne)

open scoped Classical in
private theorem observable_eq_if (l u : ℤ) (i : Layer) (η : Configuration) :
    observable l u i η = if fits l u i η then 1 else 0 := by
  classical
  unfold observable siteIndicator
  rw [prod_indicator]
  by_cases h : fits l u i η
  · rw [ite_eq_left (show ∀ x ∈ sites l u, η x = required l u i x from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (∀ x ∈ sites l u, η x = required l u i x) from h), ite_eq_right h]

private theorem extendLength_nat (n : ℕ+) (k : ℕ) :
    (extendLength n k : ℕ) = (n : ℕ) + k := rfl

private theorem extendLength_int (n : ℕ+) (k : ℕ) :
    ((extendLength n k : ℕ) : ℤ) = ((n : ℕ) : ℤ) + (k : ℤ) := by
  rw [extendLength_nat, Nat.cast_add]

private theorem extendLength_zero (n : ℕ+) : extendLength n 0 = n := by
  apply Subtype.ext
  rfl

private theorem extendLength_extend (n : ℕ+) (a b : ℕ) :
    extendLength (extendLength n a) b = extendLength n (a + b) := by
  apply Subtype.ext
  exact Nat.add_assoc _ _ _

private theorem dualityFunction_eq_observable
    (η : Configuration) (r : ℤ) (n : ℕ+) (i : Layer) :
    dualityFunction η (some (r, n, i)) = observable (r - 1) (r + ((n : ℕ) : ℤ)) i η := by
  classical
  let u : ℤ := r + ((n : ℕ) : ℤ)
  have hn := n.pos
  have hlu : r - 1 < u := by dsimp [u]; omega
  have hsites :
      sites (r - 1) u = insert (r - 1) (insert u ((Finset.range (n : ℕ)).image
        (fun j : ℕ => r + (j : ℤ)))) := by
    ext x
    simp only [sites, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      by_cases hl : x = r - 1
      · exact Or.inl hl
      by_cases hr : x = u
      · exact Or.inr (Or.inl hr)
      exact Or.inr (Or.inr ⟨(x - r).toNat, by dsimp [u] at *; omega, by omega⟩)
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩) <;> dsimp [u] at * <;> omega
  have hleft : r - 1 ∉ insert u ((Finset.range (n : ℕ)).image (fun j : ℕ => r + (j : ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    rintro (h | ⟨j, _, h⟩) <;> omega
  have hright : u ∉ (Finset.range (n : ℕ)).image (fun j : ℕ => r + (j : ℤ)) := by
    simp only [Finset.mem_image, Finset.mem_range]
    rintro ⟨j, hj, h⟩
    dsimp [u] at h
    omega
  unfold observable
  rw [hsites, Finset.prod_insert hleft, Finset.prod_insert hright, Finset.prod_image]
  · have hmiddle : (∏ j ∈ Finset.range (n : ℕ),
          siteIndicator η (r + (j : ℤ)) (required (r - 1) u i (r + (j : ℤ)))) =
        ∏ j ∈ Finset.range (n : ℕ), siteIndicator η (r + (j : ℤ)) .susceptible := by
      apply Finset.prod_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      have h₁ : r + (j : ℤ) ≠ r - 1 := by omega
      have h₂ : r + (j : ℤ) ≠ u := by dsimp [u]; omega
      simp [required, h₁, h₂]
    rw [hmiddle]
    have hL : required (r - 1) u i (r - 1) = leftState i := by simp [required]
    have hR : required (r - 1) u i u = .infectious := by simp [required, hlu.ne']
    rw [hL, hR]
    cases i <;> simp only [dualityFunction, leftState] <;> ring
  · intro a _ b _ hab
    change r + (a : ℤ) = r + (b : ℤ) at hab
    omega

private theorem fits_iff (l u : ℤ) (i : Layer) (η : Configuration) (x : ℤ)
    (hx : x ∈ sites l u) :
    fits l u i η ↔ fitsExcept l u i η x ∧ η x = required l u i x := by
  constructor
  · exact fun h => ⟨fun y hy _ => h y hy, h x hx⟩
  · rintro ⟨h, hₓ⟩ y hy
    by_cases e : y = x
    · simpa [e] using hₓ
    · exact h y hy e

private theorem fits_update_iff (l u : ℤ) (i : Layer) (η : Configuration) (x : ℤ)
    (hx : x ∈ sites l u) (a : SiteState) :
    fits l u i (Function.update η x a) ↔ fitsExcept l u i η x ∧ a = required l u i x := by
  rw [fits_iff _ _ _ _ _ hx]
  simp only [fitsExcept, Function.update_self]
  constructor <;> rintro ⟨h, ha⟩ <;> refine ⟨?_, ha⟩ <;>
    intro y hy hne <;> simpa [Function.update_of_ne hne] using h y hy hne

private theorem fits_extend_right {l u : ℤ} (hlu : l < u) (i : Layer) (η : Configuration) :
    fits l (u + 1) i η ↔
      fitsExcept l u i η u ∧ η u = .susceptible ∧ η (u + 1) = .infectious := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro y hy hne
      have hy' := Finset.mem_Icc.mp hy
      have hy'' : y ∈ sites l (u + 1) := Finset.mem_Icc.mpr ⟨hy'.1, by omega⟩
      have hup : y ≠ u + 1 := by omega
      simpa [required, hne, hup] using h y hy''
    · simpa [required, hlu.ne'] using h u (Finset.mem_Icc.mpr ⟨hlu.le, by omega⟩)
    · have hne : u + 1 ≠ l := by omega
      simpa [required, hne] using h (u + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · rintro ⟨h, hu, hu'⟩ y hy
    have hy' := Finset.mem_Icc.mp hy
    by_cases e : y = u + 1
    · subst y
      have hne : u + 1 ≠ l := by omega
      simpa [required, hne] using hu'
    by_cases e' : y = u
    · subst y
      simpa [required, hlu.ne'] using hu
    have hy'' : y ∈ sites l u := Finset.mem_Icc.mpr ⟨hy'.1, by omega⟩
    simpa [required, e, e'] using h y hy'' e'

private theorem fits_extend_left {l u : ℤ} (hlu : l < u) (η : Configuration) :
    fits (l - 1) u .G η ↔
      fitsExcept l u .G η l ∧ η l = .susceptible ∧ η (l - 1) = .infectious := by
  have hprev : l ≠ l - 1 := by omega
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro y hy hne
      have hy' := Finset.mem_Icc.mp hy
      have hy'' : y ∈ sites (l - 1) u := Finset.mem_Icc.mpr ⟨by omega, hy'.2⟩
      have hlow : y ≠ l - 1 := by omega
      simpa [required, hne, hlow] using h y hy''
    · simpa [required, hlu.ne, hprev] using h l (Finset.mem_Icc.mpr ⟨by omega, hlu.le⟩)
    · simpa [required, leftState] using h (l - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · rintro ⟨h, hl, hl'⟩ y hy
    have hy' := Finset.mem_Icc.mp hy
    by_cases e : y = l - 1
    · subst y
      simpa [required, leftState] using hl'
    by_cases e' : y = l
    · subst y
      simpa [required, hlu.ne, hprev] using hl
    have hy'' : y ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, hy'.2⟩
    simpa [required, e, e'] using h y hy'' e'

private theorem fitsExcept_left_layer {l u : ℤ} (η : Configuration) :
    fitsExcept l u .G η l ↔ fitsExcept l u .J η l := by
  unfold fitsExcept
  constructor <;> intro h y hy hn <;> simpa [required, hn] using h y hy hn

-- Only the endpoints and their immediate interior neighbors contribute to the generator.
private noncomputable def siteTerm (β γ : ℝ) (l u : ℤ) (i : Layer) (η : Configuration)
    (x : ℤ) : ℝ :=
  β * siteIndicator η x .susceptible *
    (siteIndicator η (x - 1) .infectious + siteIndicator η (x + 1) .infectious) *
    (observable l u i (Function.update η x .infectious) - observable l u i η) +
  γ * siteIndicator η x .infectious *
    (observable l u i (Function.update η x .recovered) - observable l u i η)

private theorem siteTerm_left (β γ : ℝ) {l u : ℤ} (hlu : l + 1 < u)
    (i : Layer) (η : Configuration) :
    siteTerm β γ l u i η l =
      match i with
      | .G => β * observable (l - 1) u .G η - γ * observable l u .G η
      | .J => γ * observable l u .G η := by
  classical
  have hx : l ∈ sites l u := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hn : l + 1 ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h₁ : l + 1 ≠ l := by omega
  have h₂ : l + 1 ≠ u := by omega
  have hneighbor (i : Layer) (h : fitsExcept l u i η l) : η (l + 1) = .susceptible := by
    simpa [required, h₁, h₂] using h (l + 1) hn h₁
  have hg : fits l u .G η ↔ fitsExcept l u .G η l ∧ η l = .infectious := by
    rw [fits_iff _ _ _ _ _ hx]
    simp [required, leftState]
  cases i
  · simp only [siteTerm, observable_eq_if, fits_update_iff _ _ _ _ _ hx,
      fits_extend_left (by omega : l < u), hg, required, ite_true, leftState]
    by_cases hm : fitsExcept l u .G η l
    · have hi := hneighbor .G hm
      cases hleft : η l <;> cases hout : η (l - 1) <;>
        simp [siteIndicator, hi, hleft, hout, hm]
    · simp [hm]
  · simp only [siteTerm, observable_eq_if, fits_update_iff _ _ _ _ _ hx,
      fits_iff _ _ .J _ _ hx, hg, required, ite_true, leftState, fitsExcept_left_layer]
    by_cases hm : fitsExcept l u .J η l
    · cases hleft : η l <;> simp [siteIndicator, hleft, hm]
    · simp [hm]

private theorem siteTerm_right (β γ : ℝ) {l u : ℤ} (hlu : l + 1 < u)
    (i : Layer) (η : Configuration) :
    siteTerm β γ l u i η u = β * observable l (u + 1) i η - γ * observable l u i η := by
  classical
  have hl : u ≠ l := by omega
  have hx : u ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hn : u - 1 ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h₁ : u - 1 ≠ l := by omega
  have h₂ : u - 1 ≠ u := by omega
  simp only [siteTerm, observable_eq_if, fits_update_iff _ _ _ _ _ hx,
    fits_extend_right (by omega : l < u), fits_iff l u i η u hx, required,
    ite_eq_right hl, ite_true]
  by_cases hm : fitsExcept l u i η u
  · have hi : η (u - 1) = .susceptible := by
      simpa [required, h₁, h₂] using hm (u - 1) hn h₂
    cases hright : η u <;> cases hout : η (u + 1) <;>
      simp [siteIndicator, hi, hright, hout, hm]
  · simp [hm]

private theorem siteTerm_interior (β γ : ℝ) {l u x : ℤ} (hl : l < x) (hu : x < u)
    (i : Layer) (η : Configuration) :
    siteTerm β γ l u i η x =
      -((if x = l + 1 then (match i with | .G => β | .J => 0) else 0) *
        observable l u i η) - (if x = u - 1 then β else 0) * observable l u i η := by
  classical
  have hx : x ∈ sites l u := Finset.mem_Icc.mpr ⟨hl.le, hu.le⟩
  have hprev : x - 1 ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnext : x + 1 ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hne₁ : x - 1 ≠ x := by omega
  have hne₂ : x + 1 ≠ x := by omega
  have hprevu : x - 1 ≠ u := by omega
  have hnextl : x + 1 ≠ l := by omega
  simp only [siteTerm, observable_eq_if, fits_update_iff _ _ _ _ _ hx,
    fits_iff l u i η x hx, required, ite_eq_right hl.ne', ite_eq_right hu.ne]
  by_cases hm : fitsExcept l u i η x
  · have hp := hm (x - 1) hprev hne₁
    have hn := hm (x + 1) hnext hne₂
    have e₁ : x - 1 = l ↔ x = l + 1 := by omega
    have e₂ : x + 1 = u ↔ x = u - 1 := by omega
    simp only [required, ite_eq_right hprevu, ite_eq_right hnextl, e₁, e₂] at hp hn
    have hp' : siteIndicator η (x - 1) .infectious =
        (if x = l + 1 then (if leftState i = .infectious then 1 else 0) else 0) := by
      unfold siteIndicator
      rw [hp]
      by_cases he : x = l + 1 <;> simp [he]
    have hn' : siteIndicator η (x + 1) .infectious = (if x = u - 1 then 1 else 0) := by
      unfold siteIndicator
      rw [hn]
      by_cases he : x = u - 1 <;> simp [he]
    rw [hp', hn']
    cases h : η x <;> cases i <;> simp [siteIndicator, leftState, h, hm]
    split_ifs <;> ring
  · simp [hm]

private theorem generator_observable (β γ : ℝ) {l u : ℤ} (hlu : l + 1 < u)
    (i : Layer) (η : Configuration) :
    sirGenerator β γ (sites l u) (observableOn l u i) η =
      β * (observable l (u + 1) i η - observable l u i η) +
        match i with
        | .G => β * (observable (l - 1) u .G η - observable l u .G η) -
            2 * γ * observable l u .G η
        | .J => γ * (observable l u .G η - observable l u .J η) := by
  classical
  let L := match i with
    | .G => β * observable (l - 1) u .G η - γ * observable l u .G η
    | .J => γ * observable l u .G η
  let R := β * observable l (u + 1) i η - γ * observable l u i η
  let B := (match i with | .G => β | .J => 0) * observable l u i η
  let D := β * observable l u i η
  have hsum : ∑ x ∈ sites l u, siteTerm β γ l u i η x =
      ∑ x ∈ sites l u, ((if x = l then L else 0) + (if x = u then R else 0) -
        (if x = l + 1 then B else 0) - (if x = u - 1 then D else 0)) := by
    apply Finset.sum_congr rfl
    intro x hx
    have ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
    by_cases e₁ : x = l
    · subst x
      have h₁ : l ≠ u := by omega
      have h₂ : l ≠ l + 1 := by omega
      have h₃ : l ≠ u - 1 := by omega
      simpa [h₁, h₂, h₃, L] using siteTerm_left β γ hlu i η
    by_cases e₂ : x = u
    · subst x
      have h₁ : u ≠ l + 1 := by omega
      have h₂ : u ≠ u - 1 := by omega
      simpa [e₁, h₁, h₂, R] using siteTerm_right β γ hlu i η
    simp only [ite_eq_right e₁, ite_eq_right e₂, add_zero, zero_sub]
    rw [siteTerm_interior β γ (by omega : l < x) (by omega : x < u)]
    by_cases e₃ : x = l + 1 <;> by_cases e₄ : x = u - 1 <;> simp [e₃, e₄, B, D]
  have hl : l ∈ sites l u := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hu : u ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have h₁ : l + 1 ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h₂ : u - 1 ∈ sites l u := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [sirGenerator, cylinder_observableOn]
  change (∑ x ∈ sites l u, siteTerm β γ l u i η x) = _
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left hl, ite_eq_left hu, ite_eq_left h₁, ite_eq_left h₂]
  cases i <;> dsimp [L, R, B, D] <;> ring

private theorem dualityFunction_none (η : Configuration) : dualityFunction η none = 0 := rfl

private theorem generator_duality (β γ : ℝ) (η : Configuration) (r : ℤ) (n : ℕ+) (i : Layer) :
    sirGenerator β γ (sites (r - 1) (r + ((n : ℕ) : ℤ)))
      (observableOn (r - 1) (r + ((n : ℕ) : ℤ)) i) η =
      dualGenerator β γ (dualityFunction η) (some (r, n, i)) := by
  have hn := n.pos
  have hlu : r - 1 + 1 < r + ((n : ℕ) : ℤ) := by omega
  rw [generator_observable β γ hlu]
  cases i <;> simp only [dualGenerator, dualityFunction_eq_observable,
    extendLength_int, Nat.cast_one, dualityFunction_none]
  all_goals
    have hr : r + (((n : ℕ) : ℤ) + 1) = r + ((n : ℕ) : ℤ) + 1 := by omega
    rw [hr]
  · have hl : r - 1 + (((n : ℕ) : ℤ) + 1) = r + ((n : ℕ) : ℤ) := by omega
    rw [hl]
    ring

private theorem measurable_dualityFunction (ξ : DualState) :
    Measurable (fun η : Configuration => dualityFunction η ξ) := by
  classical
  rcases ξ with _ | ⟨r, n, i⟩
  · exact measurable_const
  rw [show (fun η => dualityFunction η (some (r, n, i))) =
      observable (r - 1) (r + ((n : ℕ) : ℤ)) i from
    funext fun η => dualityFunction_eq_observable η r n i]
  unfold observable
  refine Finset.measurable_fun_prod _ fun x _ => ?_
  exact Measurable.ite (measurable_pi_apply x (measurableSet_singleton _))
    measurable_const measurable_const

private theorem dualityFunction_bound (η : Configuration) (ξ : DualState) :
    |dualityFunction η ξ| ≤ 1 := by
  classical
  rcases ξ with _ | ⟨r, n, i⟩
  · simp [dualityFunction]
  rw [dualityFunction_eq_observable, observable_eq_if]
  split_ifs <;> norm_num

variable {X ι : Type*} [Fintype ι]

-- Each row of the dual generator is a finite linear combination of evaluations.
private noncomputable def finiteAction (c : X → ι → ℝ) (p : X → ι → X)
    (f : X → ℝ) (x : X) : ℝ := ∑ j, c x j * f (p x j)

private theorem finiteAction_bound {c : X → ι → ℝ} (p : X → ι → X)
    {f : X → ℝ} {B C : ℝ} (hc : ∀ x j, |c x j| ≤ C)
    (hf : ∀ x, |f x| ≤ B) (x : X) :
    |finiteAction c p f x| ≤ (Fintype.card ι : ℝ) * C * B := by
  unfold finiteAction
  calc
    |∑ j, c x j * f (p x j)| ≤ ∑ j, |c x j * f (p x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, C * B := by
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hc x j) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hc x j))
    _ = _ := by simp [mul_assoc]

private theorem finiteAction_measurable {A : Type*} [MeasurableSpace A]
    (c : X → ι → ℝ) (p : X → ι → X) (f : A → X → ℝ)
    (hf : ∀ x, Measurable (fun a => f a x)) (x : X) :
    Measurable (fun a => finiteAction c p (f a) x) :=
  Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hf (p x j))

private theorem integral_finiteAction {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (c : X → ι → ℝ) (p : X → ι → X) (f : A → X → ℝ)
    (hf : ∀ x, Integrable (fun a => f a x) μ) (x : X) :
    (∫ a, finiteAction c p (f a) x ∂μ) = finiteAction c p (fun y => ∫ a, f a y ∂μ) x := by
  unfold finiteAction
  rw [integral_finsetSum _ (fun j _ => (hf (p x j)).const_mul (c x j))]
  simp only [integral_const_mul]

private theorem hasDerivWithinAt_finiteAction (c : X → ι → ℝ) (p : X → ι → X)
    (f : ℝ → X → ℝ) (f' : X → ℝ) {s : Set ℝ} {t : ℝ}
    (hf : ∀ x, HasDerivWithinAt (fun z => f z x) (f' x) s t) (x : X) :
    HasDerivWithinAt (fun z => finiteAction c p (f z) x) (finiteAction c p f' x) s t :=
  HasDerivWithinAt.fun_sum fun j _ => (hf (p x j)).const_mul (c x j)

private def dualDestination : DualState → Fin 4 → DualState
  | none, _ => none
  | some (r, n, i), j =>
    match j.val with
    | 0 => some (r, extendLength n 1, i)
    | 1 => match i with
      | .G => some (r - 1, extendLength n 1, .G)
      | .J => some (r, n, .G)
    | 2 => none
    | _ => some (r, n, i)

private def dualWeight (β γ : ℝ) : DualState → Fin 4 → ℝ
  | none, _ => 0
  | some (_, _, i), j =>
    match j.val, i with
    | 0, _ => β
    | 1, .G => β
    | 1, .J => γ
    | 2, .G => 2 * γ
    | 2, .J => 0
    | _, .G => -(2 * (γ + β))
    | _, .J => -(γ + β)

private theorem dualGenerator_eq_action (β γ : ℝ) (f : DualState → ℝ) :
    dualGenerator β γ f = finiteAction (dualWeight β γ) dualDestination f := by
  funext ξ
  rcases ξ with _ | ⟨r, n, i⟩
  · simp [dualGenerator, finiteAction, dualWeight]
  cases i <;> simp [dualGenerator, finiteAction, Fin.sum_univ_succ, dualWeight, dualDestination] <;>
    ring

private theorem dualWeight_bound {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (ξ : DualState) (j : Fin 4) :
    |dualWeight β γ ξ j| ≤ 2 * (γ + β) := by
  rcases ξ with _ | ⟨r, n, i⟩
  · simp only [dualWeight, abs_zero]
    positivity
  have h := add_nonneg hγ.le hβ.le
  cases i <;> fin_cases j <;> dsimp [dualWeight] <;>
    simp only [abs_neg, abs_zero, abs_of_nonneg hβ.le, abs_of_nonneg hγ.le, abs_of_nonneg h,
      abs_of_nonneg (mul_nonneg zero_le_two h), abs_of_nonneg (mul_nonneg zero_le_two hγ.le)] <;>
    linarith

private theorem integrable_bounded {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun a => by
    simpa [Real.norm_eq_abs] using hC a)

private theorem integral_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    |∫ a, f a ∂μ| ≤ C := by
  simpa [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f)
      (Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hC a))

private theorem hasDeriv_integral_Ici {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f f' : ℝ → A → ℝ} {B C t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ u, Measurable (f u)) (hB : ∀ u a, |f u a| ≤ B)
    (hC : ∀ u ∈ Ici 0, ∀ a, |f' u a| ≤ C)
    (hd : ∀ u ∈ Ici 0, ∀ a, HasDerivWithinAt (fun v => f v a) (f' u a) (Ici 0) u) :
    HasDerivWithinAt (fun u => ∫ a, f u a ∂μ) (∫ a, f' t a ∂μ) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : ∀ᶠ u in 𝓝[Ici (0 : ℝ) \ {t}] t, u ∈ Ici (0 : ℝ) \ {t} :=
    self_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[Ici (0 : ℝ) \ {t}] t) (F := fun u a => slope (fun v => f v a) t u)
    (f := f' t) (fun _ => C)
    (Eventually.of_forall fun u => by
      simp only [slope_def_field]
      exact (((hf u).sub (hf t)).div_const _).aestronglyMeasurable)
    (hmem.mono fun u hu => Eventually.of_forall fun a => by
      have hLip := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_derivWithin_le
        (f := fun v => f v a) (fun v hv => (hd v hv a).differentiableWithinAt)
        (fun v hv => by
          rw [(hd v hv a).derivWithin (uniqueDiffOn_Ici _ v hv), Real.norm_eq_abs]
          exact hC v hv a) ht hu.1
      have hne : u - t ≠ 0 := sub_ne_zero.mpr (fun e => hu.2 (by simpa using e))
      rw [slope_def_field, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr hLip)
    (integrable_const C)
    (Eventually.of_forall fun a => (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht a)))
  apply hlim.congr'
  exact Eventually.of_forall fun u => by
    simp only [slope_def_field, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub
      (integrable_bounded (hf u) (hB u)) (integrable_bounded (hf t) (hB t))]

private theorem smooth_hierarchy {s : Set ℝ} {v : ℕ → ℝ → ℝ} (hs : UniqueDiffOn ℝ s)
    (hv : ∀ k u, u ∈ s → HasDerivWithinAt (v k) (v (k + 1) u) s u)
    (m k : ℕ) : ContDiffOn ℝ m (v k) s := by
  induction m generalizing k with
  | zero =>
    simpa using (show ContinuousOn (v k) s from fun u hu => (hv k u hu).continuousWithinAt)
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun u hu => (hv k u hu).differentiableWithinAt, by simp, ?_⟩
    exact (ih (k + 1)).congr fun u hu => (hv k u hu).derivWithin (hs u hu)

-- A geometric bound on the successive derivatives makes the Taylor remainder vanish.
private theorem taylor_hierarchy (v : ℕ → ℝ → ℝ) {t B C : ℝ} (ht : 0 < t)
    (hv : ∀ k u, u ∈ Icc 0 t → HasDerivWithinAt (v k) (v (k + 1) u) (Icc 0 t) u)
    (hb : ∀ k u, u ∈ Icc 0 t → |v k u| ≤ B * C ^ k) :
    v 0 t = ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * v k 0 := by
  have hs := uniqueDiffOn_Icc ht
  have h0 : 0 ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht.le⟩
  have h₁ : t ∈ Icc (0 : ℝ) t := ⟨ht.le, le_rfl⟩
  have hiter (k : ℕ) : EqOn (iteratedDerivWithin k (v 0) (Icc 0 t)) (v k) (Icc 0 t) := by
    induction k with
    | zero => simp [EqOn]
    | succ k ih =>
      intro u hu
      rw [iteratedDerivWithin_succ]
      exact ((hv k u hu).congr_of_mem ih hu).derivWithin (hs u hu)
  let coeff (k : ℕ) := (t ^ k / (k.factorial : ℝ)) * v k 0
  have hfact (k : ℕ) : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsum : Summable coeff := by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C * t)).mul_left B) ?_
    intro k
    rw [show coeff k = _ from rfl, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg ht.le _) (hfact k).le)]
    calc
      _ ≤ t ^ k / (k.factorial : ℝ) * (B * C ^ k) :=
        mul_le_mul_of_nonneg_left (hb k 0 h0) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have herr (k : ℕ) :
      |v 0 t - ∑ j ∈ Finset.range (k + 1), coeff j| ≤
        (B * (C * t)) * ((C * t) ^ k / (k.factorial : ℝ)) := by
    have hdiff : ContDiffOn ℝ (↑k + 1) (v 0) (Icc 0 t) := by
      simpa only [Nat.cast_succ] using smooth_hierarchy hs hv (k + 1) 0
    have hr := taylor_mean_remainder_bound hdiff h₁ (C := B * C ^ (k + 1))
      (fun u hu => by rw [hiter _ hu, Real.norm_eq_abs]; exact hb _ u hu)
    rw [taylor_within_apply, Real.norm_eq_abs, sub_zero] at hr
    simp only [smul_eq_mul, hiter _ h0] at hr
    have heq : (∑ j ∈ Finset.range (k + 1), coeff j) =
        ∑ j ∈ Finset.range (k + 1), ((j.factorial : ℝ)⁻¹ * t ^ j) * v j 0 := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [coeff]
      ring
    rw [heq]
    convert hr using 1
    rw [mul_pow, pow_succ C, pow_succ t]
    ring
  have hz : Tendsto (fun k : ℕ => (B * (C * t)) * ((C * t) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B * (C * t))).mul
      (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero
  have hp := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsub := tendsto_const_nhds.sub hp (a := v 0 t)
  have hAbs := hsub.abs
  have hle := le_of_tendsto_of_tendsto' hAbs hz herr
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

private theorem iterate_action_deriv (c : X → ι → ℝ) (p : X → ι → X)
    (u : ℝ → X → ℝ)
    (hu : ∀ t ∈ Ici 0, ∀ x,
      HasDerivWithinAt (fun s => u s x) (finiteAction c p (u t) x) (Ici 0) t)
    (k : ℕ) (t : ℝ) (ht : t ∈ Ici 0) (x : X) :
    HasDerivWithinAt (fun s => (finiteAction c p)^[k] (u s) x)
      ((finiteAction c p)^[k + 1] (u t) x) (Ici 0) t := by
  induction k generalizing x with
  | zero => exact hu t ht x
  | succ k ih =>
    simp only [Function.iterate_succ_apply'] at *
    exact hasDerivWithinAt_finiteAction c p _ _ ih x

private theorem iterate_action_bound {c : X → ι → ℝ} (p : X → ι → X)
    (f : X → ℝ) {B C : ℝ} (hc : ∀ x j, |c x j| ≤ C)
    (hf : ∀ x, |f x| ≤ B) (k : ℕ) (x : X) :
    |(finiteAction c p)^[k] f x| ≤ B * ((Fintype.card ι : ℝ) * C) ^ k := by
  induction k generalizing x with
  | zero => simpa using hf x
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    convert finiteAction_bound p hc ih x using 1
    ring

private theorem action_series {c : X → ι → ℝ} (p : X → ι → X) (u : ℝ → X → ℝ)
    {t B C : ℝ} (ht : 0 < t) (hc : ∀ x j, |c x j| ≤ C)
    (hu : ∀ s ∈ Ici 0, ∀ x,
      HasDerivWithinAt (fun z => u z x) (finiteAction c p (u s) x) (Ici 0) s)
    (hb : ∀ s ∈ Icc 0 t, ∀ x, |u s x| ≤ B) (x : X) :
    u t x = ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * (finiteAction c p)^[k] (u 0) x :=
  taylor_hierarchy (fun k s => (finiteAction c p)^[k] (u s) x) ht
    (fun k s hs => (iterate_action_deriv c p u hu k s hs.1 x).mono fun _ hy => hy.1)
    (fun k s hs => iterate_action_bound p (u s) hc (hb s hs) k x)

private noncomputable def sirCurve (P : ℝ≥0 → Kernel Configuration Configuration)
    (η : Configuration) (t : ℝ) (ξ : DualState) : ℝ :=
  ∫ ζ, dualityFunction ζ ξ ∂P t.toNNReal η

private theorem curve_none (P : ℝ≥0 → Kernel Configuration Configuration)
    (η : Configuration) (t : ℝ) : sirCurve P η t none = 0 := by
  simp [sirCurve, dualityFunction_none]

private theorem curve_measurable (P : ℝ≥0 → Kernel Configuration Configuration)
    (t : ℝ) (ξ : DualState) : Measurable (fun η => sirCurve P η t ξ) :=
  (measurable_dualityFunction ξ).stronglyMeasurable.integral_kernel.measurable

private theorem curve_bound {β γ : ℝ} {P : ℝ≥0 → Kernel Configuration Configuration}
    (hP : IsSIRSemigroup β γ P) (η : Configuration) (t : ℝ) (ξ : DualState) :
    |sirCurve P η t ξ| ≤ 1 := by
  let := hP.1.1 t.toNNReal
  exact integral_bound fun ζ => dualityFunction_bound ζ ξ

private theorem curve_zero {β γ : ℝ} {P : ℝ≥0 → Kernel Configuration Configuration}
    (hP : IsSIRSemigroup β γ P) (η : Configuration) :
    sirCurve P η 0 = dualityFunction η := by
  funext ξ
  simp [sirCurve, hP.1.2.1, Kernel.id_apply]

private theorem curve_deriv {β γ : ℝ} {P : ℝ≥0 → Kernel Configuration Configuration}
    (hP : IsSIRSemigroup β γ P) (η : Configuration) (t : ℝ) (ht : 0 ≤ t) (ξ : DualState) :
    HasDerivWithinAt (fun s => sirCurve P η s ξ)
      (finiteAction (dualWeight β γ) dualDestination (sirCurve P η t) ξ) (Ici 0) t := by
  rw [← dualGenerator_eq_action]
  rcases ξ with _ | ⟨r, n, i⟩
  · simpa only [curve_none, dualGenerator] using
      (hasDerivWithinAt_const t (Ici 0) (0 : ℝ))
  let l := r - 1
  let u := r + ((n : ℕ) : ℤ)
  have h := hP.2 (sites l u) (observableOn l u i) η t.toNNReal
  rw [Real.coe_toNNReal t ht] at h
  dsimp only [l, u] at h
  simp only [cylinder_observableOn, ← dualityFunction_eq_observable _ r n i,
    generator_duality β γ _ r n i] at h
  simp only [dualGenerator_eq_action] at h ⊢
  let := hP.1.1 t.toNNReal
  unfold sirCurve
  rw [← integral_finiteAction (P t.toNNReal η) (dualWeight β γ) dualDestination dualityFunction
    (fun y => integrable_bounded (measurable_dualityFunction y)
      (fun ζ => dualityFunction_bound ζ y))]
  exact h

private noncomputable def averageCurve (P : ℝ≥0 → Kernel Configuration Configuration)
    (ν : Measure Configuration) (t : ℝ) (ξ : DualState) : ℝ :=
  ∫ η, sirCurve P η t ξ ∂ν

private theorem average_none (P : ℝ≥0 → Kernel Configuration Configuration)
    (ν : Measure Configuration) (t : ℝ) : averageCurve P ν t none = 0 := by
  simp [averageCurve, curve_none]

private theorem average_bound {β γ : ℝ} {P : ℝ≥0 → Kernel Configuration Configuration}
    (hP : IsSIRSemigroup β γ P) (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (t : ℝ) (ξ : DualState) : |averageCurve P ν t ξ| ≤ 1 :=
  integral_bound fun η => curve_bound hP η t ξ

private theorem average_deriv {β γ : ℝ} {P : ℝ≥0 → Kernel Configuration Configuration}
    (hβ : 0 < β) (hγ : 0 < γ) (hP : IsSIRSemigroup β γ P)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (t : ℝ) (ht : 0 ≤ t) (ξ : DualState) :
    HasDerivWithinAt (fun s => averageCurve P ν s ξ)
      (finiteAction (dualWeight β γ) dualDestination (averageCurve P ν t) ξ) (Ici 0) t := by
  unfold averageCurve
  rw [← integral_finiteAction ν (dualWeight β γ) dualDestination (fun η => sirCurve P η t)
    (fun y => integrable_bounded (curve_measurable P t y) (fun η => curve_bound hP η t y))]
  exact hasDeriv_integral_Ici (B := 1) (C := (Fintype.card (Fin 4) : ℝ) * (2 * (γ + β)) * 1)
    ht (fun s => curve_measurable P s ξ) (fun s η => curve_bound hP η s ξ)
    (fun s _ η => finiteAction_bound dualDestination (dualWeight_bound hβ hγ)
      (curve_bound hP η s) ξ)
    (fun s hs η => curve_deriv hP η s hs ξ)

private theorem dual_expectation {β γ : ℝ}
    {P : ℝ≥0 → Kernel Configuration Configuration} {Q : ℝ≥0 → Kernel DualState DualState}
    (hβ : 0 < β) (hγ : 0 < γ) (hP : IsSIRSemigroup β γ P) (hQ : IsDualSemigroup β γ Q)
    (η : Configuration) (ξ : DualState) (t : ℝ) (ht : 0 ≤ t) :
    sirCurve P η t ξ = ∫ y, dualityFunction η y ∂Q t.toNNReal ξ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [curve_zero hP, hQ.1.2.1, Kernel.id_apply]
  let A := finiteAction (dualWeight β γ) dualDestination
  let f := dualityFunction η
  let C := 2 * (γ + β)
  have hw := dualWeight_bound hβ hγ
  have hA (k : ℕ) (y : DualState) : |A^[k] f y| ≤ ((Fintype.card (Fin 4) : ℝ) * C) ^ k := by
    simpa only [one_mul] using
      iterate_action_bound dualDestination f hw (dualityFunction_bound η) k y
  let v (k : ℕ) (s : ℝ) : ℝ := ∫ y, A^[k] f y ∂Q s.toNNReal ξ
  have hv (k : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (v k) (v (k + 1) s) (Icc 0 t) s := by
    have h := hQ.2 (A^[k] f) ⟨_, hA k⟩ ξ s.toNNReal
    rw [Real.coe_toNNReal s hs.1, dualGenerator_eq_action] at h
    simp only [v, Function.iterate_succ_apply']
    change HasDerivWithinAt (v k) (∫ y, A (A^[k] f) y ∂Q s.toNNReal ξ) (Icc 0 t) s
    exact h.mono fun _ hx => hx.1
  have hvb (k : ℕ) (s : ℝ) (_ : s ∈ Icc 0 t) :
      |v k s| ≤ 1 * ((Fintype.card (Fin 4) : ℝ) * C) ^ k := by
    let := hQ.1.1 s.toNNReal
    simpa only [one_mul] using (integral_bound (μ := Q s.toNNReal ξ) (hA k))
  have hv0 (k : ℕ) : v k 0 = A^[k] f ξ := by
    simp [v, hQ.1.2.1, Kernel.id_apply]
  rw [show (∫ y, dualityFunction η y ∂Q t.toNNReal ξ) = v 0 t from rfl,
    taylor_hierarchy v ht hv hvb]
  rw [action_series dualDestination (sirCurve P η) ht hw (curve_deriv hP η)
    (fun s _ => curve_bound hP η s) ξ, curve_zero hP]
  simp only [hv0]
  rfl

private def shiftState (k : ℤ) : DualState → DualState
  | none => none
  | some (r, n, i) => some (r + k, n, i)

private theorem shift_dualityFunction (η : Configuration) (k : ℤ) (ξ : DualState) :
    dualityFunction η (shiftState k ξ) = dualityFunction (fun x => η (x + k)) ξ := by
  rcases ξ with _ | ⟨r, n, i⟩
  · rfl
  unfold shiftState dualityFunction siteIndicator
  have he (x : ℤ) : r + k + x = r + x + k := by omega
  simp only [sub_eq_add_neg, he]

private theorem action_shift (β γ : ℝ) (k : ℤ) (f : DualState → ℝ) (ξ : DualState) :
    finiteAction (dualWeight β γ) dualDestination (fun y => f (shiftState k y)) ξ =
      finiteAction (dualWeight β γ) dualDestination f (shiftState k ξ) := by
  simp only [← dualGenerator_eq_action]
  rcases ξ with _ | ⟨r, n, i⟩
  · rfl
  have he : r - 1 + k = r + k - 1 := by omega
  cases i <;> simp only [dualGenerator, shiftState, he]

private theorem integral_shift {ν : Measure Configuration} (hν : IsTranslationInvariant ν)
    (k : ℤ) (ξ : DualState) :
    (∫ η, dualityFunction η (shiftState k ξ) ∂ν) = ∫ η, dualityFunction η ξ ∂ν := by
  simp only [shift_dualityFunction]
  calc
    (∫ η, dualityFunction (fun x => η (x + k)) ξ ∂ν) =
        ∫ ζ, dualityFunction ζ ξ ∂Measure.map (fun η : Configuration => fun x => η (x + k)) ν :=
      (integral_map (hν k).measurable.aemeasurable
        (measurable_dualityFunction ξ).aestronglyMeasurable).symm
    _ = _ := by rw [(hν k).map_eq]

private theorem average_shift {β γ : ℝ} {P : ℝ≥0 → Kernel Configuration Configuration}
    (hβ : 0 < β) (hγ : 0 < γ) (hP : IsSIRSemigroup β γ P)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (hν : IsTranslationInvariant ν)
    (k : ℤ) (ξ : DualState) (t : ℝ) (ht : 0 ≤ t) :
    averageCurve P ν t (shiftState k ξ) = averageCurve P ν t ξ := by
  let u : ℝ → DualState → ℝ := fun s y => averageCurve P ν s (shiftState k y)
  have hzero : u 0 = averageCurve P ν 0 := by
    funext y
    simp only [u, averageCurve, curve_zero hP]
    exact integral_shift hν k y
  rcases ht.eq_or_lt with rfl | ht
  · exact congrFun hzero ξ
  have hu s (hs : s ∈ Ici 0) y :
      HasDerivWithinAt (fun z => u z y)
        (finiteAction (dualWeight β γ) dualDestination (u s) y) (Ici 0) s := by
    rw [show u s = fun y => averageCurve P ν s (shiftState k y) from rfl, action_shift]
    exact average_deriv hβ hγ hP ν s hs _
  have hw := dualWeight_bound hβ hγ
  change u t ξ = _
  rw [action_series dualDestination u ht hw hu
    (fun s _ y => average_bound hP ν s (shiftState k y)) ξ,
    action_series dualDestination (averageCurve P ν) ht hw (average_deriv hβ hγ hP ν)
      (fun s _ => average_bound hP ν s) ξ, hzero]

private theorem choose_sum_real (b : ℕ) :
    ∑ a ∈ Finset.range (b + 1), (b.choose a : ℝ) = (2 : ℝ) ^ b := by
  exact_mod_cast Nat.sum_range_choose b

private theorem layerG_deriv {β γ : ℝ} {u : ℝ → DualState → ℝ}
    (htrap : ∀ t, u t none = 0)
    (hu : ∀ t ∈ Ici 0, ∀ ξ, HasDerivWithinAt (fun s => u s ξ)
      (finiteAction (dualWeight β γ) dualDestination (u t) ξ) (Ici 0) t)
    (r : ℤ) (n : ℕ+) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => u s (some (r, n, .G)))
      (β * u t (some (r, extendLength n 1, .G)) +
        β * u t (some (r - 1, extendLength n 1, .G)) -
          (2 * (γ + β)) * u t (some (r, n, .G))) (Ici 0) t := by
  refine (hu t ht _).congr_deriv ?_
  rw [← dualGenerator_eq_action]
  simp only [dualGenerator, htrap]
  ring

private theorem layerJ_deriv {β γ : ℝ} {u : ℝ → DualState → ℝ}
    (hu : ∀ t ∈ Ici 0, ∀ ξ, HasDerivWithinAt (fun s => u s ξ)
      (finiteAction (dualWeight β γ) dualDestination (u t) ξ) (Ici 0) t)
    (r : ℤ) (n : ℕ+) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => u s (some (r, n, .J)))
      (-(γ + β) * u t (some (r, n, .J)) +
        β * u t (some (r, extendLength n 1, .J)) +
          γ * u t (some (r, n, .G))) (Ici 0) t := by
  refine (hu t ht _).congr_deriv ?_
  rw [← dualGenerator_eq_action]
  simp only [dualGenerator]
  ring

private theorem layerG_series {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (g : ℝ → ℤ → ℕ+ → ℝ) (hb : ∀ t r n, |g t r n| ≤ 1)
    (hd : ∀ t ∈ Ici 0, ∀ r n, HasDerivWithinAt (fun s => g s r n)
      (β * g t r (extendLength n 1) + β * g t (r - 1) (extendLength n 1) -
        (2 * (γ + β)) * g t r n) (Ici 0) t)
    (r : ℤ) (n : ℕ+) (t : ℝ) (ht : 0 ≤ t) :
    g t r n = Real.exp (-2 * (γ + β) * t) *
      ∑' b : ℕ, (β * t) ^ b / (b.factorial : ℝ) *
        ∑ a ∈ Finset.range (b + 1), (b.choose a : ℝ) * g 0 (r - (a : ℤ)) (extendLength n b) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [tsum_eq_single 0]
    · simp [extendLength_zero]
    · intro b hb'
      simp [zero_pow hb']
  -- The integrating factor cancels the loss term. The successive derivatives then count
  -- left and right extensions by the binomial recurrence.
  let rate := 2 * (γ + β)
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  let y (s : ℝ) (x : ℤ) (m : ℕ+) := Real.exp (rate * s) * g s x m
  have hy (s : ℝ) (hs : s ∈ Ici 0) (x : ℤ) (m : ℕ+) :
      HasDerivWithinAt (fun z => y z x m)
        (β * y s x (extendLength m 1) + β * y s (x - 1) (extendLength m 1)) (Ici 0) s := by
    have he : HasDerivWithinAt (fun z : ℝ => rate * z) rate (Ici 0) s := by
      simpa only [id_eq, mul_one] using (hasDerivWithinAt_id s (Ici 0)).const_mul rate
    refine (he.exp.mul (hd s hs x m)).congr_deriv ?_
    dsimp only [y, rate]
    ring
  let v (b : ℕ) (s : ℝ) :=
    β ^ b * ∑ a ∈ Finset.range (b + 1),
      (b.choose a : ℝ) * y s (r - (a : ℤ)) (extendLength n b)
  have hv (b : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (v b) (v (b + 1) s) (Icc 0 t) s := by
    have h := (HasDerivWithinAt.fun_sum (u := Finset.range (b + 1)) fun a _ =>
      (hy s hs.1 (r - (a : ℤ)) (extendLength n b)).const_mul (b.choose a : ℝ)).const_mul (β ^ b)
    refine (h.mono (show Icc 0 t ⊆ Ici 0 from fun _ hz => hz.1)).congr_deriv ?_
    dsimp only [v]
    rw [Finset.sum_choose_succ_mul (fun a _ => y s (r - (a : ℤ)) (extendLength n (b + 1)))]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have he : r - (a : ℤ) - 1 = r - (((a + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [extendLength_extend, he, pow_succ]
    ring
  have hvb (b : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |v b s| ≤ Real.exp (rate * t) * (2 * β) ^ b := by
    have hyb (x : ℤ) (m : ℕ+) : |y s x m| ≤ Real.exp (rate * t) := by
      calc
        _ = Real.exp (rate * s) * |g s x m| := by
          dsimp only [y]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (rate * s) := by
          simpa using mul_le_mul_of_nonneg_left (hb s x m) (Real.exp_pos _).le
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hrate)
    dsimp only [v]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hβ.le _)]
    calc
      _ ≤ β ^ b * ∑ a ∈ Finset.range (b + 1),
          |(b.choose a : ℝ) * y s (r - (a : ℤ)) (extendLength n b)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hβ.le _)
      _ ≤ β ^ b * ∑ a ∈ Finset.range (b + 1), (b.choose a : ℝ) * Real.exp (rate * t) := by
        gcongr with a _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hyb _ _) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, choose_sum_real, mul_pow]; ring
  have hexp : Real.exp (-2 * (γ + β) * t) * Real.exp (rate * t) = 1 := by
    rw [← Real.exp_add, show -2 * (γ + β) * t + rate * t = 0 by dsimp [rate]; ring, Real.exp_zero]
  have h := taylor_hierarchy v ht hv hvb
  have hzero : v 0 t = y t r n := by simp [v, extendLength_zero]
  rw [hzero] at h
  calc
    g t r n = Real.exp (-2 * (γ + β) * t) * y t r n := by
      dsimp only [y]
      rw [← mul_assoc, hexp, one_mul]
    _ = _ := by
      rw [h]
      congr 1
      apply tsum_congr
      intro b
      simp only [v, y, mul_zero, Real.exp_zero, one_mul, mul_pow]
      ring

end Helpers

/-- **Cluster duality for the one-dimensional stochastic SIR model.** For positive infection
and recovery rates, the spatial SIR process and the two-layer walk with a trap are dual in
expectation with `dualityFunction`. For a translation-invariant initial probability law the
cluster functions are independent of position, `G` has the exponential series below, and `J`
satisfies its coupled differential equation. For every deterministic initial configuration,
without translation invariance, `G` has the displayed binomial double series.

The source assumes `β > 0`, `γ > 0` and strictly positive cluster lengths. Transition kernels
are probability kernels satisfying Chapman–Kolmogorov and the SIR or dual generator equation;
these hypotheses specify the processes, without presupposing duality. The derivative at time
zero is taken from the right. The two series include index zero and both endpoints `0 ≤ a ≤ b`.

Source: C. Franceschini, E. Saada, G. M. Schütz and S. Velasco, "Duality for some models of
epidemic spreading", Stochastic Processes and their Applications 191 (2026), 104773,
https://doi.org/10.1016/j.spa.2025.104773. Numbering from https://arxiv.org/abs/2408.15613:
Section 4, Theorem 3, Proposition 7 and Theorem 4. -/
public theorem cluster_duality (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (P : ℝ≥0 → Kernel Configuration Configuration) (Q : ℝ≥0 → Kernel DualState DualState)
    (hP : IsSIRSemigroup β γ P) (hQ : IsDualSemigroup β γ Q) :
    (∀ (η : Configuration) (ξ : DualState) (t : ℝ), 0 ≤ t →
      (∫ ζ, dualityFunction ζ ξ ∂P t.toNNReal η) =
        ∫ ξ', dualityFunction η ξ' ∂Q t.toNNReal ξ) ∧
    (∀ (ν : Measure Configuration), IsProbabilityMeasure ν → IsTranslationInvariant ν →
      (∀ (r r' : ℤ) (n : ℕ+) (i : Layer) (t : ℝ), 0 ≤ t →
        cluster P ν r n i t = cluster P ν r' n i t) ∧
      (∀ (r : ℤ) (n : ℕ+) (t : ℝ), 0 ≤ t →
        cluster P ν r n .G t = Real.exp (-2 * (γ + β) * t) *
          ∑' ℓ : ℕ, (2 * β * t) ^ ℓ / (ℓ.factorial : ℝ) *
            cluster P ν r (extendLength n ℓ) .G 0) ∧
      (∀ (r : ℤ) (n : ℕ+) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun s : ℝ => cluster P ν r n .J s)
          (-(γ + β) * cluster P ν r n .J t +
            β * cluster P ν r (extendLength n 1) .J t + γ * cluster P ν r n .G t)
          (Set.Ici 0) t)) ∧
    (∀ (η : Configuration) (r : ℤ) (n : ℕ+) (t : ℝ), 0 ≤ t →
      clusterFrom P η r n .G t = Real.exp (-2 * (γ + β) * t) *
        ∑' b : ℕ, ∑ a ∈ Finset.range (b + 1),
          (b.choose a : ℝ) * ((2 : ℝ) ^ b)⁻¹ * (2 * β * t) ^ b / (b.factorial : ℝ) *
            clusterFrom P η (r - (a : ℤ)) (extendLength n b) .G 0)
    := by
  refine ⟨dual_expectation hβ hγ hP hQ, ?_, ?_⟩
  · intro ν hprob hν
    have hpos (r r' : ℤ) (n : ℕ+) (i : Layer) (t : ℝ) (ht : 0 ≤ t) :
        cluster P ν r n i t = cluster P ν r' n i t := by
      change averageCurve P ν t (some (r, n, i)) = _
      have h := average_shift hβ hγ hP ν hν (r - r') (some (r', n, i)) t ht
      rwa [shiftState, show r' + (r - r') = r by omega] at h
    refine ⟨hpos, ?_, ?_⟩
    · intro r n t ht
      have h := layerG_series hβ hγ (fun s x m => cluster P ν x m .G s)
        (fun s x m => average_bound hP ν s (some (x, m, .G)))
        (fun s hs x m => layerG_deriv (average_none P ν) (average_deriv hβ hγ hP ν) x m s hs)
        r n t ht
      rw [h]
      congr 1
      apply tsum_congr
      intro b
      have he : (∑ a ∈ Finset.range (b + 1),
          (b.choose a : ℝ) * cluster P ν (r - (a : ℤ)) (extendLength n b) .G 0) =
          (2 : ℝ) ^ b * cluster P ν r (extendLength n b) .G 0 := by
        simp_rw [hpos _ r (extendLength n b) .G 0 le_rfl, ← Finset.sum_mul, choose_sum_real]
      rw [he, mul_pow]
      ring
    · intro r n t ht
      exact layerJ_deriv (average_deriv hβ hγ hP ν) r n t ht
  · intro η r n t ht
    have h := layerG_series hβ hγ (fun s x m => clusterFrom P η x m .G s)
      (fun s x m => curve_bound hP η s (some (x, m, .G)))
      (fun s hs x m => layerG_deriv (curve_none P η) (curve_deriv hP η) x m s hs)
      r n t ht
    rw [h]
    congr 1
    apply tsum_congr
    intro b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have htwo : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show 2 * β * t = 2 * (β * t) by ring, mul_pow]
    field_simp [htwo]
    ring

end WantedExt.Biology.SIRClusterDualityWanted
