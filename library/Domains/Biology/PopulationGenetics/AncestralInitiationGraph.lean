/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Independence.IteratedIntegral
import MathlibExt.Probability.FiniteProductMarginal
import MathlibExt.Analysis.ODE.SteadyCableTransfer
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ancestral initiation graph

Every given solution of the full-rate selection–recombination equation equals the mean law
delivered by the ancestral initiation graph. Conditioning on the first split gives a finite-depth representation with the solution
at the cutoff. Almost-sure stabilization yields the limiting representation. The solution also
satisfies a recursion that adds one crossover site at a time in outward order.
-/

@[expose] public section

namespace WantedExt.Biology.AncestralInitiationGraphWanted

open MeasureTheory ProbabilityTheory Filter Topology Convexity
open scoped BigOperators ENNReal

/-- Binary haplotypes on the ordered sites `Fin n`; `false` represents allele zero. -/
abbrev Haplotype (n : ℕ) := Fin n → Bool

/-- The tail at `i` extends away from the selected site and includes `i`. -/
def tail {n : ℕ} (selected i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => if i < selected then j ≤ i else i ≤ j

/-- The head is the complement of the tail. -/
def head {n : ℕ} (selected i : Fin n) : Finset (Fin n) := (tail selected i)ᶜ

/-- Marginal mass of the restriction of `x` to `U`, evaluated using a full haplotype. -/
noncomputable def marginal {n : ℕ} (U : Finset (Fin n)) (ν : Haplotype n → ℝ)
    (x : Haplotype n) : ℝ := by
  classical
  exact ∑ y, if ∀ j ∈ U, y j = x j then ν y else 0

/-- Product of the head marginal of `μ` and the tail marginal of `ν`. -/
noncomputable def spliceLaw {n : ℕ} (selected i : Fin n)
    (μ ν : Haplotype n → ℝ) (x : Haplotype n) : ℝ :=
  marginal (head selected i) μ x * marginal (tail selected i) ν x

/-- The unnormalised mass of fit types, namely those with selected allele zero. -/
def fitMass {n : ℕ} (selected : Fin n) (ν : Haplotype n → ℝ)
    (x : Haplotype n) : ℝ := if x selected = false then ν x else 0

/-- The proportion of fit types. -/
noncomputable def fitProportion {n : ℕ} (selected : Fin n) (ν : Haplotype n → ℝ) : ℝ :=
  ∑ x, fitMass selected ν x

/-- The selection flow at time `t`: `exp (s * t)` times the fit mass of `ν` at `x`, plus the unfit
mass `ν x - fitMass selected ν x`, divided by `exp (s * t) * f + 1 - f`, where `f` is the fit
proportion of `ν`. -/
noncomputable def selectionFlow {n : ℕ} (selected : Fin n) (s t : ℝ)
    (ν : Haplotype n → ℝ) (x : Haplotype n) : ℝ :=
  (Real.exp (s * t) * fitMass selected ν x + (ν x - fitMass selected ν x)) /
    (Real.exp (s * t) * fitProportion selected ν + 1 - fitProportion selected ν)

/-- The selection–recombination vector field:
`s * (fitMass selected ν x - fitProportion selected ν * ν x)` plus, over the sites `i` other than
the selected one, `ρ i * (spliceLaw selected i ν ν x - ν x)`. -/
noncomputable def vectorField {n : ℕ} (selected : Fin n) (s : ℝ) (ρ : Fin n → ℝ)
    (ν : Haplotype n → ℝ) (x : Haplotype n) : ℝ :=
  s * (fitMass selected ν x - fitProportion selected ν * ν x) +
    ∑ i ∈ Finset.univ.erase selected, ρ i * (spliceLaw selected i ν ν x - ν x)

/-- A continuous, probability-valued solution on nonnegative times of the equation with vector field
`vectorField selected s ρ`, starting from `ν` (`ω 0 = ν`), with a right derivative at zero. -/
def IsSolution {n : ℕ} (selected : Fin n) (s : ℝ) (ρ : Fin n → ℝ)
    (ν : StdSimplex ℝ (Haplotype n)) (ω : ℝ → Haplotype n → ℝ) : Prop :=
  ω 0 = ν.weights ∧ ContinuousOn ω (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∀ x, 0 ≤ ω t x) ∧ (∑ x, ω t x = 1) ∧
        ∀ x, HasDerivWithinAt (fun u => ω u x)
          (vectorField selected s ρ (ω t) x) (Set.Ici 0) t

/-- A rooted AIG with splitting sites and selective ages at its leaves.
The first child carries the head; the second carries the tail. -/
inductive InitiationGraph (n : ℕ) where
  | leaf (age : ℝ)
  | split (site : Fin n) (upper lower : InitiationGraph n)

/-- Waiting-time law: exponential at a positive rate, and infinite at rate zero. -/
noncomputable def clockLaw (r : ℝ) : Measure ℝ≥0∞ :=
  if r = 0 then Measure.dirac ⊤ else Measure.map ENNReal.ofReal (expMeasure r)

/-- A site attaining the least finite waiting time, with `selected` as fallback. -/
noncomputable def firstSite {n : ℕ} (selected : Fin n) (w : Fin n → ℝ≥0∞) : Fin n :=
  if h : ∃ i, w i < ⊤ ∧ ∀ j, w i ≤ w j then h.choose else selected

/-- Grow an AIG from a line of age `age` for remaining time `t`, stopping at depth `depth`.
Fresh clocks are indexed by binary branch addresses. Head ages continue through a split;
tail ages restart at zero. A line without a split ends at selective age `age + t`. -/
noncomputable def growGraph {n : ℕ} (selected : Fin n)
    (w : List Bool → Fin n → ℝ≥0∞) : ℕ → ℝ → ℝ → List Bool → InitiationGraph n
  | 0, t, age, _ => .leaf (age + t)
  | depth + 1, t, age, address =>
      let i := firstSite selected (w address)
      let wait := w address i
      if wait < ENNReal.ofReal t then
        .split i
          (growGraph selected w depth (t - wait.toReal) (age + wait.toReal)
            (address ++ [true]))
          (growGraph selected w depth (t - wait.toReal) 0 (address ++ [false]))
      else .leaf (age + t)

/-- Conditional delivered law for a fixed graph: leaves are sampled independently from the
pure-selection flow at their selective ages, then head and tail alleles are spliced at splits. -/
noncomputable def deliveredLaw {n : ℕ} (selected : Fin n) (s : ℝ)
    (ν : Haplotype n → ℝ) : InitiationGraph n → Haplotype n → ℝ
  | .leaf age => selectionFlow selected s age ν
  | .split i upper lower =>
      spliceLaw selected i (deliveredLaw selected s ν upper) (deliveredLaw selected s ν lower)

/-- Coordinatewise limit, as the depth grows, of the conditional delivered laws of the depth
truncations of the graph grown from the root (age `0`, remaining time `t`). -/
noncomputable def gamma {n : ℕ} (selected : Fin n) (s t : ℝ) (ν : Haplotype n → ℝ)
    (w : List Bool → Fin n → ℝ≥0∞) (x : Haplotype n) : ℝ :=
  limUnder atTop fun depth => deliveredLaw selected s ν (growGraph selected w depth t 0 []) x

/-- An enumeration beginning at the selected site and respecting the outward order on each side.
Every tail site appears no earlier than the crossover that cuts it off. -/
def OutwardOrder {n : ℕ} (selected : Fin n) (order : Fin n ≃ Fin n) : Prop :=
  order ⟨0, lt_of_le_of_lt (Nat.zero_le _) selected.isLt⟩ = selected ∧
    ∀ i j : Fin n, i ≠ selected → j ∈ tail selected i → order.symm i ≤ order.symm j

/-- Rates with only crossover sites in positions `1, …, k` of `order` active. -/
def activeRates {n : ℕ} (selected : Fin n) (order : Fin n ≃ Fin n)
    (ρ : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  if i ≠ selected ∧ (order.symm i).val ≤ k then ρ i else 0

open Finset MathlibExt.Probability.FiniteProductMarginal

variable {n : ℕ}

private theorem marginalAt_nonneg {p : Haplotype n → ℝ} (hp : ∀ x, 0 ≤ p x) (U : Finset (Fin n))
    (x : Haplotype n) : 0 ≤ marginalAt U p x :=
  sum_nonneg fun y _ => hp y

private theorem marginal_eq (U : Finset (Fin n)) (p : Haplotype n → ℝ) :
    marginal U p = marginalAt (X := fun _ => Bool) U p := by
  funext x
  classical
  simp [marginal, marginalAt, Finset.sum_filter]

private theorem marginal_splice (selected i : Fin n) (U : Finset (Fin n))
    (p q : Haplotype n → ℝ) (x : Haplotype n) :
    marginal U (spliceLaw selected i p q) x =
      marginal (U ∩ head selected i) p x * marginal (U ∩ tail selected i) q x := by
  let D := tail selected i
  have cover (j : Fin n) : j ∈ Dᶜ ∨ j ∈ D := by
    simpa only [mem_compl] using em (j ∈ D) |>.symm
  have he : spliceLaw selected i p q = marginalAt (X := fun _ => Bool) Dᶜ p * marginalAt D q := by
    funext y
    simp only [spliceLaw, marginal_eq, Pi.mul_apply]
    rfl
  rw [he]
  simp only [marginal_eq]
  rw [marginalAt_mul (dependsOn_marginalAt _ _) (dependsOn_marginalAt _ _) cover]
  · rw [marginalAt_marginalAt (s := Dᶜ), marginalAt_marginalAt (s := D)]
    · have h₁ : Dᶜ ∩ (U ∪ (Dᶜ)ᶜ) = U ∩ Dᶜ := by ext j; by_cases hj : j ∈ D <;> simp [hj]
      have h₂ : D ∩ (U ∪ Dᶜ) = U ∩ D := by ext j; by_cases hj : j ∈ D <;> simp [hj]
      rw [h₁, h₂]
      rfl
    · intro j
      rcases (cover j).symm with h | h
      · exact Or.inl h
      · exact Or.inr (mem_union_right _ h)
    · intro j
      rcases cover j with h | h
      · exact Or.inl h
      · exact Or.inr (mem_union_right _ (by simpa using h))
  · simp

private theorem sum_splice (selected i : Fin n) (p q : Haplotype n → ℝ) :
    ∑ x, spliceLaw selected i p q x = (∑ x, p x) * (∑ x, q x) := by
  let x : Haplotype n := fun _ => false
  simpa [marginal_eq, marginalAt_empty] using
    marginal_splice selected i ∅ p q x

private theorem fitMass_nonneg (selected : Fin n) {p : Haplotype n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : Haplotype n) : 0 ≤ fitMass selected p x := by
  unfold fitMass
  split <;> simp [hp]

private theorem fitProportion_mem (selected : Fin n) {p : Haplotype n → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1) : fitProportion selected p ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun x _ => fitMass_nonneg selected hp x, ?_⟩
  rw [fitProportion, ← hp₁]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold fitMass
  split <;> simp [hp]

private noncomputable def selectionDenom (selected : Fin n) (s t : ℝ) (p : Haplotype n → ℝ) :=
  Real.exp (s * t) * fitProportion selected p + 1 - fitProportion selected p

private theorem selectionDenom_pos (selected : Fin n) (s t : ℝ)
    {p : Haplotype n → ℝ} (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1) :
    0 < selectionDenom selected s t p := by
  obtain ⟨h₀, h₁⟩ := fitProportion_mem selected hp hp₁
  rcases h₀.eq_or_lt with he | he
  · simp [selectionDenom, ← he]
  · unfold selectionDenom
    have h := mul_pos (Real.exp_pos (s * t)) he
    linarith

/-- For any finite initiation graph, the delivered haplotype weights form a probability law. -/
private theorem deliveredLaw_probability (selected : Fin n) (s : ℝ)
    (ν : StdSimplex ℝ (Haplotype n)) (g : InitiationGraph n) :
    (∀ x, 0 ≤ deliveredLaw selected s ν.weights g x) ∧
      (∑ x, deliveredLaw selected s ν.weights g x) = 1 := by
  induction g with
  | leaf t =>
    simp only [deliveredLaw]
    have hD := selectionDenom_pos selected s t ν.weights_nonneg ν.total_of_fintype
    constructor
    · intro x
      change 0 ≤ (_ : ℝ) / selectionDenom selected s t ν.weights
      apply div_nonneg _ hD.le
      unfold fitMass
      split <;> simp [ν.weights_nonneg, mul_nonneg, Real.exp_nonneg]
    · simp only [selectionFlow, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ν.total_of_fintype]
      change (Real.exp (s * t) * fitProportion selected ν.weights +
        (1 - fitProportion selected ν.weights)) / selectionDenom selected s t ν.weights = 1
      rw [← add_sub_assoc]
      exact div_self hD.ne'
  | split i g₁ g₂ h₁ h₂ =>
    simp only [deliveredLaw]
    refine ⟨fun x => ?_, by rw [sum_splice, h₁.2, h₂.2, mul_one]⟩
    simpa only [spliceLaw, marginal_eq] using mul_nonneg
      (marginalAt_nonneg h₁.1 (head selected i) x) (marginalAt_nonneg h₂.1 (tail selected i) x)

private theorem selected_mem_head {selected i : Fin n} (hi : i ≠ selected) :
    selected ∈ head selected i := by
  simp only [head, mem_compl, tail, mem_filter, mem_univ, true_and]
  split
  · omega
  · omega

private theorem fitProportion_eq_marginal (selected : Fin n) (p : Haplotype n → ℝ) :
    fitProportion selected p = marginal {selected} p (fun _ => false) := by
  classical
  simp [fitProportion, fitMass, marginal]

private theorem marginal_empty (p : Haplotype n → ℝ) (x : Haplotype n) :
    marginal ∅ p x = ∑ y, p y := by
  simp [marginal_eq, marginalAt_empty]

private theorem fitProportion_splice {selected i : Fin n} (hi : i ≠ selected)
    (p q : Haplotype n → ℝ) (hq : ∑ y, q y = 1) :
    fitProportion selected (spliceLaw selected i p q) = fitProportion selected p := by
  have hs := selected_mem_head hi
  have ht : selected ∉ tail selected i := by simpa [head] using hs
  have hempty : ({selected} : Finset (Fin n)) ∩ tail selected i = ∅ := by
    ext j
    simp +contextual [ht]
  rw [fitProportion_eq_marginal, marginal_splice,
    inter_eq_left.mpr (singleton_subset_iff.mpr hs),
    hempty, marginal_empty, hq, mul_one,
    ← fitProportion_eq_marginal]

private theorem fitProportion_deriv {selected : Fin n} {s : ℝ} {ρ : Fin n → ℝ}
    {ν : StdSimplex ℝ (Haplotype n)} {u : ℝ → Haplotype n → ℝ}
    (hu : IsSolution selected s ρ ν u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun z => fitProportion selected (u z))
      (s * (fitProportion selected (u t) * (1 - fitProportion selected (u t)))) (Set.Ici 0) t := by
  classical
  let F := Finset.univ.filter fun x : Haplotype n => x selected = false
  have hF (p : Haplotype n → ℝ) : (∑ x ∈ F, p x) = fitProportion selected p := by
    simp [F, Finset.sum_filter, fitProportion, fitMass]
  have hd := HasDerivWithinAt.fun_sum (u := F) fun x _ => (hu.2.2 t ht).2.2 x
  simp only [hF] at hd
  refine hd.congr_deriv ?_
  rw [← hF (vectorField selected s ρ (u t))]
  simp only [vectorField, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hfit : (∑ x ∈ F, fitMass selected (u t) x) = fitProportion selected (u t) := by
    rw [← hF]
    exact sum_congr rfl fun x hx => ite_eq_left (mem_filter.mp hx).2
  have hsum : (∑ i ∈ Finset.univ.erase selected, ρ i *
      (fitProportion selected (spliceLaw selected i (u t) (u t)) -
        fitProportion selected (u t))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [fitProportion_splice (mem_erase.mp hi).1 _ _ (hu.2.2 t ht).2.1, sub_self, mul_zero]
  rw [hfit]
  simp only [hF, hsum]
  ring

private theorem eq_initial_of_deriv_zero {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 :=
  MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
    (fun a ha => (hf a ha.1).mono fun _ hb => hb.1) t ⟨ht, le_rfl⟩

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (c * z)) (Real.exp (c * t) * c) t := by
  simpa using ((hasDerivAt_id t).const_mul c).exp

private theorem fitProportion_solution {selected : Fin n} {s : ℝ} {ρ : Fin n → ℝ}
    {ν : StdSimplex ℝ (Haplotype n)} {u : ℝ → Haplotype n → ℝ}
    (hu : IsSolution selected s ρ ν u) {t : ℝ} (ht : 0 ≤ t) :
    fitProportion selected (u t) =
      Real.exp (s * t) * fitProportion selected ν.weights /
        selectionDenom selected s t ν.weights := by
  let f (z : ℝ) := fitProportion selected (u z)
  let B (z : ℝ) := f z + Real.exp (s * z) * (1 - f z)
  have hB (z : ℝ) (hz : 0 ≤ z) : 0 < B z := by
    obtain ⟨h₀, h₁⟩ := fitProportion_mem selected (hu.2.2 z hz).1 (hu.2.2 z hz).2.1
    change 0 ≤ f z at h₀
    change f z ≤ 1 at h₁
    rcases h₀.eq_or_lt with he | he
    · simp [B, ← he, Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg he (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr h₁))
  have hconst : f t / B t = f 0 / B 0 := by
    apply eq_initial_of_deriv_zero _ ht
    intro z hz
    have hf := fitProportion_deriv hu hz
    change HasDerivWithinAt f (s * (f z * (1 - f z))) (Set.Ici 0) z at hf
    have hE := (hasDerivAt_exp_mul s z).hasDerivWithinAt (s := Set.Ici 0)
    have h := hf.div (hf.add (hE.mul ((hasDerivWithinAt_const z (Set.Ici 0) 1).sub hf)))
      (hB z hz).ne'
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  have h₀ : f 0 = fitProportion selected ν.weights := by simp [f, hu.1]
  have hB₀ : B 0 = 1 := by simp [B]
  rw [hB₀, div_one, div_eq_iff (hB t ht).ne'] at hconst
  change f t = _
  apply (eq_div_iff (selectionDenom_pos selected s t ν.weights_nonneg ν.total_of_fintype).ne').2
  rw [selectionDenom, ← h₀]
  change f t = f 0 * (f t + Real.exp (s * t) * (1 - f t)) at hconst
  linarith only [hconst]

/-- With only position zero active, the solution is the pure-selection flow. -/
private theorem solution_zero_eq_selectionFlow {selected : Fin n} {s : ℝ}
    {order : Fin n ≃ Fin n} (horder : OutwardOrder selected order) (ρ : Fin n → ℝ)
    {ν : StdSimplex ℝ (Haplotype n)} {u : ℝ → Haplotype n → ℝ}
    (hu : IsSolution selected s (activeRates selected order ρ 0) ν u) {t : ℝ} (ht : 0 ≤ t) :
    u t = selectionFlow selected s t ν.weights := by
  classical
  have hzero (i : Fin n) : activeRates selected order ρ 0 i = 0 := by
    unfold activeRates
    split
    · rename_i hi
      exact (hi.1 (by
        have he : order.symm i = ⟨0, Nat.zero_lt_of_lt selected.isLt⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero hi.2)
        simpa using (congrArg order he).trans horder.1)).elim
    · rfl
  let f := fitProportion selected ν.weights
  let D (z : ℝ) := selectionDenom selected s z ν.weights
  have hD (z : ℝ) : 0 < D z := selectionDenom_pos selected s z ν.weights_nonneg ν.total_of_fintype
  have hdD (z : ℝ) : HasDerivAt D (Real.exp (s * z) * s * f) z :=
    (((hasDerivAt_exp_mul s z).mul_const f).add_const 1).sub_const f
  funext x
  let c : ℝ := if x selected = false then s else 0
  have hu' (z : ℝ) (hz : 0 ≤ z) : HasDerivWithinAt (fun w => u w x)
      ((c - s * fitProportion selected (u z)) * u z x) (Set.Ici 0) z := by
    refine ((hu.2.2 z hz).2.2 x).congr_deriv ?_
    simp only [vectorField, hzero, zero_mul, sum_const_zero, add_zero]
    unfold c fitMass
    split <;> ring
  have hconst : Real.exp (-c * t) * D t * u t x = Real.exp (-c * 0) * D 0 * u 0 x := by
    apply eq_initial_of_deriv_zero _ ht
    intro z hz
    have he := (hasDerivAt_exp_mul (-c) z).hasDerivWithinAt (s := Set.Ici 0)
    refine ((he.mul (hdD z).hasDerivWithinAt).mul (hu' z hz)).congr_deriv ?_
    rw [fitProportion_solution hu hz]
    change (Real.exp (-c * z) * -c * D z +
      Real.exp (-c * z) * (Real.exp (s * z) * s * f)) * u z x +
        Real.exp (-c * z) * D z * ((c - s * (Real.exp (s * z) * f / D z)) * u z x) = 0
    field_simp [(hD z).ne']
    ring
  have hD₀ : D 0 = 1 := by simp [D, selectionDenom]
  rw [hD₀, hu.1] at hconst
  simp only [mul_zero, Real.exp_zero, one_mul] at hconst
  have hval : u t x = Real.exp (c * t) * ν.weights x / D t := by
    apply (eq_div_iff (hD t).ne').2
    have he := congrArg (fun v : ℝ => Real.exp (c * t) * v) hconst
    have hcancel : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      rw [← Real.exp_add, ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero]
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, mul_comm (D t)] at he
    exact he
  rw [hval, selectionFlow]
  change _ / D t = _ / D t
  congr 1
  unfold c fitMass
  split <;> simp

private theorem clockLaw_short_le {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    clockLaw r (Set.Iio (ENNReal.ofReal δ)) ≤ ENNReal.ofReal (r * δ) := by
  rcases hr.eq_or_lt with hr | hr
  · simp [← hr, clockLaw]
  · have hExp := isProbabilityMeasure_expMeasure hr
    rw [clockLaw, ite_eq_right hr.ne',
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Iio]
    calc
      _ ≤ expMeasure r (Set.Iic δ) := by
        apply measure_mono
        intro x hx
        exact le_of_not_gt fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h.le) hx
      _ = ENNReal.ofReal (1 - Real.exp (-(r * δ))) := by
        rw [← ofReal_measureReal (measure_ne_top (expMeasure r) _), ← cdf_eq_real,
          cdf_expMeasure_eq hr, ite_eq_left hδ.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(r * δ))])

private def shortPath (w : List Bool → Fin n → ℝ≥0∞) (δ : ℝ≥0∞) :
    ℕ → List Bool → Prop
  | 0, _ => True
  | d + 1, a => ∃ i b, w a i < δ ∧ shortPath w δ d (a ++ [b])

private def pathIndex {d : ℕ} (a : List Bool) (p : Fin d → Fin n × Bool) (j : Fin d) :
    List Bool × Fin n :=
  (a ++ ((List.ofFn p).take j.val).map Prod.snd, (p j).1)

private theorem pathIndex_injective {d : ℕ} (a : List Bool) (p : Fin d → Fin n × Bool) :
    Function.Injective (pathIndex a p) := by
  intro i j h
  apply Fin.ext
  simpa [pathIndex] using congrArg (fun c : List Bool × Fin n => c.1.length) h

private theorem shortPath_iff (w : List Bool → Fin n → ℝ≥0∞) (δ : ℝ≥0∞) (d : ℕ)
    (a : List Bool) :
    shortPath w δ d a ↔ ∃ p : Fin d → Fin n × Bool, ∀ j,
      w (pathIndex a p j).1 (pathIndex a p j).2 < δ := by
  induction d generalizing a with
  | zero =>
    simp only [shortPath, true_iff]
    exact ⟨Fin.elim0, fun j => j.elim0⟩
  | succ d ih =>
    have hzero (p : Fin (d + 1) → Fin n × Bool) : pathIndex a p 0 = (a, (p 0).1) := by
      simp [pathIndex]
    have hsucc (p : Fin (d + 1) → Fin n × Bool) (j : Fin d) :
        pathIndex a p j.succ = pathIndex (a ++ [(p 0).2]) (fun j => p j.succ) j := by
      simp [pathIndex, List.ofFn_succ, List.append_assoc]
    constructor
    · rintro ⟨i, b, hi, hp⟩
      obtain ⟨p, hp⟩ := (ih _).mp hp
      refine ⟨Fin.cons (i, b) p, ?_⟩
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · rwa [hzero, Fin.cons_zero]
      · simpa only [hsucc, Fin.cons_zero, Fin.cons_succ] using hp k
    · rintro ⟨p, hp⟩
      refine ⟨(p 0).1, (p 0).2, ?_, (ih _).mpr ⟨fun j => p j.succ, fun j => ?_⟩⟩
      · simpa only [hzero] using hp 0
      · simpa only [hsucc] using hp j.succ

private theorem ae_bounded_shortPaths {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (W : List Bool → Fin n → Ω → ℝ≥0∞) (hW : ∀ a i, HasLaw (W a i) (clockLaw (r i)) P)
    (hind : iIndepFun (fun p : List Bool × Fin n => W p.1 p.2) P) :
    ∃ δ > (0 : ℝ), ∀ᵐ η ∂P, ∀ a, ∃ d, ¬shortPath (fun b i => W b i η) (ENNReal.ofReal δ) d a := by
  classical
  let R := ∑ i, r i
  have hR : 0 ≤ R := sum_nonneg fun i _ => hr i
  let q : ℝ := 1 / (4 * n + 2)
  have hq : 0 < q := by positivity
  let δ := q / (R + 1)
  have hδ : 0 < δ := div_pos hq (by linarith)
  let C := Set.Iio (ENNReal.ofReal δ)
  have hshort (a : List Bool) (i : Fin n) : P (W a i ⁻¹' C) ≤ ENNReal.ofReal q := by
    have he := Measure.map_apply_of_aemeasurable (hW a i).aemeasurable
      (measurableSet_Iio (a := ENNReal.ofReal δ))
    rw [(hW a i).map_eq] at he
    rw [← he]
    refine (clockLaw_short_le (hr i) hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hi : r i ≤ R := single_le_sum (fun j _ => hr j) (mem_univ i)
    rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < R + 1)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  refine ⟨δ, hδ, ?_⟩
  rw [ae_all_iff]
  intro a
  have hb (d : ℕ) : P {η | shortPath (fun b i => W b i η) (ENNReal.ofReal δ) d a} ≤
      (ENNReal.ofReal ((2 * n : ℝ) * q)) ^ d := by
    let A (p : Fin d → Fin n × Bool) := ⋂ j, W (pathIndex a p j).1 (pathIndex a p j).2 ⁻¹' C
    rw [show {η | shortPath (fun b i => W b i η) (ENNReal.ofReal δ) d a} = ⋃ p, A p by
      ext η
      simp [shortPath_iff, A, C]]
    refine (measure_iUnion_fintype_le P A).trans ?_
    have hA (p : Fin d → Fin n × Bool) : P (A p) ≤ (ENNReal.ofReal q) ^ d := by
      have hi := hind.precomp (pathIndex_injective a p)
      have he := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi)
        Finset.univ (sets := fun _ => C) (fun _ _ => measurableSet_Iio)
      have he' : P (A p) = ∏ j, P (W (pathIndex a p j).1 (pathIndex a p j).2 ⁻¹' C) := by
        have hs : (⋂ j ∈ (Finset.univ : Finset (Fin d)),
            W (pathIndex a p j).1 (pathIndex a p j).2 ⁻¹' C) = A p := by
          ext η
          simp [A]
        rwa [hs] at he
      simp only [he']
      calc
        _ ≤ ∏ _ : Fin d, ENNReal.ofReal q := prod_le_prod fun j _ => hshort _ _
        _ = _ := by simp
    refine (sum_le_sum fun p _ => hA p).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_pow]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * n : ℝ))]
    simp [mul_comm]
  have hq₁ : ENNReal.ofReal ((2 * n : ℝ) * q) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    dsimp only [q]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq₁) fun d => ?_) zero_le
  exact (measure_mono fun η h => by
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at h
    exact h d).trans (hb d)

private theorem growGraph_stable_at_of_shortPaths {selected : Fin n}
    (w : List Bool → Fin n → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ a, ∃ d, ¬shortPath w (ENNReal.ofReal δ) d a) (t age : ℝ) (a : List Bool) :
    ∃ d, ∀ e, d ≤ e → growGraph selected w e t age a = growGraph selected w d t age a := by
  have hstop (t age : ℝ) (a : List Bool) (ht : t ≤ 0) :
      ∃ d, ∀ e, d ≤ e → growGraph selected w e t age a = growGraph selected w d t age a := by
    refine ⟨0, fun e _ => ?_⟩
    cases e with
    | zero => rfl
    | succ e => simp [growGraph, ENNReal.ofReal_eq_zero.mpr ht]
  have h (m : ℕ) (t age : ℝ) (a : List Bool) (ht : t ≤ m * δ) :
      ∃ d, ∀ e, d ≤ e → growGraph selected w e t age a = growGraph selected w d t age a := by
    induction m generalizing t age a with
    | zero => exact hstop t age a (by simpa using ht)
    | succ m outer =>
      obtain ⟨d, hd⟩ := hshort a
      induction d generalizing t age a with
      | zero => exact (hd trivial).elim
      | succ d inner =>
        let i := firstSite selected (w a)
        let c := w a i
        by_cases hc : c < ENNReal.ofReal t
        · have hc₀ : c ≠ ⊤ := ne_top_of_lt hc
          have hchild (b : Bool) (age' : ℝ) : ∃ k, ∀ e, k ≤ e →
              growGraph selected w e (t - c.toReal) age' (a ++ [b]) =
                growGraph selected w k (t - c.toReal) age' (a ++ [b]) := by
            by_cases hs : c < ENNReal.ofReal δ
            · exact inner _ _ _ (by linarith [ENNReal.toReal_nonneg (a := c)]) (fun h =>
                hd ⟨i, b, hs, h⟩)
            · have hδc : δ ≤ c.toReal := by
                have hh := ENNReal.toReal_mono hc₀ (le_of_not_gt hs)
                rwa [ENNReal.toReal_ofReal hδ.le] at hh
              exact outer _ _ _ (by push_cast at ht; linarith)
          obtain ⟨k₁, hk₁⟩ := hchild true (age + c.toReal)
          obtain ⟨k₂, hk₂⟩ := hchild false 0
          refine ⟨max k₁ k₂ + 1, fun e he => ?_⟩
          cases e with
          | zero => omega
          | succ e =>
            have he' : max k₁ k₂ ≤ e := by omega
            have hc' : w a (firstSite selected (w a)) < ENNReal.ofReal t := hc
            simp only [growGraph, ite_eq_left hc']
            rw [hk₁ e ((le_max_left _ _).trans he'), hk₂ e ((le_max_right _ _).trans he'),
              hk₁ _ (le_max_left _ _), hk₂ _ (le_max_right _ _)]
        · refine ⟨1, fun e he => ?_⟩
          cases e with
          | zero => omega
          | succ e =>
            have hc' : ¬w a (firstSite selected (w a)) < ENNReal.ofReal t := hc
            simp only [growGraph, ite_eq_right hc']
  obtain ⟨m, hm⟩ := exists_nat_gt (t / δ)
  exact h m t age a ((div_lt_iff₀ hδ).mp hm).le

/-- Independent clocks of nonnegative rates give eventual stabilization of the depth truncations
at every finite time, outside a single null set. -/
private theorem ae_growGraph_stabilizes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (selected : Fin n) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (W : List Bool → Fin n → Ω → ℝ≥0∞) (hW : ∀ a i, HasLaw (W a i) (clockLaw (r i)) P)
    (hind : iIndepFun (fun p : List Bool × Fin n => W p.1 p.2) P) :
    ∀ᵐ η ∂P, ∀ (t age : ℝ) (a : List Bool), ∃ d, ∀ e, d ≤ e →
      growGraph selected (fun a i => W a i η) e t age a =
        growGraph selected (fun a i => W a i η) d t age a := by
  obtain ⟨δ, hδ, hs⟩ := ae_bounded_shortPaths P r hr W hW hind
  filter_upwards [hs] with η hη t age a
  exact growGraph_stable_at_of_shortPaths _ hδ hη t age a

private theorem measurable_firstSite {Ω : Type*} [MeasurableSpace Ω] (selected : Fin n)
    {v : Fin n → Ω → ℝ≥0∞} (hv : ∀ i, Measurable (v i)) :
    Measurable (fun η => firstSite selected (fun i => v i η)) := by
  classical
  let candidates (η : Ω) (i : Fin n) := decide (v i η < ⊤ ∧ ∀ j, v i η ≤ v j η)
  have hmeas (i : Fin n) : MeasurableSet {η | v i η < ⊤ ∧ ∀ j, v i η ≤ v j η} := by
    have he : {η | v i η < ⊤ ∧ ∀ j, v i η ≤ v j η} =
        {η | v i η < ⊤} ∩ ⋂ j, {η | v i η ≤ v j η} := by
      ext η
      simp
    rw [he]
    exact (measurableSet_lt (hv i) measurable_const).inter
      (MeasurableSet.iInter fun j => measurableSet_le (hv i) (hv j))
  have hC : Measurable candidates := Measurable.of_eval fun i => by
    apply measurable_to_countable'
    intro b
    cases b with
    | false =>
      have hset : (fun η => candidates η i) ⁻¹' {false} =
          {η | v i η < ⊤ ∧ ∀ j, v i η ≤ v j η}ᶜ := by
        ext η
        simp only [Set.mem_preimage, Set.mem_singleton_iff, candidates, decide_eq_false_iff_not,
          Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact hset ▸ (hmeas i).compl
    | true =>
      have hset : (fun η => candidates η i) ⁻¹' {true} =
          {η | v i η < ⊤ ∧ ∀ j, v i η ≤ v j η} := by
        ext η
        simp only [Set.mem_preimage, Set.mem_singleton_iff, candidates, decide_eq_true_eq,
          Set.mem_ofPred_eq]
      exact hset ▸ hmeas i
  let choose (p : Fin n → Prop) := if h : ∃ i, p i then h.choose else selected
  let pick (b : Fin n → Bool) := choose fun i => b i = true
  have he : (fun η => firstSite selected (fun i => v i η)) = pick ∘ candidates := by
    funext η
    have hbase : firstSite selected (fun i => v i η) =
        choose (fun i => v i η < ⊤ ∧ ∀ j, v i η ≤ v j η) := by
      unfold firstSite choose
      by_cases h : ∃ i, v i η < ⊤ ∧ ∀ j, v i η ≤ v j η <;> simp only [h, dite_true, dite_false]
    exact hbase.trans (congrArg choose (funext fun i => propext (by simp [candidates])))
  rw [he]
  exact (measurable_of_countable pick).comp hC

private theorem measurable_selectionFlow {n : ℕ} (selected : Fin n) (s : ℝ)
    (p : Haplotype n → ℝ) (x : Haplotype n) :
    Measurable (fun t => selectionFlow selected s t p x) := by
  unfold selectionFlow
  fun_prop

private theorem measurable_marginal {Ω : Type*} [MeasurableSpace Ω] (U : Finset (Fin n))
    (v : Ω → Haplotype n → ℝ) (hv : ∀ y, Measurable (fun η => v η y)) (x : Haplotype n) :
    Measurable (fun η => marginal U (v η) x) := by
  classical
  simp only [marginal_eq, marginalAt]
  exact Finset.measurable_sum _ fun y _ => hv y

private theorem measurable_deliveredGrow {Ω : Type*} [MeasurableSpace Ω] (selected : Fin n)
    (s : ℝ) (p : Haplotype n → ℝ) (W : List Bool → Fin n → Ω → ℝ≥0∞)
    (hW : ∀ a i, Measurable (W a i)) (d : ℕ) (a : List Bool) (t age : Ω → ℝ)
    (ht : Measurable t) (ha : Measurable age) (x : Haplotype n) :
    Measurable (fun η => deliveredLaw selected s p
      (growGraph selected (fun b i => W b i η) d (t η) (age η) a) x) := by
  classical
  induction d generalizing a t age x with
  | zero =>
    exact (measurable_selectionFlow selected s p x).comp (ha.add ht)
  | succ d ih =>
    let J η := firstSite selected (fun i => W a i η)
    have hJ : Measurable J := measurable_firstSite selected (hW a)
    let U (i : Fin n) η := deliveredLaw selected s p
      (growGraph selected (fun b j => W b j η) d (t η - (W a i η).toReal)
        (age η + (W a i η).toReal) (a ++ [true]))
    let L (i : Fin n) η := deliveredLaw selected s p
      (growGraph selected (fun b j => W b j η) d (t η - (W a i η).toReal)
        0 (a ++ [false]))
    let f (i : Fin n) (η : Ω) :=
      if W a i η < ENNReal.ofReal (t η) then spliceLaw selected i (U i η) (L i η) x
      else selectionFlow selected s (age η + t η) p x
    have hl : Measurable (fun η => selectionFlow selected s (age η + t η) p x) :=
      (measurable_selectionFlow selected s p x).comp (ha.add ht)
    have hf (i : Fin n) : Measurable (f i) := by
      have hm := ENNReal.measurable_toReal.comp (hW a i)
      refine Measurable.ite (measurableSet_lt (hW a i) (ENNReal.measurable_ofReal.comp ht))
        ?_ hl
      exact (measurable_marginal (head selected i) (U i)
        (ih _ _ _ (ht.sub hm) (ha.add hm)) x).mul
        (measurable_marginal (tail selected i) (L i)
          (ih _ _ _ (ht.sub hm) measurable_const) x)
    have hsum : Measurable (fun η => ∑ i : Fin n, if i = J η then f i η else 0) :=
      Finset.measurable_sum _ fun i _ =>
        Measurable.ite (measurableSet_eq_fun measurable_const hJ) (hf i) measurable_const
    convert hsum using 1
    funext η
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [growGraph, f, J, U, L]
    split <;> rfl

private theorem deliveredGrow_tendsto {selected : Fin n} (s t : ℝ) (ν : Haplotype n → ℝ)
    (w : List Bool → Fin n → ℝ≥0∞)
    (h : ∃ d, ∀ e, d ≤ e → growGraph selected w e t 0 [] = growGraph selected w d t 0 [])
    (x : Haplotype n) :
    Tendsto (fun d => deliveredLaw selected s ν (growGraph selected w d t 0 []) x)
      atTop (𝓝 (gamma selected s t ν w x)) := by
  obtain ⟨d, hd⟩ := h
  have hlim : Tendsto (fun e => deliveredLaw selected s ν (growGraph selected w e t 0 []) x)
      atTop (𝓝 (deliveredLaw selected s ν (growGraph selected w d t 0 []) x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop d] with e he
    rw [hd _ he]
  simpa only [gamma, hlim.limUnder_eq] using hlim

/-- The limiting delivered weights are integrable and almost surely form a probability law. -/
private theorem gamma_integrable_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (selected : Fin n) (s t : ℝ) (ν : StdSimplex ℝ (Haplotype n))
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (W : List Bool → Fin n → Ω → ℝ≥0∞)
    (hW : ∀ a i, HasLaw (W a i) (clockLaw (r i)) P)
    (hind : iIndepFun (fun p : List Bool × Fin n => W p.1 p.2) P) :
    (∀ x, Integrable (fun η => gamma selected s t ν.weights (fun a i => W a i η) x) P) ∧
    ∀ᵐ η ∂P, (∀ x, 0 ≤ gamma selected s t ν.weights (fun a i => W a i η) x) ∧
      (∑ x, gamma selected s t ν.weights (fun a i => W a i η) x) = 1 := by
  have hstab := ae_growGraph_stabilizes P selected r hr W hW hind
  have hprob : ∀ᵐ η ∂P,
      (∀ x, 0 ≤ gamma selected s t ν.weights (fun a i => W a i η) x) ∧
      (∑ x, gamma selected s t ν.weights (fun a i => W a i η) x) = 1 := by
    filter_upwards [hstab] with η hη
    obtain ⟨d, hd⟩ := hη t 0 []
    have heq (x : Haplotype n) :
        gamma selected s t ν.weights (fun a i => W a i η) x =
          deliveredLaw selected s ν.weights
            (growGraph selected (fun a i => W a i η) d t 0 []) x := by
      refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop d] with e he
      rw [hd _ he]
    simpa only [heq] using deliveredLaw_probability selected s ν
      (growGraph selected (fun a i => W a i η) d t 0 [])
  refine ⟨fun x => (integrable_const (1 : ℝ)).mono' ?_ ?_, hprob⟩
  · let W' a i := (hW a i).aemeasurable.mk (W a i)
    have hm : ∀ a i, Measurable (W' a i) := fun a i => (hW a i).aemeasurable.measurable_mk
    have he : ∀ᵐ η ∂P, ∀ a i, W a i η = W' a i η := by
      rw [ae_all_iff]
      intro a
      rw [ae_all_iff]
      exact fun i => (hW a i).aemeasurable.ae_eq_mk
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun d η => deliveredLaw selected s ν.weights
        (growGraph selected (fun a i => W a i η) d t 0 []) x)
    · intro d
      refine (measurable_deliveredGrow selected s ν.weights W' hm d [] (fun _ => t) (fun _ => 0)
        measurable_const measurable_const x).aestronglyMeasurable.congr ?_
      filter_upwards [he] with η hη
      rw [show (fun a i => W a i η) = (fun a i => W' a i η) from funext fun a => funext (hη a)]
    · filter_upwards [hstab] with η hη
      exact deliveredGrow_tendsto s t ν.weights _ (hη t 0 []) x
  · filter_upwards [hprob] with η hη
    rw [Real.norm_of_nonneg (hη.1 x), ← hη.2]
    exact single_le_sum (fun y _ => hη.1 y) (mem_univ x)

private theorem marginal_add (U : Finset (Fin n)) (p q : Haplotype n → ℝ) (x : Haplotype n) :
    marginal U (fun y => p y + q y) x = marginal U p x + marginal U q x := by
  simp only [marginal_eq, marginalAt, Finset.sum_add_distrib]

private theorem marginal_sub (U : Finset (Fin n)) (p q : Haplotype n → ℝ) (x : Haplotype n) :
    marginal U (fun y => p y - q y) x = marginal U p x - marginal U q x := by
  simp only [marginal_eq, marginalAt, Finset.sum_sub_distrib]

private theorem marginal_mul (U : Finset (Fin n)) (c : ℝ) (p : Haplotype n → ℝ)
    (x : Haplotype n) :
    marginal U (fun y => c * p y) x = c * marginal U p x := by
  simp only [marginal_eq, marginalAt, Finset.mul_sum]

private theorem marginal_sum {ι : Type*} (U : Finset (Fin n)) (I : Finset ι)
    (v : ι → Haplotype n → ℝ) (x : Haplotype n) :
    marginal U (fun y => ∑ i ∈ I, v i y) x = ∑ i ∈ I, marginal U (v i) x := by
  simp only [marginal_eq, marginalAt]
  rw [Finset.sum_comm]

private theorem hasDerivWithinAt_marginal {u : ℝ → Haplotype n → ℝ} {l : Haplotype n → ℝ}
    {S : Set ℝ} {t : ℝ} (h : ∀ x, HasDerivWithinAt (fun z => u z x) (l x) S t)
    (U : Finset (Fin n)) (x : Haplotype n) :
    HasDerivWithinAt (fun z => marginal U (u z) x) (marginal U l x) S t := by
  classical
  simpa only [marginal_eq, marginalAt] using
    HasDerivWithinAt.fun_sum (u := Finset.univ.filter fun y => ∀ j ∈ U, y j = x j) fun y _ => h y

private theorem continuousOn_marginal {u : ℝ → Haplotype n → ℝ} {S : Set ℝ}
    (hu : ContinuousOn u S) (U : Finset (Fin n)) (x : Haplotype n) :
    ContinuousOn (fun z => marginal U (u z) x) S := by
  classical
  simp only [marginal_eq, marginalAt]
  exact continuousOn_finsetSum _ fun y _ => (continuous_apply y).comp_continuousOn hu

private theorem marginal_integral {f : ℝ → Haplotype n → ℝ} {a b : ℝ}
    (hf : ∀ y, IntervalIntegrable (fun z => f z y) volume a b) (U : Finset (Fin n))
    (x : Haplotype n) :
    marginal U (fun y => ∫ z in a..b, f z y) x = ∫ z in a..b, marginal U (f z) x := by
  classical
  simp only [marginal_eq, marginalAt]
  exact (intervalIntegral.integral_finsetSum (fun y _ => hf y)).symm

private theorem locallyLipschitz_vectorField (selected : Fin n) (s : ℝ) (ρ : Fin n → ℝ) :
    LocallyLipschitz (vectorField selected s ρ) := by
  classical
  have hm (U : Finset (Fin n)) (x : Haplotype n) :
      ContDiff ℝ 1 (fun p : Haplotype n → ℝ => marginal U p x) := by
    simp only [marginal_eq, marginalAt]
    exact ContDiff.sum fun y _ => contDiff_apply ℝ (fun _ => ℝ) y
  have hf (x : Haplotype n) :
      ContDiff ℝ 1 (fun p : Haplotype n → ℝ => fitMass selected p x) := by
    by_cases hx : x selected = false
    · simp only [fitMass, hx, ite_true]
      exact contDiff_apply ℝ (fun _ => ℝ) x
    · simpa only [fitMass, ite_eq_right hx] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : Haplotype n → ℝ => (0 : ℝ)))
  have hF : ContDiff ℝ 1 (fitProportion selected) := ContDiff.sum fun x _ => hf x
  have hv : ContDiff ℝ 1 (vectorField selected s ρ) := by
    rw [contDiff_pi]
    intro x
    simp only [vectorField, spliceLaw]
    exact (contDiff_const.mul ((hf x).sub (hF.mul (contDiff_apply ℝ (fun _ => ℝ) x)))).add
      (ContDiff.sum fun i _ =>
        contDiff_const.mul (((hm _ _).mul (hm _ _)).sub (contDiff_apply ℝ (fun _ => ℝ) x)))
  exact hv.locallyLipschitz

private theorem solution_unique {selected : Fin n} {s : ℝ} {ρ : Fin n → ℝ}
    {u v : ℝ → Haplotype n → ℝ}
    (hu : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun z => u z x)
      (vectorField selected s ρ (u t) x) (Set.Ici 0) t)
    (hv : ∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun z => v z x)
      (vectorField selected s ρ (v t) x) (Set.Ici 0) t)
    (h₀ : u 0 = v 0) {t : ℝ} (ht : 0 ≤ t) : u t = v t :=
  MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn
    (locallyLipschitz_vectorField selected s ρ)
    (fun a ha => hasDerivWithinAt_pi.mpr (hu a ha))
    (fun a ha => hasDerivWithinAt_pi.mpr (hv a ha)) h₀ ht

private theorem tail_subset_side {selected i j : Fin n} (h : j ∉ tail selected i) :
    tail selected i ⊆ head selected j ∨ tail selected i ⊆ tail selected j := by
  by_cases hi : i < selected <;> by_cases hj : j < selected
  · right
    intro x hx
    simp only [tail, mem_filter, mem_univ, true_and, hi, hj, ite_true] at h hx ⊢
    omega
  · left
    intro x hx
    simp only [head, mem_compl, tail, mem_filter, mem_univ, true_and, hi, hj, ite_true,
      ite_false] at hx ⊢
    omega
  · left
    intro x hx
    simp only [head, mem_compl, tail, mem_filter, mem_univ, true_and, hi, hj, ite_true,
      ite_false] at hx ⊢
    omega
  · right
    intro x hx
    simp only [tail, mem_filter, mem_univ, true_and, hi, hj, ite_false] at h hx ⊢
    omega

private theorem marginal_mix (selected i : Fin n) (a : ℝ) (p b : Haplotype n → ℝ)
    (U : Finset (Fin n)) (x : Haplotype n) :
    marginal U (fun y => a * p y + spliceLaw selected i p b y) x =
      a * marginal U p x +
        marginal (U ∩ head selected i) p x * marginal (U ∩ tail selected i) b x := by
  rw [marginal_add, marginal_mul, marginal_splice]

private theorem marginal_mix_away {selected i : Fin n} (a : ℝ) {p b : Haplotype n → ℝ}
    (hb : ∑ y, b y = 1 - a) {U : Finset (Fin n)} (hU : U ⊆ head selected i) (x : Haplotype n) :
    marginal U (fun y => a * p y + spliceLaw selected i p b y) x = marginal U p x := by
  have hempty : U ∩ tail selected i = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_of_subset_left hU (disjoint_compl_left))
  rw [marginal_mix, inter_eq_left.mpr hU, hempty, marginal_empty, hb]
  ring

private theorem splice_mix {selected i j : Fin n} (a : ℝ) {p b : Haplotype n → ℝ}
    (hb : ∑ y, b y = 1 - a)
    (h : tail selected i ⊆ head selected j ∨ tail selected i ⊆ tail selected j)
    (x : Haplotype n) :
    let q := fun y => a * p y + spliceLaw selected i p b y
    spliceLaw selected j q q x = a * spliceLaw selected j p p x +
      spliceLaw selected i (spliceLaw selected j p p) b x := by
  dsimp only
  rcases h with h | h
  · have hT : tail selected j ⊆ head selected i := by
      intro k hk
      simp only [head, mem_compl]
      exact fun hi => (mem_compl.mp (h hi)) hk
    rw [spliceLaw, marginal_mix_away a hb hT, marginal_mix, inter_eq_right.mpr h]
    simp only [spliceLaw]
    rw [marginal_splice, inter_eq_right.mpr hT, inter_comm (head selected i) (head selected j)]
    ring
  · have hH : head selected j ⊆ head selected i := by
      intro k hk
      simp only [head, mem_compl] at hk ⊢
      exact fun hi => hk (h hi)
    rw [spliceLaw, marginal_mix_away a hb hH, marginal_mix, inter_eq_right.mpr h]
    simp only [spliceLaw]
    rw [marginal_splice, inter_eq_right.mpr hH, inter_comm (head selected i) (tail selected j)]
    ring

private theorem marginal_fitMass {selected : Fin n} {U : Finset (Fin n)} (hU : selected ∈ U)
    (p : Haplotype n → ℝ) (x : Haplotype n) :
    marginal U (fitMass selected p) x = if x selected = false then marginal U p x else 0 := by
  classical
  simp only [marginal_eq, marginalAt]
  by_cases hx : x selected = false
  · rw [ite_eq_left hx]
    refine sum_congr rfl fun y hy => ?_
    have hyx := (mem_filter.mp hy).2 selected hU
    simp only [fitMass, hyx, hx, ite_true]
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun y hy => ?_
    have hyx := (mem_filter.mp hy).2 selected hU
    simp [fitMass, hyx, hx]

private theorem vectorField_mix {selected i : Fin n} (hi : i ≠ selected)
    (s : ℝ) (ρ : Fin n → ℝ) (a : ℝ) {p b : Haplotype n → ℝ} (hb : ∑ y, b y = 1 - a)
    (hout : ∀ j, j ≠ selected → ρ j ≠ 0 → j ∉ tail selected i) (x : Haplotype n) :
    let q := fun y => a * p y + spliceLaw selected i p b y
    vectorField selected s ρ q x = a * vectorField selected s ρ p x +
      spliceLaw selected i (vectorField selected s ρ p) b x := by
  let q := fun y => a * p y + spliceLaw selected i p b y
  let C := head selected i
  let D := tail selected i
  have hsel : selected ∈ C := selected_mem_head hi
  have hF : fitProportion selected q = fitProportion selected p := by
    simp only [fitProportion_eq_marginal]
    exact marginal_mix_away a hb (singleton_subset_iff.mpr hsel) _
  have hr (j : Fin n) (hj : j ∈ univ.erase selected) :
      ρ j * (spliceLaw selected j q q x - q x) =
        a * (ρ j * (spliceLaw selected j p p x - p x)) +
        (ρ j * (marginal C (spliceLaw selected j p p) x - marginal C p x)) *
          marginal D b x := by
    by_cases h : ρ j = 0
    · simp [h]
    · have hm := splice_mix (p := p) a hb (tail_subset_side (hout j (mem_erase.mp hj).1 h)) x
      change spliceLaw selected j q q x = _ at hm
      rw [hm]
      simp only [q, spliceLaw]
      ring
  have hrSum := sum_congr rfl hr
  change vectorField selected s ρ q x = _
  unfold vectorField
  rw [hrSum, hF]
  change _ = a * _ + marginal C _ x * marginal D b x
  simp only [marginal_add, marginal_mul, marginal_sub, marginal_sum, marginal_fitMass hsel,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold q fitMass
  by_cases hx : x selected = false <;> simp [spliceLaw, C, D, hx] <;> ring


private theorem vectorField_active_succ {selected : Fin n} {order : Fin n ≃ Fin n}
    (horder : OutwardOrder selected order) (s : ℝ) (ρ : Fin n → ℝ) (k : Fin n)
    (hk : 0 < k.val) (p : Haplotype n → ℝ) (x : Haplotype n) :
    vectorField selected s (activeRates selected order ρ k.val) p x =
      vectorField selected s (activeRates selected order ρ (k.val - 1)) p x +
        ρ (order k) * (spliceLaw selected (order k) p p x - p x) := by
  classical
  have hks : order k ≠ selected := by
    intro h
    have : k.val = 0 := congrArg Fin.val (order.injective (h.trans horder.1.symm))
    omega
  have hr (j : Fin n) :
      activeRates selected order ρ k.val j =
        activeRates selected order ρ (k.val - 1) j + if j = order k then ρ j else 0 := by
    by_cases hj : j = order k
    · subst j
      simp [activeRates, hks, show ¬(k.val ≤ k.val - 1) by omega]
    · have he : (order.symm j).val ≠ k.val := fun he =>
        hj (by simpa using congrArg order (Fin.ext he))
      simp only [activeRates, hj, ite_false, add_zero]
      have he' : (order.symm j).val ≤ k.val ↔ (order.symm j).val ≤ k.val - 1 := by omega
      simp only [he']
  simp only [vectorField, hr, add_mul, Finset.sum_add_distrib]
  have he : (∑ j ∈ univ.erase selected,
      (if j = order k then ρ j else 0) * (spliceLaw selected j p p x - p x)) =
      ρ (order k) * (spliceLaw selected (order k) p p x - p x) := by
    rw [sum_eq_single (order k)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp [hks]
  rw [he]
  ring

private theorem hasDerivWithinAt_integral_nonneg {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∫ z in 0..u, f z) (f t) (Set.Ici 0) t := by
  have hint : IntervalIntegrable f volume 0 t :=
    (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | hp
  · exact intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) (t := Set.Ioi 0)
      hint ((hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0) ((hf 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hf' := hf.mono Set.Ioi_subset_Ici_self
    exact (intervalIntegral.integral_hasStrictDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hf' t hp)
      ((hf' t hp).continuousAt (Ioi_mem_nhds hp))).hasDerivAt.hasDerivWithinAt

/-- Adding the next crossover in outward order gives the head marginal at the observation
time times the integrated tail marginal, together with the term for no new crossover. -/
private theorem solution_activeRates_succ {selected : Fin n} {s : ℝ}
    {order : Fin n ≃ Fin n} (horder : OutwardOrder selected order) (ρ : Fin n → ℝ) (k : Fin n)
    (hk : 0 < k.val) {ν : StdSimplex ℝ (Haplotype n)} {u v : ℝ → Haplotype n → ℝ}
    (hu : IsSolution selected s (activeRates selected order ρ (k.val - 1)) ν u)
    (hv : IsSolution selected s (activeRates selected order ρ k.val) ν v)
    {t : ℝ} (ht : 0 ≤ t) (x : Haplotype n) :
    v t x = Real.exp (-(ρ (order k) * t)) * u t x +
      marginal (head selected (order k)) (u t) x *
        ∫ z in (0 : ℝ)..t, ρ (order k) * Real.exp (-(ρ (order k) * z)) *
          marginal (tail selected (order k)) (u z) x := by
  classical
  let i := order k
  let r := ρ i
  let C := head selected i
  let D := tail selected i
  let ρ₀ := activeRates selected order ρ (k.val - 1)
  let ρ₁ := activeRates selected order ρ k.val
  let a (z : ℝ) := Real.exp (-r * z)
  let F (z : ℝ) (y : Haplotype n) := (r * a z) * u z y
  let b (z : ℝ) (y : Haplotype n) := ∫ w in 0..z, F w y
  let q (z : ℝ) (y : Haplotype n) := a z * u z y + spliceLaw selected i (u z) (b z) y
  have hsel : i ≠ selected := by
    intro h
    have : k.val = 0 := congrArg Fin.val (order.injective (h.trans horder.1.symm))
    omega
  have hout (j : Fin n) (hj : j ≠ selected) (hj' : ρ₀ j ≠ 0) : j ∉ D := by
    intro h
    have hjk : (order.symm j).val ≤ k.val - 1 := by
      by_contra hk'
      exact hj' (by simp [ρ₀, activeRates, hk'])
    have hkj : k.val ≤ (order.symm j).val := by
      simpa [i] using horder.2 i j hsel h
    omega
  have ha (z : ℝ) : HasDerivAt a (-r * a z) z :=
    (hasDerivAt_exp_mul (-r) z).congr_deriv (mul_comm _ _)
  have hF (y : Haplotype n) : ContinuousOn (fun z => F z y) (Set.Ici 0) :=
    (continuousOn_const.mul (fun z _ => (ha z).continuousAt.continuousWithinAt)).mul
      ((continuous_apply y).comp_continuousOn hu.2.1)
  have hb (z : ℝ) (hz : 0 ≤ z) (y : Haplotype n) :
      HasDerivWithinAt (fun w => b w y) (F z y) (Set.Ici 0) z :=
    hasDerivWithinAt_integral_nonneg (hF y) hz
  have hmass (z : ℝ) (hz : 0 ≤ z) : (∑ y, b z y) = 1 - a z := by
    have h := eq_initial_of_deriv_zero (f := fun w => (∑ y, b w y) + a w) (t := z)
      (fun w hw => ((HasDerivWithinAt.fun_sum fun y (_ : y ∈ univ) => hb w hw y).add
        (ha w).hasDerivWithinAt).congr_deriv (by
          simp only [F, ← Finset.mul_sum, (hu.2.2 w hw).2.1, mul_one]
          ring)) hz
    have h₀ : (∑ y, b 0 y) + a 0 = 1 := by simp [b, a]
    linarith
  have hderiv (z : ℝ) (hz : 0 ≤ z) (y : Haplotype n) :
      HasDerivWithinAt (fun w => q w y) (vectorField selected s ρ₁ (q z) y) (Set.Ici 0) z := by
    have hp := (hu.2.2 z hz).2.2
    have hc := hasDerivWithinAt_marginal hp C y
    have hd := hasDerivWithinAt_marginal (hb z hz) D y
    rw [show marginal D (F z) y = r * a z * marginal D (u z) y from marginal_mul _ _ _ _] at hd
    refine (((ha z).hasDerivWithinAt.mul (hp y)).add (hc.mul hd)).congr_deriv ?_
    have hC : marginal C (q z) y = marginal C (u z) y :=
      marginal_mix_away (a z) (hmass z hz) Subset.rfl y
    have hD : marginal D (q z) y = a z * marginal D (u z) y + marginal D (b z) y := by
      change marginal D (fun y => a z * u z y + spliceLaw selected i (u z) (b z) y) _ = _
      have hCD : D ∩ C = ∅ := by simp [C, D, head]
      rw [marginal_mix, hCD, inter_self, marginal_empty, (hu.2.2 z hz).2.1, one_mul]
    rw [vectorField_active_succ horder s ρ k hk, vectorField_mix hsel s ρ₀ (a z)
      (hmass z hz) hout]
    change _ = a z * vectorField selected s ρ₀ (u z) y +
      spliceLaw selected i (vectorField selected s ρ₀ (u z)) (b z) y +
        r * (spliceLaw selected i (q z) (q z) y - q z y)
    have hsplice (p₁ p₂ : Haplotype n → ℝ) :
        spliceLaw selected i p₁ p₂ y = marginal C p₁ y * marginal D p₂ y := rfl
    simp only [hsplice, hC, hD]
    have hq : q z y = a z * u z y + marginal C (u z) y * marginal D (b z) y := rfl
    rw [hq]
    ring
  have h₀ : v 0 = q 0 := by
    funext y
    simp [q, b, a, hv.1, hu.1, spliceLaw, marginal_eq, marginalAt]
  have he := congrFun (solution_unique (fun z hz => (hv.2.2 z hz).2.2) hderiv h₀ ht) x
  change v t x = a t * u t x + marginal C (u t) x * _ at he
  rw [he]
  have hInt (y : Haplotype n) : IntervalIntegrable (fun z => F z y) volume 0 t :=
    ((hF y).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  change a t * u t x + marginal C (u t) x * marginal D (b t) x = _
  rw [show marginal D (b t) x = ∫ z in (0 : ℝ)..t, marginal D (F z) x from
    marginal_integral hInt D x]
  simp only [F, marginal_mul, a, neg_mul, r, C, D, i]

private noncomputable def alleleFactor (selected : Fin n) (s T : ℝ) (x : Haplotype n) : ℝ :=
  if x selected = false then Real.exp (s * T) else 1

private theorem selectionFlow_eq_factor (selected : Fin n) (s T : ℝ) (p : Haplotype n → ℝ)
    (x : Haplotype n) :
    selectionFlow selected s T p x =
      alleleFactor selected s T x * p x / selectionDenom selected s T p := by
  unfold selectionFlow selectionDenom fitMass alleleFactor
  split <;> simp

private theorem splice_selectionFlow {selected i : Fin n} (hi : i ≠ selected) (s T : ℝ)
    (p : Haplotype n → ℝ) (x : Haplotype n) :
    spliceLaw selected i (selectionFlow selected s T p) p x =
      alleleFactor selected s T x * spliceLaw selected i p p x /
        selectionDenom selected s T p := by
  classical
  have hC : marginal (head selected i) (selectionFlow selected s T p) x =
      alleleFactor selected s T x * marginal (head selected i) p x /
        selectionDenom selected s T p := by
    simp only [marginal_eq, marginalAt, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro y hy
    rw [selectionFlow_eq_factor]
    simp only [alleleFactor, (mem_filter.mp hy).2 selected (selected_mem_head hi)]
  rw [spliceLaw, hC, spliceLaw]
  ring

private theorem full_field {selected : Fin n} {r : Fin n → ℝ} (hr : r selected = 0)
    (s : ℝ) (p : Haplotype n → ℝ) (x : Haplotype n) :
    vectorField selected s r p x =
      s * (fitMass selected p x - fitProportion selected p * p x) +
        (∑ i, r i * spliceLaw selected i p p x) - (∑ i, r i) * p x := by
  let f i := r i * (spliceLaw selected i p p x - p x)
  have he := sum_erase_add univ f (mem_univ selected)
  have h₀ : f selected = 0 := by simp [f, hr]
  rw [h₀, add_zero] at he
  unfold vectorField
  change _ + ∑ i ∈ univ.erase selected, f i = _
  rw [he]
  simp only [f, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

private theorem aged_deriv {selected : Fin n} {ν : StdSimplex ℝ (Haplotype n)}
    {u : ℝ → Haplotype n → ℝ} {s : ℝ} {r : Fin n → ℝ} (hr : r selected = 0)
    (hu : IsSolution selected s r ν u) (T z : ℝ) (hz : 0 ≤ z) (x : Haplotype n) :
    let q w := selectionFlow selected s (T - w) (u w)
    HasDerivWithinAt (fun w => q w x)
      ((∑ i, r i * spliceLaw selected i (q z) (u z) x) - (∑ i, r i) * q z x)
      (Set.Ici 0) z := by
  dsimp only
  let E (w : ℝ) := Real.exp (s * (T - w))
  let D (w : ℝ) := selectionDenom selected s (T - w) (u w)
  let f (w : ℝ) := fitProportion selected (u w)
  let A (w : ℝ) := alleleFactor selected s (T - w) x
  let c : ℝ := if x selected = false then s else 0
  let R := ∑ i, r i
  have hd : D z ≠ 0 :=
    (selectionDenom_pos selected s _ (hu.2.2 z hz).1 (hu.2.2 z hz).2.1).ne'
  have hE : HasDerivWithinAt E (-s * E z) (Set.Ici 0) z := by
    have h := (((hasDerivAt_id z).const_sub T).const_mul s).exp
    simpa [E, mul_comm] using h.hasDerivWithinAt (s := Set.Ici 0)
  have hf := fitProportion_deriv hu hz
  change HasDerivWithinAt f (s * (f z * (1 - f z))) _ z at hf
  have hD : HasDerivWithinAt D (-s * f z * D z) (Set.Ici 0) z := by
    refine (((hE.mul hf).add_const 1).sub hf).congr_deriv ?_
    change _ = -s * f z * (E z * f z + 1 - f z)
    ring
  have hA : HasDerivWithinAt A (-c * A z) (Set.Ici 0) z := by
    by_cases hx : x selected = false
    · simpa [A, c, alleleFactor, hx, E] using hE
    · simpa [A, c, alleleFactor, hx] using
        (hasDerivWithinAt_const z (Set.Ici (0 : ℝ)) (1 : ℝ))
  have hS : (∑ i, r i * spliceLaw selected i (selectionFlow selected s (T - z) (u z))
      (u z) x) = A z * (∑ i, r i * spliceLaw selected i (u z) (u z) x) / D z := by
    simp only [Finset.mul_sum, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = selected
    · simp [hi, hr]
    · rw [splice_selectionFlow hi]
      dsimp only [A, D]
      ring
  have hx : s * fitMass selected (u z) x = c * u z x := by
    by_cases h : x selected = false <;> simp [c, fitMass, h]
  simp only [hS, selectionFlow_eq_factor]
  refine (((hA.mul ((hu.2.2 z hz).2.2 x)).div hD hd)).congr_deriv ?_
  simp only [Pi.mul_apply, full_field hr, mul_sub s, hx]
  change ((-c * A z * u z x + A z * (c * u z x - s * (f z * u z x) +
    (∑ i, r i * spliceLaw selected i (u z) (u z) x) - R * u z x)) * D z -
    A z * u z x * (-s * f z * D z)) / D z ^ 2 = _
  change _ = A z * _ / D z - R * (A z * u z x / D z)
  field_simp [hd]
  ring

private theorem selectionFlow_zero (selected : Fin n) (s : ℝ) (p : Haplotype n → ℝ) :
    selectionFlow selected s 0 p = p := by
  funext x
  simp [selectionFlow]

private theorem solution_first_split {selected : Fin n} {s : ℝ} {r : Fin n → ℝ}
    {ν : StdSimplex ℝ (Haplotype n)} {u : ℝ → Haplotype n → ℝ} (hu : IsSolution selected s r ν u)
    (hr : r selected = 0) (t age : ℝ) (ht : 0 ≤ t) (x : Haplotype n) :
    selectionFlow selected s age (u t) x =
      Real.exp (-((∑ i, r i) * t)) * selectionFlow selected s (age + t) ν.weights x +
        ∑ i, ∫ v in (0 : ℝ)..t, r i * Real.exp (-((∑ j, r j) * v)) *
          spliceLaw selected i (selectionFlow selected s (age + v) (u (t - v))) (u (t - v)) x := by
  let R := ∑ i, r i
  let T := age + t
  let q z := selectionFlow selected s (T - z) (u z)
  let e (z : ℝ) := Real.exp (R * (z - t))
  let B i z := r i * e z * spliceLaw selected i (q z) (u z) x
  have hd (z : ℝ) (hz : 0 ≤ z) (y : Haplotype n) := aged_deriv hr hu T z hz y
  have hq : ContinuousOn q (Set.Ici 0) :=
    continuousOn_pi.mpr fun y z hz => (hd z hz y).continuousWithinAt
  have he (z : ℝ) : HasDerivAt e (e z * R) z := by
    simpa [e] using (((hasDerivAt_id z).sub_const t).const_mul R).exp
  have hB (i : Fin n) : ContinuousOn (B i) (Set.Ici 0) :=
    ((continuousOn_const.mul (fun z _ => (he z).continuousAt.continuousWithinAt)).mul
      ((continuousOn_marginal hq _ x).mul (continuousOn_marginal hu.2.1 _ x)))
  have hv (z : ℝ) (hz : 0 ≤ z) : HasDerivWithinAt (fun w => e w * q w x)
      (∑ i, B i z) (Set.Ici 0) z := by
    refine ((he z).hasDerivWithinAt.mul (hd z hz x)).congr_deriv ?_
    have hsum : (∑ i, B i z) = e z *
        (∑ i, r i * spliceLaw selected i (q z) (u z) x) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by dsimp only [B]; ring
    rw [hsum]
    change e z * R * q z x + e z * (_ - R * q z x) = _
    ring
  have h := eq_initial_of_deriv_zero (f := fun z => e z * q z x -
      ∑ i, ∫ w in (0 : ℝ)..z, B i w) (t := t) (fun z hz =>
    ((hv z hz).sub (HasDerivWithinAt.fun_sum fun i (_ : i ∈ univ) =>
      hasDerivWithinAt_integral_nonneg (hB i) hz)).congr_deriv (sub_self _)) ht
  have hInt (i : Fin n) :
      (∫ z in (0 : ℝ)..t, B i z) = ∫ v in (0 : ℝ)..t, r i * Real.exp (-(R * v)) *
        spliceLaw selected i (selectionFlow selected s (age + v) (u (t - v))) (u (t - v)) x := by
    have hrev := intervalIntegral.integral_comp_sub_left (B i) (a := 0) (b := t) t
    rw [sub_self, sub_zero] at hrev
    rw [← hrev]
    congr 1
    funext v
    simp only [B, e, q, T, sub_sub_cancel_left, mul_neg,
      show age + t - (t - v) = age + v by ring]
  simp only [hInt, intervalIntegral.integral_same, sum_const_zero, sub_zero, e, sub_self,
    mul_zero, Real.exp_zero, one_mul, zero_sub, mul_neg, q, T, add_sub_cancel_right, hu.1] at h
  change _ = Real.exp (-(R * t)) * _ + _
  linarith only [h]

private theorem flow_probability (selected : Fin n) (s a : ℝ) (p : Haplotype n → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) :
    (∀ x, 0 ≤ selectionFlow selected s a p x) ∧ (∑ x, selectionFlow selected s a p x) = 1 := by
  let v : StdSimplex ℝ (Haplotype n) :=
    { weights := Finsupp.equivFunOnFinite.symm p
      nonneg := fun y => by simpa using hp y
      total := by simpa [Finsupp.sum_fintype] using hm }
  simpa [v, deliveredLaw] using deliveredLaw_probability selected s v (.leaf a)

private abbrev ClockArray (n : ℕ) := (List Bool × Fin n) → ℝ≥0∞

private noncomputable def cutLaw (selected : Fin n) (s : ℝ) (p : Haplotype n → ℝ)
    (u : ℝ → Haplotype n → ℝ) : ℕ → ClockArray n → ℝ → ℝ → Haplotype n → ℝ
  | 0, _, t, a => selectionFlow selected s a (u (max t 0))
  | d + 1, w, t, a =>
    let i := firstSite selected fun j => w ([], j)
    let v := w ([], i)
    if v < ENNReal.ofReal t then spliceLaw selected i
      (cutLaw selected s p u d (fun j => w (true :: j.1, j.2)) (t - v.toReal) (a + v.toReal))
      (cutLaw selected s p u d (fun j => w (false :: j.1, j.2)) (t - v.toReal) 0)
    else selectionFlow selected s (a + t) p

private theorem cut_probability {selected : Fin n} {s : ℝ} {ν : StdSimplex ℝ (Haplotype n)}
    {u : ℝ → Haplotype n → ℝ} {r : Fin n → ℝ} (hu : IsSolution selected s r ν u)
    (d : ℕ) (w : ClockArray n) (t a : ℝ) :
    let v := cutLaw selected s ν.weights u d w t a
    (∀ x, 0 ≤ v x) ∧ ∑ x, v x = 1 := by
  induction d generalizing w t a with
  | zero =>
    exact flow_probability selected s a _ (hu.2.2 _ (le_max_right t 0)).1
      (hu.2.2 _ (le_max_right t 0)).2.1
  | succ d ih =>
    simp only [cutLaw]
    split
    · apply And.intro
      · intro x
        simpa only [spliceLaw, marginal_eq] using mul_nonneg
          (marginalAt_nonneg (ih _ _ _).1 _ x) (marginalAt_nonneg (ih _ _ _).1 _ x)
      · rw [sum_splice, (ih _ _ _).2, (ih _ _ _).2, mul_one]
    · exact deliveredLaw_probability selected s ν (.leaf (a + t))

private theorem measurable_index {Z I β : Type*} [MeasurableSpace Z] [MeasurableSpace I]
    [MeasurableSpace β] [Countable I] [MeasurableSingletonClass I] (f : I → Z → β) (j : Z → I)
    (hf : ∀ i, Measurable (f i)) (hj : Measurable j) : Measurable (fun z => f (j z) z) := by
  have h : Measurable (fun p : Z × I => f p.2 p.1) := measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk hj)

private theorem measurable_cut {Z : Type*} [MeasurableSpace Z] {selected : Fin n} {s : ℝ}
    {p : Haplotype n → ℝ} {u : ℝ → Haplotype n → ℝ} (hu : ContinuousOn u (Set.Ici 0))
    (d : ℕ) {w : Z → ClockArray n} (hw : Measurable w) {t a : Z → ℝ}
    (ht : Measurable t) (ha : Measurable a) (x : Haplotype n) :
    Measurable (fun z => cutLaw selected s p u d (w z) (t z) (a z) x) := by
  have hU : Continuous (fun z : ℝ => u (max z 0)) :=
    hu.comp_continuous (continuous_id.max continuous_const) (fun z => le_max_right z 0)
  induction d generalizing w t a x with
  | zero =>
    simp only [cutLaw, selectionFlow]
    have H (y : Haplotype n) : Measurable (fun z => u (max (t z) 0) y) :=
      ((continuous_apply y).comp hU).measurable.comp ht
    have hfit (y : Haplotype n) : Measurable (fun z => fitMass selected (u (max (t z) 0)) y) := by
      by_cases h : y selected = false <;> simp only [fitMass, h, ite_true]
      · exact H y
      · exact measurable_const
    have hf : Measurable (fun z => fitProportion selected (u (max (t z) 0))) :=
      Finset.measurable_sum _ fun y _ => hfit y
    have he : Measurable (fun z => Real.exp (s * a z)) :=
      Real.measurable_exp.comp (measurable_const.mul ha)
    exact ((he.mul (hfit x)).add ((H x).sub (hfit x))).div
      (((he.mul hf).add measurable_const).sub hf)
  | succ d ih =>
    let J z := firstSite selected fun i => w z ([], i)
    have hJ : Measurable J := measurable_firstSite selected fun j => (measurable_pi_apply _).comp hw
    let v z := w z ([], J z)
    have hv : Measurable v := by
      have hh : Measurable (fun q : Z × Fin n => w q.1 ([], q.2)) :=
        measurable_from_prod_countable_left fun i => (measurable_pi_apply ([], i)).comp hw
      exact hh.comp (measurable_id.prodMk hJ)
    have hc (b : Bool) : Measurable (fun z (j : List Bool × Fin n) => w z (b :: j.1, j.2)) :=
      Measurable.of_eval fun j => (measurable_pi_apply (b :: j.1, j.2)).comp hw
    let U z := cutLaw selected s p u d (fun j => w z (true :: j.1, j.2))
      (t z - (v z).toReal) (a z + (v z).toReal)
    let L z := cutLaw selected s p u d (fun j => w z (false :: j.1, j.2)) (t z - (v z).toReal) 0
    have hm := ENNReal.measurable_toReal.comp hv
    have hsp (i : Fin n) : Measurable (fun z => spliceLaw selected i (U z) (L z) x) :=
      (measurable_marginal _ U (ih (hc true) (ht.sub hm) (ha.add hm)) x).mul
        (measurable_marginal _ L (ih (hc false) (ht.sub hm) measurable_const) x)
    simp only [cutLaw, ite_apply]
    change Measurable (fun z => if v z < ENNReal.ofReal (t z) then
      spliceLaw selected (J z) (U z) (L z) x else selectionFlow selected s (a z + t z) p x)
    have hchoice := measurable_index (fun i z => spliceLaw selected i (U z) (L z) x) J hsp hJ
    exact Measurable.ite (measurableSet_lt hv (ENNReal.measurable_ofReal.comp ht)) hchoice
      ((measurable_selectionFlow selected s p x).comp (ha.add ht))

private def graphHeight : InitiationGraph n → ℕ
  | .leaf _ => 0
  | .split _ g h => max (graphHeight g) (graphHeight h) + 1

private theorem cut_eq_of_height (selected : Fin n) (s : ℝ) (p : Haplotype n → ℝ)
    (u : ℝ → Haplotype n → ℝ) (w : List Bool → Fin n → ℝ≥0∞) (d : ℕ) (a : List Bool)
    (t age : ℝ) (h : graphHeight (growGraph selected w d t age a) < d) :
    cutLaw selected s p u d (fun j => w (a ++ j.1) j.2) t age =
      deliveredLaw selected s p (growGraph selected w d t age a) := by
  induction d generalizing a t age with
  | zero => omega
  | succ d ih =>
    simp only [cutLaw, growGraph, List.append_nil] at h ⊢
    split at h
    · rename_i hwait
      rw [ite_eq_left hwait, ite_eq_left hwait]
      simp only [graphHeight, Nat.add_lt_add_iff_right, max_lt_iff] at h
      simp only [deliveredLaw]
      rw [← ih _ _ _ h.1, ← ih _ _ _ h.2]
      simp
    · rename_i hwait
      rw [ite_eq_right hwait, ite_eq_right hwait]
      rfl

private theorem exp_ae_pos {R : ℝ} (hR : 0 < R) : ∀ᵐ v ∂expMeasure R, 0 < v := by
  let instProb := isProbabilityMeasure_expMeasure hR
  have h : (expMeasure R).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hR]
    simp
  rw [ae_iff]
  simp only [not_lt]
  change (expMeasure R) (Set.Iic 0) = 0
  rw [← ofReal_measureReal (measure_ne_top _ _), h, ENNReal.ofReal_zero]

private theorem clock_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → ℝ≥0∞} (hV : HasLaw V (clockLaw 0) P) : ∀ᵐ z ∂P, V z = ⊤ := by
  apply (hV.ae_iff (p := fun v => v = ⊤) (by fun_prop)).2
  simp [clockLaw]

private theorem clock_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} (hr : 0 < r) {V : Ω → ℝ≥0∞} (hV : HasLaw V (clockLaw r) P) :
    (∀ᵐ z ∂P, V z ≠ ⊤) ∧ HasLaw (fun z => (V z).toReal) (expMeasure r) P := by
  have h := hV
  simp only [clockLaw, ite_eq_right hr.ne'] at h
  constructor
  · apply (h.ae_iff (p := fun v => v ≠ ⊤) (by fun_prop)).2
    exact (ae_map_iff ENNReal.measurable_ofReal.aemeasurable
      (measurableSet_singleton ⊤).compl).2 (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  · apply HasLaw.fun_comp _ h
    refine ⟨ENNReal.measurable_toReal.aemeasurable, ?_⟩
    rw [Measure.map_map ENNReal.measurable_toReal ENNReal.measurable_ofReal]
    calc
      _ = (expMeasure r).map id := Measure.map_congr <| (exp_ae_pos hr).mono
        fun z hz => ENNReal.toReal_ofReal hz.le
      _ = _ := Measure.map_id

private theorem integral_early_exp {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (F : ℝ → ℝ) :
    (∫ v, (Set.Iio t).indicator F v ∂expMeasure R) =
      ∫ v in (0 : ℝ)..t, R * Real.exp (-(R * v)) * F v := by
  rw [integral_expMeasure_eq_setIntegral hR]
  have he : (fun v => R * Real.exp (-(R * v)) * (Set.Iio t).indicator F v) =
      (Set.Iio t).indicator (fun v => R * Real.exp (-(R * v)) * F v) := by
    funext v
    by_cases h : v ∈ Set.Iio t <;> simp [h]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

private theorem marked_exp_integral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → ℝ} {J : Ω → ι} {q : ι → ℝ} {R : ℝ} (hR : 0 < R)
    (hT : HasLaw T (expMeasure R) P) (hmT : Measurable T) (hmJ : Measurable J)
    (hind : IndepFun T J P) (hJ : ∀ j, P.real (J ⁻¹' {j}) = q j / R)
    (t L : ℝ) (ht : 0 ≤ t) (F : ι → ℝ → ℝ) (hm : ∀ i, Measurable (F i))
    {M : ℝ} (hb : ∀ i v, |F i v| ≤ M) :
    (∫ z, if T z < t then F (J z) (T z) else L ∂P) =
      Real.exp (-(R * t)) * L + ∑ i, ∫ v in (0 : ℝ)..t, q i * Real.exp (-(R * v)) * F i v := by
  classical
  let G j := (Set.Iio t).indicator (F j)
  let I (j : ι) := ({j} : Set ι).indicator (fun _ => (1 : ℝ))
  let B := (Set.Ici t).indicator (fun _ : ℝ => L)
  have hG j : Measurable (G j) := (hm j).indicator measurableSet_Iio
  have hI j : Measurable (I j) := measurable_const.indicator (measurableSet_singleton _)
  have hi (j : ι) : Integrable (fun z => I j (J z) * G j (T z)) P := by
    refine Integrable.of_bound (((hI j).comp hmJ).mul ((hG j).comp hmT)).aestronglyMeasurable
      (max M 0) (ae_of_all _ fun z => ?_)
    by_cases hc : J z = j <;> by_cases hv : T z < t <;>
      simp [I, G, hc, hv, Real.norm_eq_abs, (hb j _).trans (le_max_left M 0)]
  have he (z : Ω) : (if T z < t then F (J z) (T z) else L) =
      B (T z) + ∑ j, I j (J z) * G j (T z) := by
    rw [sum_eq_single (J z)]
    · by_cases hv : T z < t <;> simp [B, I, G, hv, not_le.mpr, le_of_not_gt]
    · intro k _ hk
      simp [I, Ne.symm hk]
    · simp
  have hB : (fun z => B (T z)) = (T ⁻¹' Set.Ici t).indicator (fun _ => L) := rfl
  have hno : P.real (T ⁻¹' Set.Ici t) = Real.exp (-(R * t)) := by
    change P.real {z | T z ∈ Set.Ici t} = _
    rw [hT.measureReal_eq (p := fun v => v ∈ Set.Ici t) measurableSet_Ici]
    change (expMeasure R).real (Set.Ici t) = _
    let instNA : NullSingletonClass (expMeasure R) := by
      unfold expMeasure gammaMeasure
      infer_instance
    rw [measureReal_congr Ioi_ae_eq_Ici.symm, expMeasure_real_Ioi_of_nonneg hR ht]
  simp_rw [he]
  rw [integral_add (hB ▸ (integrable_const L).indicator (hmT measurableSet_Ici))
    (integrable_finsetSum _ fun j _ => hi j), integral_finsetSum _ (fun j _ => hi j), hB,
    integral_indicator (hmT measurableSet_Ici), setIntegral_const, smul_eq_mul, hno]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  refine ((hind.symm.comp (hI j) (hG j)).integral_fun_mul_eq_mul_integral
    ((hI j).comp hmJ).aestronglyMeasurable ((hG j).comp hmT).aestronglyMeasurable).trans ?_
  change (∫ z, I j (J z) ∂P) * _ = _
  have hmass : (∫ z, I j (J z) ∂P) = q j / R := by
    change (∫ z, (J ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) z ∂P) = _
    exact (integral_indicator_one (μ := P) (hmJ (measurableSet_singleton j))).trans (hJ j)
  rw [hmass, hT.integral_comp (hG j).aestronglyMeasurable]
  change _ * (∫ v, (Set.Iio t).indicator (F j) v ∂expMeasure R) = _
  rw [integral_early_exp hR ht, ← intervalIntegral.integral_const_mul]
  congr 1
  funext v
  field_simp

private theorem firstSite_of_strict {selected i : Fin n} {w : Fin n → ℝ≥0∞} (hi : w i ≠ ⊤)
    (h : ∀ j, j ≠ i → w i < w j) : firstSite selected w = i := by
  have hex : ∃ j, w j < ⊤ ∧ ∀ k, w j ≤ w k :=
    ⟨i, lt_top_iff_ne_top.mpr hi, fun k => (eq_or_ne k i).elim (by rintro rfl; rfl)
      fun hk => (h k hk).le⟩
  rw [firstSite, dite_eq_left hex]
  exact not_ne_iff.mp fun hn => (h _ hn).not_ge (hex.choose_spec.2 i)

private theorem root_clock_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (selected : Fin n) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (V : Fin n → Ω → ℝ≥0∞) (hmV : ∀ i, Measurable (V i))
    (hV : ∀ i, HasLaw (V i) (clockLaw (r i)) P) (hind : iIndepFun V P)
    (t L : ℝ) (ht : 0 ≤ t) (F : Fin n → ℝ → ℝ) (hm : ∀ i, Measurable (F i))
    {M : ℝ} (hb : ∀ i v, |F i v| ≤ M) :
    (∫ z, let i := firstSite selected (fun j => V j z)
          if V i z < ENNReal.ofReal t then F i (V i z).toReal else L ∂P) =
      Real.exp (-((∑ i, r i) * t)) * L +
        ∑ i, ∫ v in (0 : ℝ)..t, r i * Real.exp (-((∑ j, r j) * v)) * F i v := by
  classical
  have hzero : ∀ᵐ z ∂P, ∀ i, r i = 0 → V i z = ⊤ := by
    rw [ae_all_iff]
    intro i
    by_cases h : r i = 0
    · exact (clock_top (h ▸ hV i)).mono fun z hz _ => hz
    · exact ae_of_all _ fun _ hi => (h hi).elim
  by_cases ha : ∃ i, 0 < r i
  · let A := univ.filter fun i => 0 < r i
    have hA : A.Nonempty := ha.elim fun i hi => ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨m, hmcard⟩ := Nat.exists_eq_succ_of_ne_zero hA.card_pos.ne'
    let e : Fin (m + 1) ≃ A := (Fintype.equivFinOfCardEq (by simpa using hmcard)).symm
    let g (j : Fin (m + 1)) : Fin n := (e j).val
    have hg : Function.Injective g := Subtype.val_injective.comp e.injective
    have hp (j) : 0 < r (g j) := (mem_filter.mp (e j).property).2
    have hgSum (H : Fin n → ℝ) (h₀ : ∀ i, r i = 0 → H i = 0) :
        (∑ j, H (g j)) = ∑ i, H i := by
      refine (e.sum_comp (fun i => H i.val)).trans ((sum_coe_sort A H).trans ?_)
      exact sum_subset (subset_univ A) fun i _ h => h₀ i (le_antisymm
        (le_of_not_gt fun hi => h (mem_filter.mpr ⟨mem_univ _, hi⟩)) (hr i))
    let X (j : Fin (m + 1)) (z : Ω) := (V (g j) z).toReal
    have hX j : HasLaw (X j) (expMeasure (r (g j))) P := (clock_finite (hp j) (hV _)).2
    have hXm j : Measurable (X j) := ENNReal.measurable_toReal.comp (hmV _)
    have hI : iIndepFun X P := (hind.precomp hg).comp (fun _ => ENNReal.toReal)
      (fun _ => ENNReal.measurable_toReal)
    let T z := univ.inf' univ_nonempty (fun j => X j z)
    obtain ⟨J, hJm, hwin, hT, hTJ, hJ, _⟩ :=
      competing_exponential_clocks (fun j => r (g j)) hp hXm hX hI
    change HasLaw T _ P at hT
    have hR := hgSum r (fun _ h => h)
    rw [hR] at hT hJ
    have hRp : 0 < ∑ i, r i := hR ▸ sum_pos (fun j _ => hp j) univ_nonempty
    have hTm : Measurable T := by
      apply measurable_of_Ioi
      intro v
      change MeasurableSet {z | v < univ.inf' univ_nonempty (fun j => X j z)}
      simp only [Finset.lt_inf'_iff, Finset.mem_univ, true_implies, Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => hXm j measurableSet_Ioi
    have hfin : ∀ᵐ z ∂P, ∀ j, V (g j) z ≠ ⊤ :=
      ae_all_iff.mpr fun j => (clock_finite (hp j) (hV _)).1
    have he := marked_exp_integral P hRp hT hTm hJm hTJ hJ t L ht
      (fun j => F (g j)) (fun j => hm _) (fun j => hb _)
    rw [← hgSum (fun i => ∫ v in (0 : ℝ)..t, r i * Real.exp (-((∑ j, r j) * v)) * F i v)
      (fun i hi => by simp [hi]), ← he]
    apply integral_congr_ae
    filter_upwards [hwin, hfin, hzero] with z hz hf hz₀
    change T z = X (J z) z ∧ _ at hz
    have hsite : firstSite selected (fun i => V i z) = g (J z) := by
      apply firstSite_of_strict (hf _)
      intro i hi
      by_cases hpos : 0 < r i
      · let j := e.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩
        have hij : g j = i := congrArg Subtype.val (e.apply_symm_apply _)
        rw [← hij]
        apply (ENNReal.toReal_lt_toReal (hf _) (hf _)).mp
        change X (J z) z < X j z
        rw [← hz.1]
        exact hz.2 j (fun h => hi (hij.symm.trans (congrArg g h)))
      · rw [hz₀ i (le_antisymm (le_of_not_gt hpos) (hr i))]
        exact lt_top_iff_ne_top.mpr (hf _)
    dsimp only
    simp only [hsite, hz.1, X, ENNReal.lt_ofReal_iff_toReal_lt (hf _)]
  · have h : ∀ i, r i = 0 := fun i => le_antisymm (not_lt.mp (fun hi => ha ⟨i, hi⟩)) (hr i)
    simp only [h, sum_const_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
      intervalIntegral.integral_zero, add_zero]
    calc
      _ = ∫ _ : Ω, L ∂P := integral_congr_ae (hzero.mono fun z hz => by simp [hz _ (h _)])
      _ = L := by simp

private theorem disjoint_blocks {I J K Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    (W : I → Z → ℝ≥0∞) (hm : ∀ i, Measurable (W i)) (hind : iIndepFun W P)
    (f : J → I) (g : K → I) (hd : ∀ j k, f j ≠ g k) :
    IndepFun (fun z j => W (f j) z) (fun z k => W (g k) z) P := by
  have hdis : Disjoint (Set.range f) (Set.range g) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨j, rfl⟩ ⟨k, he⟩
    exact hd j k he.symm
  have h := hind.indepFun_set _ _ hdis hm
  let F (v : Set.range f → ℝ≥0∞) (j : J) := v ⟨f j, Set.mem_range_self _⟩
  let G (v : Set.range g → ℝ≥0∞) (k : K) := v ⟨g k, Set.mem_range_self _⟩
  have hF : Measurable F := Measurable.of_eval fun j => measurable_pi_apply _
  have hG : Measurable G := Measurable.of_eval fun k => measurable_pi_apply _
  exact h.comp hF hG

private def joinClocks (v : Fin n → ℝ≥0∞) (w : Bool × (List Bool × Fin n) → ℝ≥0∞) :
    ClockArray n
  | ([], i) => v i
  | (b :: l, i) => w (b, l, i)

private theorem measurable_join :
    Measurable (fun p : (Fin n → ℝ≥0∞) × (Bool × (List Bool × Fin n) → ℝ≥0∞) =>
      joinClocks p.1 p.2) := by
  apply Measurable.of_eval
  rintro ⟨_ | ⟨b, l⟩, i⟩
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply (b, l, i)).comp measurable_snd

private theorem prob_bound {p : Haplotype n → ℝ}
    (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (x : Haplotype n) : |p x| ≤ 1 := by
  rw [abs_of_nonneg (hp.1 _), ← hp.2]
  exact single_le_sum (fun y _ => hp.1 y) (mem_univ x)

private theorem integral_marginal {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    {p : Z → Haplotype n → ℝ} (hp : ∀ y, Integrable (fun z => p z y) P)
    (U : Finset (Fin n)) (x : Haplotype n) :
    (∫ z, marginal U (p z) x ∂P) = marginal U (fun y => ∫ z, p z y ∂P) x := by
  simp only [marginal_eq, marginalAt]
  exact integral_finsetSum _ fun y _ => hp y

private theorem cut_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {selected : Fin n} {s : ℝ} {r : Fin n → ℝ}
    {ν : StdSimplex ℝ (Haplotype n)} {u : ℝ → Haplotype n → ℝ} (hu : IsSolution selected s r ν u)
    (hr : ∀ i, 0 ≤ r i) (hrs : r selected = 0) (d : ℕ) (W : (List Bool × Fin n) → Ω → ℝ≥0∞)
    (hmW : ∀ j, Measurable (W j)) (hW : ∀ j, HasLaw (W j) (clockLaw (r j.2)) P)
    (hind : iIndepFun W P) (t a : ℝ) (ht : 0 ≤ t) (x : Haplotype n) :
    (∫ z, cutLaw selected s ν.weights u d (fun j => W j z) t a x ∂P) =
      selectionFlow selected s a (u t) x := by
  classical
  induction d generalizing W t a x with
  | zero => simp [cutLaw, max_eq_left ht]
  | succ d ih =>
    let root (z : Ω) (i : Fin n) := W ([], i) z
    let kids (z : Ω) (j : Bool × (List Bool × Fin n)) := W (j.1 :: j.2.1, j.2.2) z
    let child (b : Bool) (j : List Bool × Fin n) := (b :: j.1, j.2)
    have hroot : Measurable root := Measurable.of_eval fun _ => hmW _
    have hkids : Measurable kids := Measurable.of_eval fun _ => hmW _
    have hsep : IndepFun root kids P :=
      disjoint_blocks P W hmW hind (fun i : Fin n => ([], i))
        (fun j : Bool × (List Bool × Fin n) => (j.1 :: j.2.1, j.2.2))
        (fun i j h => by cases h)
    have hlr : IndepFun (fun z j => W (child true j) z) (fun z j => W (child false j) z) P :=
      disjoint_blocks P W hmW hind (child true) (child false) fun j k h => by simp [child] at h
    let C (v : Fin n → ℝ≥0∞) (w : Bool × (List Bool × Fin n) → ℝ≥0∞) :=
      cutLaw selected s ν.weights u (d + 1) (joinClocks v w) t a x
    have hmC : Measurable (Function.uncurry C) :=
      measurable_cut hu.2.1 _ measurable_join measurable_const measurable_const x
    have hCb v w : |C v w| ≤ 1 := prob_bound (cut_probability hu _ _ _ _) x
    have hsplit := integral_comp_eq_integral_integral_of_indepFun hroot hkids hsep rfl hmC hCb
    have hw (z : Ω) : joinClocks (root z) (kids z) = (fun j => W j z) := by
      funext j
      rcases j with ⟨_ | ⟨b, l⟩, i⟩ <;> rfl
    have hstart : (∫ z, cutLaw selected s ν.weights u (d + 1) (fun j => W j z) t a x ∂P) =
        ∫ z, ∫ y, C (root z) (kids y) ∂P ∂P := by
      calc
        _ = ∫ z, C (root z) (kids z) ∂P := by simp only [C, hw]
        _ = _ := hsplit.trans <| integral_congr_ae <| ae_of_all _ fun z =>
          integral_map hkids.aemeasurable (hmC.comp (measurable_const.prodMk measurable_id)
            ).aestronglyMeasurable
    let U v := u (max (t - v) 0)
    let F i v := spliceLaw selected i (selectionFlow selected s (a + v) (U v)) (U v) x
    have hU : Measurable U := (hu.2.1.comp_continuous
      ((continuous_const.sub continuous_id).max continuous_const) (fun v => le_max_right _ _)
      ).measurable
    have hUp (v : ℝ) : (∀ y, 0 ≤ U v y) ∧ ∑ y, U v y = 1 :=
      ⟨(hu.2.2 _ (le_max_right _ _)).1, (hu.2.2 _ (le_max_right _ _)).2.1⟩
    have hF (i) : Measurable (F i) := by
      have hflow (y : Haplotype n) : Measurable (fun v => selectionFlow selected s (a + v)
          (U v) y) :=
        measurable_cut (p := ν.weights) (selected := selected) (s := s) hu.2.1 0
          (w := fun _ => (fun _ => 0)) measurable_const
          (measurable_const.sub measurable_id) (measurable_const.add measurable_id) y
      exact (measurable_marginal _ _ hflow x).mul
        (measurable_marginal _ _ (fun y => (measurable_pi_apply y).comp hU) x)
    have hFb (i v) : |F i v| ≤ 1 := by
      have h₁ := flow_probability selected s (a + v) _ (hUp v).1 (hUp v).2
      apply prob_bound (p := spliceLaw selected i (selectionFlow selected s (a + v) (U v)) (U v))
      refine ⟨fun y => ?_, by rw [sum_splice, h₁.2, (hUp v).2, mul_one]⟩
      simpa only [spliceLaw, marginal_eq] using
        mul_nonneg (marginalAt_nonneg h₁.1 _ y) (marginalAt_nonneg (hUp v).1 _ y)
    let L := selectionFlow selected s (a + t) ν.weights x
    have hcond (v : Fin n → ℝ≥0∞) :
        (∫ y, C v (kids y) ∂P) =
          if v (firstSite selected v) < ENNReal.ofReal t then
            F (firstSite selected v) (v (firstSite selected v)).toReal else L := by
      let i := firstSite selected v
      let b := (v i).toReal
      let f (c : Bool) (w : ClockArray n) :=
        cutLaw selected s ν.weights u d w (t - b) (if c then a + b else 0)
      let Z (c : Bool) (z : Ω) := f c (fun j => W (child c j) z)
      change (∫ y, (if v i < ENNReal.ofReal t then spliceLaw selected i (Z true y) (Z false y)
        else selectionFlow selected s (a + t) ν.weights) x ∂P) =
          if v i < ENNReal.ofReal t then F i b else L
      by_cases h : v i < ENNReal.ofReal t
      · have hb : 0 ≤ t - b := sub_nonneg.mpr <|
          ((ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt h)).mp h).le
        simp only [ite_eq_left h]
        have hm (c : Bool) (y : Haplotype n) : Measurable (fun w => f c w y) :=
          measurable_cut hu.2.1 _ measurable_id measurable_const measurable_const y
        have hz (c : Bool) : Measurable (fun z j => W (child c j) z) :=
          Measurable.of_eval (fun _ => hmW _)
        have hzi (c : Bool) (y : Haplotype n) : Integrable (fun z => Z c z y) P :=
          Integrable.of_bound ((hm c y).comp (hz c)).aestronglyMeasurable 1 <|
            ae_of_all _ (fun z => prob_bound (cut_probability hu _ _ _ _) y)
        have hmean (c : Bool) (y : Haplotype n) : (∫ z, Z c z y ∂P) =
            selectionFlow selected s (if c then a + b else 0) (u (t - b)) y :=
          ih (fun j => W (child c j)) (fun j => hmW (child c j)) (fun j => hW (child c j))
            (hind.precomp (g := child c) (by
            rintro ⟨l, i⟩ ⟨l', i'⟩ he
            simpa [child] using he)) _ _ hb y
        have hH := measurable_marginal (head selected i) (f true) (hm true) x
        have hT := measurable_marginal (tail selected i) (f false) (hm false) x
        change (∫ z, marginal (head selected i) (Z true z) x *
          marginal (tail selected i) (Z false z) x ∂P) = F i b
        refine ((hlr.comp hH hT).integral_fun_mul_eq_mul_integral
          (hH.comp (hz true)).aestronglyMeasurable (hT.comp (hz false)).aestronglyMeasurable
          ).trans ?_
        change (∫ z, marginal (head selected i) (Z true z) x ∂P) *
          (∫ z, marginal (tail selected i) (Z false z) x ∂P) = _
        rw [integral_marginal P (hzi true), integral_marginal P (hzi false)]
        simp only [F, U, max_eq_left hb, hmean, ite_true, Bool.false_eq_true,
          ite_false, selectionFlow_zero, spliceLaw]
      · simp only [ite_eq_right h, integral_const, probReal_univ, one_smul, L]
    rw [hstart]
    simp_rw [hcond]
    have hrootI : iIndepFun (fun i z => root z i) P :=
      hind.precomp (g := fun i => ([], i)) (fun _ _ h => congrArg Prod.snd h)
    rw [root_clock_integral P selected r hr (fun i z => root z i)
      (fun i => hmW _) (fun i => hW _) hrootI t L ht F hF hFb, solution_first_split hu hrs t a ht]
    congr 1
    refine sum_congr rfl fun i _ => intervalIntegral.integral_congr fun v hv => ?_
    have hb : 0 ≤ t - v := sub_nonneg.mpr ((Set.uIcc_of_le ht ▸ hv).2)
    simp only [F, U, max_eq_left hb]

private theorem solution_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {selected : Fin n} {s : ℝ} {r : Fin n → ℝ}
    {ν : StdSimplex ℝ (Haplotype n)} {u : ℝ → Haplotype n → ℝ} (hu : IsSolution selected s r ν u)
    (hr : ∀ i, 0 ≤ r i) (hrs : r selected = 0) (W : List Bool → Fin n → Ω → ℝ≥0∞)
    (hW : ∀ a i, HasLaw (W a i) (clockLaw (r i)) P)
    (hind : iIndepFun (fun j : List Bool × Fin n => W j.1 j.2) P)
    (t : ℝ) (ht : 0 ≤ t) (x : Haplotype n) :
    u t x = ∫ z, gamma selected s t ν.weights (fun a i => W a i z) x ∂P := by
  let V (j : List Bool × Fin n) := (hW j.1 j.2).aemeasurable.mk (W j.1 j.2)
  have hm (j) : Measurable (V j) := (hW _ _).aemeasurable.measurable_mk
  have he (j : List Bool × Fin n) : W j.1 j.2 =ᵐ[P] V j := (hW _ _).aemeasurable.ae_eq_mk
  have hV j : HasLaw (V j) (clockLaw (r j.2)) P := (hW _ _).congr (he j).symm
  let C d z := cutLaw selected s ν.weights u d (fun j => V j z) t 0 x
  have hM (d) : (∫ z, C d z ∂P) = u t x := by
    simpa only [selectionFlow_zero] using cut_mean P hu hr hrs d V hm hV (hind.congr he) t 0 ht x
  have hCm (d) : Measurable (C d) :=
    measurable_cut hu.2.1 d (Measurable.of_eval hm) measurable_const measurable_const x
  have hstab := ae_growGraph_stabilizes P selected r hr W hW hind
  apply tendsto_nhds_unique (l := atTop) (f := fun d => ∫ z, C d z ∂P)
  · simp only [hM]
    exact tendsto_const_nhds
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun d => (hCm d).aestronglyMeasurable) (integrable_const 1)
  · exact fun d => ae_of_all _ fun z => prob_bound (cut_probability hu d _ t 0) x
  · filter_upwards [hstab, ae_all_iff.mpr he] with z hst hz
    let w a i := W a i z
    obtain ⟨d, hd⟩ := hst t 0 []
    apply (deliveredGrow_tendsto s t ν.weights w ⟨d, hd⟩ x).congr'
    filter_upwards [eventually_ge_atTop d,
      eventually_gt_atTop (graphHeight (growGraph selected w d t 0 []))] with k hk hheight
    have hlt : graphHeight (growGraph selected w k t 0 []) < k := by rwa [hd _ hk]
    have hcut := congrFun (cut_eq_of_height selected s ν.weights u w k [] t 0 hlt) x
    have hWz : (fun j : List Bool × Fin n => V j z) = fun j => w j.1 j.2 :=
      funext fun j => (hz j).symm
    simpa only [C, hWz, List.nil_append] using hcut.symm

/-- The selection–recombination solution equals the mean conditional law delivered by the
ancestral initiation graph. There are finitely many ordered biallelic sites and a selected
site, the fit allele is zero, `s > 0`, and all crossover rates are nonnegative. The initial
law is a standard simplex element, with no restriction on its fit proportion. Independent
exponential clocks implement independent rate-`ρᵢ` splittings on each line; zero-rate clocks
are infinite. Almost-sure finite stabilization and integrability make the graph expectation
well-defined. The equivalent outward-order recursion includes the pure-selection base case
and keeps the head at time `t` while integrating the tail at time `τ`. All identities include
`t = 0`; solutions use a right derivative there. Sites are indexed from zero in Lean.

Source: F. Alberti, C. Herrmann and E. Baake, "Selection, recombination, and the ancestral
initiation graph", Theoretical Population Biology 142 (2021), 46–56,
https://doi.org/10.1016/j.tpb.2021.08.001; arXiv:2101.10080, Sections 2–3
(Theorem 2.2, Definition 3.3, Proposition 3.5 and Definition 3.6),
https://doi.org/10.48550/arXiv.2101.10080. -/
public theorem solution_eq_mean_deliveredLaw
    (n : ℕ) (selected : Fin n) (s : ℝ) (hs : 0 < s)
    (ρ : Fin n → ℝ) (hρ : ∀ i, i ≠ selected → 0 ≤ ρ i)
    (ν : StdSimplex ℝ (Haplotype n))
    (order : Fin n ≃ Fin n) (horder : OutwardOrder selected order)
    (ω : ℕ → ℝ → Haplotype n → ℝ)
    (hω : ∀ k, k < n → IsSolution selected s (activeRates selected order ρ k) ν (ω k))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Fin n → Ω → ℝ≥0∞)
    (hW : ∀ address i, HasLaw (W address i)
      (clockLaw (if i = selected then 0 else ρ i)) P)
    (hind : iIndepFun (fun p : List Bool × Fin n => W p.1 p.2) P) :
    (∀ t : ℝ, 0 ≤ t →
      (∀ᵐ η ∂P, ∃ depth : ℕ, ∀ d : ℕ, depth ≤ d →
        growGraph selected (fun a i => W a i η) d t 0 [] =
          growGraph selected (fun a i => W a i η) depth t 0 []) ∧
      (∀ x, Integrable (fun η => gamma selected s t ν.weights (fun a i => W a i η) x) P) ∧
      (∀ᵐ η ∂P,
        (∀ x, 0 ≤ gamma selected s t ν.weights (fun a i => W a i η) x) ∧
        (∑ x, gamma selected s t ν.weights (fun a i => W a i η) x) = 1) ∧
      (∀ x, ω (n - 1) t x =
        ∫ η, gamma selected s t ν.weights (fun a i => W a i η) x ∂P)) ∧
    (∀ t : ℝ, 0 ≤ t → ω 0 t = selectionFlow selected s t ν.weights) ∧
    (∀ k : Fin n, 0 < k.val → ∀ t : ℝ, 0 ≤ t → ∀ x : Haplotype n,
      ω k.val t x = Real.exp (-(ρ (order k) * t)) * ω (k.val - 1) t x +
        marginal (head selected (order k)) (ω (k.val - 1) t) x *
          ∫ τ in (0 : ℝ)..t, ρ (order k) * Real.exp (-(ρ (order k) * τ)) *
            marginal (tail selected (order k)) (ω (k.val - 1) τ) x)
    := by
  have _ := hs
  let r i := if i = selected then 0 else ρ i
  have hr (i : Fin n) : 0 ≤ r i := by
    by_cases hi : i = selected <;> simp [r, hi, hρ]
  have hrs : r selected = 0 := by simp [r]
  have hn : 0 < n := Nat.zero_lt_of_lt selected.isLt
  have he : activeRates selected order ρ (n - 1) = r := by
    funext i
    have hi := (order.symm i).isLt
    by_cases h : i = selected <;> simp [activeRates, r, h, show (order.symm i).val ≤ n - 1 by omega]
  have hu := hω (n - 1) (by omega)
  rw [he] at hu
  refine ⟨fun t ht => ?_, (fun t ht => solution_zero_eq_selectionFlow horder ρ (hω 0 hn) ht),
    fun k hk t ht x => solution_activeRates_succ horder ρ k hk (hω _ (by have := k.isLt; omega))
      (hω _ k.isLt) ht x⟩
  have hstab := ae_growGraph_stabilizes P selected r hr W hW hind
  obtain ⟨hint, hprob⟩ := gamma_integrable_probability P selected s t ν r hr W hW hind
  exact ⟨hstab.mono (fun z hz => hz t 0 []), hint, hprob,
    solution_mean P hu hr hrs W hW hind t ht⟩

end WantedExt.Biology.AncestralInitiationGraphWanted
