/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

open MeasureTheory Convexity
open scoped BigOperators ENNReal NNReal

namespace WantedExt.Economics.SellingExperimentsToPrivatelyInformedBuyer

noncomputable section

abbrev Belief (I : ℕ) := StdSimplex ℝ (Fin I)

instance (I : ℕ) : MeasurableSpace (Belief I) := borel (Belief I)

structure Experiment (I : ℕ) where
  K : ℕ
  signal : Fin I → StdSimplex ℝ (Fin K)

def fullyInformative (I : ℕ) : Experiment I :=
  ⟨I, StdSimplex.single⟩

def baseline {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ) (θ : Belief I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ i, θ.weights i * u i j)

def value {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ)
    (E : Experiment I) (θ : Belief I) : ℝ :=
  (∑ k, Finset.univ.sup' Finset.univ_nonempty
    (fun j => ∑ i, θ.weights i * (E.signal i).weights k * u i j)) - baseline u θ

theorem value_nonneg {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ)
    (E : Experiment I) (θ : Belief I) : 0 ≤ value u E θ := by
  apply sub_nonneg.mpr
  apply Finset.sup'_le
  intro j _
  calc
    (∑ i, θ.weights i * u i j) = ∑ k, ∑ i, θ.weights i * (E.signal i).weights k * u i j := by
      rw [Finset.sum_comm]
      congr 1
      funext i
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have h : ∑ k, (E.signal i).weights k = 1 := by
        simp
      rw [h, one_mul]
    _ ≤ ∑ k, Finset.univ.sup' Finset.univ_nonempty
        (fun j => ∑ i, θ.weights i * (E.signal i).weights k * u i j) :=
      Finset.sum_le_sum (fun k _ =>
        Finset.le_sup' (fun j => ∑ i, θ.weights i * (E.signal i).weights k * u i j)
          (Finset.mem_univ j))

structure MechanismData (I J : ℕ) where
  experiment : Belief I → Experiment I
  price : Belief I → ℝ≥0
  action : (θ : Belief I) → Fin (experiment θ).K → Fin J

def isMechanism {I J : ℕ} (u : Fin I → Fin J → ℝ) (m : MechanismData I J) : Prop :=
  Measurable m.price ∧ ∀ θ k,
    0 < ∑ i, θ.weights i * ((m.experiment θ).signal i).weights k →
    ∀ j, (∑ i, θ.weights i * ((m.experiment θ).signal i).weights k * u i j) ≤
      ∑ i, θ.weights i * ((m.experiment θ).signal i).weights k * u i (m.action θ k)

def incentiveCompatible {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ)
    (m : MechanismData I J) : Prop :=
  ∀ θ θ', value u (m.experiment θ') θ - (m.price θ' : ℝ) ≤
    value u (m.experiment θ) θ - (m.price θ : ℝ)

def individuallyRational {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ)
    (m : MechanismData I J) : Prop :=
  ∀ θ, 0 ≤ value u (m.experiment θ) θ - (m.price θ : ℝ)

def responsive {I J : ℕ} (m : MechanismData I J) : Prop :=
  ∀ θ, ∃ h : (m.experiment θ).K = J,
    ∀ j : Fin J, m.action θ (Fin.cast h.symm j) = j

def revenue {I : ℕ} (F : ProbabilityMeasure (Belief I)) (t : Belief I → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ θ, (t θ : ℝ≥0∞) ∂(F : Measure (Belief I))

def stateSignal {I : ℕ} (E : Experiment I) (θ : Belief I) :
    StdSimplex ℝ (Fin I × Fin E.K) where
  weights := Finsupp.equivFunOnFinite.symm (fun p => θ.weights p.1 * (E.signal p.1).weights p.2)
  nonneg p := by
    simpa using mul_nonneg (θ.weights_nonneg p.1) ((E.signal p.1).weights_nonneg p.2)
  total := by
    rw [Finsupp.sum_fintype]
    · change (∑ p : Fin I × Fin E.K, θ.weights p.1 * (E.signal p.1).weights p.2) = 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have h (i : Fin I) : ∑ k, (E.signal i).weights k = 1 := by simp
      simp_rw [h, mul_one]
      simp
    · simp

def outcome {I J : ℕ} (m : MechanismData I J) (θ : Belief I) :
    StdSimplex ℝ (Fin I × Fin J × ℝ≥0) :=
  (stateSignal (m.experiment θ) θ).map (fun p => (p.1, m.action θ p.2, m.price θ))

structure Menu (I : ℕ) where
  experiments : Set (Experiment I)
  price : experiments → ℝ≥0

def paidPrice {I : ℕ} (M : Menu I) (c : Belief I → Option M.experiments)
    (θ : Belief I) : ℝ≥0 :=
  match c θ with
  | none => 0
  | some E => M.price E

def netValue {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ) (M : Menu I)
    (θ : Belief I) (e : Option M.experiments) : ℝ :=
  match e with
  | none => 0
  | some E => value u E.val θ - (M.price E : ℝ)

def isChoiceRule {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ) (M : Menu I)
    (c : Belief I → Option M.experiments) : Prop :=
  Measurable (paidPrice M c) ∧ ∀ θ e, netValue u M θ e ≤ netValue u M θ (c θ)

def menuRevenue {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ)
    (F : ProbabilityMeasure (Belief I)) (M : Menu I) : ℝ≥0∞ :=
  ⨆ (c : Belief I → Option M.experiments) (_ : isChoiceRule u M c),
    revenue F (paidPrice M c)

def optimalMenu {I J : ℕ} [NeZero J] (u : Fin I → Fin J → ℝ)
    (F : ProbabilityMeasure (Belief I)) (M : Menu I) : Prop :=
  ∀ M', menuRevenue u F M' ≤ menuRevenue u F M

structure SellingExperimentsData (I J : ℕ) where
  fullyInformative : Experiment I
  baseline : Belief I → ℝ
  value : Experiment I → Belief I → ℝ
  mechanisms : Set (MechanismData I J)
  incentiveCompatible : MechanismData I J → Prop
  individuallyRational : MechanismData I J → Prop
  responsive : MechanismData I J → Prop
  mechanismRevenue : MechanismData I J → ℝ≥0∞
  outcome : MechanismData I J → Belief I → StdSimplex ℝ (Fin I × Fin J × ℝ≥0)
  choiceRules : (M : Menu I) → Set (Belief I → Option M.experiments)
  menuRevenue : Menu I → ℝ≥0∞
  optimalMenu : Menu I → Prop

/-- **Selling experiments to a privately informed buyer.** For nonempty finite state and action
sets `Fin I` and `Fin J`, utilities `u`, and a Borel probability measure `F` on the belief simplex,
the model consists of the following defining data: the identity experiment; baseline payoff
`max_j ∑_i θ_i u_ij`; experiment value `∑_k max_j ∑_i θ_i π_ik u_ij - baseline θ`;
mechanisms with nonnegative measurable prices and actions maximizing the conditional payoff
on every positive-probability signal; incentive compatibility and individual rationality given
by the respective net-value inequalities; responsiveness given by action-indexed signals and
the identity action rule; expected-price revenue; the joint state/action/price distribution;
measurable-price maximizing menu choice, including zero-valued no purchase; menu revenue as
the supremum over choice rules; and optimality by comparison with every menu.

Signals use the same state-dependent probability row for every buyer belief, encoding conditional
independence of the signal from the buyer's information given the state. Outcomes are finitely
supported real probability distributions. Revenues use the extended nonnegative Lebesgue integral;
the supremum over an empty set of choice rules is zero. No existence of a maximizing choice rule
or optimal menu is asserted. Nonnegativity of the value is a consequence of its formula, rather
than a defining condition of this model.

Source: generalising D. Bergemann, A. Bonatti and A. Smolin, "The design and price of
information", *American Economic Review* 108(1) (2018), 1–48, §§I, II.A (6), II.B (8)–(10)
and outcomes, https://doi.org/10.1257/aer.20161079, whose model assumes nonnegative payoffs
$u_{ij} \ge 0$, at least as many actions as states ($I \le J$) and $u_{ii} > u_{ij}$ for all
$j \ne i$ (§I, (1)). -/
def_wanted sellingExperimentsToPrivatelyInformedBuyer
    (I J : ℕ) [NeZero I] [NeZero J] (u : Fin I → Fin J → ℝ)
    (F : ProbabilityMeasure (Belief I)) :
    { d : SellingExperimentsData I J //
      d.fullyInformative = fullyInformative I ∧
      d.baseline = baseline u ∧
      d.value = value u ∧
      d.mechanisms = {m | isMechanism u m} ∧
      d.incentiveCompatible = incentiveCompatible u ∧
      d.individuallyRational = individuallyRational u ∧
      d.responsive = responsive ∧
      d.mechanismRevenue = (fun m => revenue F m.price) ∧
      d.outcome = outcome ∧
      d.choiceRules = (fun M => {c | isChoiceRule u M c}) ∧
      d.menuRevenue = menuRevenue u F ∧
      d.optimalMenu = optimalMenu u F }

end

end WantedExt.Economics.SellingExperimentsToPrivatelyInformedBuyer
