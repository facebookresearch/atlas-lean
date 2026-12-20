/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueCertificate
public import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
public import MathlibExt.GameTheory.MechanismDesign.AllocationLottery
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The three-type two-item revenue certificate in the finite direct LP

For the constructed example of `ThreeTypeRevenue`, the feasible outcomes are whole item-to-owner
assignments. The certificate uses high-to-low deviations, low-type participation, four capacity
bounds and two nonnegativity bounds. To certify the Bayesian program, divide each incentive or
participation multiplier by its true-type mass, since the Bayesian row includes that mass.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

open Convexity Finset FiniteRevenueProgram

/-- The sole bidder has report type `BuyerType`. -/
abbrev TypeSpace : Unit → Type := fun _ ↦ BuyerType

/-- A full allocation of the two labeled items, with at most one owner per item. -/
abbrev Allocation := Item → Option Unit

/-- Make a one-buyer profile from its sole report. -/
def profile (t : BuyerType) : (i : Unit) → TypeSpace i := fun _ ↦ t

private theorem profile_eta (b : (i : Unit) → TypeSpace i) : profile (b ()) = b := by
  funext i
  cases i
  rfl

private theorem sum_profiles {M : Type*} [AddCommMonoid M]
    (f : ((i : Unit) → TypeSpace i) → M) :
    ∑ b, f b = f (profile .left) + f (profile .right) + f (profile .high) := by
  classical
  have h : (univ : Finset ((i : Unit) → TypeSpace i)) =
      {profile .left, profile .right, profile .high} := by
    ext b
    rw [← profile_eta b]
    cases b () <;> simp
  rw [h, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · decide
  · decide

@[simp] private theorem update_profile (b : (i : Unit) → TypeSpace i) (t : BuyerType) :
    Function.update b () t = profile t := by
  funext i
  cases i
  simp [profile]

/-- A profile receives the mass of its sole report: `1/4` at each low type and `1/2` at the
high type. -/
def typePrior (b : (i : Unit) → TypeSpace i) : ℝ := mass (b ())

/-- Every report profile has nonnegative mass. -/
theorem typePrior_nonneg (b : (i : Unit) → TypeSpace i) : 0 ≤ typePrior b := mass_nonneg _

/-- The masses of all report profiles sum to one. -/
theorem typePrior_sum : ∑ b, typePrior b = 1 := by
  rw [sum_profiles]
  norm_num [typePrior, profile, mass]

/-- The additive value of the bidder's actual bundle in a joint outcome. -/
def allocationValue (_ : Unit) (t : BuyerType) (a : Allocation) : ℝ :=
  value t .first * (if a .first = some () then 1 else 0) +
    value t .second * (if a .second = some () then 1 else 0)

/-- Joint allocations in which the bidder receives the specified item. -/
def itemEvent (j : Item) : Finset Allocation :=
  univ.filter fun a ↦ a j = some ()

private def itemRow (b : (i : Unit) → TypeSpace i) (j : Item) :
    Point TypeSpace Allocation →ₗ[ℝ] ℝ := ∑ a ∈ itemEvent j, probability b a

private theorem marginal_eq_event (q : AllocationLottery Item Unit) (j : Item) :
    q.marginal () j = ∑ a ∈ itemEvent j, q.weights a := by
  rw [AllocationLottery.marginal_eq_sum]
  change q.weights.sum (fun a w ↦ if a j = some () then w else 0) = _
  rw [Finsupp.sum_fintype _ _ (by simp), itemEvent, Finset.sum_filter]

/-- Project a joint-lottery mechanism to the example's per-item marginals and signed payment. -/
def marginalRule (m : Mechanism TypeSpace Allocation) (t : BuyerType) : ExpectedOutcome :=
  ⟨AllocationLottery.marginal (m (profile t)).1 (), (m (profile t)).2 ()⟩

/-- Projection preserves quasilinear utility at every true type and report, not just on truth. -/
theorem utility_marginalRule (m : Mechanism TypeSpace Allocation) (t r : BuyerType) :
    utility t (marginalRule m r) = FiniteRevenueProgram.utility allocationValue () t
      (m (profile r)) := by
  simp only [utility, marginalRule, FiniteRevenueProgram.utility, Taxation.quasilinearUtility,
    expectedValue, allocationValue, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    marginal_eq_event, itemEvent, Finset.sum_filter, mul_ite, ite_mul, mul_one, zero_mul, mul_zero]

/-- Projection preserves expected revenue under the three-point law. -/
theorem revenue_marginalRule (m : Mechanism TypeSpace Allocation) :
    revenue (marginalRule m) = expectedRevenue typePrior m := by
  rw [revenue, average_eq, expectedRevenue, sum_profiles]
  simp [typePrior, profile, marginalRule, mass]
  ring

/-- Assign an item to the sole bidder exactly when the entry delivers it at the given coin
outcome. -/
def menuAllocation (k : Menu) (e : Entry) (coin : Bool) : Allocation :=
  fun j ↦ if gets k e coin j then some () else none

/-- For each report, draw uniformly from the two allocations of its chosen entry and use that
entry's expected payment. -/
def menuMechanism (k : Menu) : Mechanism TypeSpace Allocation := fun b ↦
  let e := chosen (b ())
  (convexCombPair (1 / 2 : ℝ) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (.single (menuAllocation k e false)) (.single (menuAllocation k e true)),
    fun _ ↦ (menuOutcome k e).payment)

/-- For either menu and any report, the joint mechanism's projected marginals and expected
payment equal the expected outcome given by `menuRule`. -/
theorem marginalRule_menuMechanism (k : Menu) (t : BuyerType) :
    marginalRule (menuMechanism k) t = menuRule k t := by
  change ExpectedOutcome.mk _ _ = ExpectedOutcome.mk _ _
  congr 1
  funext j
  simp only [menuMechanism, profile, AllocationLottery.marginal_convexCombPair,
    AllocationLottery.marginal_single, menuAllocation, menuOutcome, coinMean, indicator]
  by_cases hf : gets k (chosen t) false j = true <;>
    by_cases ht : gets k (chosen t) true j = true <;> norm_num [hf, ht]

/-- The primal point induced by either menu is feasible in the ex-post program. -/
theorem menuPoint_exPostFeasible (k : Menu) :
    ExPostFeasible allocationValue (ofMechanism (menuMechanism k)) := by
  rw [exPostFeasible_ofMechanism_iff]
  constructor
  · intro i b r
    cases i
    rw [update_profile, ← profile_eta b]
    simpa only [profile, ← utility_marginalRule, marginalRule_menuMechanism] using
      menu_truthful k (b ()) r
  · intro i b
    cases i
    rw [← profile_eta b]
    simpa only [profile, ← utility_marginalRule, marginalRule_menuMechanism] using
      menu_ir k (b ())

/-- Under `typePrior`, the primal point induced by either menu earns the same revenue as its
expected-outcome rule. -/
theorem revenueRow_menuPoint (k : Menu) :
    revenueRow typePrior (ofMechanism (menuMechanism k)) = revenue (menuRule k) := by
  rw [revenueRow_ofMechanism, ← revenue_marginalRule]
  congr 1
  exact funext (marginalRule_menuMechanism k)

private theorem itemRow_apply (b : (i : Unit) → TypeSpace i) (j : Item)
    (x : Point TypeSpace Allocation) : itemRow b j x = ∑ a ∈ itemEvent j, probability b a x := by
  simp [itemRow, LinearMap.sum_apply]

private theorem utilityRow_eq_items (t : BuyerType) (b : (i : Unit) → TypeSpace i)
    (x : Point TypeSpace Allocation) :
    utilityRow allocationValue () t b x =
      value t .first * itemRow b .first x + value t .second * itemRow b .second x -
        payment b () x := by
  simp only [utilityRow_apply, allocationValue, add_mul, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.mul_sum, itemRow_apply, itemEvent, Finset.sum_filter]

private theorem event_nonneg_lhs (b : (i : Unit) → TypeSpace i) (j : Item) :
    (SimplexUpperRow.nonneg b (itemEvent j)).lhs = -itemRow b j := rfl

private theorem event_capacity_lhs (b : (i : Unit) → TypeSpace i) (j : Item) :
    (SimplexUpperRow.capacity b (itemEvent j)).lhs = itemRow b j := rfl

/-- The ten ex-post rows, in order: high-to-left and high-to-right IC, left and right IR;
capacity for the first item at left, the second at right, and both at high (first, then second);
nonnegativity for the second item at left and the first at right. -/
def certificateRows : Fin 10 → ExPostUpperRow TypeSpace Allocation := ![
  .ic () (profile .high) .left, .ic () (profile .high) .right,
  .ir () (profile .left), .ir () (profile .right),
  .simplex (.capacity (profile .left) (itemEvent .first)),
  .simplex (.capacity (profile .right) (itemEvent .second)),
  .simplex (.capacity (profile .high) (itemEvent .first)),
  .simplex (.capacity (profile .high) (itemEvent .second)),
  .simplex (.nonneg (profile .left) (itemEvent .second)),
  .simplex (.nonneg (profile .right) (itemEvent .first))]

/-- The multipliers in `certificateRows` order are
`(1/4, 1/4, 1/2, 1/2, 1/4, 1/4, 3/2, 3/2, 3/4, 3/4)`. -/
def certificateWeights : Fin 10 → ℝ :=
  ![1 / 4, 1 / 4, 1 / 2, 1 / 2, 1 / 4, 1 / 4, 3 / 2, 3 / 2, 3 / 4, 3 / 4]

/-- The weighted ex-post rows sum to the revenue objective: allocation coefficients cancel,
and the left, right and high payment coefficients are `1/4`, `1/4` and `1/2`, respectively.
The normalization multipliers are zero. -/
def revenueCertificate : UpperCertificate (ExPostUpperRow.lhs allocationValue)
    (revenueRow typePrior) where
  size := 10
  row := certificateRows
  weight := certificateWeights
  weight_nonneg j := by fin_cases j <;> norm_num [certificateWeights]
  massWeight := fun _ ↦ 0
  stationarity := by
    apply LinearMap.ext
    intro x
    simp only [zero_smul, Finset.sum_const_zero, add_zero, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ, certificateWeights, certificateRows,
      ExPostUpperRow.lhs, event_nonneg_lhs, event_capacity_lhs, dsicRow, exPostIRRow,
      LinearMap.sub_apply, LinearMap.neg_apply, update_profile, utilityRow_eq_items, profile, value]
    simp only [revenueRow, sum_profiles, Fintype.sum_unique, typePrior, profile, mass,
      show (default : Unit) = () from rfl, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The ex-post certificate bound, the sum of the weighted right-hand sides, is `7/2`. -/
theorem revenueCertificate_bound : revenueCertificate.bound ExPostUpperRow.rhs = 7 / 2 := by
  unfold UpperCertificate.bound
  change (∑ j : Fin 10, certificateWeights j * ExPostUpperRow.rhs
    (certificateRows j)) + (∑ _ : (i : Unit) → TypeSpace i, (0 : ℝ)) = 7 / 2
  norm_num [certificateWeights, certificateRows, ExPostUpperRow.rhs, SimplexUpperRow.rhs,
    Fin.sum_univ_succ]

private theorem typeSlice (t : BuyerType) :
    (univ.filter fun b : (i : Unit) → TypeSpace i ↦ b () = t) = {profile t} := by
  ext b
  constructor
  · intro hb
    rw [← profile_eta b, (Finset.mem_filter.mp hb).2, mem_singleton]
  · intro hb
    rw [Finset.mem_singleton.mp hb]
    simp [profile]

/-- A singleton type slice: the Bayesian deviation row is the ex-post row times the true mass. -/
theorem bicRow_eq_mass_smul_dsicRow (t r : BuyerType) :
    bicRow allocationValue typePrior () t r =
      mass t • dsicRow allocationValue () (profile t) r := by
  rw [bicRow_eq_sum_dsicRow, typeSlice, sum_singleton]
  rfl

/-- The Bayesian IR row on a singleton slice is likewise scaled by the true type's mass. -/
theorem interimIRRow_eq_mass_smul_exPostIRRow (t : BuyerType) :
    interimIRRow allocationValue typePrior () t =
      mass t • exPostIRRow allocationValue () (profile t) := by
  rw [interimIRRow_eq_sum_exPostIRRow, typeSlice, sum_singleton]
  rfl

/-- Keep each event row. Replace profilewise IC and IR rows with their Bayesian counterparts
for the bidder's true type at that profile, keeping the same deviation report for IC. -/
def bayesVersion : ExPostUpperRow TypeSpace Allocation → BayesUpperRow TypeSpace Allocation
  | .simplex r => .simplex r
  | .ic i b r => .ic i (b i) r
  | .ir i b => .ir i (b i)

/-- The scale is `1` for an event row and the bidder's true-type mass for an IC or IR row. -/
def bayesRowScale : ExPostUpperRow TypeSpace Allocation → ℝ
  | .simplex _ => 1
  | .ic i b _ | .ir i b => mass (b i)

private theorem bayesRowScale_pos (r : ExPostUpperRow TypeSpace Allocation) :
    0 < bayesRowScale r := by
  have hm (t : BuyerType) : 0 < mass t := by cases t <;> norm_num [mass]
  cases r with
  | simplex r => exact zero_lt_one
  | ic i b r => exact hm (b i)
  | ir i b => exact hm (b i)

private theorem bayesVersion_lhs (r : ExPostUpperRow TypeSpace Allocation) :
    BayesUpperRow.lhs allocationValue typePrior (bayesVersion r) =
      bayesRowScale r • ExPostUpperRow.lhs allocationValue r := by
  cases r with
  | simplex r => simp [bayesVersion, bayesRowScale, BayesUpperRow.lhs, ExPostUpperRow.lhs]
  | ic i b r =>
    cases i
    simpa only [bayesVersion, bayesRowScale, BayesUpperRow.lhs, ExPostUpperRow.lhs,
      profile_eta] using bicRow_eq_mass_smul_dsicRow (b ()) r
  | ir i b =>
    cases i
    simpa only [bayesVersion, bayesRowScale, BayesUpperRow.lhs, ExPostUpperRow.lhs,
      profile_eta] using interimIRRow_eq_mass_smul_exPostIRRow (b ())

/-- The ten Bayesian rows use the ex-post multipliers divided by their positive row scales,
with zero normalization multipliers. Their weighted sum equals the revenue objective. -/
def bayesRevenueCertificate : UpperCertificate (BayesUpperRow.lhs allocationValue typePrior)
    (revenueRow typePrior) where
  size := 10
  row := fun j ↦ bayesVersion (certificateRows j)
  weight := fun j ↦ certificateWeights j / bayesRowScale (certificateRows j)
  weight_nonneg j := by
    exact div_nonneg (revenueCertificate.weight_nonneg j) (bayesRowScale_pos _).le
  massWeight := fun _ ↦ 0
  stationarity := revenueCertificate.stationarity.trans <| congrArg (· + _) <| by
    apply Finset.sum_congr rfl
    intro j _
    rw [bayesVersion_lhs, smul_smul, div_mul_cancel₀ _ (bayesRowScale_pos _).ne']
    rfl

/-- The Bayesian certificate bound is `7/2`. -/
theorem bayesRevenueCertificate_bound :
    bayesRevenueCertificate.bound BayesUpperRow.rhs = 7 / 2 := by
  rw [← revenueCertificate_bound, UpperCertificate.bound, UpperCertificate.bound]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro j _
  change (certificateWeights j / bayesRowScale (certificateRows j)) *
    BayesUpperRow.rhs (bayesVersion (certificateRows j)) =
      certificateWeights j * ExPostUpperRow.rhs (certificateRows j)
  generalize certificateRows j = r
  cases r with
  | simplex r => simp [bayesRowScale, bayesVersion, BayesUpperRow.rhs, ExPostUpperRow.rhs]
  | ic i b r => simp [bayesVersion, BayesUpperRow.rhs, ExPostUpperRow.rhs]
  | ir i b => simp [bayesVersion, BayesUpperRow.rhs, ExPostUpperRow.rhs]

/-- The ex-post optimal expected revenue for the three-type law is `7/2`. -/
theorem exPostOPT_eq : exPostOPT allocationValue typePrior = 7 / 2 := by
  have hR : revenueRow typePrior (ofMechanism (menuMechanism .deterministic)) = 7 / 2 :=
    (revenueRow_menuPoint .deterministic).trans deterministic_revenue
  have h := exPost_isGreatest_of_certificate revenueCertificate
    (menuPoint_exPostFeasible .deterministic) (hR.trans revenueCertificate_bound.symm)
  exact h.csSup_eq.trans hR

/-- The Bayesian optimal expected revenue for the three-type law is `7/2`. -/
theorem bayesOPT_eq :
    bayesOPT allocationValue typePrior typePrior_nonneg typePrior_sum = 7 / 2 := by
  have hR : revenueRow typePrior (ofMechanism (menuMechanism .deterministic)) = 7 / 2 :=
    (revenueRow_menuPoint .deterministic).trans deterministic_revenue
  have hx := bayesFeasible_of_exPostFeasible allocationValue typePrior
    typePrior_nonneg typePrior_sum (menuPoint_exPostFeasible .deterministic)
  have h := bayes_isGreatest_of_certificate typePrior_nonneg typePrior_sum bayesRevenueCertificate
    hx (hR.trans bayesRevenueCertificate_bound.symm)
  exact h.csSup_eq.trans hR

/-- The half-item lottery menu earns strictly less than the ex-post optimal expected revenue. -/
theorem lotteryPoint_lt_opt :
    revenueRow typePrior (ofMechanism (menuMechanism .lottery)) <
      exPostOPT allocationValue typePrior := by
  rw [revenueRow_menuPoint, lottery_revenue, exPostOPT_eq]
  norm_num

end MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue
