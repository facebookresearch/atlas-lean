/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
import Mathlib.Data.FinEnum

/-!
# Tests for the finite mechanism-to-LP compiler

Kernel-checked cases (`decide +kernel`, no native evaluation) for one buyer with two types and
for two bidders, covering accepted and rejected exact rational certificates, row semantics,
charge splits, forbidden outcomes, zero-mass types and the transfer to real optimality.
-/

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExt.Analysis.Convex
open Matrix

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesisLP

/-! ### One buyer: values 1 (type 0) and 3 (type 1) for the sale outcome 1 -/

abbrev T1 : Fin 1 → Type := fun _ => Fin 2
abbrev R1 : Type := Row T1 (Fin 2)
abbrev C1 : Type := Col T1 (Fin 2)

/-- Value of the sale outcome `1` to the buyer; the no-sale outcome `0` is worth `0`. -/
def buyerValue (θ : Fin 2) (o : Fin 2) : ℚ := if o = 1 then (if θ = 0 then 1 else 3) else 0

/-- Equal prior; the designer maximizes expected revenue `∑ r, (1/2) * t r 0`. -/
def buyer : Instance (Fin 1) T1 (Fin 2) ℚ where
  value _ θ o := buyerValue θ o
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 2
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 1 / 2

def dsicReq : Requirements := ⟨true, true, false, false⟩
def bayesReq : Requirements := ⟨false, false, true, true⟩
def irOnlyReq : Requirements := ⟨false, true, false, false⟩

/-- The low and high type profiles. -/
def rL : Profile T1 := fun _ => 0
def rH : Profile T1 := fun _ => 1

/-- Posted price 3: only the high type buys. -/
def priceThreeQ : Profile T1 → Fin 2 → ℚ := fun r o =>
  if r 0 = 1 then (if o = 1 then 1 else 0) else (if o = 0 then 1 else 0)

def priceThreeT : Profile T1 → Fin 1 → ℚ := fun r _ => if r 0 = 1 then 3 else 0

/-- Posted price 1: both types buy. Feasible, revenue 1. -/
def priceOneQ : Profile T1 → Fin 2 → ℚ := fun _ o => if o = 1 then 1 else 0

def priceOneT : Profile T1 → Fin 1 → ℚ := fun _ _ => 1

def eR : R1 ≃ Fin (FinEnum.card R1) := FinEnum.equiv
def eC : C1 ≃ Fin (FinEnum.card C1) := FinEnum.equiv

/-- A rule as a checker vector over `Fin n`. -/
def xFin (Q : Profile T1 → Fin 2 → ℚ) (t : Profile T1 → Fin 1 → ℚ) :
    Fin (FinEnum.card C1) → ℚ :=
  encode Q t ∘ eC.symm

/-- A row-indexed dual vector as a checker vector over `Fin m`. -/
def yFin (f : R1 → ℚ) : Fin (FinEnum.card R1) → ℚ := f ∘ eR.symm

/-- Dual certificate for revenue `3/2` under DSIC and ex-post IR: weight `3/2` on the high
type's upper normalization, `1/2` on the high-to-low deviation, `1` on low-type IR. -/
def yDSIC : R1 → ℚ
  | .inl r => if r 0 = 1 then 3 / 2 else 0
  | .inr (.inr (.inr (.inl ⟨_, r, θ'⟩))) => if r 0 = 1 ∧ θ' = 0 then 1 / 2 else 0
  | .inr (.inr (.inr (.inr (.inl (_, r))))) => if r 0 = 0 then 1 else 0
  | _ => 0

/-- The same bound for the prior-weighted rows: Bayesian rows carry the prior `1/2`. -/
def yBayes : R1 → ℚ
  | .inl r => if r 0 = 1 then 3 / 2 else 0
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨_, θ, θ'⟩))))) => if θ = 1 ∧ θ' = 0 then 1 else 0
  | .inr (.inr (.inr (.inr (.inr (.inr ⟨_, θ⟩))))) => if θ = 0 then 2 else 0
  | _ => 0

/-- The DSIC certificate with one negative weight. -/
def yNegative : R1 → ℚ
  | .inr (.inl r) => if r 0 = 0 then -1 else 0
  | j => yDSIC j

/-! #### Row semantics on explicit vectors -/

/-- The low type's deviation row at the posted-price-3 rule: utility `1 - 3` after reporting
high, minus truthful utility `0`, at the low type's true value. -/
example : (matrix dsicReq buyer *ᵥ encode priceThreeQ priceThreeT)
    (.inr (.inr (.inr (.inl ⟨0, rL, 1⟩)))) = -2 := by decide +kernel

example : (matrix dsicReq buyer *ᵥ encode priceThreeQ priceThreeT)
    (.inr (.inr (.inr (.inl ⟨0, rL, 1⟩)))) =
      utility buyer priceThreeQ priceThreeT 0 (rL 0) (Function.update rL 0 1) -
        utility buyer priceThreeQ priceThreeT 0 (rL 0) rL := by
  rw [matrix_mulVec_apply, rowCoeff_dotProduct_dsic]
  simp [dsicReq]

/-- The truthful diagonal deviation row is the zero row. -/
example : rowCoeff dsicReq buyer (.inr (.inr (.inr (.inl ⟨0, rH, 1⟩)))) = 0 := by
  decide +kernel

example : IsLPFeasible dsicReq buyer (encode priceThreeQ priceThreeT) := by decide +kernel
example : IsLPFeasible dsicReq buyer (encode priceOneQ priceOneT) := by decide +kernel
example : IsLPFeasible bayesReq buyer (encode priceThreeQ priceThreeT) := by decide +kernel

example : objectiveCoeff buyer ⬝ᵥ encode priceThreeQ priceThreeT = 3 / 2 := by decide +kernel
example : objectiveCoeff buyer ⬝ᵥ encode priceOneQ priceOneT = 1 := by decide +kernel

/-! #### Charge splits -/

/-- Add `5` to both charge parts. -/
def shiftSplit (x : C1 → ℚ) : C1 → ℚ
  | .inl p => x (.inl p)
  | .inr (.inl p) => x (.inr (.inl p)) + 5
  | .inr (.inr p) => x (.inr (.inr p)) + 5

/-- Two different nonnegative splits of the same signed charge decode to the same rule, are
both feasible and have the same objective. -/
example :
    shiftSplit (encode priceThreeQ priceThreeT) ≠ encode priceThreeQ priceThreeT ∧
      decodeT (shiftSplit (encode priceThreeQ priceThreeT)) = priceThreeT ∧
      decodeQ (shiftSplit (encode priceThreeQ priceThreeT)) = priceThreeQ ∧
      IsLPFeasible dsicReq buyer (shiftSplit (encode priceThreeQ priceThreeT)) ∧
      objectiveCoeff buyer ⬝ᵥ shiftSplit (encode priceThreeQ priceThreeT) = 3 / 2 := by
  decide +kernel

/-- A negative (subsidy) charge is encoded by its negative part and decodes exactly. -/
example : decodeT (encode priceOneQ (fun _ _ => (-2 : ℚ))) = fun _ _ => -2 := by decide +kernel

/-! #### Exact rational certificates -/

theorem accepts_priceThree :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq buyer eR eC)
      (finRhs dsicReq buyer eR) (finObjective buyer eC) (xFin priceThreeQ priceThreeT)
      (yFin yDSIC) 0 = true := by
  decide +kernel

theorem accepts_priceThree_bayes :
    RationalLPCertificate.checksLPGap _ _ (finMatrix bayesReq buyer eR eC)
      (finRhs bayesReq buyer eR) (finObjective buyer eC) (xFin priceThreeQ priceThreeT)
      (yFin yBayes) 0 = true := by
  decide +kernel

/-- A feasible but suboptimal primal is rejected at zero gap and accepted at gap `1/2`. -/
example :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq buyer eR eC)
      (finRhs dsicReq buyer eR) (finObjective buyer eC) (xFin priceOneQ priceOneT)
      (yFin yDSIC) 0 = false := by
  decide +kernel

theorem accepts_priceOne_gap :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq buyer eR eC)
      (finRhs dsicReq buyer eR) (finObjective buyer eC) (xFin priceOneQ priceOneT)
      (yFin yDSIC) (1 / 2) = true := by
  decide +kernel

/-- Negative dual weights are rejected. -/
example :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq buyer eR eC)
      (finRhs dsicReq buyer eR) (finObjective buyer eC) (xFin priceThreeQ priceThreeT)
      (yFin yNegative) 0 = false := by
  decide +kernel

/-- The DSIC certificate is not a certificate for the prior-weighted rows. -/
example :
    RationalLPCertificate.checksLPGap _ _ (finMatrix bayesReq buyer eR eC)
      (finRhs bayesReq buyer eR) (finObjective buyer eC) (xFin priceThreeQ priceThreeT)
      (yFin yDSIC) 0 = false := by
  decide +kernel

/-- Wrong objective sign (minimizing revenue) rejects the same pair. -/
def buyerNegated : Instance (Fin 1) T1 (Fin 2) ℚ := { buyer with chargeWeight := fun _ _ => -1 / 2 }

example :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq buyerNegated eR eC)
      (finRhs dsicReq buyerNegated eR) (finObjective buyerNegated eC)
      (xFin priceThreeQ priceThreeT) (yFin yDSIC) 0 = false := by
  decide +kernel

/-- A malformed primal whose rows sum to `2` is rejected. -/
example :
    RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq buyer eR eC)
      (finRhs dsicReq buyer eR) (finObjective buyer eC) (xFin (fun _ _ => 1) priceThreeT)
      (yFin yDSIC) (100 : ℚ) = false := by
  decide +kernel

/-! #### Kernel-checked real optimality -/

theorem realPoint_priceThree_Q :
    decodeQ (realPoint eC (xFin priceThreeQ priceThreeT)) =
      fun r o => (priceThreeQ r o : ℝ) := by
  funext r o
  simp [decodeQ, realPoint, xFin, encode]

theorem realPoint_priceThree_T :
    decodeT (realPoint eC (xFin priceThreeQ priceThreeT)) =
      fun r i => (priceThreeT r i : ℝ) := by
  funext r i
  simp only [decodeT, realPoint, xFin, Function.comp_apply, Equiv.symm_apply_apply, encode]
  push_cast
  exact max_zero_sub_max_neg_zero_eq_self _

/-- **Posted price 3 is optimal.** Among all real DSIC and ex-post IR rules (arbitrary real
lotteries and signed real charges) for the buyer, posted price 3 maximizes expected revenue,
and its revenue is `3/2`. -/
theorem priceThree_isOptimal :
    IsOptimalRule dsicReq (buyer.map (Rat.castHom ℝ)) (fun r o => (priceThreeQ r o : ℝ))
        (fun r i => (priceThreeT r i : ℝ)) ∧
      objective (buyer.map (Rat.castHom ℝ)) (fun r o => (priceThreeQ r o : ℝ))
        (fun r i => (priceThreeT r i : ℝ)) = 3 / 2 := by
  obtain ⟨hopt, -⟩ := optimalRule_of_checks_zero _ _ _ _ _ _ accepts_priceThree
  obtain ⟨-, hobj⟩ := primal_of_checks _ _ _ _ _ _ 0 accepts_priceThree
  rw [realPoint_priceThree_Q, realPoint_priceThree_T] at hopt hobj
  refine ⟨hopt, ?_⟩
  rw [hobj]
  have : finObjective buyer eC ⬝ᵥ xFin priceThreeQ priceThreeT = 3 / 2 := by decide +kernel
  rw [this]
  norm_num

/-- The same optimum against all real rules satisfying the prior-weighted Bayesian and interim
rows. -/
theorem priceThree_isOptimal_bayes :
    IsOptimalRule bayesReq (buyer.map (Rat.castHom ℝ)) (fun r o => (priceThreeQ r o : ℝ))
        (fun r i => (priceThreeT r i : ℝ)) := by
  obtain ⟨hopt, -⟩ := optimalRule_of_checks_zero _ _ _ _ _ _ accepts_priceThree_bayes
  rwa [realPoint_priceThree_Q, realPoint_priceThree_T] at hopt

/-- Dual upper bound from an inexact pair: every real DSIC and ex-post IR rule has revenue at
most `3/2`, and posted price 1 is a real feasible rule. -/
example (Q : Profile T1 → Fin 2 → ℝ) (t : Profile T1 → Fin 1 → ℝ)
    (h : IsFeasibleRule dsicReq (buyer.map (Rat.castHom ℝ)) Q t) :
    objective (buyer.map (Rat.castHom ℝ)) Q t ≤ 3 / 2 := by
  have hb := objective_le_dual_of_checks _ _ _ _ _ _ _ accepts_priceOne_gap Q t h
  have : finRhs dsicReq buyer eR ⬝ᵥ yFin yDSIC = 3 / 2 := by decide +kernel
  rw [this] at hb
  push_cast at hb
  exact hb

example : IsFeasibleRule dsicReq (buyer.map (Rat.castHom ℝ))
    (decodeQ (realPoint eC (xFin priceOneQ priceOneT)))
    (decodeT (realPoint eC (xFin priceOneQ priceOneT))) :=
  (primal_of_checks _ _ _ _ _ _ _ accepts_priceOne_gap).1

/-! #### Deviations are evaluated at the true type -/

/-- Each type buys at its own value: ex-post IR, but not DSIC. -/
def ownValueQ : Profile T1 → Fin 2 → ℚ := priceOneQ
def ownValueT : Profile T1 → Fin 1 → ℚ := fun r _ => if r 0 = 1 then 3 else 1

example : IsLPFeasible irOnlyReq buyer (encode ownValueQ ownValueT) := by decide +kernel
example : ¬ IsLPFeasible dsicReq buyer (encode ownValueQ ownValueT) := by decide +kernel

/-- Evaluating the high type's deviation at the *reported* low value would see no gain. -/
example : utility buyer ownValueQ ownValueT 0 0 (Function.update rH 0 0) ≤
    utility buyer ownValueQ ownValueT 0 (rH 0) rH := by decide +kernel

/-- At the true high value the deviation gains `2`. -/
example : utility buyer ownValueQ ownValueT 0 (rH 0) (Function.update rH 0 0) =
    utility buyer ownValueQ ownValueT 0 (rH 0) rH + 2 := by decide +kernel

/-- Rejection by the compiled program transfers to the semantic statement. -/
example : ¬ IsDSIC buyer ownValueQ ownValueT := by
  intro hD
  have hR : IsFeasibleRule dsicReq buyer ownValueQ ownValueT :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ => hD,
      fun _ => by unfold IsExPostIR; decide +kernel,
      fun h => by simp [dsicReq] at h, fun h => by simp [dsicReq] at h⟩
  have : ¬ IsLPFeasible dsicReq buyer (encode ownValueQ ownValueT) := by decide +kernel
  exact this (isLPFeasible_encode hR).1

/-- An independent direct check of the same semantic fact. -/
example : ¬ IsDSIC buyer ownValueQ ownValueT := by
  unfold IsDSIC
  decide +kernel

/-! #### Forbidden outcomes -/

/-- The low report may not receive the sale outcome. -/
def buyerNoLowSale : Instance (Fin 1) T1 (Fin 2) ℚ :=
  { buyer with allowed := fun r o => !(r 0 = 0 && o = 1) }

example : ¬ IsLPFeasible dsicReq buyerNoLowSale (encode priceOneQ priceOneT) := by decide +kernel
example : IsLPFeasible dsicReq buyerNoLowSale (encode priceThreeQ priceThreeT) := by
  decide +kernel

/-! #### Zero-mass types in the prior-weighted rows -/

/-- All prior mass on the low type. -/
def buyerSkew : Instance (Fin 1) T1 (Fin 2) ℚ :=
  { buyer with prior := fun r => if r 0 = 0 then 1 else 0 }

/-- The zero-mass high type is charged `1` for nothing: it would gain by deviating and has
negative utility, but its Bayesian and interim rows are vacuous. -/
def chargeHighQ : Profile T1 → Fin 2 → ℚ := fun _ o => if o = 0 then 1 else 0
def chargeHighT : Profile T1 → Fin 1 → ℚ := fun r _ => if r 0 = 1 then 1 else 0

example : IsLPFeasible bayesReq buyerSkew (encode chargeHighQ chargeHighT) := by decide +kernel
example : ¬ IsLPFeasible dsicReq buyerSkew (encode chargeHighQ chargeHighT) := by decide +kernel

/-- The zero-mass report high gives a free sale: the positive-mass low type gains by reporting
it, so the Bayesian row of the low type is violated. -/
def freeHighQ : Profile T1 → Fin 2 → ℚ := fun r o =>
  if r 0 = 1 then (if o = 1 then 1 else 0) else (if o = 0 then 1 else 0)

example : ¬ IsLPFeasible bayesReq buyerSkew (encode freeHighQ (fun _ _ => 0)) := by
  decide +kernel

/-- The zero-mass report still needs a row of mass one. -/
def emptyHighQ : Profile T1 → Fin 2 → ℚ := fun r o =>
  if r 0 = 1 then 0 else (if o = 0 then 1 else 0)

example : ¬ IsLPFeasible bayesReq buyerSkew (encode emptyHighQ (fun _ _ => 0)) := by
  decide +kernel

/-! ### Two bidders, one item, values 1 (type 0) and 3 (type 1) -/

abbrev T2 : Fin 2 → Type := fun _ => Fin 2

/-- Outcomes: `0` no sale, `1` bidder 0 wins, `2` bidder 1 wins. -/
def bidderValue (i : Fin 2) (θ : Fin 2) (o : Fin 3) : ℚ :=
  if o.val = i.val + 1 then (if θ = 0 then 1 else 3) else 0

def auction : Instance (Fin 2) T2 (Fin 3) ℚ where
  value := bidderValue
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 4
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 1 / 4

def typeValue (θ : Fin 2) : ℚ := if θ = 0 then 1 else 3

/-- Bidder 0 wins ties. -/
def winner (r : Profile T2) : Fin 2 := if r 1 ≤ r 0 then 0 else 1

def winQ (r : Profile T2) (o : Fin 3) : ℚ := if o.val = (winner r).val + 1 then 1 else 0

/-- Second price: the winner pays the other bidder's value. -/
def secondPriceT (r : Profile T2) (i : Fin 2) : ℚ :=
  if i = winner r then typeValue (r (1 - i)) else 0

/-- First price: the winner pays its own value. -/
def firstPriceT (r : Profile T2) (i : Fin 2) : ℚ := if i = winner r then typeValue (r i) else 0

example : IsLPFeasible dsicReq auction (encode winQ secondPriceT) := by decide +kernel
example : ¬ IsLPFeasible dsicReq auction (encode winQ firstPriceT) := by decide +kernel
example : IsLPFeasible irOnlyReq auction (encode winQ firstPriceT) := by decide +kernel
example : objectiveCoeff auction ⬝ᵥ encode winQ secondPriceT = 3 / 2 := by decide +kernel

/-- Independent direct checks of the same semantic facts. -/
example : IsDSIC auction winQ secondPriceT := by unfold IsDSIC; decide +kernel
example : ¬ IsDSIC auction winQ firstPriceT := by unfold IsDSIC; decide +kernel

/-- Bidder 1 of type 3 facing a bidder 0 of type 3 loses the tie; misreporting does not help. -/
example : (matrix dsicReq auction *ᵥ encode winQ secondPriceT)
    (.inr (.inr (.inr (.inl ⟨1, fun _ => 1, 0⟩)))) = 0 := by decide +kernel

/-! ### Nonnegative zero marginals use the actual instance and row APIs -/

/-- A normalized nonnegative prior with zero mass on bidder 0's low type. -/
def auctionNull : Instance (Fin 2) T2 (Fin 3) ℚ :=
  { auction with prior := fun r => if r 0 = 1 then 1 / 2 else 0 }

example : ∀ r ∈ fiber (Θ := T2) 0 0, auctionNull.prior r = 0 :=
  prior_eq_zero_of_zero_marginal auctionNull 0 0 (by decide +kernel) (by decide +kernel)

example (Q : Profile T2 → Fin 3 → ℚ) (t : Profile T2 → Fin 2 → ℚ) :
    (∑ r ∈ fiber (Θ := T2) 0 0,
      auctionNull.prior r * utility auctionNull Q t 0 0 (Function.update r 0 1)) = 0 ∧
    (∑ r ∈ fiber (Θ := T2) 0 0, auctionNull.prior r * utility auctionNull Q t 0 0 r) = 0 ∧
    (∑ r ∈ fiber (Θ := T2) 0 0, auctionNull.prior r * auctionNull.outside 0 0) = 0 :=
  bic_row_of_zero_marginal auctionNull Q t 0 0 1 (by decide +kernel) (by decide +kernel)

example : rowCoeff bayesReq auctionNull
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, 0, 1⟩)))))) = 0 :=
  rowCoeff_bic_of_zero_marginal bayesReq auctionNull 0 0 1
    (by decide +kernel) (by decide +kernel)

/-! ### Signed cancellation is not a zero-weight fiber -/

/-- Two signed weights cancel in bidder 0's low-type fiber. This is not a probability prior. -/
def auctionSigned : Instance (Fin 2) T2 (Fin 3) ℚ :=
  { auction with prior := fun r => if r 0 = 0 then (if r 1 = 0 then 1 else -1) else 0 }

/-- No sale at any report, so every outcome row is a valid point mass. -/
def cancelQ : Profile T2 → Fin 3 → ℚ := fun _ o => if o = 0 then 1 else 0

/-- Bidder 0 gets a subsidy only at report `(0, 1)`; reporting high removes it. -/
def cancelT : Profile T2 → Fin 2 → ℚ := fun r i =>
  if i = 0 ∧ r 0 = 0 ∧ r 1 = 1 then -1 else 0

def bicOnlyReq : Requirements := ⟨false, false, true, false⟩

/-- Zero signed marginal does not erase the true-type BIC row: its value is `1 > 0`, so the
semantic BIC predicate and the compiled program both reject this otherwise normalized rule. -/
example :
    (∑ r ∈ fiber (Θ := T2) 0 0, auctionSigned.prior r) = 0 ∧
      ¬ IsBIC auctionSigned cancelQ cancelT ∧
      (matrix bicOnlyReq auctionSigned *ᵥ encode cancelQ cancelT)
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, 0, 1⟩)))))) = 1 ∧
      ¬ IsLPFeasible bicOnlyReq auctionSigned (encode cancelQ cancelT) := by
  unfold IsBIC
  decide +kernel

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesisLP
