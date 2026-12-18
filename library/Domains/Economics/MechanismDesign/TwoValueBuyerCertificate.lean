/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyer
public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An exact optimality certificate for the buyer with value 1 or 3

The finite mechanism-design compiler `MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP`
compiles the two-type instance of `MathlibExt.Economics.TwoValueBuyer` into an explicit rational
linear program: one agent (`Fin 1`) with types `Fin 2` (index `0` has value `1`, index `1` has
value `3`), outcomes `Fin 2` (`0` keep, `1` sell), the buyer's outside option `0`, every outcome
allowed, prior weight `p θ` on the profile of type `θ`, and the objective `∑ θ, p θ * t θ`, the
weighted signed charge. Only the dominant-strategy and ex-post participation rows are selected
(`dsicReq`). Rows and columns are enumerated by `eR` and `eC`, and `checks p` applies the exact
rational checker `MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap` to the enumerated
program.

Under the equal prior the checker accepts the posted price `3` with a dual that puts `3 / 2` on the
high type's upper normalization row, `1` on the low type's participation row and `1 / 2` on the
high type's row against reporting low. The kernel evaluates the checker; no feasibility is
assumed. Through the compiler's real optimality theorem and a bridge between the compiled rules of
a two-entry menu and the screening model's `ProbabilityMenu`, `IndividuallyRational` and
`IncentiveCompatible`, acceptance bounds the revenue of every individually rational,
incentive-compatible menu with sale probabilities in `[0, 1]` by `3 / 2`. Charges are arbitrary
reals and may be negative. This is a second proof of
`MathlibExt.Economics.TwoValueBuyer.revenue_le`, obtained from the certificate rather than the
algebra.

The checker rejects full extraction with every dual vector and gap budget, although full
extraction is individually rational; rejects the feasible posted price `1` at zero gap with every
dual vector, and accepts it with `dualThree` exactly when the gap budget is at least `1 / 2`;
rejects the optimal primal with a corrupted dual, a negative dual, the wrong objective sign and a
malformed primal. Under the prior with high-type probability `1 / 4`, it rejects the posted price
`3` at zero gap with every dual, accepts the posted price `1` with its own certificate, and accepts
the posted price `3` with that certificate exactly when the gap budget is at least `1 / 4`.

## Main results

* `TwoValueBuyerCertificate.isFeasibleRule_menu_iff`: the compiled rule of a menu is feasible iff
  the menu is a probability menu, individually rational and incentive compatible.
* `TwoValueBuyerCertificate.certificate_accepted`: at equal probabilities, price `3` passes with
  `dualThree` at zero gap.
* `TwoValueBuyerCertificate.revenue_le_of_certificate`: at equal probabilities for values `1` and
  `3`, every individually rational, incentive-compatible probability menu earns at most `3/2`.
* `TwoValueBuyerCertificate.fullExtraction_rejected`: full extraction is rejected with every
  dual vector and gap budget.
* `TwoValueBuyerCertificate.quarter_revenueAt_le_of_certificate`: at high-type mass `1/4`, every
  individually rational, incentive-compatible menu with sale probabilities in `[0, 1]` earns at
  most `1`.

## References

* V. Conitzer and T. Sandholm, "Automated Mechanism Design: Complexity Results Stemming from the
  Single-Agent Setting", ICEC 2003, §7 Theorem 5 (the single-agent linear program with payments).
-/

@[expose] public section

namespace MathlibExt.Economics.TwoValueBuyerCertificate

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP MathlibExt.Analysis.Convex
open Matrix

/-! ### The compiled instance -/

/-- One buyer whose type is `0` (value `1`) or `1` (value `3`). -/
abbrev T1 : Fin 1 → Type := fun _ => Fin 2

/-- The low value `1` and the high value `3`, indexed by `0` and `1`. -/
def values : Fin 2 → ℚ := ![1, 3]

/-- The buyer has values `1` and `3`, each with probability `1/2`. -/
def prior : Fin 2 → ℚ := ![1 / 2, 1 / 2]

/-- The low value `1` has probability `3/4`, the high value `3` probability `1/4`. -/
def quarterPrior : Fin 2 → ℚ := ![3 / 4, 1 / 4]

/-- **The two-value buyer as a compiler instance.** Outcome `1` sells the item, worth `values θ`
to type `θ`; outcome `0` keeps it, worth `0`. The outside option is `0`, every outcome is
allowed, the profile of type `θ` has prior weight `p θ`, and the objective weights the charge at
that profile by `p θ`, with no outcome weight. -/
def buyerInstance (p : Fin 2 → ℚ) : Instance (Fin 1) T1 (Fin 2) ℚ where
  value _ θ o := if o = 1 then values θ else 0
  outside _ _ := 0
  allowed _ _ := true
  prior r := p (r 0)
  outcomeWeight _ _ := 0
  chargeWeight r _ := p (r 0)

/-- Dominant-strategy incentive compatibility and ex-post participation only. -/
def dsicReq : Requirements := ⟨true, true, false, false⟩

/-- Enumeration of the compiled rows. -/
def eR : Row T1 (Fin 2) ≃ Fin (FinEnum.card (Row T1 (Fin 2))) := FinEnum.equiv

/-- Enumeration of the compiled columns. -/
def eC : Col T1 (Fin 2) ≃ Fin (FinEnum.card (Col T1 (Fin 2))) := FinEnum.equiv

/-- The exact rational checker applied to the enumerated program of `buyerInstance p`. -/
def checks (p : Fin 2 → ℚ) (x : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ)
    (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ) (ε : ℚ) : Bool :=
  RationalLPCertificate.checksLPGap _ _ (finMatrix dsicReq (buyerInstance p) eR eC)
    (finRhs dsicReq (buyerInstance p) eR) (finObjective (buyerInstance p) eC) x y ε

/-! ### Rules of two-entry menus -/

/-- The sale and keep weights at report `θ` are `q θ` and `1 - q θ`. Over the reals these are
probabilities when `0 ≤ q θ ≤ 1`. -/
def ruleQ {K : Type*} [Ring K] (q : Fin 2 → K) : Profile T1 → Fin 2 → K :=
  fun r o => if o = 1 then q (r 0) else 1 - q (r 0)

/-- Charges of the rule that charges `t θ` to the report `θ`. -/
def ruleT {K : Type*} (t : Fin 2 → K) : Profile T1 → Fin 1 → K := fun r _ => t (r 0)

/-- Encode the sale weights `q` and charges `t`, splitting each charge into its positive and
negative parts. The weights need not be feasible to form this vector. -/
def primal (q t : Fin 2 → ℚ) : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ :=
  encode (ruleQ q) (ruleT t) ∘ eC.symm

/-- **Dual weights by row family.** `upper θ` and `lower θ` weight the upper and lower
normalization rows of the profile of type `θ`, `ir θ` its participation row, and `ic θ θ'` the
row of true type `θ` against reporting `θ'`. The forbidden-outcome rows and the unselected
Bayesian and interim rows get weight `0`. -/
def rowWeights (upper lower ir : Fin 2 → ℚ) (ic : Fin 2 → Fin 2 → ℚ) : Row T1 (Fin 2) → ℚ
  | .inl r => upper (r 0)
  | .inr (.inl r) => lower (r 0)
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl ⟨_, r, θ'⟩))) => ic (r 0) θ'
  | .inr (.inr (.inr (.inr (.inl (_, r))))) => ir (r 0)
  | .inr (.inr (.inr (.inr (.inr _)))) => 0

/-- The checker vector of `rowWeights upper lower ir ic`. -/
def dual (upper lower ir : Fin 2 → ℚ) (ic : Fin 2 → Fin 2 → ℚ) :
    Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  rowWeights upper lower ir ic ∘ eR.symm

/-! ### Bridge to the screening model -/

private theorem profile_eq_const (r : Profile T1) : r = fun _ => r 0 :=
  funext fun i => by fin_cases i; rfl

private theorem update_const (θ θ' : Fin 2) :
    Function.update (fun _ => θ : Profile T1) 0 θ' = fun _ => θ' :=
  funext fun i => by fin_cases i; simp

private theorem sum_profile {M : Type*} [AddCommMonoid M] (f : Profile T1 → M) :
    ∑ r, f r = f (fun _ => 0) + f (fun _ => 1) := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  rfl

private theorem cast_values (θ : Fin 2) : ((values θ : ℚ) : ℝ) = if θ = 0 then 1 else 3 := by
  fin_cases θ <;> simp [values]

/-- In the compiled real semantics, type `θ` reporting `θ'` to the rule of `q` and `t` gets
`value θ * q θ' - t θ'`. -/
theorem utility_rule (p : Fin 2 → ℚ) (q t : Fin 2 → ℝ) (θ θ' : Fin 2) :
    GameTheory.MechanismDesign.FiniteSynthesisLP.utility ((buyerInstance p).map (Rat.castHom ℝ))
        (ruleQ q) (ruleT t) 0 θ (fun _ => θ') = (values θ : ℝ) * q θ' - t θ' := by
  simp [GameTheory.MechanismDesign.FiniteSynthesisLP.utility, Fin.sum_univ_two, ruleQ, ruleT,
    buyerInstance]

/-- **The compiled rule of a menu is feasible exactly for a valid menu.** Under the dominant-
strategy and ex-post participation requirements, for every prior `p`, the rule selling with
probability `qL` or `qH` and charging `tL` or `tH` to the low or high report is a feasible rule of
the real instance iff the menu has probabilities in `[0, 1]`, is individually rational and is
incentive compatible in the screening model with values `1` and `3`. Charges are arbitrary real
numbers, negative ones included. -/
theorem isFeasibleRule_menu_iff (p : Fin 2 → ℚ) (m : Menu) :
    IsFeasibleRule dsicReq ((buyerInstance p).map (Rat.castHom ℝ)) (ruleQ ![m.qL, m.qH])
        (ruleT ![m.tL, m.tH]) ↔
      ProbabilityMenu m ∧ IndividuallyRational 1 3 m ∧ IncentiveCompatible 1 3 m := by
  have hu := utility_rule p ![m.qL, m.qH] ![m.tL, m.tH]
  simp only [cast_values] at hu
  constructor
  · intro h
    have hq : ∀ θ : Fin 2, 0 ≤ (![m.qL, m.qH] : Fin 2 → ℝ) θ ∧
        (![m.qL, m.qH] : Fin 2 → ℝ) θ ≤ 1 := by
      intro θ
      have h1 := h.nonneg (fun _ => θ) 1
      have h0 := h.nonneg (fun _ => θ) 0
      simp only [ruleQ, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide] at h1 h0
      exact ⟨h1, by linarith⟩
    have hir : ∀ θ : Fin 2, (0 : ℝ) ≤ (if θ = 0 then 1 else 3) * (![m.qL, m.qH] : Fin 2 → ℝ) θ -
        (![m.tL, m.tH] : Fin 2 → ℝ) θ := by
      intro θ
      have := h.exPostIR rfl 0 (fun _ => θ)
      beta_reduce at this
      rw [hu] at this
      simpa [buyerInstance] using this
    have hic : ∀ θ θ' : Fin 2,
        (if θ = 0 then (1 : ℝ) else 3) * (![m.qL, m.qH] : Fin 2 → ℝ) θ' -
            (![m.tL, m.tH] : Fin 2 → ℝ) θ' ≤
          (if θ = 0 then (1 : ℝ) else 3) * (![m.qL, m.qH] : Fin 2 → ℝ) θ -
            (![m.tL, m.tH] : Fin 2 → ℝ) θ := by
      intro θ θ'
      have := h.dsic rfl 0 (fun _ => θ) θ'
      rwa [update_const, hu, hu] at this
    obtain ⟨hq0, hq0'⟩ := hq 0
    obtain ⟨hq1, hq1'⟩ := hq 1
    have hir0 := hir 0
    have hir1 := hir 1
    have hic10 := hic 1 0
    have hic01 := hic 0 1
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one, ↓reduceIte, one_mul,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hq0 hq0' hq1 hq1' hir0 hir1 hic10 hic01
    refine ⟨⟨hq0, hq0', hq1, hq1'⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Screening.utility] <;> linarith
  · rintro ⟨⟨hq0, hq0', hq1, hq1'⟩, ⟨hir0, hir1⟩, ⟨hic0, hic1⟩⟩
    simp only [Screening.utility] at hir0 hir1 hic0 hic1
    refine ⟨fun r o => ?_, fun r => ?_, fun r o h => ?_, fun _ i r θ' => ?_, fun _ i r => ?_,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [profile_eq_const r]
      fin_cases o <;> generalize r 0 = θ <;> fin_cases θ <;> simp [ruleQ] <;> linarith
    · simp [ruleQ, Fin.sum_univ_two]
    · simp [buyerInstance] at h
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨θ, rfl⟩ : ∃ θ, r = fun _ => θ := ⟨r 0, profile_eq_const r⟩
      beta_reduce
      rw [update_const, hu, hu]
      fin_cases θ <;> fin_cases θ' <;> simp <;> linarith
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨θ, rfl⟩ : ∃ θ, r = fun _ => θ := ⟨r 0, profile_eq_const r⟩
      beta_reduce
      rw [hu]
      simp only [Instance.map_outside, buyerInstance, map_zero]
      fin_cases θ <;> simp <;> linarith

/-- **The compiled objective of a rule is the weighted charge** `p 0 * t 0 + p 1 * t 1`. -/
theorem objective_rule (p : Fin 2 → ℚ) (q t : Fin 2 → ℝ) :
    objective ((buyerInstance p).map (Rat.castHom ℝ)) (ruleQ q) (ruleT t) =
      (p 0 : ℝ) * t 0 + (p 1 : ℝ) * t 1 := by
  simp [objective, sum_profile, ruleT, buyerInstance]

/-- For equally likely values `1` and `3`, the menu objective is its expected charge. -/
theorem objective_menu (m : Menu) :
    objective ((buyerInstance prior).map (Rat.castHom ℝ)) (ruleQ ![m.qL, m.qH])
      (ruleT ![m.tL, m.tH]) = revenue m := by
  rw [objective_rule]
  simp [prior, revenue, revenueAt]

/-- The compiled objective of a menu's rule under `quarterPrior` is
`revenueAt (3 / 4) (1 / 4)`. -/
theorem quarter_objective_menu (m : Menu) :
    objective ((buyerInstance quarterPrior).map (Rat.castHom ℝ)) (ruleQ ![m.qL, m.qH])
      (ruleT ![m.tL, m.tH]) = revenueAt (3 / 4) (1 / 4) m := by
  rw [objective_rule]
  simp [quarterPrior, revenueAt]

/-- **Decoding a primal vector.** The real point of `primal q t` decodes to the rule of the real
casts of `q` and `t`. -/
theorem decode_primal (q t : Fin 2 → ℚ) :
    decodeQ (realPoint eC (primal q t)) = ruleQ (fun θ => (q θ : ℝ)) ∧
      decodeT (realPoint eC (primal q t)) = ruleT (fun θ => (t θ : ℝ)) := by
  constructor
  · funext r o
    simp only [decodeQ, realPoint, primal, Function.comp_apply, Equiv.symm_apply_apply, encode,
      ruleQ]
    split_ifs <;> push_cast <;> rfl
  · funext r i
    simp only [decodeT, realPoint, primal, Function.comp_apply, Equiv.symm_apply_apply, encode,
      ruleT]
    push_cast
    exact max_zero_sub_max_neg_zero_eq_self _

/-! ### The certificate -/

/-- The primal vector of the posted price `3`. -/
def primalThree : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ := primal ![0, 1] ![0, 3]

/-- The scaled dual: `3 / 2` on the high type's upper normalization row, `1` on the low type's
participation row, `1 / 2` on the high type's row against reporting low. -/
def dualThree : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  dual ![0, 3 / 2] 0 ![1, 0] ![![0, 0], ![1 / 2, 0]]

/-- With equally likely values `1` and `3`, price `3` passes the zero-gap check with `dualThree`. -/
theorem certificate_accepted : checks prior primalThree dualThree 0 = true := by
  decide +kernel


/-- The primal vector decodes to the rule of the posted price `3`. -/
theorem decode_primalThree :
    decodeQ (realPoint eC primalThree) = ruleQ ![postedThree.qL, postedThree.qH] ∧
      decodeT (realPoint eC primalThree) = ruleT ![postedThree.tL, postedThree.tH] := by
  obtain ⟨hQ, hT⟩ := decode_primal ![0, 1] ![0, 3]
  refine ⟨hQ.trans (congrArg ruleQ ?_), hT.trans (congrArg ruleT ?_)⟩ <;>
    funext θ <;> fin_cases θ <;> simp [postedThree]

/-- For equally likely values `1` and `3`, the accepted certificate proves that price `3` is
individually rational and incentive compatible and earns the dual value `3/2`. Every individually
rational, incentive-compatible menu with sale probabilities in `[0, 1]` and arbitrary real
charges earns at most `3/2`. -/
theorem revenue_le_of_certificate :
    IndividuallyRational 1 3 postedThree ∧ IncentiveCompatible 1 3 postedThree ∧
      ((finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ dualThree : ℚ) : ℝ) = 3 / 2 ∧
      ∀ m : Menu, ProbabilityMenu m → IndividuallyRational 1 3 m → IncentiveCompatible 1 3 m →
        revenue m ≤ 3 / 2 := by
  obtain ⟨⟨hfeas, hopt⟩, heq⟩ :=
    optimalRule_of_checks_zero dsicReq (buyerInstance prior) eR eC primalThree dualThree
      certificate_accepted
  obtain ⟨hQ, hT⟩ := decode_primalThree
  rw [hQ, hT] at hfeas hopt
  obtain ⟨-, hir, hic⟩ := (isFeasibleRule_menu_iff prior postedThree).1 hfeas
  have hval : ((finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ dualThree : ℚ) : ℝ) = 3 / 2 := by
    have : finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ dualThree = 3 / 2 := by decide +kernel
    rw [this]; norm_num
  refine ⟨hir, hic, hval, fun m hm hirm hicm => ?_⟩
  have := hopt _ _ ((isFeasibleRule_menu_iff prior m).2 ⟨hm, hirm, hicm⟩)
  rwa [objective_menu, objective_menu, postedThree_revenue] at this

/-! ### Rejections -/

/-- The primal vector of full extraction. -/
def primalFull : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ := primal ![1, 1] ![1, 3]

/-- The primal vector decodes to the rule of full extraction. -/
theorem decode_primalFull :
    decodeQ (realPoint eC primalFull) = ruleQ ![fullExtraction.qL, fullExtraction.qH] ∧
      decodeT (realPoint eC primalFull) = ruleT ![fullExtraction.tL, fullExtraction.tH] := by
  obtain ⟨hQ, hT⟩ := decode_primal ![1, 1] ![1, 3]
  refine ⟨hQ.trans (congrArg ruleQ ?_), hT.trans (congrArg ruleT ?_)⟩ <;>
    funext θ <;> fin_cases θ <;> simp [fullExtraction]

/-- For equally likely values `1` and `3`, full extraction is rejected for every dual and every
gap budget: high-to-low misreporting is profitable, whereas acceptance would imply feasibility. -/
theorem fullExtraction_rejected (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ) (ε : ℚ) :
    checks prior primalFull y ε = false := by
  by_contra h
  obtain ⟨hfeas, -⟩ :=
    primal_of_checks dsicReq (buyerInstance prior) eR eC primalFull y ε (Bool.not_eq_false _ ▸ h)
  obtain ⟨hQ, hT⟩ := decode_primalFull
  rw [hQ, hT] at hfeas
  exact fullExtraction_not_incentiveCompatible ((isFeasibleRule_menu_iff prior _).1 hfeas).2.2

/-- The rejected full-extraction primal still decodes to a normalized, nonnegative rule that is
ex-post individually rational in the compiled real semantics. -/
theorem decode_primalFull_individuallyRational :
    (∀ r o, 0 ≤ decodeQ (realPoint eC primalFull) r o) ∧
      (∀ r, ∑ o, decodeQ (realPoint eC primalFull) r o = 1) ∧
      IsExPostIR ((buyerInstance prior).map (Rat.castHom ℝ)) (decodeQ (realPoint eC primalFull))
        (decodeT (realPoint eC primalFull)) := by
  obtain ⟨hQ, hT⟩ := decode_primalFull
  rw [hQ, hT]
  refine ⟨fun r o => ?_, fun r => ?_, fun i r => ?_⟩
  · simp only [ruleQ]
    generalize r 0 = θ
    fin_cases o <;> fin_cases θ <;> simp [fullExtraction]
  · simp [ruleQ, Fin.sum_univ_two]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨θ, rfl⟩ : ∃ θ, r = fun _ => θ := ⟨r 0, profile_eq_const r⟩
    beta_reduce
    rw [utility_rule]
    fin_cases θ <;> simp [buyerInstance, values, fullExtraction]

/-- The primal vector of the posted price `1`. -/
def primalOne : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ := primal ![1, 1] ![1, 1]

/-- The primal vector decodes to the rule of the posted price `1`. -/
theorem decode_primalOne :
    decodeQ (realPoint eC primalOne) = ruleQ ![postedOne.qL, postedOne.qH] ∧
      decodeT (realPoint eC primalOne) = ruleT ![postedOne.tL, postedOne.tH] := by
  obtain ⟨hQ, hT⟩ := decode_primal ![1, 1] ![1, 1]
  refine ⟨hQ.trans (congrArg ruleQ ?_), hT.trans (congrArg ruleT ?_)⟩ <;>
    funext θ <;> fin_cases θ <;> simp [postedOne]

/-- The posted price `1` satisfies every compiled row: it is a feasible primal vector. -/
theorem primalOne_feasible :
    IsLPFeasible dsicReq (buyerInstance prior) (encode (ruleQ ![1, 1]) (ruleT ![1, 1])) := by
  decide +kernel

/-- For equally likely values `1` and `3`, feasible price `1` fails at zero gap with every dual:
its expected charge is `1`, strictly below the `3/2` attained by feasible price `3`. -/
theorem primalOne_rejected (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ) :
    checks prior primalOne y 0 = false := by
  by_contra h
  obtain ⟨⟨-, hopt⟩, -⟩ :=
    optimalRule_of_checks_zero dsicReq (buyerInstance prior) eR eC primalOne y
      (Bool.not_eq_false _ ▸ h)
  obtain ⟨hQ, hT⟩ := decode_primalOne
  rw [hQ, hT] at hopt
  have := hopt _ _ ((isFeasibleRule_menu_iff prior postedThree).2
    ⟨postedThree_probabilityMenu, postedThree_individuallyRational,
      postedThree_incentiveCompatible⟩)
  rw [objective_menu, objective_menu, postedThree_revenue] at this
  simp only [revenue, revenueAt, postedOne] at this
  norm_num at this

/-- For equally likely values `1` and `3`, price `1` has gap `1/2` against `dualThree`, and all
other checks pass. -/
private theorem primalOne_dualThree_parts :
    (∀ i, 0 ≤ primalOne i) ∧
      (∀ j, (finMatrix dsicReq (buyerInstance prior) eR eC *ᵥ primalOne) j ≤
        finRhs dsicReq (buyerInstance prior) eR j) ∧
      (∀ j, 0 ≤ dualThree j) ∧
      (∀ i, finObjective (buyerInstance prior) eC i ≤
        ((finMatrix dsicReq (buyerInstance prior) eR eC)ᵀ *ᵥ dualThree) i) ∧
      finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ dualThree -
        finObjective (buyerInstance prior) eC ⬝ᵥ primalOne = 1 / 2 := by
  decide +kernel

/-- For equally likely values `1` and `3`, the checker accepts price `1` with `dualThree`
exactly when the gap budget is at least `1/2`. -/
theorem primalOne_accepted_iff (ε : ℚ) :
    checks prior primalOne dualThree ε = true ↔ 1 / 2 ≤ ε := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := primalOne_dualThree_parts
  rw [checks, RationalLPCertificate.checksLPGap_eq_true_iff, h5]
  constructor
  · exact fun h => h.2.2.2.2.2
  · exact fun h => ⟨h1, h2, h3, h4, by norm_num, h⟩

/-- For equally likely values `1` and `3`, price `1` with `dualThree` passes at budget `1/2`. -/
theorem primalOne_accepted_half : checks prior primalOne dualThree (1 / 2) = true :=
  (primalOne_accepted_iff _).2 le_rfl

/-- A corrupted dual without the participation weight. -/
def dualNoParticipation : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  dual ![0, 3 / 2] 0 0 ![![0, 0], ![1 / 2, 0]]

/-- For equally likely values `1` and `3`, removing the low participation weight from `dualThree`
makes the zero-gap check reject the price-`3` primal. -/
theorem dualNoParticipation_rejected :
    checks prior primalThree dualNoParticipation 0 = false := by
  decide +kernel

/-- A dual with negative weights: `dualThree` plus `-1 / 2` on both normalization rows of the
low type's profile. The two rows have opposite coefficients, so the shift changes neither
`Aᵀ y` nor `b ⬝ y`. -/
def dualNegative : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  dual ![-1 / 2, 3 / 2] ![-1 / 2, 0] ![1, 0] ![![0, 0], ![1 / 2, 0]]

/-- For equally likely values `1` and `3`, `dualNegative` covers every objective column and
matches the price-`3` primal objective. Only the dual sign check fails. -/
theorem dualNegative_covers :
    (∀ i, finObjective (buyerInstance prior) eC i ≤
        ((finMatrix dsicReq (buyerInstance prior) eR eC)ᵀ *ᵥ dualNegative) i) ∧
      finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ dualNegative =
        finObjective (buyerInstance prior) eC ⬝ᵥ primalThree := by
  decide +kernel

/-- For equally likely values `1` and `3`, price `3` with `dualNegative` fails at zero gap. -/
theorem dualNegative_rejected : checks prior primalThree dualNegative 0 = false := by
  decide +kernel

/-- Negating both equal weights `1/2` negates the objective of the values-`1,3` instance. The
checker then rejects the price-`3` primal with `dualThree` at zero gap. -/
theorem wrongSign_rejected : checks (-prior) primalThree dualThree 0 = false := by
  decide +kernel

/-- A malformed primal with sale weight `-1` and keep weight `2` at the low report. -/
def primalMalformed : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ := primal ![-1, 1] ![0, 3]

/-- **Malformed primal.** The checker rejects a primal vector with a negative entry. -/
theorem primalMalformed_rejected :
    checks prior primalMalformed dualThree 0 = false := by
  decide +kernel

/-! ### The switched prior -/

/-- The dual for the posted price `1` under `quarterPrior`: `1 / 4` and `3 / 4` on the upper
normalization rows of the low and high profiles, `1` on the low type's participation row and
`1 / 4` on the high type's row against reporting low. -/
def dualQuarter : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  dual ![1 / 4, 3 / 4] 0 ![1, 0] ![![0, 0], ![1 / 4, 0]]

/-- With values `1` and `3` of probabilities `3/4` and `1/4`, price `3` with `dualThree` fails
the zero-gap check. -/
theorem quarter_certificate_rejected :
    checks quarterPrior primalThree dualThree 0 = false := by
  decide +kernel

/-- With values `1` and `3` of probabilities `3/4` and `1/4`, price `1` with `dualQuarter`
passes the zero-gap check. -/
theorem quarter_certificate_accepted :
    checks quarterPrior primalOne dualQuarter 0 = true := by
  decide +kernel

/-- With values `1` and `3` of probabilities `3/4` and `1/4`, every individually rational,
incentive-compatible menu with sale probabilities in `[0, 1]` and arbitrary real charges earns
at most `1`, the expected charge of price `1`. -/
theorem quarter_revenueAt_le_of_certificate (m : Menu) (hm : ProbabilityMenu m)
    (hir : IndividuallyRational 1 3 m) (hic : IncentiveCompatible 1 3 m) :
    revenueAt (3 / 4) (1 / 4) m ≤ 1 := by
  obtain ⟨⟨-, hopt⟩, -⟩ :=
    optimalRule_of_checks_zero dsicReq (buyerInstance quarterPrior) eR eC primalOne dualQuarter
      quarter_certificate_accepted
  obtain ⟨hQ, hT⟩ := decode_primalOne
  rw [hQ, hT] at hopt
  have := hopt _ _ ((isFeasibleRule_menu_iff quarterPrior m).2 ⟨hm, hir, hic⟩)
  rwa [quarter_objective_menu, quarter_objective_menu, revenueAt_quarter.1] at this

/-- With values `1` and `3` of probabilities `3/4` and `1/4`, price `3` is rejected at zero gap
for every dual, since price `1` earns more. -/
theorem quarter_primalThree_rejected (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ) :
    checks quarterPrior primalThree y 0 = false := by
  by_contra h
  obtain ⟨⟨-, hopt⟩, -⟩ :=
    optimalRule_of_checks_zero dsicReq (buyerInstance quarterPrior) eR eC primalThree y
      (Bool.not_eq_false _ ▸ h)
  obtain ⟨hQ, hT⟩ := decode_primalThree
  rw [hQ, hT] at hopt
  have := hopt _ _ ((isFeasibleRule_menu_iff quarterPrior postedOne).2
    ⟨by simp [ProbabilityMenu, postedOne], postedOne_individuallyRational_incentiveCompatible⟩)
  rw [quarter_objective_menu, quarter_objective_menu, revenueAt_quarter.1,
    revenueAt_quarter.2] at this
  norm_num at this

/-- The gap of the posted price `3` against `dualQuarter` is `1 / 4`, and every other check
passes. -/
private theorem quarter_primalThree_parts :
    (∀ i, 0 ≤ primalThree i) ∧
      (∀ j, (finMatrix dsicReq (buyerInstance quarterPrior) eR eC *ᵥ primalThree) j ≤
        finRhs dsicReq (buyerInstance quarterPrior) eR j) ∧
      (∀ j, 0 ≤ dualQuarter j) ∧
      (∀ i, finObjective (buyerInstance quarterPrior) eC i ≤
        ((finMatrix dsicReq (buyerInstance quarterPrior) eR eC)ᵀ *ᵥ dualQuarter) i) ∧
      finRhs dsicReq (buyerInstance quarterPrior) eR ⬝ᵥ dualQuarter -
        finObjective (buyerInstance quarterPrior) eC ⬝ᵥ primalThree = 1 / 4 := by
  decide +kernel

/-- With values `1` and `3` of probabilities `3/4` and `1/4`, price `3` with `dualQuarter`
is accepted exactly when the gap budget is at least `1/4`. -/
theorem quarter_primalThree_accepted_iff (ε : ℚ) :
    checks quarterPrior primalThree dualQuarter ε = true ↔ 1 / 4 ≤ ε := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := quarter_primalThree_parts
  rw [checks, RationalLPCertificate.checksLPGap_eq_true_iff, h5]
  constructor
  · exact fun h => h.2.2.2.2.2
  · exact fun h => ⟨h1, h2, h3, h4, by norm_num, h⟩

end MathlibExt.Economics.TwoValueBuyerCertificate
