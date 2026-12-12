/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
meta import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
public import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler
meta import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler
public import Mathlib.Tactic.Linarith

/-!
# Course exercises: the lesson instances themselves (weeks 1, 3, 4, 5 and 6)

Each statement below is about the exact instance and numbers of a lesson exercise, in the general
compiler's exact-rational semantics: the checker rows of Exercise 1.1, the lottery row of 1.4, the
null-report row of 1.5, the two-buyer giveaway, the zero-mass report of 3.5, the two transfer
splits of 4.1, a coordinate vector outside the image of the encoding (4.2), the eight rows of
the running example (5.1), both compiler bugs of 5.3, the active-row count of 5.4 and the
infeasible instance of week 6.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact

open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler (auction dsicReq R2 C2)

/-- No incentive or participation family: normalization, nonnegativity and support only. -/
def noReq : Requirements := ⟨false, false, false, false⟩
/-- DSIC and ex-post IR. -/
def dsicIR : Requirements := ⟨true, true, false, false⟩

def rL : Profile T1 := fun _ => 0
def rH : Profile T1 := fun _ => 1

/-- A one-buyer table from the two rows (`keep`, `sell`) and charges. -/
def rows (qL qH : ℚ × ℚ) (tL tH : ℚ) : Col T1 (Fin 2) → ℚ :=
  encode (fun r o => if r 0 = 0 then (if o = 0 then qL.1 else qL.2)
    else (if o = 0 then qH.1 else qH.2)) (fun r _ => if r 0 = 0 then tL else tH)

/-- Only the sale outcome is allowed at the low report. -/
def sellOnlyAtL : Instance (Fin 1) T1 (Fin 2) ℚ :=
  { revenueI with allowed := fun r o => if r 0 = 0 then decide (o = 1) else true }

/-! ### Exercise 1.1: the checker rows (row at `L`; the `H` row is the valid `δ_keep`) -/

/-- **Exercise 1.1.** (a) `(keep 1, sell 1)` is rejected; (b) `(keep 3/2, sell −1/2)` sums to one
and is rejected; (c) `(1/2, 1/2)` is accepted when every outcome is allowed and rejected when
only `sell` is allowed; (d) `δ_keep` likewise. -/
theorem ex1_1 :
    ¬ IsLPFeasible noReq revenueI (rows (1, 1) (1, 0) 0 0) ∧
      ¬ IsLPFeasible noReq revenueI (rows (3 / 2, -1 / 2) (1, 0) 0 0) ∧
      IsLPFeasible noReq revenueI (rows (1 / 2, 1 / 2) (1, 0) 0 0) ∧
      ¬ IsLPFeasible noReq sellOnlyAtL (rows (1 / 2, 1 / 2) (1, 0) 0 0) ∧
      IsLPFeasible noReq revenueI (rows (1, 0) (1, 0) 0 0) ∧
      ¬ IsLPFeasible noReq sellOnlyAtL (rows (1, 0) (1, 0) 0 0) := by
  decide +kernel

/-! ### Exercise 1.4: the lottery row -/

def lotteryQ (r : Profile T1) (o : Fin 2) : ℚ :=
  if r 0 = 0 then 1 / 2 else (if o = 1 then 1 else 0)
def lotteryT (r : Profile T1) (_ : Fin 1) : ℚ := if r 0 = 0 then 1 / 2 else 2

/-- **Exercise 1.4.** Utilities `0` and `1`, expected revenue `5/4`, expected welfare `7/4`. -/
theorem ex1_4 :
    utility revenueI lotteryQ lotteryT 0 0 rL = 0 ∧
      utility revenueI lotteryQ lotteryT 0 1 rH = 1 ∧
      objective revenueI lotteryQ lotteryT = 5 / 4 ∧
      objective welfareI lotteryQ lotteryT = 7 / 4 := by
  decide +kernel

/-! ### Exercise 1.5: a zero-prior report still needs a valid row -/

/-- All mass on the high type. -/
def pointH : Instance (Fin 1) T1 (Fin 2) ℚ :=
  { revenueI with prior := fun r => if r 0 = 1 then 1 else 0 }

/-- **Exercise 1.5.** The only positive-mass row (`H ↦ δ_sell`, charge `3`) sums to one, yet the
table with `L ↦ (sell 2, keep 0)` is rejected: validity is checked at the zero-prior report. -/
theorem ex1_5 :
    pointH.prior rL = 0 ∧
      decodeQ (rows (0, 2) (0, 1) 0 3) rH 0 + decodeQ (rows (0, 2) (0, 1) 0 3) rH 1 = 1 ∧
      ¬ IsLPFeasible noReq pointH (rows (0, 2) (0, 1) 0 3) := by
  decide +kernel

/-! ### Week 1 independent problem: two buyers, the higher value wins, no charges -/

abbrev T2' : Fin 2 → Type := fun _ => Fin 2

def bidValue (i : Fin 2) (θ : Fin 2) (o : Fin 3) : ℚ :=
  if o.val = i.val + 1 then (if θ = 0 then 1 else 3) else 0

/-- Expected welfare of the two-buyer sale (outcome weights `1/4 * value`). -/
def twoWelfare : Instance (Fin 2) T2' (Fin 3) ℚ where
  value := bidValue
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 4
  outcomeWeight r o := 1 / 4 * (bidValue 0 (r 0) o + bidValue 1 (r 1) o)
  chargeWeight _ _ := 0
def twoRevenue : Instance (Fin 2) T2' (Fin 3) ℚ :=
  { twoWelfare with outcomeWeight := fun _ _ => 0, chargeWeight := fun _ _ => 1 / 4 }

def giveQ (r : Profile T2') (o : Fin 3) : ℚ :=
  if r 1 ≤ r 0 then (if o = 1 then 1 else 0) else (if o = 2 then 1 else 0)

/-- **Week 1 independent problem.** Revenue `0`, expected welfare `5/2`. -/
theorem ex1_indep :
    objective twoRevenue giveQ (fun _ _ => 0) = 0 ∧
      objective twoWelfare giveQ (fun _ _ => 0) = 5 / 2 := by
  decide +kernel

/-! ### Exercise 3.5: the zero-mass type `M` is still a profitable report -/

abbrev T3 : Fin 1 → Type := fun _ => Fin 3

def threeValue (θ : Fin 3) (o : Fin 2) : ℚ := if o = 1 then ![1, 3, 2] θ else 0

def threeI : Instance (Fin 1) T3 (Fin 2) ℚ where
  value _ θ o := threeValue θ o
  outside _ _ := 0
  allowed _ _ := true
  prior r := ![1 / 2, 1 / 2, 0] (r 0)
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 0

def threeQ (r : Profile T3) (o : Fin 2) : ℚ :=
  if o = 1 then ![0, 1, 1] (r 0) else 1 - ![0, 1, 1] (r 0)
def threeT (r : Profile T3) (_ : Fin 1) : ℚ := ![0, 3, 0] (r 0)

/-- **Exercise 3.5.** Every row of the zero-mass type `M` holds with both sides `0`; the row
`H → M` is violated (`3/2 > 0`), so the table is not BIC. -/
theorem ex3_5 :
    (∀ θ' : Fin 3,
      ∑ r ∈ fiber (0 : Fin 1) (2 : Fin 3), threeI.prior r * utility threeI threeQ threeT 0 2
          (Function.update r 0 θ') = 0 ∧
        ∑ r ∈ fiber (0 : Fin 1) (2 : Fin 3),
          threeI.prior r * utility threeI threeQ threeT 0 2 r = 0) ∧
      ∑ r ∈ fiber (0 : Fin 1) (1 : Fin 3), threeI.prior r * utility threeI threeQ threeT 0 1
          (Function.update r 0 2) = 3 / 2 ∧
      ∑ r ∈ fiber (0 : Fin 1) (1 : Fin 3), threeI.prior r * utility threeI threeQ threeT 0 1 r = 0 ∧
      ¬ IsBIC threeI threeQ threeT := by
  unfold IsBIC
  decide +kernel

/-! ### Exercise 4.1: two splits of the same charge -/

/-- Posted price `2` with the canonical split `(2, 0)` of the high charge. -/
def split20 : Col T1 (Fin 2) → ℚ := rows (1, 0) (0, 1) 0 2
/-- The same rule with the high charge split as `(3, 1)`. -/
def split31 : Col T1 (Fin 2) → ℚ := fun c =>
  match c with
  | .inr (.inl (r, _)) => if r 0 = 1 then 3 else 0
  | .inr (.inr (r, _)) => if r 0 = 1 then 1 else 0
  | c => split20 c

/-- **Exercise 4.1.** Both vectors decode to the same rule and charges, are feasible for DSIC and
ex-post IR, and have the same objective. -/
theorem ex4_1 :
    split20 ≠ split31 ∧ decodeQ split20 = decodeQ split31 ∧ decodeT split20 = decodeT split31 ∧
      IsLPFeasible dsicIR revenueI split20 ∧ IsLPFeasible dsicIR revenueI split31 ∧
      objectiveCoeff revenueI ⬝ᵥ split20 = objectiveCoeff revenueI ⬝ᵥ split31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · funext r o; revert r o; decide +kernel
  · funext r i; revert r i; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### Exercise 4.2: a coordinate vector outside the image of the encoding -/

/-- In every encoding the positive and negative parts of a charge are not both positive. -/
theorem encode_parts_mul_eq_zero {ι : Type} {Θ : ι → Type} {O : Type}
    (Q : Profile Θ → O → ℚ) (t : Profile Θ → ι → ℚ) (r : Profile Θ) (i : ι) :
    encode Q t (.inr (.inl (r, i))) * encode Q t (.inr (.inr (r, i))) = 0 := by
  simp only [encode]
  rcases le_total 0 (t r i) with h | h
  · rw [max_eq_right (by linarith : -t r i ≤ 0), mul_zero]
  · rw [max_eq_right h, zero_mul]

/-- **Exercise 4.2.** `split31` (high charge split `(3, 1)`) is the encoding of no rule, while
re-encoding its decoded rule returns the canonical split with the same charge. -/
theorem ex4_2 :
    (∀ (Q : Profile T1 → Fin 2 → ℚ) (t : Profile T1 → Fin 1 → ℚ), encode Q t ≠ split31) ∧
      decodeT (encode (decodeQ split31) (decodeT split31)) = decodeT split31 := by
  refine ⟨fun Q t h => ?_, decodeT_encode _ _⟩
  have h0 := encode_parts_mul_eq_zero Q t rH 0
  rw [h] at h0
  revert h0
  decide +kernel

/-! ### Exercise 5.1: the eight active rows of the running example -/

/-- Lesson row `k` (`k = 0, …, 7` for rows 1–8 of Exercise 5.1): coefficient on `z(θ, o)`. -/
def zCoef (k : Fin 8) (θ o : Fin 2) : ℚ :=
  ![![![1, 1], ![0, 0]], ![![-1, -1], ![0, 0]], ![![0, 0], ![1, 1]], ![![0, 0], ![-1, -1]],
    ![![0, -1], ![0, 0]], ![![0, 0], ![0, -3]], ![![0, 3], ![0, -3]], ![![0, -1], ![0, 1]]] k θ o
/-- Lesson row `k`: coefficient on `t_θ⁺` (the coefficient on `t_θ⁻` is its negative). -/
def tCoef (k : Fin 8) (θ : Fin 2) : ℚ :=
  ![![0, 0], ![0, 0], ![0, 0], ![0, 0], ![1, 0], ![0, 1], ![-1, 1], ![1, -1]] k θ

def lessonRow (k : Fin 8) : Col T1 (Fin 2) → ℚ
  | .inl (r, o) => zCoef k (r 0) o
  | .inr (.inl (r, _)) => tCoef k (r 0)
  | .inr (.inr (r, _)) => -tCoef k (r 0)

/-- The compiler's row for lesson row `k`. -/
def compilerRow : Fin 8 → Row T1 (Fin 2)
  | 0 => .inl rL
  | 1 => .inr (.inl rL)
  | 2 => .inl rH
  | 3 => .inr (.inl rH)
  | 4 => .inr (.inr (.inr (.inr (.inl (0, rL)))))
  | 5 => .inr (.inr (.inr (.inr (.inl (0, rH)))))
  | 6 => .inr (.inr (.inr (.inl ⟨0, rH, 0⟩)))
  | 7 => .inr (.inr (.inr (.inl ⟨0, rL, 1⟩)))

/-- **Exercise 5.1.** The compiler's eight rows for DSIC and ex-post IR are exactly the lesson's
eight rows, with the lesson's right-hand sides; the objective is the lesson's
`(0, 0, 0, 0, 1/2, −1/2, 1/2, −1/2)`. -/
theorem ex5_1 :
    (∀ k c, rowCoeff dsicIR revenueI (compilerRow k) c = lessonRow k c) ∧
      (∀ k, rhs dsicIR revenueI (compilerRow k) = ![1, -1, 1, -1, 0, 0, 0, 0] k) ∧
      (∀ c, objectiveCoeff revenueI c =
        match c with
        | .inl _ => 0
        | .inr (.inl _) => 1 / 2
        | .inr (.inr _) => -1 / 2) := by
  decide +kernel

/-! ### Exercise 5.3: both compiler bugs on the lesson table `(1, 0; 1, 2)` -/

def bugQ (_ : Profile T1) (o : Fin 2) : ℚ := if o = 1 then 1 else 0
def bugT (r : Profile T1) (_ : Fin 1) : ℚ := if r 0 = 0 then 0 else 2

/-- Utility with the charge sign reversed (bug 2). -/
def reversedUtility (Q : Profile T1 → Fin 2 → ℚ) (t : Profile T1 → Fin 1 → ℚ) (θ : Fin 2)
    (r : Profile T1) : ℚ :=
  ∑ o, saleValue θ o * Q r o + t r 0

/-- **Exercise 5.3.** The correct row `H → L` has value `2 > 0` (the table is not DSIC); the row
evaluated at the reported type has value `0`; the row with reversed charge sign has value `−2`. -/
theorem ex5_3 :
    utility revenueI bugQ bugT 0 1 rL - utility revenueI bugQ bugT 0 1 rH = 2 ∧
      ¬ IsDSIC revenueI bugQ bugT ∧
      utility revenueI bugQ bugT 0 0 rL - utility revenueI bugQ bugT 0 1 rH = 0 ∧
      reversedUtility bugQ bugT 1 rL - reversedUtility bugQ bugT 1 rH = -2 := by
  unfold IsDSIC
  decide +kernel

/-! ### Exercise 5.4: indexed rows versus active rows -/

/-- **Exercise 5.4.** For two buyers with types `{1, 3}` and outcomes `{no sale, 1, 2}` under DSIC
and ex-post IR, the compiler has `28` columns and indexes `56` rows (all families, including the
diagonal deviation rows, the forbidden-outcome rows and the unselected Bayesian rows); exactly
`24` rows have a nonzero coefficient vector: `8` normalization, `8` ex-post IR and `8`
off-diagonal deviation rows, as counted in the lesson. -/
theorem ex5_4 :
    Fintype.card C2 = 28 ∧ Fintype.card R2 = 56 ∧
      (Finset.univ.filter fun j : R2 => ∃ c : C2, rowCoeff dsicReq auction j c ≠ 0).card = 24 := by
  decide +kernel

/-! ### Week 6 independent problem: an infeasible instance -/

/-- One buyer, one outcome worth `−1` to both types, zero outside option. -/
def negI : Instance (Fin 1) T1 (Fin 1) ℚ where
  value _ _ _ := -1
  outside _ _ := 0
  allowed _ _ := true
  prior _ := 1 / 2
  outcomeWeight _ _ := 0
  chargeWeight _ _ := 0

def irReq : Requirements := ⟨false, true, false, false⟩

/-- **Week 6 independent problem (semantics).** With no positive transfers (`t ≥ 0`) no rule is
ex-post individually rational. -/
theorem ex6_indep_no_rule (Q : Profile T1 → Fin 1 → ℚ) (t : Profile T1 → Fin 1 → ℚ)
    (hs : ∀ r, ∑ o, Q r o = 1) (ht : ∀ r i, 0 ≤ t r i) : ¬ IsExPostIR negI Q t := by
  intro h
  have h1 := h 0 rL
  have hs1 := hs rL
  have ht1 := ht rL 0
  simp [utility, negI, Finset.univ_unique, Finset.sum_singleton] at h1 hs1
  linarith

/-- **Week 6 independent problem (program).** Every feasible vector of the compiled program pays
some report a subsidy; so adding the no-positive-transfer rows makes the program infeasible. -/
theorem ex6_indep_lp (x : Col T1 (Fin 1) → ℚ) (hx : IsLPFeasible irReq negI x) :
    ∃ r i, decodeT x r i < 0 := by
  by_contra hneg
  simp only [not_exists, not_lt] at hneg
  have hf := (isFeasibleRule_decode hx).1
  exact ex6_indep_no_rule (decodeQ x) (decodeT x) hf.sum_eq_one hneg (hf.exPostIR rfl)

/-- Without that restriction, paying the buyer `1` is feasible. -/
theorem ex6_indep_subsidy : IsLPFeasible irReq negI (encode (fun _ _ => 1) (fun _ _ => -1)) := by
  decide +kernel

/-! ### Exercise 6.2: completeness on the posted-price-3 table -/

/-- The lesson's coordinate order `(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)` of the
compiler's columns (outcome `1` is a sale, `0` keeps the item). -/
def lessonCol : Fin 8 → Col T1 (Fin 2)
  | 0 => .inl (rL, 1)
  | 1 => .inl (rL, 0)
  | 2 => .inl (rH, 1)
  | 3 => .inl (rH, 0)
  | 4 => .inr (.inl (rL, 0))
  | 5 => .inr (.inr (rL, 0))
  | 6 => .inr (.inl (rH, 0))
  | 7 => .inr (.inr (rH, 0))

/-- **Exercise 6.2.** For `m = (0, 0; 1, 3)` (no sale at `L`; sale at price `3` at `H`, the posted
price `3`), `encode m` is `(0, 1, 1, 0, 0, 0, 3, 0)` in the lesson's coordinate order, which lists
every column once; the lesson's rows 1–8 (`compilerRow`, see `ex5_1`) evaluate to
`1, −1, 1, −1, 0, 0, 0, −2` against right-hand sides `1, −1, 1, −1, 0, 0, 0, 0`, so the vector is
feasible for DSIC and ex-post IR; and its objective `c·x` is `3/2 = S(m)`. -/
theorem ex6_2 :
    encode (postedQ 3) (postedT 3) = rows (1, 0) (0, 1) 0 3 ∧
      Function.Bijective lessonCol ∧
      (∀ k, rows (1, 0) (0, 1) 0 3 (lessonCol k) = ![0, 1, 1, 0, 0, 0, 3, 0] k) ∧
      (∀ k, Matrix.mulVec (matrix dsicIR revenueI) (rows (1, 0) (0, 1) 0 3) (compilerRow k) =
        ![1, -1, 1, -1, 0, 0, 0, -2] k) ∧
      (∀ k, rhs dsicIR revenueI (compilerRow k) = ![1, -1, 1, -1, 0, 0, 0, 0] k) ∧
      IsLPFeasible dsicIR revenueI (rows (1, 0) (0, 1) 0 3) ∧
      objectiveCoeff revenueI ⬝ᵥ rows (1, 0) (0, 1) 0 3 = 3 / 2 ∧
      objective revenueI (postedQ 3) (postedT 3) = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext c; revert c; decide +kernel
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by decide +kernel, by decide +kernel⟩
  all_goals decide +kernel

/-! ### Exercise 1.1: which of the three checker conditions fails -/

/-- The low report's row of `x` sums to one. -/
abbrev SumOneAtL (x : Col T1 (Fin 2) → ℚ) : Prop := ∑ o, decodeQ x rL o = 1
/-- The low report's row of `x` is nonnegative. -/
abbrev NonnegAtL (x : Col T1 (Fin 2) → ℚ) : Prop := ∀ o, 0 ≤ decodeQ x rL o
/-- The low report's row of `x` puts no mass on an outcome that `I` forbids there. -/
abbrev SupportAtL (I : Instance (Fin 1) T1 (Fin 2) ℚ) (x : Col T1 (Fin 2) → ℚ) : Prop :=
  ∀ o, I.allowed rL o = false → decodeQ x rL o = 0

/-- **Exercise 1.1 (the conditions).** With every outcome allowed, row (a) `(keep 1, sell 1)`
fails only the sum and row (b) `(keep 3/2, sell −1/2)` fails only nonnegativity; with only `sell`
allowed, row (c) `(1/2, 1/2)` fails only the support condition. -/
theorem ex1_1_conditions :
    (¬ SumOneAtL (rows (1, 1) (1, 0) 0 0) ∧ NonnegAtL (rows (1, 1) (1, 0) 0 0) ∧
        SupportAtL revenueI (rows (1, 1) (1, 0) 0 0)) ∧
      (SumOneAtL (rows (3 / 2, -1 / 2) (1, 0) 0 0) ∧
        ¬ NonnegAtL (rows (3 / 2, -1 / 2) (1, 0) 0 0) ∧
        SupportAtL revenueI (rows (3 / 2, -1 / 2) (1, 0) 0 0)) ∧
      (SumOneAtL (rows (1 / 2, 1 / 2) (1, 0) 0 0) ∧ NonnegAtL (rows (1 / 2, 1 / 2) (1, 0) 0 0) ∧
        ¬ SupportAtL sellOnlyAtL (rows (1 / 2, 1 / 2) (1, 0) 0 0)) := by
  decide +kernel

/-- **Exercise 1.1 (only `sell` allowed).** The checker rejects rows (a) and (b) also when only
`sell` is allowed at `L`: (a) fails the sum and the support condition (mass `1` on `keep`) but is
nonnegative; (b) sums to one but fails nonnegativity and the support condition (mass `3/2` on
`keep`). -/
theorem ex1_1_sell_only :
    (¬ IsLPFeasible noReq sellOnlyAtL (rows (1, 1) (1, 0) 0 0) ∧
        ¬ SumOneAtL (rows (1, 1) (1, 0) 0 0) ∧ NonnegAtL (rows (1, 1) (1, 0) 0 0) ∧
        ¬ SupportAtL sellOnlyAtL (rows (1, 1) (1, 0) 0 0)) ∧
      (¬ IsLPFeasible noReq sellOnlyAtL (rows (3 / 2, -1 / 2) (1, 0) 0 0) ∧
        SumOneAtL (rows (3 / 2, -1 / 2) (1, 0) 0 0) ∧
        ¬ NonnegAtL (rows (3 / 2, -1 / 2) (1, 0) 0 0) ∧
        ¬ SupportAtL sellOnlyAtL (rows (3 / 2, -1 / 2) (1, 0) 0 0)) := by
  decide +kernel

end MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact
