/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UNSATISFYING LINEAR SUBSYSTEM belongs to NP

A certificate for an instance `(n, eqs, K)` is a pair `(D, y)`, where `D` is a positive natural
number (a common denominator) and `y` is a list of `n` encoded integers `(yp, yn)` representing
the rational vector `x_j = (yp_j - yn_j) / D`. Clearing the positive denominator `D` and moving
negative terms across the equality turns each linear equation `a · x = β` into a natural-number
identity `dotPos a y + β.2 * D = dotNeg a y + β.1 * D`.

* `check`, `check_sound`: a passing certificate gives a well-formed instance and a rational vector
  leaving at most `K` equations unsatisfied.
* `exists_short_certificate`: if a well-formed instance decoded from `x` is feasible, splitting a
  rational solution `x₀` on the satisfied subsystem into nonnegative parts `x₀⁺ - x₀⁻` and applying
  `MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_abs_le` yields a short
  common-denominator certificate `(D, y)` whose canonical encoding has length at most
  `250 * (|x| + 1) ^ 4`.
* `verify`, `verify_eq_true_iff`, `polyVerify`: the verifier on bit strings, built from finite-state
  scans (`Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan`), the frame loops of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, and bounded iteration
  (`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate`) for fixed-width binary addition, binary
  multiplication, equation evaluation, and counting unsatisfied equations up to `K`.
* `unsatisfyingLinearSubsystem_mem_NP`: UNSATISFYING LINEAR SUBSYSTEM belongs to NP.

## References

For the underlying decision problem:
* [P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*
  (MINIMUM UNSATISFYING LINEAR SUBSYSTEM, web edition of 20 March 2000)][crescenzi2000compendium].
* [E. Amaldi and V. Kann, *The complexity and approximability of finding maximum feasible
  subsystems of linear relations* (Theoretical Computer Science 147, 1995,
  pp. 181-210)][amaldi1995maxfls] (not read; unverified).
* [E. Amaldi and V. Kann, *On the approximability of minimizing nonzero variables or unsatisfied
  relations in linear systems* (Theoretical Computer Science 209, 1998,
  pp. 237-260)][amaldi1998minulr] (not read; unverified).

Whereas the standard membership argument checks solvability of a guessed satisfied subsystem by
Gaussian elimination, this formalization certifies a rational solution directly as a
common-denominator integer vector `(D, y)` via
`MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_abs_le` and verifies each
equation in cleared-denominator natural arithmetic using fixed-width iterative loops.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

open scoped Matrix
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Decoded certificates and soundness -/

/-- A certificate: a common positive denominator `D` and the `n` integer numerators `y`. -/
private abbrev Certificate := ℕ × List (ℕ × ℕ)

/-- Positive part of the integer dot product `a · y`. -/
private def dotPos (a y : List (ℕ × ℕ)) : ℕ :=
  ((a.zip y).map fun p => p.1.1 * p.2.1 + p.1.2 * p.2.2).sum

/-- Negative part of the integer dot product `a · y`. -/
private def dotNeg (a y : List (ℕ × ℕ)) : ℕ :=
  ((a.zip y).map fun p => p.1.1 * p.2.2 + p.1.2 * p.2.1).sum

/-- Whether `y / D` satisfies the equation `(a, β)` in cleared-denominator natural arithmetic. -/
private def eqSat (D : ℕ) (y : List (ℕ × ℕ)) (e : List (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (dotPos e.1 y + e.2.2 * D = dotNeg e.1 y + e.2.1 * D)

/-- Decoded certificate check. -/
private def check (i : MinimumWeightSolutionToLinearEquationsInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun e => decide (e.1.length = i.1)) &&
    decide (0 < i.2.2) &&
    decide (i.2.2 ≤ i.2.1.length) &&
    decide (0 < c.1) &&
    decide (c.2.length = i.1) &&
    decide ((i.2.1.filter fun e => !eqSat c.1 c.2 e).length ≤ i.2.2)

private theorem dotPos_sub_dotNeg {n : ℕ} :
    ∀ (a y : List (ℕ × ℕ)), a.length = n → y.length = n →
      (dotPos a y : ℤ) - (dotNeg a y : ℤ) =
        ∑ j : Fin n, intOf (a.getD j (0, 0)) * intOf (y.getD j (0, 0))
  | [], [], ha, _ => by
    subst ha
    simp [dotPos, dotNeg]
  | (ap, an) :: a, (yp, yn) :: y, ha, hy => by
    cases n with
    | zero => simp at ha
    | succ n =>
      have ha' : a.length = n := by simpa using ha
      have hy' : y.length = n := by simpa using hy
      have ih := dotPos_sub_dotNeg a y ha' hy'
      rw [Fin.sum_univ_succ]
      simp only [dotPos, dotNeg, List.zip_cons_cons, List.map_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_mul, List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero,
        Fin.val_succ, intOf] at ih ⊢
      linarith
  | [], _ :: _, ha, hy => by simp at ha hy; omega
  | _ :: _, [], ha, hy => by simp at ha hy; omega

private theorem eqSat_iff {n D : ℕ} (hD : 0 < D) {a y : List (ℕ × ℕ)} (ha : a.length = n)
    (hy : y.length = n) (β : ℕ × ℕ) :
    eqSat D y (a, β) = true ↔
      rowValue a (fun j : Fin n => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) = (intOf β : ℚ) := by
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hmul :
      rowValue a (fun j : Fin n => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) * (D : ℚ) =
        (((dotPos a y : ℤ) - (dotNeg a y : ℤ)) : ℚ) := by
    rw [rowValue, Finset.sum_mul]
    have hsum :
        (∑ j : Fin n, (intOf (a.getD j (0, 0)) : ℚ) * ((intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) *
          (D : ℚ)) =
        ((∑ j : Fin n, intOf (a.getD j (0, 0)) * intOf (y.getD j (0, 0)) : ℤ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc', div_mul_cancel₀ _ hD0]
    rw [hsum, ← dotPos_sub_dotNeg a y ha hy]
    push_cast
    rfl
  rw [eqSat, decide_eq_true_eq]
  constructor
  · intro h
    apply mul_right_cancel₀ hD0
    rw [hmul]
    have hz : (dotPos a y : ℤ) - (dotNeg a y : ℤ) = intOf β * (D : ℤ) := by
      simp only [intOf]
      have h' : ((dotPos a y + β.2 * D : ℕ) : ℤ) = ((dotNeg a y + β.1 * D : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    exact_mod_cast hz
  · intro h
    have hq : (((dotPos a y : ℤ) - (dotNeg a y : ℤ)) : ℚ) = ((intOf β * (D : ℤ)) : ℚ) := by
      rw [← hmul, h]
      push_cast
      rfl
    have hz : (dotPos a y : ℤ) - (dotNeg a y : ℤ) = intOf β * (D : ℤ) := by exact_mod_cast hq
    simp only [intOf] at hz
    have hnat : ((dotPos a y + β.2 * D : ℕ) : ℤ) = ((dotNeg a y + β.1 * D : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hnat

private theorem check_sound {i : MinimumWeightSolutionToLinearEquationsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ UnsatisfyingLinearSubsystemFeasible i := by
  classical
  obtain ⟨n, eqs, K⟩ := i
  obtain ⟨D, y⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hrows, hKpos⟩, hKle⟩, hD⟩, hy⟩, hcnt⟩ := h
  refine ⟨⟨hrows, hKpos, hKle⟩, fun j : Fin n => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ), ?_⟩
  have hfilt : (eqs.filter fun e => rowValue e.1
      (fun j : Fin n => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) ≠ intOf e.2) =
      eqs.filter fun e => !eqSat D y e := by
    refine List.filter_congr fun e he => ?_
    have hiff := eqSat_iff hD (hrows e he) hy e.2
    cases hs : eqSat D y e
    · simp only [Bool.not_false, decide_eq_true_eq]
      intro heq
      have := hiff.mpr heq
      simp [hs] at this
    · simp only [Bool.not_true, decide_eq_false_iff_not]
      exact not_not.mpr (hiff.mp hs)
  rw [hfilt]
  exact hcnt

/-! ### Decoding size bounds and short certificate existence -/

private theorem decodeNat_lt_two_pow (p : List Bool) : decodeNat p < 2 ^ (p.length + 1) := by
  have hs : (decodeNat p).size ≤ p.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  exact Nat.size_le.mp hs

private theorem pair_nat_lt_two_pow {s : List Bool} {p : ℕ × ℕ} (h : bitDecode s = some p) :
    p.1 < 2 ^ s.length ∧ p.2 < 2 ^ s.length := by
  obtain ⟨sp, sq, rfl, hp, hq⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have ep : decodeNat sp = p.1 := Option.some.inj hp
  have eq : decodeNat sq = p.2 := Option.some.inj hq
  have h1 := decodeNat_lt_two_pow sp
  have h2 := decodeNat_lt_two_pow sq
  rw [ep] at h1
  rw [eq] at h2
  have hl1 : sp.length + 1 ≤ (delimit sp ++ sq).length := by
    simp only [List.length_append, length_delimit]; omega
  have hl2 : sq.length + 1 ≤ (delimit sp ++ sq).length := by
    simp only [List.length_append, length_delimit]; omega
  exact ⟨h1.trans_le (Nat.pow_le_pow_right (by decide) hl1),
    h2.trans_le (Nat.pow_le_pow_right (by decide) hl2)⟩

private theorem exists_block_of_decode_list {α : Type} [BitstringEncoding α]
    {s : List Bool} {l : List α} (h : bitDecode (α := List α) s = some l)
    {a : α} (ha : a ∈ l) :
    ∃ b : List Bool, bitDecode (α := α) b = some a ∧ b.length ≤ s.length := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => simp at ha
  | @cons b a' bs l' hba _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · refine ⟨b, hba, ?_⟩
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega
    · obtain ⟨c, hc, hlen⟩ := ih ha'
      refine ⟨c, hc, ?_⟩
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega

private theorem instance_entry_bounds {x : List Bool}
    {i : MinimumWeightSolutionToLinearEquationsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    i.1 ≤ x.length ∧ i.2.1.length ≤ x.length ∧
      ∀ e ∈ i.2.1, (∀ p ∈ e.1, |intOf p| ≤ (2 : ℤ) ^ x.length) ∧
        |intOf e.2| ≤ (2 : ℤ) ^ x.length := by
  obtain ⟨n, eqs, K⟩ := i
  have hm : eqs.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hEp_le : Ep.length ≤ (delimit Np ++ (delimit Ep ++ Kp)).length := by
    simp only [List.length_append, length_delimit]; omega
  have hne : eqs ≠ [] := by
    intro he
    have hKpos : 0 < K := hw.2.1
    have hKle : K ≤ eqs.length := hw.2.2
    simp only [he, List.length_nil] at hKle
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil eqs hne
  have hn : n ≤ (delimit Np ++ (delimit Ep ++ Kp)).length := by
    obtain ⟨b₀, hb₀, hbl⟩ := exists_block_of_decode_list hEp he₀
    have hl := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hb₀
    rw [hw.1 e₀ he₀] at hl
    exact hl.trans (hbl.trans hEp_le)
  refine ⟨hn, hm, fun e he => ?_⟩
  obtain ⟨be, hbe, hbel⟩ := exists_block_of_decode_list hEp he
  obtain ⟨ba, bb, rfl, hba, hbb⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hbe
  have hba_le : ba.length ≤ (delimit Np ++ (delimit Ep ++ Kp)).length := by
    have : ba.length ≤ (delimit ba ++ bb).length := by
      simp only [List.length_append, length_delimit]; omega
    exact this.trans (hbel.trans hEp_le)
  have hbb_le : bb.length ≤ (delimit Np ++ (delimit Ep ++ Kp)).length := by
    have : bb.length ≤ (delimit ba ++ bb).length := by
      simp only [List.length_append, length_delimit]; omega
    exact this.trans (hbel.trans hEp_le)
  constructor
  · intro p hp
    obtain ⟨bp, hbp, hbpl⟩ := exists_block_of_decode_list hba hp
    obtain ⟨hp1, hp2⟩ := pair_nat_lt_two_pow hbp
    have hpow : 2 ^ bp.length ≤ 2 ^ (delimit Np ++ (delimit Ep ++ Kp)).length :=
      Nat.pow_le_pow_right (by decide) (hbpl.trans hba_le)
    have h1 : (p.1 : ℤ) < (2 : ℤ) ^ (delimit Np ++ (delimit Ep ++ Kp)).length := by
      exact_mod_cast hp1.trans_le hpow
    have h2 : (p.2 : ℤ) < (2 : ℤ) ^ (delimit Np ++ (delimit Ep ++ Kp)).length := by
      exact_mod_cast hp2.trans_le hpow
    rw [intOf, abs_le]
    constructor <;> omega
  · obtain ⟨hb1, hb2⟩ := pair_nat_lt_two_pow hbb
    have hpow : 2 ^ bb.length ≤ 2 ^ (delimit Np ++ (delimit Ep ++ Kp)).length :=
      Nat.pow_le_pow_right (by decide) hbb_le
    have h1 : (e.2.1 : ℤ) < (2 : ℤ) ^ (delimit Np ++ (delimit Ep ++ Kp)).length := by
      exact_mod_cast hb1.trans_le hpow
    have h2 : (e.2.2 : ℤ) < (2 : ℤ) ^ (delimit Np ++ (delimit Ep ++ Kp)).length := by
      exact_mod_cast hb2.trans_le hpow
    rw [intOf, abs_le]
    constructor <;> omega

private theorem length_encode_pair_list_le (y : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ p ∈ y, p.1.size ≤ M ∧ p.2.size ≤ M) :
    (bitEncode y).length ≤ y.length * (6 * M + 3) := by
  induction y with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p y ih =>
    have hp := h p (by simp)
    have hy := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode y).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem exists_short_certificate {x : List Bool}
    {i : MinimumWeightSolutionToLinearEquationsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : UnsatisfyingLinearSubsystemFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 250 * (x.length + 1) ^ 4 ∧ check i c = true := by
  classical
  obtain ⟨n, eqs, K⟩ := i
  obtain ⟨hn, hm, hentries⟩ := instance_entry_bounds hx hw
  obtain ⟨x₀, hx₀⟩ := hf
  let S := eqs.filter fun e => decide (rowValue e.1 x₀ = (intOf e.2 : ℚ))
  have hS_le : S.length ≤ x.length := (List.length_filter_le _ _).trans hm
  let A : Matrix (Fin S.length) (Fin n ⊕ Fin n) ℤ := fun k s =>
    match s with
    | .inl j => intOf ((S.get k).1.getD j (0, 0))
    | .inr j => -intOf ((S.get k).1.getD j (0, 0))
  let b : Fin S.length → ℤ := fun k => intOf (S.get k).2
  let xr : Fin n ⊕ Fin n → ℝ := fun s =>
    match s with
    | .inl j => max (x₀ j : ℝ) 0
    | .inr j => max (-(x₀ j : ℝ)) 0
  have hxr0 : 0 ≤ xr := fun s => by cases s <;> exact le_max_right _ _
  have hA_bd : ∀ k s, |A k s| ≤ (2 : ℤ) ^ x.length := by
    intro k s
    have hmem : S.get k ∈ eqs := (List.mem_filter.mp (List.get_mem S k)).1
    have hrow : (S.get k).1.length = n := hw.1 _ hmem
    cases s with
    | inl j =>
      have hlt : j.1 < (S.get k).1.length := hrow.symm ▸ j.2
      simp only [A]
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hentries _ hmem).1 _ (List.getElem_mem hlt)
    | inr j =>
      have hlt : j.1 < (S.get k).1.length := hrow.symm ▸ j.2
      simp only [A, abs_neg]
      rw [List.getD_eq_getElem _ _ hlt]
      exact (hentries _ hmem).1 _ (List.getElem_mem hlt)
  have hb_bd : ∀ k, |b k| ≤ (2 : ℤ) ^ x.length := fun k =>
    (hentries _ (List.mem_filter.mp (List.get_mem S k)).1).2
  have hAxr : (A.map (Int.cast : ℤ → ℝ)) *ᵥ xr = fun k => (b k : ℝ) := by
    funext k
    have hsat : rowValue (S.get k).1 x₀ = (intOf (S.get k).2 : ℚ) := by
      have := (List.mem_filter.mp (List.get_mem S k)).2
      exact of_decide_eq_true this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type]
    simp only [A, xr, b, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib, ← mul_sub]
    have hsplit : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, max_eq_left (by linarith)]; linarith
      · rw [max_eq_left hr, max_eq_right (by linarith)]; linarith
    simp only [hsplit]
    have hcast := congrArg (Rat.cast (K := ℝ)) hsat
    simp only [rowValue, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hcast
    exact hcast
  obtain ⟨q', hq'0, hAq', hq'bd⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_abs_le
      A b x.length hA_bd hb_bd hxr0 hAxr
  have hcard_ι : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
  have hcard_κ : Fintype.card (Fin S.length) = S.length := by simp
  set E : ℕ := (2 * n) * (2 * n + S.length + 2 * x.length) with hE_def
  have hF_le : (Fintype.card (Fin n ⊕ Fin n)).factorial *
      (Fintype.card (Fin S.length) * 4 ^ x.length + 1) ^ Fintype.card (Fin n ⊕ Fin n) ≤ 2 ^ E := by
    rw [hcard_ι, hcard_κ]
    exact MathlibExt.Analysis.Convex.LPBasic.factorial_mul_pow_le_two_pow _ _ _
  have hq'_num : ∀ s, (q' s).num.natAbs ≤ 2 ^ E := fun s => (hq'bd s).1.trans hF_le
  have hq'_den : ∀ s, (q' s).den ≤ 2 ^ E := fun s => (hq'bd s).2.trans hF_le
  let D : ℕ := ∏ s : Fin n ⊕ Fin n, (q' s).den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ => (q' s).pos
  let y : List (ℕ × ℕ) := List.ofFn fun j : Fin n =>
    ((q' (.inl j)).num.natAbs * (D / (q' (.inl j)).den),
     (q' (.inr j)).num.natAbs * (D / (q' (.inr j)).den))
  have hy_len : y.length = n := List.length_ofFn
  have hcoord : ∀ s : Fin n ⊕ Fin n,
      (((q' s).num.natAbs * (D / (q' s).den) : ℕ) : ℚ) / (D : ℚ) = q' s := by
    intro s
    have hdvd : (q' s).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hden0 : ((q' s).den : ℚ) ≠ 0 := by exact_mod_cast (q' s).pos.ne'
    have hnum_nn : 0 ≤ (q' s).num := Rat.num_nonneg.mpr (hq'0 s)
    have hnum_eq : ((q' s).num.natAbs : ℚ) = ((q' s).num : ℚ) := by
      have hz : ((q' s).num.natAbs : ℤ) = (q' s).num := Int.natAbs_of_nonneg hnum_nn
      simpa using congrArg (Int.cast (R := ℚ)) hz
    have hmul_den : ((D / (q' s).den : ℕ) : ℚ) * ((q' s).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq0 : ((D / (q' s).den : ℕ) : ℚ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul_den
      exact hD0 hmul_den.symm
    calc (((q' s).num.natAbs * (D / (q' s).den) : ℕ) : ℚ) / (D : ℚ)
        = ((q' s).num : ℚ) * ((D / (q' s).den : ℕ) : ℚ) / (D : ℚ) := by rw [Nat.cast_mul, hnum_eq]
      _ = ((q' s).num : ℚ) * ((D / (q' s).den : ℕ) : ℚ) /
            (((D / (q' s).den : ℕ) : ℚ) * ((q' s).den : ℚ)) := by rw [hmul_den]
      _ = ((q' s).num : ℚ) / ((q' s).den : ℚ) := by field_simp [hq0, hden0]
      _ = q' s := Rat.num_div_den (q' s)
  have hx1_eq : ∀ j : Fin n,
      (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ) = q' (.inl j) - q' (.inr j) := by
    intro j
    have hlt : j.1 < y.length := hy_len.symm ▸ j.2
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [y, List.getElem_ofFn, intOf, Int.cast_sub, Int.cast_natCast, sub_div, hcoord]
  have hS_sat : ∀ e ∈ eqs, rowValue e.1 x₀ = (intOf e.2 : ℚ) → eqSat D y e = true := by
    intro e he hsat0
    have heS : e ∈ S := List.mem_filter.mpr ⟨he, decide_eq_true hsat0⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp heS
    rw [eqSat_iff hD_pos (hw.1 e he) hy_len e.2]
    have hrow_k := congrFun hAq' k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type] at hrow_k
    simp only [A, b, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib, ← mul_sub] at hrow_k
    rw [← hk]
    simp only [rowValue, hx1_eq]
    exact hrow_k
  have hcheck : check (n, eqs, K) (D, y) = true := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩, hD_pos⟩, hy_len⟩, ?_⟩
    have hle : (eqs.filter fun e => !eqSat D y e).length ≤
        (eqs.filter fun e => decide (rowValue e.1 x₀ ≠ (intOf e.2 : ℚ))).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun e he hns => ?_
      simp only [Bool.not_eq_true', decide_eq_true_eq] at hns ⊢
      intro hsat0
      have := hS_sat e he hsat0
      simp [hns] at this
    exact hle.trans hx₀
  -- Bit-length bound for `(D, y)`.
  set X := x.length
  have hE_le : E ≤ 10 * (X + 1) ^ 2 := by
    have : E ≤ 2 * X * (2 * X + X + 2 * X) := by
      rw [hE_def]
      exact Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hD_le : D ≤ 2 ^ (2 * n * E) := by
    calc D = ∏ s : Fin n ⊕ Fin n, (q' s).den := rfl
      _ ≤ ∏ _s : Fin n ⊕ Fin n, 2 ^ E :=
          Finset.prod_le_prod fun s _ => hq'_den s
      _ = (2 ^ E) ^ Fintype.card (Fin n ⊕ Fin n) := by rw [Finset.prod_const, Finset.card_univ]
      _ = 2 ^ (2 * n * E) := by rw [hcard_ι, ← pow_mul, mul_comm]
  have hD_size : D.size ≤ 20 * (X + 1) ^ 3 + 1 := by
    have h1 : D.size ≤ 2 * n * E + 1 :=
      Nat.size_le.mpr (hD_le.trans_lt (Nat.pow_lt_pow_succ (by decide)))
    have h2 : 2 * n * E ≤ 2 * X * (10 * (X + 1) ^ 2) := Nat.mul_le_mul (by omega) hE_le
    nlinarith
  have hy_size : ∀ p ∈ y, p.1.size ≤ 30 * (X + 1) ^ 3 + 1 ∧ p.2.size ≤ 30 * (X + 1) ^ 3 + 1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    have hbound : ∀ s : Fin n ⊕ Fin n,
        ((q' s).num.natAbs * (D / (q' s).den)).size ≤ 30 * (X + 1) ^ 3 + 1 := by
      intro s
      have hmul : (q' s).num.natAbs * (D / (q' s).den) ≤ 2 ^ ((2 * n + 1) * E) := by
        calc (q' s).num.natAbs * (D / (q' s).den) ≤ 2 ^ E * D :=
              Nat.mul_le_mul (hq'_num s) (Nat.div_le_self _ _)
          _ ≤ 2 ^ E * 2 ^ (2 * n * E) := Nat.mul_le_mul_left _ hD_le
          _ = 2 ^ ((2 * n + 1) * E) := by rw [← pow_add]; congr 1; ring
      have h1 : ((q' s).num.natAbs * (D / (q' s).den)).size ≤ (2 * n + 1) * E + 1 :=
        Nat.size_le.mpr (hmul.trans_lt (Nat.pow_lt_pow_succ (by decide)))
      have h2 : (2 * n + 1) * E ≤ (2 * X + 1) * (10 * (X + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) hE_le
      nlinarith
    exact ⟨hbound (.inl j), hbound (.inr j)⟩
  refine ⟨(D, y), ?_, hcheck⟩
  have hyl := length_encode_pair_list_le y (30 * (X + 1) ^ 3 + 1) hy_size
  rw [hy_len] at hyl
  change (delimit (bitEncode D) ++ bitEncode y).length ≤ 250 * (X + 1) ^ 4
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hyn : n * (6 * (30 * (X + 1) ^ 3 + 1) + 3) ≤
      (X + 1) * (6 * (30 * (X + 1) ^ 3 + 1) + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-! ### Polynomial-time reversal, fixed-width addition, multiplication and equality -/

private theorem bitsVal_eq_head_tail (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

private theorem bitsVal_lt_two_pow (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b l ih =>
    rw [bitsVal_eq_head_tail]
    simp only [List.headD_cons, List.tail_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bitsVal_eq_head_tail]; simp [ih]

/-- One step of bitstring reversal on `delimit todo ++ acc`. -/
private def stepRev (s : List Bool) : List Bool :=
  let todo := firstFrame s
  let acc := afterFrame s
  if todo.isEmpty then s else delimit todo.tail ++ (todo.headD false :: acc)

private theorem stepRev_iterate : ∀ (k : ℕ) (todo acc : List Bool), todo.length ≤ k →
    stepRev^[k] (delimit todo ++ acc) = delimit [] ++ (todo.reverse ++ acc)
  | 0, todo, acc, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : todo.length = 0)]
    simp
  | k + 1, [], acc, _ => by
    have hfix : stepRev (delimit [] ++ acc) = delimit [] ++ acc := by simp [stepRev]
    rw [Function.iterate_fixed hfix]
    simp
  | k + 1, b :: todo, acc, h => by
    rw [Function.iterate_succ_apply]
    have hs : stepRev (delimit (b :: todo) ++ acc) = delimit todo ++ (b :: acc) := by
      simp [stepRev]
    rw [hs, stepRev_iterate k todo (b :: acc) (by simp at h; omega)]
    simp

private theorem length_stepRev (s : List Bool) : (stepRev s).length ≤ s.length := by
  have hf := length_frames s
  dsimp only [stepRev]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < (firstFrame s).length := by
      cases hx : firstFrame s with
      | nil => simp [hx] at h
      | cons _ _ => simp
    simp only [List.length_append, length_delimit, List.length_tail, List.length_cons]
    omega

private theorem polyStepRev : IsPolyTime stepRev := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIte (hF.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (hF.comp polyTail) (polyAppend ((polyHead hF).comp isPolyTime_singleton) hA))

private theorem polyRev : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hiter := IsPolyTime.iterate polyStepRev 0 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepRev t
    omega
  have h := (polyDelimit.comp hiter).comp polyAfterFrame
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  have hstep := stepRev_iterate ((bitEncode (delimit x)).length + 1) x [] (by
    rw [length_bitEncode_bits, length_delimit]; omega)
  simp only [List.append_nil] at hstep
  rw [hstep, afterFrame_delimit]

/-- Fixed-width LSB-first binary addition keeping the width of `xs`. -/
private def addFixedAux (carry : Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | x :: xs, ys =>
    let y := ys.headD false
    xor (xor x y) carry :: addFixedAux ((x && y) || (carry && (x || y))) xs ys.tail

private theorem length_addFixedAux (carry : Bool) (xs ys : List Bool) :
    (addFixedAux carry xs ys).length = xs.length := by
  induction xs generalizing carry ys with
  | nil => rfl
  | cons x xs ih => simp [addFixedAux, ih]

private theorem bitsVal_addFixedAux (carry : Bool) (xs ys : List Bool)
    (h : bitsVal xs + bitsVal ys + carry.toNat < 2 ^ xs.length) :
    bitsVal (addFixedAux carry xs ys) = bitsVal xs + bitsVal ys + carry.toNat := by
  induction xs generalizing carry ys with
  | nil =>
    have h0 : bitsVal [] = 0 := rfl
    rw [h0, List.length_nil, pow_zero, Nat.zero_add] at h
    have hy : bitsVal ys = 0 := by omega
    have hc : carry.toNat = 0 := by omega
    simp [addFixedAux, h0, hy, hc]
  | cons x xs ih =>
    have hbit : (xor (xor x (ys.headD false)) carry).toNat +
        2 * ((x && ys.headD false) || (carry && (x || ys.headD false))).toNat =
        x.toNat + (ys.headD false).toNat + carry.toNat := by
      cases x <;> cases ys.headD false <;> cases carry <;> decide
    have hx : bitsVal (x :: xs) = x.toNat + 2 * bitsVal xs := bitsVal_eq_head_tail (x :: xs)
    have hy : bitsVal ys = (ys.headD false).toNat + 2 * bitsVal ys.tail := bitsVal_eq_head_tail ys
    have hsub : bitsVal xs + bitsVal ys.tail +
        ((x && ys.headD false) || (carry && (x || ys.headD false))).toNat < 2 ^ xs.length := by
      simp only [List.length_cons, pow_succ] at h
      omega
    have hrec := ih _ ys.tail hsub
    simp only [addFixedAux]
    rw [bitsVal_eq_head_tail, List.headD_cons, List.tail_cons, hrec]
    omega

private def stA (xs ys : List Bool) (c : Bool) (rev : List Bool) : List Bool :=
  delimit xs ++ (delimit ys ++ (delimit [c] ++ rev))

private def stepA (s : List Bool) : List Bool :=
  let xs := firstFrame s
  let r₁ := afterFrame s
  let ys := firstFrame r₁
  let r₂ := afterFrame r₁
  let c := (firstFrame r₂).headD false
  let rev := afterFrame r₂
  if xs.isEmpty then s
  else
    let x := xs.headD false
    let y := ys.headD false
    stA xs.tail ys.tail ((x && y) || (c && (x || y))) (xor (xor x y) c :: rev)

private theorem stepA_iterate : ∀ (k : ℕ) (xs ys : List Bool) (c : Bool) (rev : List Bool),
    xs.length ≤ k →
      afterFrame (afterFrame (afterFrame (stepA^[k] (stA xs ys c rev)))) =
        (addFixedAux c xs ys).reverse ++ rev
  | 0, xs, ys, c, rev, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
    simp [stA, addFixedAux]
  | k + 1, [], ys, c, rev, _ => by
    have hfix : stepA (stA [] ys c rev) = stA [] ys c rev := by simp [stepA, stA]
    rw [Function.iterate_fixed hfix]
    simp [stA, addFixedAux]
  | k + 1, x :: xs, ys, c, rev, h => by
    rw [Function.iterate_succ_apply]
    have hs : stepA (stA (x :: xs) ys c rev) =
        stA xs ys.tail ((x && ys.headD false) || (c && (x || ys.headD false)))
          (xor (xor x (ys.headD false)) c :: rev) := by
      simp [stepA, stA]
    rw [hs, stepA_iterate k xs ys.tail _ _ (by simp at h; omega)]
    simp [addFixedAux]

private theorem length_stepA (s : List Bool) : (stepA s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  dsimp only [stepA]
  split_ifs with h
  · omega
  · have hpos : 0 < (firstFrame s).length := by
      cases hx : firstFrame s with
      | nil => simp [hx] at h
      | cons _ _ => simp
    simp only [stA, List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega

private theorem polyStepA : IsPolyTime stepA := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hxs := hF
  have hys := hA.comp hF
  have hc := polyHead ((hA.comp hA).comp hF)
  have hrev := (hA.comp hA).comp hA
  have hx := polyHead hxs
  have hy := polyHead hys
  have hsum := combine xor (combine xor hx hy) hc
  have hcar :=
    combine Bool.or (combine Bool.and hx hy) (combine Bool.and hc (combine Bool.or hx hy))
  exact polyIte (hxs.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (hxs.comp polyTail) (polyPack (hys.comp polyTail)
      (polyPack (hcar.comp isPolyTime_singleton)
        (polyAppend (hsum.comp isPolyTime_singleton) hrev))))

private theorem polyAddFixedRaw :
    IsPolyTime fun s => addFixedAux false (firstFrame s) (afterFrame s) := by
  have hinit : IsPolyTime fun s => stA (firstFrame s) (afterFrame s) false [] :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyPack (polyConst [false]) (polyConst [])))
  have hiter := IsPolyTime.iterate polyStepA 12 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepA t
    omega
  have h := ((hinit.comp hiter).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)).comp polyRev
  convert h using 2 with s
  simp only [Function.comp_apply]
  rw [stepA_iterate]
  · simp
  · rw [length_bitEncode_bits]
    simp only [stA, List.length_append, length_delimit]
    omega

private theorem polyAddFixed {xs ys : List Bool → List Bool} (hxs : IsPolyTime xs)
    (hys : IsPolyTime ys) : IsPolyTime fun s => addFixedAux false (xs s) (ys s) := by
  have h := (polyPack hxs hys).comp polyAddFixedRaw
  simpa [Function.comp_def] using h

/-- Schoolbook binary multiplication into a fixed-width accumulator. -/
private def mulAux : List Bool → List Bool → List Bool → List Bool
  | _, [], acc => acc
  | a, b :: bs, acc => mulAux (false :: a) bs (if b then addFixedAux false acc a else acc)

private theorem bitsVal_mulAux (a bs acc : List Bool)
    (h : bitsVal acc + bitsVal a * bitsVal bs < 2 ^ acc.length) :
    bitsVal (mulAux a bs acc) = bitsVal acc + bitsVal a * bitsVal bs := by
  induction bs generalizing a acc with
  | nil => simp [mulAux, bitsVal]
  | cons b bs ih =>
    have hb : bitsVal (b :: bs) = b.toNat + 2 * bitsVal bs := bitsVal_eq_head_tail (b :: bs)
    have ha : bitsVal (false :: a) = 2 * bitsVal a := by
      rw [bitsVal_eq_head_tail]; simp
    cases b with
    | false =>
      simp only [mulAux, Bool.false_eq_true, ↓reduceIte]
      have h' : bitsVal acc + bitsVal (false :: a) * bitsVal bs < 2 ^ acc.length := by
        rw [ha]; rw [hb] at h; simp at h; nlinarith
      rw [ih (false :: a) acc h', ha, hb]
      simp; ring
    | true =>
      simp only [mulAux, ↓reduceIte]
      have hadd : bitsVal acc + bitsVal a + (false).toNat < 2 ^ acc.length := by
        rw [hb] at h
        simp only [Bool.toNat_true, Bool.toNat_false] at h ⊢
        nlinarith
      have hval := bitsVal_addFixedAux false acc a hadd
      have hlen := length_addFixedAux false acc a
      have h' : bitsVal (addFixedAux false acc a) + bitsVal (false :: a) * bitsVal bs <
          2 ^ (addFixedAux false acc a).length := by
        rw [hval, hlen, ha]
        rw [hb] at h
        simp only [Bool.toNat_true, Bool.toNat_false] at h ⊢
        nlinarith
      rw [ih (false :: a) (addFixedAux false acc a) h', hval, ha, hb]
      simp; ring

/-- Product of two binary naturals in a fixed-width bitstring. -/
private def mulBits (x y : List Bool) : List Bool :=
  let a := Cslib.Complexity.FramedCNF.normalizeNat x
  let b := Cslib.Complexity.FramedCNF.normalizeNat y
  mulAux a b (List.replicate (a.length + b.length) false)

private theorem bitsVal_mulBits (x y : List Bool) :
    bitsVal (mulBits x y) = decodeNat x * decodeNat y := by
  unfold mulBits
  set a := Cslib.Complexity.FramedCNF.normalizeNat x
  set b := Cslib.Complexity.FramedCNF.normalizeNat y
  have ha := bitsVal_lt_two_pow a
  have hb := bitsVal_lt_two_pow b
  have hlt : bitsVal (List.replicate (a.length + b.length) false) + bitsVal a * bitsVal b <
      2 ^ (List.replicate (a.length + b.length) false).length := by
    rw [bitsVal_replicate_false, List.length_replicate, Nat.zero_add, pow_add]
    have h1 : bitsVal a * bitsVal b < 2 ^ a.length * 2 ^ b.length := by
      have ha1 : bitsVal a + 1 ≤ 2 ^ a.length := ha
      have hb1 : bitsVal b + 1 ≤ 2 ^ b.length := hb
      nlinarith
    exact h1
  rw [bitsVal_mulAux a b _ hlt, bitsVal_replicate_false, Nat.zero_add]
  dsimp only [a, b]
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    bitsVal_encodeNat, bitsVal_encodeNat]

private def stM (a bs acc : List Bool) : List Bool :=
  delimit a ++ (delimit bs ++ acc)

private def stepM (s : List Bool) : List Bool :=
  let a := firstFrame s
  let r := afterFrame s
  let bs := firstFrame r
  let acc := afterFrame r
  if bs.isEmpty then s
  else stM (false :: a) bs.tail (if bs.headD false then addFixedAux false acc a else acc)

private theorem stepM_iterate : ∀ (k : ℕ) (a bs acc : List Bool), bs.length ≤ k →
    afterFrame (afterFrame (stepM^[k] (stM a bs acc))) = mulAux a bs acc
  | 0, a, bs, acc, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [stM, mulAux]
  | k + 1, a, [], acc, _ => by
    have hfix : stepM (stM a [] acc) = stM a [] acc := by simp [stepM, stM]
    rw [Function.iterate_fixed hfix]
    simp [stM, mulAux]
  | k + 1, a, b :: bs, acc, h => by
    rw [Function.iterate_succ_apply]
    have hs : stepM (stM a (b :: bs) acc) =
        stM (false :: a) bs (if b then addFixedAux false acc a else acc) := by
      simp [stepM, stM]
    rw [hs, stepM_iterate k (false :: a) bs _ (by simp at h; omega)]
    rfl

private theorem length_stepM (s : List Bool) : (stepM s).length ≤ s.length + 2 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  dsimp only [stepM]
  by_cases h : (firstFrame (afterFrame s)).isEmpty = true
  · simp [h]
  · simp only [h]
    have hpos : 0 < (firstFrame (afterFrame s)).length := by
      cases hx : firstFrame (afterFrame s) with
      | nil => simp [hx] at h
      | cons _ _ => simp
    have hacc : (if (firstFrame (afterFrame s)).headD false = true then
        addFixedAux false (afterFrame (afterFrame s)) (firstFrame s)
        else afterFrame (afterFrame s)).length = (afterFrame (afterFrame s)).length := by
      split_ifs
      · exact length_addFixedAux _ _ _
      · rfl
    simp only [Bool.false_eq_true, ↓reduceIte, stM, List.length_append, length_delimit,
      List.length_cons, List.length_tail, hacc]
    omega

private theorem polyStepM : IsPolyTime stepM := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hF
  have hbs := hA.comp hF
  have hacc := hA.comp hA
  exact polyIte (hbs.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (polyAppend (polyConst [false]) ha)
      (polyPack (hbs.comp polyTail) (polyIte (polyHead hbs) (polyAddFixed hacc ha) hacc)))

private theorem scan_replicate_false (x : List Bool) :
    scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () x =
      List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, List.replicate_succ, ih]

private theorem polyMulBitsRaw : IsPolyTime fun s => mulBits (firstFrame s) (afterFrame s) := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have ha := polyFirstFrame.comp hN
  have hb := polyAfterFrame.comp hN
  have hzeros : IsPolyTime fun s =>
      List.replicate ((Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)).length +
        (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame s)).length) false := by
    have h := (polyAppend ha hb).comp
      (polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ())
    convert h using 2 with s
    simp only [Function.comp_apply, scan_replicate_false, List.length_append]
  have hinit : IsPolyTime fun s =>
      stM (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s))
        (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame s))
        (List.replicate ((Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)).length +
          (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame s)).length) false) :=
    polyPack ha (polyPack hb hzeros)
  have hiter := IsPolyTime.iterate polyStepM 6 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepM t
    omega
  have h := (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)
  convert h using 2 with s
  simp only [Function.comp_apply, mulBits]
  rw [stepM_iterate]
  rw [length_bitEncode_bits]
  simp only [stM, List.length_append, length_delimit]
  omega

private theorem polyMulBits {x y : List Bool → List Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => mulBits (x s) (y s) := by
  have h := (polyPack hx hy).comp polyMulBitsRaw
  simpa [Function.comp_def] using h

/-- Comparing two bitstrings by their LSB-first natural values `bitsVal`. -/
private def stepEq (s : List Bool) : List Bool :=
  let u := firstFrame s
  let r := afterFrame s
  let v := firstFrame r
  let eq := (afterFrame r).headD false
  delimit u.tail ++ (delimit v.tail ++ [eq && (u.headD false == v.headD false)])

private theorem stepEq_iterate : ∀ (k : ℕ) (u v : List Bool) (eq : Bool),
    u.length ≤ k → v.length ≤ k →
      stepEq^[k] (delimit u ++ (delimit v ++ [eq])) =
        delimit [] ++ (delimit [] ++ [eq && decide (bitsVal u = bitsVal v)])
  | 0, u, v, eq, hu, hv => by
    rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : v.length = 0)]
    simp [bitsVal]
  | k + 1, u, v, eq, hu, hv => by
    rw [Function.iterate_succ_apply]
    have hs : stepEq (delimit u ++ (delimit v ++ [eq])) =
        delimit u.tail ++ (delimit v.tail ++ [eq && (u.headD false == v.headD false)]) := by
      simp [stepEq]
    rw [hs, stepEq_iterate k u.tail v.tail _ (by simp; omega) (by simp; omega)]
    rw [bitsVal_eq_head_tail u, bitsVal_eq_head_tail v]
    congr 2
    cases eq <;> cases u.headD false <;> cases v.headD false <;> simp <;> omega

private theorem length_stepEq (s : List Bool) : (stepEq s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  simp only [stepEq, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepEq : IsPolyTime stepEq := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu := polyHead hF
  have hv := polyHead (hA.comp hF)
  have heq := polyHead (hA.comp hA)
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    ((combine Bool.and heq (combine (fun x y => x == y) hu hv)).comp isPolyTime_singleton))

private theorem polyBitsEqRaw :
    IsPolyTime fun s => decide (bitsVal (firstFrame s) = bitsVal (afterFrame s)) := by
  have hinit : IsPolyTime fun s => delimit (firstFrame s) ++ (delimit (afterFrame s) ++ [true]) :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst [true]))
  have hiter := IsPolyTime.iterate polyStepEq 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepEq t
    omega
  have h := (hinit.comp hiter).comp (polyHead (polyAfterFrame.comp polyAfterFrame))
  convert h using 2 with s
  simp only [Function.comp_apply]
  rw [stepEq_iterate]
  · simp
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega
  · rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega

private theorem polyBitsEq {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide (bitsVal (u s) = bitsVal (v s)) := by
  have h := (polyPack hu hv).comp polyBitsEqRaw
  simpa [Function.comp_def] using h

/-! ### Evaluating one equation on raw bitstrings -/

private def stD (xs ys accL accR : List Bool) : List Bool :=
  delimit xs ++ (delimit ys ++ (delimit accL ++ accR))

private def stepDot (t : List Bool) : List Bool :=
  let xs := firstFrame t
  let r₁ := afterFrame t
  let ys := firstFrame r₁
  let r₂ := afterFrame r₁
  let accL := firstFrame r₂
  let accR := afterFrame r₂
  if xs.isEmpty || ys.isEmpty then t
  else
    let a := firstFrame xs
    let y := firstFrame ys
    let ap := firstFrame a
    let an := afterFrame a
    let yp := firstFrame y
    let yn := afterFrame y
    let accL' := addFixedAux false (addFixedAux false accL (mulBits ap yp)) (mulBits an yn)
    let accR' := addFixedAux false (addFixedAux false accR (mulBits ap yn)) (mulBits an yp)
    stD (afterFrame xs) (afterFrame ys) accL' accR'

private theorem length_stepDot (t : List Bool) : (stepDot t).length ≤ t.length + 3 := by
  have h₁ := length_frames t
  have h₂ := length_frames (afterFrame t)
  have h₃ := length_frames (afterFrame (afterFrame t))
  have h₄ := length_afterFrame_le (firstFrame t)
  have h₅ := length_afterFrame_le (firstFrame (afterFrame t))
  dsimp only [stepDot]
  split_ifs
  · omega
  · simp only [stD, List.length_append, length_delimit, length_addFixedAux]
    omega

private theorem polyStepDot : IsPolyTime stepDot := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hxs := hF
  have hys := hA.comp hF
  have haccL := (hA.comp hA).comp hF
  have haccR := (hA.comp hA).comp hA
  have hap := (hxs.comp hF).comp hF
  have han := (hxs.comp hF).comp hA
  have hyp := (hys.comp hF).comp hF
  have hyn := (hys.comp hF).comp hA
  have haccL' := polyAddFixed (polyAddFixed haccL (polyMulBits hap hyp)) (polyMulBits han hyn)
  have haccR' := polyAddFixed (polyAddFixed haccR (polyMulBits hap hyn)) (polyMulBits han hyp)
  exact polyIte (combine Bool.or (hxs.comp polyIsEmpty) (hys.comp polyIsEmpty))
    ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (hxs.comp hA) (polyPack (hys.comp hA) (polyPack haccL' haccR')))

private theorem stepDot_iterate {xs ys : List Bool} {a y : List (ℕ × ℕ)}
    (hx : bitDecode (α := List (ℕ × ℕ)) xs = some a)
    (hy : bitDecode (α := List (ℕ × ℕ)) ys = some y) (hlen : a.length = y.length) :
    ∀ (k : ℕ) (accL accR : List Bool), a.length ≤ k →
      bitsVal accL + dotPos a y < 2 ^ accL.length →
      bitsVal accR + dotNeg a y < 2 ^ accR.length →
      let res := stepDot^[k] (stD xs ys accL accR)
      bitsVal (firstFrame (afterFrame (afterFrame res))) = bitsVal accL + dotPos a y ∧
        bitsVal (afterFrame (afterFrame (afterFrame res))) = bitsVal accR + dotNeg a y := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some a at hx
  change (undelimitBlocks ys).bind (List.mapM bitDecode) = some y at hy
  obtain ⟨bx, hbx, hmx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨by_, hby, hmy⟩ := Option.bind_eq_some_iff.mp hy
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbx,
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hby]
  have hfx := List.mapM_eq_some_iff_forall₂.mp hmx
  have hfy := List.mapM_eq_some_iff_forall₂.mp hmy
  clear hx hy hbx hby hmx hmy
  induction hfx generalizing by_ y with
  | nil =>
    cases hfy with
    | nil =>
      intro k accL accR _ _ _
      have hfix : stepDot (stD [] [] accL accR) = stD [] [] accL accR := by simp [stepDot, stD]
      simp only [List.map_nil, List.flatten_nil]
      rw [Function.iterate_fixed hfix]
      simp [stD, dotPos, dotNeg]
    | cons _ _ => simp at hlen
  | @cons px pa bx a' hpa _ ih =>
    cases hfy with
    | nil => simp at hlen
    | @cons py pb by' y' hpb hfy' =>
      intro k accL accR hk hL hR
      cases k with
      | zero => simp at hk
      | succ k =>
        have hlen' : a'.length = y'.length := by simpa using hlen
        obtain ⟨hpa1, hpa2⟩ := decode_pair_fields hpa
        obtain ⟨hpb1, hpb2⟩ := decode_pair_fields hpb
        have epa1 : decodeNat (firstFrame px) = pa.1 := Option.some.inj hpa1
        have epa2 : decodeNat (afterFrame px) = pa.2 := Option.some.inj hpa2
        have epb1 : decodeNat (firstFrame py) = pb.1 := Option.some.inj hpb1
        have epb2 : decodeNat (afterFrame py) = pb.2 := Option.some.inj hpb2
        have hne1 : (delimit px ++ (bx.map delimit).flatten).isEmpty = false := by
          cases px <;> simp [delimit]
        have hne2 : (delimit py ++ (by'.map delimit).flatten).isEmpty = false := by
          cases py <;> simp [delimit]
        set accL₁ := addFixedAux false accL (mulBits (firstFrame px) (firstFrame py))
        set accL₂ := addFixedAux false accL₁ (mulBits (afterFrame px) (afterFrame py))
        set accR₁ := addFixedAux false accR (mulBits (firstFrame px) (afterFrame py))
        set accR₂ := addFixedAux false accR₁ (mulBits (afterFrame px) (firstFrame py))
        have hL_step : bitsVal accL₂ = bitsVal accL + (pa.1 * pb.1 + pa.2 * pb.2) := by
          have h1 : bitsVal accL + bitsVal (mulBits (firstFrame px) (firstFrame py)) +
              (false).toNat < 2 ^ accL.length := by
            rw [bitsVal_mulBits, epa1, epb1]
            simp only [dotPos, List.zip_cons_cons, List.map_cons, List.sum_cons] at hL
            simp; omega
          have hv1 : bitsVal accL₁ = bitsVal accL + pa.1 * pb.1 := by
            rw [bitsVal_addFixedAux false accL _ h1, bitsVal_mulBits, epa1, epb1]; simp
          have h2 : bitsVal accL₁ + bitsVal (mulBits (afterFrame px) (afterFrame py)) +
              (false).toNat < 2 ^ accL₁.length := by
            rw [hv1, length_addFixedAux, bitsVal_mulBits, epa2, epb2]
            simp only [dotPos, List.zip_cons_cons, List.map_cons, List.sum_cons] at hL
            simp; omega
          rw [bitsVal_addFixedAux false accL₁ _ h2, hv1, bitsVal_mulBits, epa2, epb2]
          simp; omega
        have hR_step : bitsVal accR₂ = bitsVal accR + (pa.1 * pb.2 + pa.2 * pb.1) := by
          have h1 : bitsVal accR + bitsVal (mulBits (firstFrame px) (afterFrame py)) +
              (false).toNat < 2 ^ accR.length := by
            rw [bitsVal_mulBits, epa1, epb2]
            simp only [dotNeg, List.zip_cons_cons, List.map_cons, List.sum_cons] at hR
            simp; omega
          have hv1 : bitsVal accR₁ = bitsVal accR + pa.1 * pb.2 := by
            rw [bitsVal_addFixedAux false accR _ h1, bitsVal_mulBits, epa1, epb2]; simp
          have h2 : bitsVal accR₁ + bitsVal (mulBits (afterFrame px) (firstFrame py)) +
              (false).toNat < 2 ^ accR₁.length := by
            rw [hv1, length_addFixedAux, bitsVal_mulBits, epa2, epb1]
            simp only [dotNeg, List.zip_cons_cons, List.map_cons, List.sum_cons] at hR
            simp; omega
          rw [bitsVal_addFixedAux false accR₁ _ h2, hv1, bitsVal_mulBits, epa2, epb1]
          simp; omega
        have hstep : stepDot (stD ((px :: bx).map delimit).flatten ((py :: by').map delimit).flatten
            accL accR) = stD (bx.map delimit).flatten (by'.map delimit).flatten accL₂ accR₂ := by
          simp only [List.map_cons, List.flatten_cons, stepDot, stD, firstFrame_delimit,
            afterFrame_delimit, hne1, hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            accL₂, accL₁, accR₂, accR₁]
        rw [Function.iterate_succ_apply, hstep]
        have hrec := ih hlen' by' hfy' k accL₂ accR₂ (by simp at hk; omega) (by
          rw [hL_step, length_addFixedAux, length_addFixedAux]
          simp only [dotPos, List.zip_cons_cons, List.map_cons, List.sum_cons] at hL ⊢
          omega) (by
          rw [hR_step, length_addFixedAux, length_addFixedAux]
          simp only [dotNeg, List.zip_cons_cons, List.map_cons, List.sum_cons] at hR ⊢
          omega)
        rw [hL_step, hR_step] at hrec
        simp only [dotPos, dotNeg, List.zip_cons_cons, List.map_cons, List.sum_cons] at hrec ⊢
        constructor <;> omega

private theorem dot_le_of_bounds {A Y : ℕ} :
    ∀ (a y : List (ℕ × ℕ)), (∀ p ∈ a, p.1 < A ∧ p.2 < A) → (∀ q ∈ y, q.1 < Y ∧ q.2 < Y) →
      dotPos a y ≤ a.length * (2 * A * Y) ∧ dotNeg a y ≤ a.length * (2 * A * Y)
  | [], _, _, _ => by simp [dotPos, dotNeg]
  | _ :: _, [], _, _ => by simp [dotPos, dotNeg]
  | p :: a, q :: y, ha, hy => by
    have hp := ha p (by simp)
    have hq := hy q (by simp)
    have ih := dot_le_of_bounds a y (fun r hr => ha r (by simp [hr]))
      (fun r hr => hy r (by simp [hr]))
    have h1 : p.1 * q.1 ≤ A * Y := Nat.mul_le_mul hp.1.le hq.1.le
    have h2 : p.2 * q.2 ≤ A * Y := Nat.mul_le_mul hp.2.le hq.2.le
    have h3 : p.1 * q.2 ≤ A * Y := Nat.mul_le_mul hp.1.le hq.2.le
    have h4 : p.2 * q.1 ≤ A * Y := Nat.mul_le_mul hp.2.le hq.1.le
    have hmul : 2 * A * Y = A * Y + A * Y := by ring
    simp only [dotPos, dotNeg, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul] at ih ⊢
    constructor <;> linarith

/-- Raw bitstring check of whether equation `e` is satisfied by certificate `c = (D, y)`. -/
private def eqSatInit (s : List Bool) : List Bool :=
  let c := firstFrame s
  let e := afterFrame s
  let d := firstFrame c
  let ys := afterFrame c
  let xs := firstFrame e
  let b := afterFrame e
  let bp := firstFrame b
  let bn := afterFrame b
  let z := List.replicate (s.length + 2) false
  stD xs ys (addFixedAux false z (mulBits bn d)) (addFixedAux false z (mulBits bp d))

private def eqSatRaw (c e : List Bool) : Bool :=
  let t := eqSatInit (delimit c ++ e)
  let res := stepDot^[(bitEncode t).length + 1] t
  decide (bitsVal (firstFrame (afterFrame (afterFrame res))) =
    bitsVal (afterFrame (afterFrame (afterFrame res))))

private theorem polyEqSatRaw : IsPolyTime fun s => eqSatRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hpack : IsPolyTime fun s => delimit (firstFrame s) ++ afterFrame s := polyPack hF hA
  have hzeros : IsPolyTime fun s : List Bool => List.replicate (s.length + 2) false := by
    have h := polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => [false, false]) ()
    convert h using 2 with s
    have haux (u : List Bool) :
        scan (fun (_ : Unit) _ => ((), [false])) (fun _ => [false, false]) () u =
          List.replicate (u.length + 2) false := by
      induction u with
      | nil => rfl
      | cons b u ih => simp [scan, ih, List.replicate_succ]
    exact (haux s).symm
  have hd := hF.comp hF
  have hys := hF.comp hA
  have hxs := hA.comp hF
  have hbp := (hA.comp hA).comp hF
  have hbn := (hA.comp hA).comp hA
  have hinit : IsPolyTime eqSatInit :=
    polyPack hxs (polyPack hys
      (polyPack (polyAddFixed hzeros (polyMulBits hbn hd))
        (polyAddFixed hzeros (polyMulBits hbp hd))))
  have hiter := IsPolyTime.iterate polyStepDot 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepDot t
    omega
  have hres := (hpack.comp hinit).comp hiter
  have hcmp := polyBitsEq (hres.comp ((hA.comp hA).comp hF)) (hres.comp ((hA.comp hA).comp hA))
  convert hcmp using 2 with s
  rfl

private theorem eqSatRaw_eq {c e : List Bool} {D : ℕ} {y a : List (ℕ × ℕ)} {β : ℕ × ℕ}
    (hc : bitDecode c = some (D, y)) (he : bitDecode e = some (a, β))
    (hlen : a.length = y.length) : eqSatRaw c e = eqSat D y (a, β) := by
  obtain ⟨dp, yp, rfl, hdp, hyp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hc
  obtain ⟨ap, bp, rfl, hap, hbp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts he
  have eD : decodeNat dp = D := Option.some.inj hdp
  obtain ⟨hbp1, hbp2⟩ := decode_pair_fields hbp
  have ebp1 : decodeNat (firstFrame bp) = β.1 := Option.some.inj hbp1
  have ebp2 : decodeNat (afterFrame bp) = β.2 := Option.some.inj hbp2
  set s := delimit (delimit dp ++ yp) ++ (delimit ap ++ bp)
  have hs_len : s.length = 4 * dp.length + 2 * yp.length + 2 * ap.length + bp.length + 4 := by
    simp only [s, List.length_append, length_delimit]; omega
  have ha_bd : ∀ p ∈ a, p.1 < 2 ^ ap.length ∧ p.2 < 2 ^ ap.length := by
    intro p hp
    obtain ⟨b, hb, hbl⟩ := exists_block_of_decode_list hap hp
    obtain ⟨h1, h2⟩ := pair_nat_lt_two_pow hb
    have hpow : 2 ^ b.length ≤ 2 ^ ap.length := Nat.pow_le_pow_right (by decide) hbl
    exact ⟨h1.trans_le hpow, h2.trans_le hpow⟩
  have hy_bd : ∀ q ∈ y, q.1 < 2 ^ yp.length ∧ q.2 < 2 ^ yp.length := by
    intro q hq
    obtain ⟨b, hb, hbl⟩ := exists_block_of_decode_list hyp hq
    obtain ⟨h1, h2⟩ := pair_nat_lt_two_pow hb
    have hpow : 2 ^ b.length ≤ 2 ^ yp.length := Nat.pow_le_pow_right (by decide) hbl
    exact ⟨h1.trans_le hpow, h2.trans_le hpow⟩
  obtain ⟨hdotP, hdotN⟩ := dot_le_of_bounds a y ha_bd hy_bd
  have hal : a.length < 2 ^ ap.length :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hap).trans_lt Nat.lt_two_pow_self
  have hdotP_lt : dotPos a y < 2 ^ s.length := by
    have hpos : 0 < 2 * 2 ^ ap.length * 2 ^ yp.length := by positivity
    have h1 : dotPos a y < 2 ^ ap.length * (2 * 2 ^ ap.length * 2 ^ yp.length) :=
      hdotP.trans_lt (Nat.mul_lt_mul_of_pos_right hal hpos)
    have h2 : 2 ^ ap.length * (2 * 2 ^ ap.length * 2 ^ yp.length) =
        2 ^ (2 * ap.length + yp.length + 1) := by
      rw [show 2 * ap.length + yp.length + 1 = ap.length + (1 + ap.length + yp.length) by omega,
        pow_add, pow_add, pow_add, pow_one]
    rw [h2] at h1
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hdotN_lt : dotNeg a y < 2 ^ s.length := by
    have hpos : 0 < 2 * 2 ^ ap.length * 2 ^ yp.length := by positivity
    have h1 : dotNeg a y < 2 ^ ap.length * (2 * 2 ^ ap.length * 2 ^ yp.length) :=
      hdotN.trans_lt (Nat.mul_lt_mul_of_pos_right hal hpos)
    have h2 : 2 ^ ap.length * (2 * 2 ^ ap.length * 2 ^ yp.length) =
        2 ^ (2 * ap.length + yp.length + 1) := by
      rw [show 2 * ap.length + yp.length + 1 = ap.length + (1 + ap.length + yp.length) by omega,
        pow_add, pow_add, pow_add, pow_one]
    rw [h2] at h1
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hβ1, hβ2⟩ := pair_nat_lt_two_pow hbp
  have hD_lt : D < 2 ^ (dp.length + 1) := eD ▸ decodeNat_lt_two_pow dp
  have hβ2D_lt : β.2 * D < 2 ^ s.length := by
    have h1 : β.2 * D < 2 ^ bp.length * 2 ^ (dp.length + 1) := by
      have ha1 : β.2 + 1 ≤ 2 ^ bp.length := hβ2
      have hb1 : D + 1 ≤ 2 ^ (dp.length + 1) := hD_lt
      nlinarith
    rw [← pow_add] at h1
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hβ1D_lt : β.1 * D < 2 ^ s.length := by
    have h1 : β.1 * D < 2 ^ bp.length * 2 ^ (dp.length + 1) := by
      have ha1 : β.1 + 1 ≤ 2 ^ bp.length := hβ1
      have hb1 : D + 1 ≤ 2 ^ (dp.length + 1) := hD_lt
      nlinarith
    rw [← pow_add] at h1
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  set z := List.replicate (s.length + 2) false
  have haccL₀_val : bitsVal (addFixedAux false z (mulBits (afterFrame bp) dp)) = β.2 * D := by
    have hlt : bitsVal z + bitsVal (mulBits (afterFrame bp) dp) + (false).toNat < 2 ^ z.length := by
      rw [bitsVal_replicate_false, bitsVal_mulBits, ebp2, eD, List.length_replicate]
      simp only [Bool.toNat_false, Nat.zero_add, Nat.add_zero]
      exact hβ2D_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [bitsVal_addFixedAux false z _ hlt, bitsVal_replicate_false, bitsVal_mulBits, ebp2, eD]
    simp
  have haccR₀_val : bitsVal (addFixedAux false z (mulBits (firstFrame bp) dp)) = β.1 * D := by
    have hlt : bitsVal z + bitsVal (mulBits (firstFrame bp) dp) + (false).toNat < 2 ^ z.length := by
      rw [bitsVal_replicate_false, bitsVal_mulBits, ebp1, eD, List.length_replicate]
      simp only [Bool.toNat_false, Nat.zero_add, Nat.add_zero]
      exact hβ1D_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [bitsVal_addFixedAux false z _ hlt, bitsVal_replicate_false, bitsVal_mulBits, ebp1, eD]
    simp
  have hinit : eqSatInit s =
      stD ap yp (addFixedAux false z (mulBits (afterFrame bp) dp))
        (addFixedAux false z (mulBits (firstFrame bp) dp)) := by
    simp only [eqSatInit, s, firstFrame_delimit, afterFrame_delimit, z]
  unfold eqSatRaw
  change decide (bitsVal (firstFrame (afterFrame (afterFrame
      (stepDot^[(bitEncode (eqSatInit s)).length + 1] (eqSatInit s))))) =
    bitsVal (afterFrame (afterFrame (afterFrame
      (stepDot^[(bitEncode (eqSatInit s)).length + 1] (eqSatInit s)))))) = _
  rw [hinit]
  have hstep := stepDot_iterate hap hyp hlen
    ((bitEncode (stD ap yp (addFixedAux false z (mulBits (afterFrame bp) dp))
      (addFixedAux false z (mulBits (firstFrame bp) dp)))).length + 1)
    (addFixedAux false z (mulBits (afterFrame bp) dp))
    (addFixedAux false z (mulBits (firstFrame bp) dp))
    (by
      have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hap
      rw [length_bitEncode_bits]
      simp only [stD, List.length_append, length_delimit]
      omega)
    (by
      rw [haccL₀_val, length_addFixedAux, List.length_replicate]
      have hpow : 2 ^ s.length + 2 ^ s.length < 2 ^ (s.length + 2) := by
        have hpos : 0 < 2 ^ s.length := Nat.two_pow_pos s.length
        rw [pow_add]
        omega
      omega)
    (by
      rw [haccR₀_val, length_addFixedAux, List.length_replicate]
      have hpow : 2 ^ s.length + 2 ^ s.length < 2 ^ (s.length + 2) := by
        have hpos : 0 < 2 ^ s.length := Nat.two_pow_pos s.length
        rw [pow_add]
        omega
      omega)
  dsimp only at hstep
  rw [hstep.1, hstep.2, haccL₀_val, haccR₀_val, eqSat]
  simp only [Nat.add_comm]

/-! ### Counting unsatisfied equations against the binary bound `K` -/

private def stU (c eqs acc : List Bool) : List Bool :=
  delimit c ++ (delimit eqs ++ acc)

private def stepU (s : List Bool) : List Bool :=
  let c := firstFrame s
  let r := afterFrame s
  let eqs := firstFrame r
  let acc := afterFrame r
  if eqs.isEmpty then s
  else
    let acc' := if eqSatRaw c (firstFrame eqs) then acc else false :: acc
    stU c (afterFrame eqs) acc'

private theorem length_stepU (s : List Bool) : (stepU s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_afterFrame_le (firstFrame (afterFrame s))
  dsimp only [stepU]
  by_cases h : (firstFrame (afterFrame s)).isEmpty = true
  · simp [h]
  · have h' : (firstFrame (afterFrame s)).isEmpty = false := by
      cases hc : (firstFrame (afterFrame s)).isEmpty <;> simp_all
    simp only [h', Bool.false_eq_true, ↓reduceIte, stU]
    split_ifs <;>
      simp only [List.length_append, length_delimit, List.length_cons] <;> omega

private theorem polyStepU : IsPolyTime stepU := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := hF
  have heqs := hA.comp hF
  have hacc := hA.comp hA
  have hsat : IsPolyTime fun s =>
      eqSatRaw (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    have h := (polyPack hc (heqs.comp hF)).comp polyEqSatRaw
    simpa [Function.comp_def] using h
  have hacc' := polyIte hsat hacc (polyAppend (polyConst [false]) hacc)
  exact polyIte (heqs.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack hc (polyPack (heqs.comp hA) hacc'))

private theorem stepU_iterate (c : List Bool) :
    ∀ (steps : ℕ) (bs : List (List Bool)) (acc : List Bool), bs.length ≤ steps →
      afterFrame (afterFrame (stepU^[steps] (stU c (bs.map delimit).flatten acc))) =
        List.replicate (bs.filter fun b => !eqSatRaw c b).length false ++ acc
  | 0, bs, acc, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [stU]
  | steps + 1, [], acc, _ => by
    have hfix : stepU (stU c [] acc) = stU c [] acc := by
      simp only [stepU, stU, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ↓reduceIte]
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_fixed hfix]
    simp [stU]
  | steps + 1, b :: bs, acc, h => by
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    rw [Function.iterate_succ_apply]
    have hstep : stepU (stU c ((b :: bs).map delimit).flatten acc) =
        stU c (bs.map delimit).flatten (if eqSatRaw c b then acc else false :: acc) := by
      simp only [List.map_cons, List.flatten_cons, stepU, stU, firstFrame_delimit,
        afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    cases hsat : eqSatRaw c b with
    | true =>
      simp only [↓reduceIte]
      rw [stepU_iterate c steps bs acc (by simp at h; omega)]
      simp [hsat]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [stepU_iterate c steps bs (false :: acc) (by simp at h; omega)]
      simp only [List.filter_cons, hsat, Bool.not_false, ↓reduceIte, List.length_cons,
        List.replicate_succ', List.append_assoc, List.singleton_append]

private def unsatMarks (c eqs : List Bool) : List Bool :=
  let t := stU c eqs []
  afterFrame (afterFrame (stepU^[(bitEncode t).length + 1] t))

private theorem polyUnsatMarks {c eqs : List Bool → List Bool} (hc : IsPolyTime c)
    (heqs : IsPolyTime eqs) : IsPolyTime fun s => unsatMarks (c s) (eqs s) := by
  have hinit : IsPolyTime fun s => stU (c s) (eqs s) [] :=
    polyPack hc (polyPack heqs (polyConst []))
  have hiter := IsPolyTime.iterate polyStepU 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepU t
    omega
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)

private def countUnsatLeRaw (c k eqs : List Bool) : Bool :=
  !frameLt k (unsatMarks c eqs)

private theorem polyCountUnsatLe {c k eqs : List Bool → List Bool} (hc : IsPolyTime c)
    (hk : IsPolyTime k) (heqs : IsPolyTime eqs) :
    IsPolyTime fun s => countUnsatLeRaw (c s) (k s) (eqs s) :=
  polyNotB (polyFrameLt hk (polyUnsatMarks hc heqs))

private theorem countUnsatLeRaw_decode {c k eqs : List Bool} {D K : ℕ} {y : List (ℕ × ℕ)}
    {es : List (List (ℕ × ℕ) × (ℕ × ℕ))}
    (hc : bitDecode c = some (D, y)) (hk : bitDecode k = some K)
    (heqs : bitDecode eqs = some es) (hrows : ∀ e ∈ es, e.1.length = y.length) :
    countUnsatLeRaw c k eqs = decide ((es.filter fun e => !eqSat D y e).length ≤ K) := by
  have eK : decodeNat k = K := Option.some.inj hk
  change (undelimitBlocks eqs).bind (List.mapM bitDecode) = some es at heqs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp heqs
  have hfl := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  have hmarks : unsatMarks c eqs =
      List.replicate (bs.filter fun b => !eqSatRaw c b).length false := by
    unfold unsatMarks
    rw [hfl, stepU_iterate]
    · simp
    · have hlen := Cslib.Complexity.PolynomialEncoding.blocks_length_le hb
      rw [length_bitEncode_bits]
      simp only [stU, List.length_append, length_delimit]
      rw [← hfl]
      omega
  have hfilt : (bs.filter fun b => !eqSatRaw c b).length =
      (es.filter fun e => !eqSat D y e).length := by
    clear hb hm hfl hk eK heqs hmarks
    induction hfa with
    | nil => rfl
    | @cons b e bs es hbe _ ih =>
      have hsat := eqSatRaw_eq hc hbe (hrows e (List.mem_cons_self ..))
      rw [List.filter_cons, List.filter_cons, hsat]
      have ih' := ih fun e' he' => hrows e' (List.mem_cons_of_mem e he')
      cases eqSat D y e <;> simp [ih']
  have hrep : ((List.replicate (es.filter fun e => !eqSat D y e).length ([] : List Bool)).map
      delimit).flatten = List.replicate (es.filter fun e => !eqSat D y e).length false := by
    simp [delimit]
  rw [countUnsatLeRaw, hmarks, hfilt, ← hrep, frameLt, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [List.length_replicate, eK, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt]

/-! ### Full verifier and membership in NP -/

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let r₁ := afterFrame x
  let eqs := firstFrame r₁
  let K := afterFrame r₁
  let D := firstFrame w
  let y := afterFrame w
  allF (fun N e => frameCountEq N (firstFrame e)) N eqs &&
    !K.isEmpty &&
    (frameLt K eqs || frameCountEq K eqs) &&
    !D.isEmpty &&
    frameCountEq N y &&
    countUnsatLeRaw w K eqs

/-- **Polynomial-time certificate verifier for UNSATISFYING LINEAR SUBSYSTEM.** Given a pair
$(x, w)$ of finite bit strings, this function checks that $x$ decodes under the canonical bitstring
encoding to a well-formed instance $(n, \mathrm{eqs}, K)$ (every equation row has length $n$ and
$0 < K \le |\mathrm{eqs}|$), that $w$ decodes under the canonical bitstring encoding to a pair
$(D, y)$ consisting of a positive natural number $D$ and a list $y$ of $n$ pairs of natural numbers
$(p_j, q_j)$ encoding the integer numerators $p_j - q_j$, and that the rational vector
$x_j = (p_j - q_j) / D$ leaves at most $K$ equations of $\mathrm{eqs}$ unsatisfied, evaluated in
cleared-denominator natural arithmetic using fixed-width binary loops. Undecodable bit strings,
malformed instances, and certificates with $D = 0$ or $|y| \neq n$ are rejected.

Source: derived here. -/
public def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

private theorem checkRaw_eq {x w : List Bool}
    {i : MinimumWeightSolutionToLinearEquationsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, eqs, K⟩ := i
  obtain ⟨D, y⟩ := c
  obtain ⟨hN, hr₁⟩ := decode_pair_fields hx
  obtain ⟨heqs, hK⟩ := decode_pair_fields hr₁
  obtain ⟨hD, hy⟩ := decode_pair_fields hw
  have eN : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have eD : decodeNat (firstFrame w) = D := Option.some.inj hD
  have hall : allF (fun N e => frameCountEq N (firstFrame e)) (firstFrame x)
      (firstFrame (afterFrame x)) = eqs.all fun e => decide (e.1.length = n) := by
    refine allF_decode heqs fun b e hb => ?_
    obtain ⟨hb1, -⟩ := decode_pair_fields hb
    rw [frameCountEq_decode hb1, eN]
  have hKpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [← eK, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, List.isEmpty_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  have hKle : (frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame (afterFrame x))) =
      decide (K ≤ eqs.length) := by
    rw [frameLt_decode heqs, frameCountEq_decode heqs, eK, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hDpos : (!(firstFrame w).isEmpty) = decide (0 < D) := by
    rw [← eD, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, List.isEmpty_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  have hy_eq : frameCountEq (firstFrame x) (afterFrame w) = decide (y.length = n) := by
    rw [frameCountEq_decode hy, eN]
  simp only [checkRaw, check, hall, hKpos, hKle, hDpos, hy_eq]
  cases hrows : eqs.all (fun e => decide (e.1.length = n))
  · simp
  cases hyl : decide (y.length = n)
  · simp
  simp only [Bool.true_and, Bool.and_true]
  have hrows' : ∀ e ∈ eqs, e.1.length = y.length := by
    intro e he
    have h1 : e.1.length = n := of_decide_eq_true ((List.all_eq_true.mp hrows) e he)
    have h2 : y.length = n := of_decide_eq_true hyl
    omega
  rw [countUnsatLeRaw_decode hw hK heqs hrows']

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have heqs := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hD := hW.comp hF
  have hy := hW.comp hA
  have h1 := polyAllF (P := fun N e => frameCountEq N (firstFrame e))
    (polyFrameCountEq hF (hA.comp hF)) hN heqs
  have h2 := polyNotB (hK.comp polyIsEmpty)
  have h3 := combine Bool.or (polyFrameLt hK heqs) (polyFrameCountEq hK heqs)
  have h4 := polyNotB (hD.comp polyIsEmpty)
  have h5 := polyFrameCountEq hN hy
  have h6 := polyCountUnsatLe hW hK heqs
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4) h5) h6

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable MinimumWeightSolutionToLinearEquationsInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod (polyDecodable_list hpair) hpair))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **Specification of the UNSATISFYING LINEAR SUBSYSTEM verifier.** For every pair $(x, w)$ of
finite bit strings, `verify (x, w)` is `true` if and only if $x$ decodes under the canonical
bitstring encoding to a well-formed instance $(n, \mathrm{eqs}, K)$ (every equation row has length
$n$ and $0 < K \le |\mathrm{eqs}|$), $w$ decodes under the canonical bitstring encoding to a pair
$(D, y)$ with $D \in \mathbb{N}$, $0 < D$, and $y$ a list of $n$ pairs of natural numbers
$(p_j, q_j)$ encoding the integer numerators $p_j - q_j$, and the rational vector
$x_j = (p_j - q_j) / D$ leaves at most $K$ equations of $\mathrm{eqs}$ unsatisfied.

Source: derived here. -/
public theorem verify_eq_true_iff (x w : List Bool) :
    verify (x, w) = true ↔
      ∃ (i : MinimumWeightSolutionToLinearEquationsInstance) (D : ℕ) (y : List (ℕ × ℕ)),
        bitDecode x = some i ∧ bitDecode w = some (D, y) ∧
        WellFormed i ∧ 0 < D ∧ y.length = i.1 ∧
        (i.2.1.filter fun e =>
          rowValue e.1 (fun j : Fin i.1 => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) ≠
            intOf e.2).length ≤ i.2.2 := by
  cases hx : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) x with
  | none => simp [verify, hx]
  | some i =>
    cases hw : bitDecode (α := Certificate) w with
    | none => simp [verify, hw]
    | some c =>
      obtain ⟨D, y⟩ := c
      obtain ⟨n, eqs, K⟩ := i
      simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw,
        Option.some.injEq]
      simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨⟨hrows, hKpos⟩, hKle⟩, hD⟩, hy⟩, hcnt⟩
        refine ⟨(n, eqs, K), D, y, rfl, rfl, ⟨hrows, hKpos, hKle⟩, hD, hy, ?_⟩
        have hfilt : (eqs.filter fun e =>
            rowValue e.1 (fun j : Fin n => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) ≠
              intOf e.2) = eqs.filter fun e => !eqSat D y e := by
          refine List.filter_congr fun e he => ?_
          have hiff := eqSat_iff hD (hrows e he) hy e.2
          cases hs : eqSat D y e
          · simp only [Bool.not_false, decide_eq_true_eq]
            intro heq
            have := hiff.mpr heq
            simp [hs] at this
          · simp only [Bool.not_true, decide_eq_false_iff_not]
            exact not_not.mpr (hiff.mp hs)
        rw [hfilt]
        exact hcnt
      · rintro ⟨i', D', y', hi', hdy', ⟨hrows, hKpos, hKle⟩, hD, hy, hcnt⟩
        cases hi'
        cases hdy'
        refine ⟨⟨⟨⟨⟨hrows, hKpos⟩, hKle⟩, hD⟩, hy⟩, ?_⟩
        have hfilt : (eqs.filter fun e =>
            rowValue e.1 (fun j : Fin n => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) ≠
              intOf e.2) = eqs.filter fun e => !eqSat D y e := by
          refine List.filter_congr fun e he => ?_
          have hiff := eqSat_iff hD (hrows e he) hy e.2
          cases hs : eqSat D y e
          · simp only [Bool.not_false, decide_eq_true_eq]
            intro heq
            have := hiff.mpr heq
            simp [hs] at this
          · simp only [Bool.not_true, decide_eq_false_iff_not]
            exact not_not.mpr (hiff.mp hs)
        rw [← hfilt]
        exact hcnt

/-- **UNSATISFYING LINEAR SUBSYSTEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unsatisfyingLinearSubsystem_mem_NP :
    unsatisfyingLinearSubsystemDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 250 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) x with
  | none => simp [unsatisfyingLinearSubsystemDec, hx, verify]
  | some i =>
    simp only [unsatisfyingLinearSubsystemDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hchk⟩ := exists_short_certificate hx hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using hlen
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode c), hchk]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem
