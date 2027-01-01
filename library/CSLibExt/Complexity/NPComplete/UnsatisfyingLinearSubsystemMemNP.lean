/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# UNSATISFYING LINEAR SUBSYSTEM belongs to NP

A certificate `(D, y)` represents a rational vector: when `D > 0` and `y` has one pair
`(p, q)` per variable, that coordinate is `(p - q) / D`. For a row of the same length,
`eqSat_iff` clears the denominator and moves negative terms across the equality, so the
check needs only natural-number arithmetic.

* `verify` rejects failed decodes and runs `check` on the decoded instance and certificate.
  `verify_eq_true_iff` characterizes acceptance in terms of the rational vector.
* `exists_short_certificate`: for a well-formed, feasible instance `i`, split a solution on the
  satisfied subsystem into nonnegative parts and apply
  `MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_abs_le`. The witness built
  this way passes `check` and has encoded length at most `250 * (L + 1) ^ 4`, where `L` is the
  length of the canonical encoding of `i`.
* `sumFixed_eq` shows that the fixed-width binary sums in the two dot-product loops agree
  with ordinary natural-number sums for every list of terms. `polyCheck` uses this equality
  to prove polynomial time on canonical encodings.
* `unsatisfyingLinearSubsystem_mem_NP` uses `mem_NP_of_polyRaw` to handle arbitrary input
  strings, including noncanonical encodings.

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
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

open scoped Matrix
open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Decoded certificates and soundness -/

/-- A certificate: a common positive denominator `D` and the `n` integer numerators `y`. -/
private abbrev Certificate := ℕ × List (ℕ × ℕ)

-- Each dot-product loop uses a fixed-width binary accumulator. Allow one carry bit per term.
private def sumFixed (l : List ℕ) : ℕ :=
  let width := (l.map fun n => n.size + 1).sum
  (l.map (BitVec.ofNat width)).sum.toNat

private theorem sumFixed_eq (l : List ℕ) : sumFixed l = l.sum := by
  have hsum (l : List ℕ) (w : ℕ) : (l.map (BitVec.ofNat w)).sum = BitVec.ofNat w l.sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, BitVec.ofNat_add]
  have hwidth : l.sum.size ≤ (l.map fun n => n.size + 1).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h := PolyRaw.length_encode_add_le a l.sum
      simp only [BinaryNatEncoding.length_bitEncode, List.map_cons, List.sum_cons] at h ⊢
      omega
  simp only [sumFixed, hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.size_le.mp hwidth)]

/-- For each `((u, v), (p, q))` in the zip of `a` and `y`, add `u * p + v * q`. -/
private def dotPos (a y : List (ℕ × ℕ)) : ℕ :=
  sumFixed ((a.zip y).map fun p => p.1.1 * p.2.1 + p.1.2 * p.2.2)

/-- For each `((u, v), (p, q))` in the zip of `a` and `y`, add `u * q + v * p`. -/
private def dotNeg (a y : List (ℕ × ℕ)) : ℕ :=
  sumFixed ((a.zip y).map fun p => p.1.1 * p.2.2 + p.1.2 * p.2.1)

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
    simp [dotPos, dotNeg, sumFixed_eq]
  | (ap, an) :: a, (yp, yn) :: y, ha, hy => by
    cases n with
    | zero => simp at ha
    | succ n =>
      have ha' : a.length = n := by simpa using ha
      have hy' : y.length = n := by simpa using hy
      have ih := dotPos_sub_dotNeg a y ha' hy'
      rw [Fin.sum_univ_succ]
      simp only [dotPos, dotNeg, sumFixed_eq, List.zip_cons_cons, List.map_cons, List.sum_cons,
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

private theorem check_iff (i : MinimumWeightSolutionToLinearEquationsInstance) (D : ℕ)
    (y : List (ℕ × ℕ)) :
    check i (D, y) = true ↔ WellFormed i ∧ 0 < D ∧ y.length = i.1 ∧
      (i.2.1.filter fun e =>
        rowValue e.1 (fun j : Fin i.1 => (intOf (y.getD j (0, 0)) : ℚ) / (D : ℚ)) ≠
          intOf e.2).length ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun hrows => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hD => and_congr_right fun hy => ?_
  apply iff_of_eq
  congr 2
  refine List.filter_congr fun e he => ?_
  rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
  exact not_congr (eqSat_iff hD (hrows e he) hy e.2)

/-! ### Size bounds for the canonical encoding and existence of a short witness -/

private theorem instance_entry_bounds {i : MinimumWeightSolutionToLinearEquationsInstance}
    (hw : WellFormed i) :
    i.1 ≤ (bitEncode i).length ∧ i.2.1.length ≤ (bitEncode i).length ∧
      ∀ e ∈ i.2.1, (∀ p ∈ e.1, |intOf p| ≤ (2 : ℤ) ^ (bitEncode i).length) ∧
        |intOf e.2| ≤ (2 : ℤ) ^ (bitEncode i).length := by
  have heqs := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hrow (e) (he : e ∈ i.2.1) := (PolyRaw.length_encode_mem_le he).trans heqs
  have hentry (p : ℕ × ℕ) (hp : (bitEncode p).length ≤ (bitEncode i).length) :
      |intOf p| ≤ (2 : ℤ) ^ (bitEncode i).length := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length] at hp
    have h₁ : (p.1 : ℤ) < (2 : ℤ) ^ (bitEncode i).length := by
      exact_mod_cast (Nat.size_le.mp (by omega : p.1.size ≤ (bitEncode i).length))
    have h₂ : (p.2 : ℤ) < (2 : ℤ) ^ (bitEncode i).length := by
      exact_mod_cast (Nat.size_le.mp (by omega : p.2.size ≤ (bitEncode i).length))
    rw [intOf, abs_le]
    constructor <;> omega
  refine ⟨?_, (PolyRaw.length_le_encode_list _).trans heqs, fun e he => ?_⟩
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil i.2.1
      (List.ne_nil_of_length_pos (hw.2.1.trans_le hw.2.2))
    rw [← hw.1 e he]
    exact (PolyRaw.length_le_encode_list e.1).trans
      ((PolyRaw.length_encode_fst_le e).trans (hrow e he))
  · exact ⟨fun p hp => hentry p ((PolyRaw.length_encode_mem_le hp).trans
      ((PolyRaw.length_encode_fst_le e).trans (hrow e he))),
      hentry e.2 ((PolyRaw.length_encode_snd_le e).trans (hrow e he))⟩

private theorem exists_short_certificate {i : MinimumWeightSolutionToLinearEquationsInstance}
    (hw : WellFormed i) (hf : UnsatisfyingLinearSubsystemFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (bitEncode c).length ≤ 250 * ((bitEncode i).length + 1) ^ 4 := by
  classical
  obtain ⟨n, eqs, K⟩ := i
  obtain ⟨hn, hm, hentries⟩ := instance_entry_bounds hw
  set X := (bitEncode (n, eqs, K)).length
  obtain ⟨x₀, hx₀⟩ := hf
  let S := eqs.filter fun e => decide (rowValue e.1 x₀ = (intOf e.2 : ℚ))
  have hS_le : S.length ≤ X := (List.length_filter_le _ _).trans hm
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
  have hA_bd : ∀ k s, |A k s| ≤ (2 : ℤ) ^ X := by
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
  have hb_bd : ∀ k, |b k| ≤ (2 : ℤ) ^ X := fun k =>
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
      A b X hA_bd hb_bd hxr0 hAxr
  have hcard_ι : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
  have hcard_κ : Fintype.card (Fin S.length) = S.length := by simp
  set E : ℕ := (2 * n) * (2 * n + S.length + 2 * X) with hE_def
  have hF_le : (Fintype.card (Fin n ⊕ Fin n)).factorial *
      (Fintype.card (Fin S.length) * 4 ^ X + 1) ^ Fintype.card (Fin n ⊕ Fin n) ≤ 2 ^ E := by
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
  refine ⟨(D, y), hcheck, ?_⟩
  have hyl := PolyRaw.length_encode_list_le y (3 * (30 * (X + 1) ^ 3 + 1) + 1) fun p hp => by
    obtain ⟨h₁, h₂⟩ := hy_size p hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  rw [hy_len] at hyl
  have := hyl.trans (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hn))
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-! ### Polynomial-time verification and membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : MinimumWeightSolutionToLinearEquationsInstance × Certificate =>
      check z.1 z.2) := by
  simp only [check, eqSat, dotPos, dotNeg, sumFixed_eq]
  fun_prop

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
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => check i c
  | _, _ => false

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
      simp [verify, hx, hw, check_iff]

/-- **UNSATISFYING LINEAR SUBSYSTEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unsatisfyingLinearSubsystem_mem_NP :
    unsatisfyingLinearSubsystemDec ∈ Cslib.Complexity.NP := by
  classical
  have hpair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hpair' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hlist := polyCanonical_list hpair
  have hlist' := polyDecodable_list hpair'
  have heqs := polyCanonical_list (polyCanonical_prod hlist hpair)
  have heqs' := polyDecodable_list (polyDecodable_prod hlist' hpair')
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod heqs polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod heqs' polyDecodable_nat))
    (polyCanonical_prod polyCanonical_nat hlist) (polyDecodable_prod polyDecodable_nat hlist')
    (P := fun i => WellFormed i ∧ UnsatisfyingLinearSubsystemFeasible i) ?_ polyCheck ?_
    (Polynomial.C 250 * (Polynomial.X + 1) ^ 4) ?_
  · intro x
    cases hx : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) x <;>
      simp [unsatisfyingLinearSubsystemDec, hx]
  · rintro i ⟨D, y⟩ h
    obtain ⟨hw, -, -, hcnt⟩ := (check_iff i D y).mp h
    exact ⟨hw, _, hcnt⟩
  · rintro i ⟨hw, hf⟩
    simpa using exists_short_certificate hw hf

end MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem
