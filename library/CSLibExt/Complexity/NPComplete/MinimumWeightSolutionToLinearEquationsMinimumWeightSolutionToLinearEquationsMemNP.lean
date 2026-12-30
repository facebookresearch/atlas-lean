/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Minimum weight solution to linear equations belongs to NP

`minimumWeightSolutionToLinearEquations_mem_NP` proves NP membership for rational solutions
with a bound on the number of nonzero coordinates. For a nonempty system, a small rational
solution on the given support yields integer numerators and a common positive denominator.
The verifier checks the support size and the scaled equations. An empty system has a
constant-size certificate even when its binary-encoded dimension is large.

The problem is MP5 in M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide
to the Theory of NP-Completeness*, W. H. Freeman (1979).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open scoped BigOperators Matrix

private abbrev Instance := MinimumWeightSolutionToLinearEquationsInstance

private def signedPair (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

@[simp] private theorem intOf_signedPair (z : ℤ) : intOf (signedPair z) = z := by
  unfold intOf signedPair
  omega

private theorem instance_width (i : Instance) :
    let n := (bitEncode i).length
    i.2.1.length ≤ n ∧
    ∀ e ∈ i.2.1, e.1.length ≤ n ∧ |intOf e.2| ≤ (2 : ℤ) ^ n ∧
      ∀ a ∈ e.1, |intOf a| ≤ (2 : ℤ) ^ n := by
  let n := (bitEncode i).length
  have bound (a : ℕ × ℕ) (h : (bitEncode a).length ≤ n) : |intOf a| ≤ (2 : ℤ) ^ n := by
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at h
    have h₁ : (a.1 : ℤ) < 2 ^ n := by exact_mod_cast Nat.size_le.mp (show a.1.size ≤ n by omega)
    have h₂ : (a.2 : ℤ) < 2 ^ n := by exact_mod_cast Nat.size_le.mp (show a.2.size ≤ n by omega)
    rw [intOf, abs_le]
    omega
  have hl := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine ⟨(PolyRaw.length_le_encode_list _).trans hl, fun e he => ?_⟩
  have hr := (PolyRaw.length_encode_mem_le he).trans hl
  have ha := (PolyRaw.length_encode_fst_le e).trans hr
  exact ⟨(PolyRaw.length_le_encode_list _).trans ha,
    bound _ ((PolyRaw.length_encode_snd_le e).trans hr),
    fun _ h => bound _ ((PolyRaw.length_encode_mem_le h).trans ha)⟩

private def width {R : Type} [Semiring R] (n : R) : R := (n + 1) * (3 * n + 3) ^ 2

private theorem small_scaled {i : Instance} (hw : WellFormed i)
    (hm : i.1 ≤ (bitEncode i).length) (hf : MinimumWeightSolutionToLinearEquationsFeasible i) :
    ∃ (d : ℕ) (z : Fin i.1 → ℤ), 0 < d ∧ d < 2 ^ width (bitEncode i).length ∧
      (∀ j, (z j).natAbs < 2 ^ width (bitEncode i).length) ∧
      (Finset.univ.filter fun j => z j ≠ 0).card ≤ i.2.2 ∧
      ∀ e ∈ i.2.1, ∑ j : Fin i.1, intOf (e.1.getD j (0, 0)) * z j = intOf e.2 * (d : ℤ) := by
  classical
  let b := bitEncode i
  obtain ⟨y, hyc, hy⟩ := hf
  obtain ⟨hn, hb⟩ := instance_width i
  -- Fix signs before applying the nonnegative feasibility bound. Zero signs preserve sparsity.
  let s (j : Fin i.1) : ℤ := if y j < 0 then -1 else if y j = 0 then 0 else 1
  have hs (j : Fin i.1) : (s j : ℚ) * |y j| = y j := by
    unfold s
    split_ifs with h₁ h₂
    · simp [abs_of_neg h₁]
    · simp [h₂]
    · simp [abs_of_nonneg (le_of_not_gt h₁)]
  have hs₀ (j : Fin i.1) (hj : y j = 0) : s j = 0 := by simp [s, hj]
  have hs₁ (j : Fin i.1) : |s j| ≤ 1 := by unfold s; split_ifs <;> decide
  let A : Matrix (Fin i.2.1.length) (Fin i.1) ℤ :=
    Matrix.of fun k j => intOf ((i.2.1.get k).1.getD j (0, 0)) * s j
  let rhs (k : Fin i.2.1.length) := intOf (i.2.1.get k).2
  have hA (k : Fin i.2.1.length) (j : Fin i.1) : |A k j| ≤ (2 : ℤ) ^ b.length := by
    have he := (hb (i.2.1.get k) (List.get_mem ..)).2.2
    have hj : j.val < (i.2.1.get k).1.length := by
      rw [hw.1 _ (List.get_mem ..)]
      exact j.isLt
    change |intOf ((i.2.1.get k).1.getD j (0, 0)) * s j| ≤ _
    rw [abs_mul, List.getD_eq_getElem _ _ hj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hs₁ j)).trans
      (he _ (List.getElem_mem hj))
  have hr (k : Fin i.2.1.length) : |rhs k| ≤ (2 : ℤ) ^ b.length :=
    (hb _ (List.get_mem ..)).2.1
  have hAy : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => |(y j : ℝ)|) =
      fun k => (rhs k : ℝ) := by
    funext k
    have he := hy _ (List.get_mem i.2.1 k)
    have hr' : ∑ j : Fin i.1, (intOf ((i.2.1.get k).1.getD j (0, 0)) : ℝ) * (y j : ℝ) =
        (rhs k : ℝ) := by exact_mod_cast he
    rw [← hr']
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (s j : ℝ) * |(y j : ℝ)| = (y j : ℝ) := by exact_mod_cast hs j
    rw [mul_assoc, hj]
  obtain ⟨q, _, hq, hsize⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A rhs
      b.length hA hr (fun j => abs_nonneg _) hAy
  let B := (3 * b.length + 3) ^ 2
  have hB : (Fintype.card (Fin i.1) + Fintype.card (Fin i.2.1.length) + b.length + 2) ^ 2
      ≤ B := by
    simp only [Fintype.card_fin, B, b]
    exact Nat.pow_le_pow_left (by omega) _
  have hd (j : Fin i.1) : (q j).den < 2 ^ B :=
    Nat.size_le.mp ((hsize j).2.trans hB)
  have hnum (j : Fin i.1) : (q j).num.natAbs < 2 ^ B :=
    Nat.size_le.mp ((hsize j).1.trans hB)
  -- Clearing all denominators together keeps every row equation at the same scale.
  let d := ∏ j : Fin i.1, (q j).den
  let f (j : Fin i.1) := ∏ k ∈ (Finset.univ.erase j), (q k).den
  let z (j : Fin i.1) := s j * (f j : ℤ) * (q j).num
  have hpos (t : Finset (Fin i.1)) : 0 < ∏ j ∈ t, (q j).den :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => (q j).pos.ne')
  have hdpos : 0 < d := hpos Finset.univ
  have hdf (j : Fin i.1) : (q j).den * f j = d :=
    Finset.mul_prod_erase Finset.univ (fun k => (q k).den) (Finset.mem_univ j)
  have hprod (t : Finset (Fin i.1)) : ∏ j ∈ t, (q j).den ≤ 2 ^ (b.length * B) := by
    calc
      _ ≤ ∏ _ ∈ t, 2 ^ B := Finset.prod_le_prod fun j _ => (hd j).le
      _ = 2 ^ (t.card * B) := by rw [Finset.prod_const, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
        ((Finset.card_le_univ _).trans (by simpa using hm)))
  have hfz (j : Fin i.1) : (z j : ℚ) = (d : ℚ) * ((s j : ℚ) * q j) := by
    have he : (d : ℚ) = ((q j).den : ℚ) * (f j : ℚ) := by exact_mod_cast (hdf j).symm
    have hnz : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (q j).pos)
    have hmul : ((q j).den : ℚ) * q j = ((q j).num : ℚ) := by
      calc
        _ = ((q j).den : ℚ) * (((q j).num : ℚ) / ((q j).den : ℚ)) :=
          congrArg _ (Rat.num_div_den (q j)).symm
        _ = _ := by field_simp
    rw [he]
    push_cast [z]
    calc
      _ = (f j : ℚ) * (s j : ℚ) * ((q j).num : ℚ) := by ring
      _ = _ := by rw [← hmul]; ring
  have hzc : (Finset.univ.filter fun j => z j ≠ 0).card ≤ i.2.2 := by
    refine (Finset.card_le_card ?_).trans hyc
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun hh => hj (by simp [z, hs₀ j hh])
  refine ⟨d, z, hdpos, ?_, ?_, hzc, fun e he => ?_⟩
  · refine (hprod Finset.univ).trans_lt ?_
    apply Nat.pow_lt_pow_right (by decide)
    have hBp : 0 < B := by dsimp [B]; positivity
    change b.length * B < (b.length + 1) * B
    rw [Nat.add_mul, one_mul]
    omega
  · intro j
    have hsg : (s j).natAbs ≤ 1 := by
      have hp := hs₁ j
      rw [Int.abs_eq_natAbs] at hp
      exact_mod_cast hp
    have hfp : 0 < f j := hpos (Finset.univ.erase j)
    calc
      (z j).natAbs = (s j).natAbs * f j * (q j).num.natAbs := by simp [z, Int.natAbs_mul]
      _ ≤ f j * (q j).num.natAbs := by
        simpa using Nat.mul_le_mul_right ((q j).num.natAbs) (Nat.mul_le_mul_right (f j) hsg)
      _ < f j * 2 ^ B := Nat.mul_lt_mul_of_pos_left (hnum j) hfp
      _ ≤ 2 ^ (b.length * B) * 2 ^ B := Nat.mul_le_mul_right _ (hprod _)
      _ = _ := by rw [← pow_add, width, Nat.add_mul, one_mul]
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp he
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hk := congrFun hq k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Int.cast_mul] at hk
    simp only [hfz]
    rw [← hk, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [rhs]
    ring

/-! ## Checking the certificate -/

-- The verifier computes the indicators and products itself. Only a common denominator
-- and the signed numerators need to be supplied.
private abbrev Cert := ℕ × List (ℕ × ℕ)

private def posTerm (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := u.1.1 * u.2.1 + u.1.2 * u.2.2
private def negTerm (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := u.1.1 * u.2.2 + u.1.2 * u.2.1
private def indicator (z : ℕ × ℕ) : ℕ := if z.1 = z.2 then 0 else 1

-- Checking the numerator count inside the row test lets an empty system use no numerators.
private def check (i : Instance) (c : Cert) : Bool :=
  (i.2.1.all fun e => decide (e.1.length = i.1)) && decide (0 < i.2.2 ∧ i.2.2 ≤ i.1) &&
    decide (0 < c.1 ∧ (c.2.map indicator).sum ≤ i.2.2) &&
    i.2.1.all fun e =>
      let us := e.1.zip c.2
      decide (c.2.length = i.1 ∧
        (us.map posTerm).sum + e.2.2 * c.1 = (us.map negTerm).sum + e.2.1 * c.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : Instance × Cert => check z.1 z.2) := by
  unfold check indicator posTerm negTerm
  fun_prop

/-! ## Correctness and size of certificates -/

private theorem sum_indicators {m : ℕ} (z : Fin m → ℕ × ℕ) :
    ((List.ofFn z).map indicator).sum = (Finset.univ.filter fun j => intOf (z j) ≠ 0).card := by
  rw [List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (z j).1 = (z j).2
  · simp [indicator, intOf, h]
  · have hz : intOf (z j) ≠ 0 := by unfold intOf; omega
    simp [indicator, h, hz]

private theorem row_balance {m : ℕ} {as : List (ℕ × ℕ)} (ha : as.length = m)
    (z : Fin m → ℕ × ℕ) (rhs : ℕ × ℕ) (d : ℕ) :
    ((as.zip (List.ofFn z)).map posTerm).sum + rhs.2 * d =
      ((as.zip (List.ofFn z)).map negTerm).sum + rhs.1 * d ↔
    ∑ j : Fin m, intOf (as.getD j (0, 0)) * intOf (z j) = intOf rhs * (d : ℤ) := by
  let u (j : Fin m) := (as.getD j (0, 0), z j)
  have hu : as.zip (List.ofFn z) = List.ofFn u := by
    apply List.ext_getElem
    · simp [ha]
    intro j _ hk
    have hj : j < as.length := by simpa [ha] using hk
    simp only [List.getElem_zip, List.getElem_ofFn, u, List.getD_eq_getElem _ _ hj]
  simp only [hu, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have h : (∑ j, (posTerm (u j) : ℤ)) - ∑ j, (negTerm (u j) : ℤ) =
      ∑ j : Fin m, intOf (as.getD j (0, 0)) * intOf (z j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold intOf posTerm negTerm u
    push_cast
    ring
  have hr : intOf rhs * (d : ℤ) = (rhs.1 : ℤ) * d - (rhs.2 : ℤ) * d := by
    unfold intOf
    ring
  rw [← h, hr, sub_eq_sub_iff_add_eq_add, add_comm ((rhs.1 : ℤ) * d)]
  norm_cast

private theorem cert_sound {i : Instance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ MinimumWeightSolutionToLinearEquationsFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hd, hcount⟩, rows⟩ := h
  refine ⟨hw, ?_⟩
  by_cases he : i.2.1 = []
  · exact ⟨fun _ => 0, by simp, by simp [he]⟩
  obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil _ he
  have hlen := (rows e hem).1
  let z (j : Fin i.1) := c.2.getD j (0, 0)
  have hz : List.ofFn z = c.2 := by
    apply List.ext_getElem (by simp [hlen])
    intro j _ hj
    simp only [List.getElem_ofFn, z, List.getD_eq_getElem _ _ hj]
  have hdq : (c.1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  refine ⟨fun j => (intOf (z j) : ℚ) / (c.1 : ℚ), ?_, fun r hr => ?_⟩
  · rw [← hz, sum_indicators] at hcount
    simpa [div_ne_zero_iff, hdq] using hcount
  have hbal := (rows r hr).2
  rw [← hz] at hbal
  have hdot := (row_balance (hw.1 r hr) z r.2 c.1).mp hbal
  have hq : ∑ j : Fin i.1, (intOf (r.1.getD j (0, 0)) : ℚ) * (intOf (z j) : ℚ) =
      (intOf r.2 : ℚ) * (c.1 : ℚ) := by exact_mod_cast hdot
  simp_rw [← mul_div_assoc, ← Finset.sum_div, hq, mul_div_cancel_right₀ _ hdq]

private def certificateSpace {R : Type} [Semiring R] (n : R) : R :=
  2 * width n + 1 + n * (2 * (3 * width n + 1) + 1)

private theorem cert_complete {i : Instance} (hw : WellFormed i)
    (hf : MinimumWeightSolutionToLinearEquationsFeasible i) :
    ∃ c : Cert, check i c = true ∧
      (bitEncode c).length ≤ certificateSpace (bitEncode i).length := by
  let n := (bitEncode i).length
  by_cases he : i.2.1 = []
  · refine ⟨(1, []), ?_, ?_⟩
    · simp [check, he, hw.2.1, hw.2.2]
    · change 3 ≤ certificateSpace n
      have hp : 0 < width n := by unfold width; positivity
      unfold certificateSpace
      omega
  obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil _ he
  have hm : i.1 ≤ n := (hw.1 e hem).symm.le.trans ((instance_width i).2 e hem).1
  obtain ⟨d, z, hd, hd', hz, hweight, hrows⟩ := small_scaled hw hm hf
  let zs (j : Fin i.1) := signedPair (z j)
  refine ⟨(d, List.ofFn zs), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.length_ofFn,
      true_and, sum_indicators]
    refine ⟨⟨hw, hd, ?_⟩, fun r hr => ?_⟩
    · simpa only [zs, intOf_signedPair] using hweight
    · apply (row_balance (hw.1 r hr) zs r.2 d).mpr
      simpa only [zs, intOf_signedPair] using hrows r hr
  · rw [PolyRaw.length_encode_prod]
    refine Nat.add_le_add ?_ ((PolyRaw.length_encode_list_le (List.ofFn zs) (3 * width n + 1)
      ?_).trans (Nat.mul_le_mul_right _ (by simpa using hm)))
    · simp only [BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr hd')) 1
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hj : (z j).natAbs < 2 ^ width n := hz j
      have hp : (z j).toNat.size ≤ width n := Nat.size_le.mpr (by omega)
      have hn : (-(z j)).toNat.size ≤ width n := Nat.size_le.mpr (by omega)
      simp only [PolyRaw.length_encode_prod, zs, signedPair, BinaryNatEncoding.length_bitEncode]
      omega

/-- **MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumWeightSolutionToLinearEquations_mem_NP :
    minimumWeightSolutionToLinearEquationsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
    MinimumWeightSolutionToLinearEquationsFeasible i) ?_ ?_ ?_ ?_ ?_ polyCheck
    (fun _ _ => cert_sound) (certificateSpace Polynomial.X) ?_
  · repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  · repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [minimumWeightSolutionToLinearEquationsDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa only [certificateSpace, width, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X] using
      cert_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
