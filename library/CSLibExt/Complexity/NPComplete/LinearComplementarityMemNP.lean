/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LinearComplementarityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear complementarity belongs to NP

Fixing one zero in each complementary pair leaves one variable per column: either the
slack or the original variable. Apply the short rational witness theorem to this system,
then clear denominators. The certificate gives a positive denominator `d` and nonnegative
numerators `a` for `z`. The verifier checks `M a + d q ≥ 0` and `aⱼ = 0` or
`(M a + d q)ⱼ = 0` in every row by accumulating the two parts of the signed sums separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

open MetaMathlibExt BitstringEncoding
open scoped Matrix

private abbrev Pair := ℕ × ℕ
private abbrev Inst := LinearComplementarityInstance

private def diff (p : Pair) : ℤ := (p.1 : ℤ) - p.2

private def coeff (i : Inst) (z : Fin i.1 → ℚ) : Matrix (Fin i.1) (Fin i.1) ℤ :=
  Matrix.of fun r j => if z j = 0 then (if j = r then 1 else 0)
    else -diff ((i.2.1.getD r []).getD j (0, 0))

private def rhs (i : Inst) (r : Fin i.1) := diff (i.2.2.getD r (0, 0))

private theorem system_iff (i : Inst) (z y : Fin i.1 → ℚ) :
    (coeff i z).map (Int.cast : ℤ → ℚ) *ᵥ y = (fun r => (rhs i r : ℚ)) ↔
      ∀ r, slack i (fun j => if z j = 0 then 0 else y j) r = if z r = 0 then y r else 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro r
  have term (j : Fin i.1) : ((coeff i z r j : ℤ) : ℚ) * y j =
      (if j = r then (if z j = 0 then y j else 0) else 0) -
        entry i r j * (if z j = 0 then 0 else y j) := by
    by_cases h : z j = 0 <;> simp [coeff, h, entry, diff]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, term, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rhs, diff, Int.cast_sub, Int.cast_natCast,
    slack, qEntry]
  rw [sub_eq_iff_eq_add', eq_comm]

private theorem shortSolution {i : Inst} {B : ℕ}
    (hm : ∀ r j : Fin i.1, |diff ((i.2.1.getD r []).getD j (0, 0))| ≤ 2 ^ B)
    (hq : ∀ r, |rhs i r| ≤ 2 ^ B) (hf : LinearComplementarityFeasible i) :
    ∃ z : Fin i.1 → ℚ, (∀ j, 0 ≤ z j) ∧
      (∀ j, 0 ≤ slack i z j ∧ (z j = 0 ∨ slack i z j = 0)) ∧
      ∀ j, (z j).num.natAbs.size ≤ (i.1 + i.1 + B + 2) ^ 2 ∧
        (z j).den.size ≤ (i.1 + i.1 + B + 2) ^ 2 := by
  obtain ⟨z, hz, hw, he⟩ := hf
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hz j) (hw j))).mp he
  let x := fun j => if z j = 0 then slack i z j else z j
  have hx : 0 ≤ x := fun j => by dsimp [x]; split <;> first | exact hw j | exact hz j
  have hAx : (coeff i z).map (Int.cast : ℤ → ℚ) *ᵥ x = fun r => (rhs i r : ℚ) := by
    rw [system_iff, show (fun j => if z j = 0 then 0 else x j) = z by
      funext j; by_cases h : z j = 0 <;> simp [x, h]]
    intro r
    by_cases h : z r = 0
    · simp [x, h]
    · simpa [h] using (mul_eq_zero.mp (hc r (Finset.mem_univ _))).resolve_left h
  have hA (r j : Fin i.1) : |coeff i z r j| ≤ 2 ^ B := by
    simp only [coeff, Matrix.of_apply]
    split_ifs
    · simpa using (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := B))
    · simp
    · rw [abs_neg]; exact hm r j
  have hReal : (coeff i z).map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ)) =
      fun r => (rhs i r : ℝ) := by
    funext r
    simpa [Matrix.mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (congrFun hAx r)
  obtain ⟨y, hy, hAy, hs⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le
      (coeff i z) (rhs i) B hA hq (fun j => Rat.cast_nonneg.mpr (hx j)) hReal
  rw [system_iff] at hAy
  refine ⟨fun j => if z j = 0 then 0 else y j, ?_, ?_, ?_⟩
  · intro j; dsimp only; split <;> first | exact le_rfl | exact hy j
  · intro j
    rw [hAy]
    have h : 0 ≤ y j := hy j
    by_cases he : z j = 0 <;> simp [he, h]
  · intro j
    dsimp only
    split
    · have h : 1 ≤ (i.1 + i.1 + B + 2) ^ 2 := one_le_pow₀ (by omega)
      simpa using h
    · simpa using hs j

private theorem commonScale {n K : ℕ} (z : Fin n → ℚ) (hz : ∀ j, 0 ≤ z j)
    (hs : ∀ j, (z j).num.natAbs.size ≤ K ∧ (z j).den.size ≤ K) :
    ∃ (d : ℕ) (a : Fin n → ℕ), 0 < d ∧ (∀ j, (a j : ℚ) = z j * d) ∧
      d.size ≤ K * (n + 1) + 1 ∧ ∀ j, (a j).size ≤ K * (n + 1) + 1 := by
  let den := fun j => (z j).den
  have bound (s : Finset (Fin n)) : ∏ j ∈ s, den j ≤ 2 ^ (K * n) := by
    rw [pow_mul]
    exact (Finset.prod_le_pow_card s den (2 ^ K) (fun j _ =>
      (Nat.size_le.mp (hs j).2).le)).trans (Nat.pow_le_pow_right (by positivity)
        (by simpa using s.card_le_univ))
  refine ⟨∏ j, den j, fun j => (z j).num.natAbs * ∏ k ∈ Finset.univ.erase j, den k,
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => (z j).den_ne_zero)), ?_, ?_, ?_⟩
  · intro j
    rw [← Finset.mul_prod_erase _ den (Finset.mem_univ j), Nat.cast_mul, Nat.cast_mul,
      ← mul_assoc, show z j * (den j : ℚ) = (z j).num from Rat.mul_den_eq_num _]
    congr 1
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hz j))]
  · rw [Nat.size_le]
    exact (bound _).trans_lt (pow_lt_pow_right₀ (by decide) (by rw [mul_add, mul_one]; omega))
  · intro j
    rw [Nat.size_le, mul_add, mul_one, pow_succ, pow_add, mul_comm (2 ^ (K * n))]
    have h := Nat.mul_le_mul (Nat.size_le.mp (hs j).1).le (bound (Finset.univ.erase j))
    exact h.trans_lt (by
      have : 0 < 2 ^ K * 2 ^ (K * n) := by positivity
      omega)

/-! ### Scaled certificates -/

open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Attach the right-hand side to the numerator at the same index so a single
-- simultaneous scan of rows and certificate entries can check the equations.
private abbrev Record := ℕ × Pair
private abbrev Cert := ℕ × List Record

private def total (f : Pair → ℕ) (es : List Record) (row : List Pair) : ℕ :=
  ((es.zip row).map fun p => p.1.1 * f p.2).sum

private def rowOK (c : Cert) (e : Record) (row : List Pair) : Bool :=
  let p := total Prod.fst c.2 row + c.1 * e.2.1
  let m := total Prod.snd c.2 row + c.1 * e.2.2
  decide (m ≤ p) && (decide (e.1 = 0) || decide (p = m))

private def verify (x : Inst × Cert) : Bool :=
  let i := x.1
  let c := x.2
  decide (i.2.1.length = i.1) && i.2.1.all (fun row => decide (row.length = i.1)) &&
    decide (i.2.2.length = i.1) && decide (0 < c.1) && decide (c.2.length = i.1) &&
    (c.2.zip i.2.2).all (fun p => decide (p.1.2 = p.2)) &&
    (c.2.zip i.2.1).all (fun p => rowOK c p.1 p.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip in
private theorem polyVerify : PolyRaw verify := by
  unfold verify rowOK total
  fun_prop

private theorem verify_iff {i : Inst} {c : Cert} :
    verify (i, c) = true ↔ WellFormed i ∧ 0 < c.1 ∧ c.2.length = i.1 ∧
      (∀ j : Fin i.1, (c.2.getD j (0, 0, 0)).2 = i.2.2.getD j (0, 0)) ∧
      ∀ j : Fin i.1, rowOK c (c.2.getD j (0, 0, 0)) (i.2.1.getD j []) = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, WellFormed, and_assoc,
    List.all_eq_true (p := fun row : List Pair => decide (row.length = i.1))]
  refine and_congr_right fun hm => and_congr_right fun _ => and_congr_right fun hq =>
    and_congr_right fun _ => and_congr_right fun he => ?_
  rw [ListChecks.all_zip_eq_true_iff (0, 0, 0) (0, 0) (he.trans hq.symm),
    ListChecks.all_zip_eq_true_iff (0, 0, 0) [] (he.trans hm.symm)]
  simp only [he, Fin.forall_iff, decide_eq_true_eq]

private theorem total_eq {n : ℕ} {es : List Record} {row : List Pair} (he : es.length = n)
    (hr : row.length = n) (f : Pair → ℕ) :
    total f es row = ∑ j : Fin n, (es.getD j (0, 0, 0)).1 * f (row.getD j (0, 0)) := by
  unfold total
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [he, hr]
  · intro j hj hj'
    have hjn : j < n := by simpa using hj'
    have h₁ : j < es.length := by omega
    have h₂ : j < row.length := by omega
    simp [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]

private theorem rows_iff {i : Inst} {c : Cert} {z : Fin i.1 → ℚ}
    (hw : WellFormed i) (hd : 0 < c.1) (he : c.2.length = i.1)
    (hq : ∀ j : Fin i.1, (c.2.getD j (0, 0, 0)).2 = i.2.2.getD j (0, 0))
    (ha : ∀ j : Fin i.1, ((c.2.getD j (0, 0, 0)).1 : ℚ) = z j * c.1) :
    (∀ j : Fin i.1, rowOK c (c.2.getD j (0, 0, 0)) (i.2.1.getD j []) = true) ↔
      ∀ j, 0 ≤ slack i z j ∧ (z j = 0 ∨ slack i z j = 0) := by
  apply forall_congr'
  intro r
  let row := i.2.1.getD r []
  have hr : row.length = i.1 := by
    apply hw.2.1
    have h : r.val < i.2.1.length := by rw [hw.1]; exact r.isLt
    simp [row, List.getElem?_eq_getElem h]
  let q := i.2.2.getD r (0, 0)
  let p := total Prod.fst c.2 row + c.1 * q.1
  let m := total Prod.snd c.2 row + c.1 * q.2
  have hdiff : (p : ℚ) - m = slack i z r * c.1 := by
    simp only [p, m, total_eq he hr, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, ha,
      slack, qEntry, entry, add_mul, Finset.sum_mul, row, q]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have hd' : (0 : ℚ) < c.1 := by exact_mod_cast hd
  have h₁ : m ≤ p ↔ 0 ≤ slack i z r := by
    rw [← mul_nonneg_iff_of_pos_right hd', ← hdiff, sub_nonneg, Nat.cast_le]
  have h₂ : p = m ↔ slack i z r = 0 := by
    rw [← mul_eq_zero_iff_right hd'.ne', ← hdiff, sub_eq_zero, Nat.cast_inj]
  have h₃ : (c.2.getD r (0, 0, 0)).1 = 0 ↔ z r = 0 := by
    rw [← mul_eq_zero_iff_right hd'.ne', ← ha, Nat.cast_eq_zero]
  simp only [rowOK, hq r, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact and_congr h₁ (or_congr h₃ h₂)

private theorem sound {i : Inst} {c : Cert} (h : verify (i, c) = true) :
    WellFormed i ∧ LinearComplementarityFeasible i := by
  obtain ⟨hw, hd, he, hq, hr⟩ := verify_iff.mp h
  let z := fun j : Fin i.1 => ((c.2.getD j (0, 0, 0)).1 : ℚ) / c.1
  have hd' : (0 : ℚ) < c.1 := by exact_mod_cast hd
  have hz := (rows_iff (z := z) hw hd he hq
    (fun j => (div_mul_cancel₀ _ hd'.ne').symm)).mp hr
  refine ⟨hw, z, fun j => by unfold z; positivity, fun j => (hz j).1, ?_⟩
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr (hz j).2

/-! ### A short witness for each well-formed feasible instance -/

private theorem diff_bound {u : Pair} {B : ℕ} (h : (bitEncode u).length ≤ B) :
    |diff u| ≤ 2 ^ B := by
  rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h
  have hp : (u.1 : ℤ) < 2 ^ B := by
    exact_mod_cast Nat.size_le.mp (show u.1.size ≤ B by omega)
  have hm : (u.2 : ℤ) < 2 ^ B := by
    exact_mod_cast Nat.size_le.mp (show u.2.size ≤ B by omega)
  rw [diff, abs_sub_le_iff]
  omega

open PolyRaw in
private theorem complete {i : Inst} (hw : WellFormed i) (hf : LinearComplementarityFeasible i) :
    ∃ c : Cert, verify (i, c) = true ∧
      (bitEncode c).length ≤ 100 * ((bitEncode i).length + 1) ^ 4 := by
  let N := (bitEncode i).length
  have hm := (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have hq := (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hlen : i.1 ≤ N := hw.1.ge.trans ((length_le_encode_list _).trans hm)
  have hq' (r : Fin i.1) : (bitEncode (i.2.2.getD r (0, 0))).length ≤ N + 1 :=
    (length_encode_getD_le _ _ _).trans (Nat.add_le_add hq (by decide))
  have hm' (r j : Fin i.1) :
      (bitEncode ((i.2.1.getD r []).getD j (0, 0))).length ≤ N + 1 := by
    have hrow := length_encode_getD_le i.2.1 r []
    rw [encode_nil, List.length_nil, Nat.add_zero] at hrow
    exact (length_encode_getD_le _ _ _).trans (Nat.add_le_add (hrow.trans hm) (by decide))
  obtain ⟨z, hz, hr, hs⟩ := shortSolution (fun r j => diff_bound (hm' r j))
    (fun r => diff_bound (hq' r)) hf
  obtain ⟨d, a, hd, ha, hd', ha'⟩ := commonScale z hz hs
  let es := List.ofFn fun j : Fin i.1 => (a j, i.2.2.getD j (0, 0))
  have he : es.length = i.1 := List.length_ofFn
  have eh (j : Fin i.1) : es.getD j (0, 0, 0) = (a j, i.2.2.getD j (0, 0)) := by
    simp [es]
  have eq (j : Fin i.1) : (es.getD j (0, 0, 0)).2 = i.2.2.getD j (0, 0) :=
    congrArg Prod.snd (eh j)
  refine ⟨(d, es), verify_iff.mpr ⟨hw, hd, he, eq, ?_⟩, ?_⟩
  · refine (rows_iff (c := (d, es)) (z := z) hw hd he eq ?_).mpr hr
    intro j
    simpa only [eh] using ha j
  · let K := (N + N + (N + 1) + 2) ^ 2 * (N + 1) + 1
    have hK : (i.1 + i.1 + (N + 1) + 2) ^ 2 * (i.1 + 1) + 1 ≤ K := by
      unfold K
      gcongr
    have hes := length_encode_list_le es (2 * K + 1 + (N + 1)) fun e hu => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      rw [length_encode_prod, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (by dsimp; gcongr; exact (ha' j).trans hK) (hq' j)
    rw [length_encode_prod, BinaryNatEncoding.length_bitEncode]
    calc
      _ ≤ 2 * K + 1 + N * (2 * (2 * K + 1 + (N + 1)) + 1) :=
        Nat.add_le_add (by dsimp; gcongr; exact hd'.trans hK)
          (hes.trans (Nat.mul_le_mul_right _ (he.le.trans hlen)))
      _ ≤ 100 * (N + 1) ^ 4 := by
        unfold K
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 4)]

/-- **LINEAR COMPLEMENTARITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem linearComplementarity_mem_NP :
    linearComplementarityDec ∈ Cslib.Complexity.NP := by
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hp' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ LinearComplementarityFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list hp)) (polyCanonical_list hp)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list hp')) (polyDecodable_list hp')))
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat hp)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hp')))
    ?_ polyVerify (fun _ _ => sound) (Polynomial.C 100 * (Polynomial.X + 1) ^ 4) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [linearComplementarityDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.LinearComplementarity
