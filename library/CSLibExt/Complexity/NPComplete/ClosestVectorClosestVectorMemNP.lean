/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ClosestVectorDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# CLOSEST VECTOR PROBLEM belongs to NP

The verifier checks the input dimensions and positive radius, a scaled right inverse with
nonzero scale, and the squared distance from the target to the lattice point given by the
coefficients. It computes the sums directly from the decoded lists. For a well-formed instance
and integer coefficients satisfying the distance inequality, the determinant and adjugate supply
the scale and matrix. The encoded length of this witness is at most a polynomial in the length
of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClosestVector

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open scoped BigOperators

private abbrev IntegerCode := ℕ × ℕ

private def code (z : ℤ) : IntegerCode := (z.toNat, (-z).toNat)

@[simp] private theorem intOf_code (z : ℤ) : intOf (code z) = z := by
  unfold code intOf
  omega

private theorem abs_intOf_lt {p : IntegerCode} {m : ℕ}
    (h₁ : p.1 < 2 ^ m) (h₂ : p.2 < 2 ^ m) :
    |intOf p| < (2 : ℤ) ^ m := by
  have h₁' : (p.1 : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast h₁
  have h₂' : (p.2 : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast h₂
  rw [abs_lt]
  unfold intOf
  omega

private theorem det_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : n ≤ 2 ^ m) (hA : ∀ a b, |A a b| ≤ (2 : ℤ) ^ m) :
    |A.det| ≤ (2 : ℤ) ^ (2 * m * n) := by
  calc
    |A.det| ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ j, A (σ j) j| := by
      rw [Matrix.det_apply']
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℤ) ^ (m * n) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod, Equiv.Perm.sign_abs, one_mul, pow_mul]
      have hp := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ => (2 : ℤ) ^ m)
        (fun j _ => abs_nonneg (A (σ j) j)) (fun j _ => hA _ _)
      simpa using hp
    _ ≤ (2 : ℤ) ^ (2 * m * n) := by
      have hf : n.factorial ≤ (2 ^ m) ^ n :=
        (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        two_mul, add_mul, pow_add]
      have h : (n.factorial : ℤ) ≤ (2 : ℤ) ^ (m * n) := by
        rw [pow_mul]
        exact_mod_cast hf
      exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem adjugate_bound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : n ≤ 2 ^ m) (hA : ∀ a b, |A a b| ≤ (2 : ℤ) ^ m) (i j : Fin n) :
    |A.adjugate i j| ≤ (2 : ℤ) ^ (2 * m * n) := by
  rw [Matrix.adjugate_apply]
  apply det_bound _ hn
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split
    · rw [abs_one]
      exact one_le_pow₀ (by decide)
    · rw [abs_zero]
      positivity
  · rw [Matrix.updateRow_ne h]
    exact hA _ _

private theorem det_ne_zero_of_scaled_right_inverse {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (h : A * B = d • (1 : Matrix (Fin n) (Fin n) ℤ)) (hd : d ≠ 0) : A.det ≠ 0 := by
  intro hz
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at he
  exact (pow_ne_zero _ hd) he.symm

private theorem abs_vecMul_bound {n a b c : ℕ} {u : Fin n → ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hn : n ≤ 2 ^ c)
    (hu : ∀ j, |u j| ≤ (2 : ℤ) ^ a) (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ b)
    (j : Fin n) : |Matrix.vecMul u A j| ≤ (2 : ℤ) ^ (c + (a + b)) := by
  rw [Matrix.vecMul, dotProduct]
  calc
    |∑ i, u i * A i j| ≤ ∑ i, |u i * A i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 : ℤ) ^ (a + b) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, pow_add]
      exact mul_le_mul (hu i) (hA i j) (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℤ) ^ (c + (a + b)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn' : (n : ℤ) ≤ (2 : ℤ) ^ c := by exact_mod_cast hn
      simpa only [pow_add] using mul_le_mul_of_nonneg_right hn'
        (pow_nonneg (by decide : (0 : ℤ) ≤ 2) (a + b))

private theorem lattice_point_bound (i : ClosestVectorInstance) (x : Fin (dim i) → ℤ) (m : ℕ)
    (hb : ∀ j, |target i j| ≤ (2 : ℤ) ^ m) (hK : (i.2.2 : ℤ) ≤ (2 : ℤ) ^ m)
    (hx : ∑ j, (Matrix.vecMul x (basisMatrix i) j - target i j) ^ 2 ≤ (i.2.2 : ℤ) ^ 2)
    (j : Fin (dim i)) : |Matrix.vecMul x (basisMatrix i) j| ≤ (2 : ℤ) ^ (m + 1) := by
  have hj := (Finset.single_le_sum (f := fun t =>
    (Matrix.vecMul x (basisMatrix i) t - target i t) ^ 2)
    (fun t _ => sq_nonneg _) (Finset.mem_univ j)).trans hx
  have hdist : |Matrix.vecMul x (basisMatrix i) j - target i j| ≤ (i.2.2 : ℤ) := by
    rw [abs_le]
    constructor <;> by_contra! h <;> nlinarith
  have htri := abs_add_le (Matrix.vecMul x (basisMatrix i) j - target i j) (target i j)
  rw [sub_add_cancel] at htri
  rw [pow_succ]
  linarith [hb j]

private theorem coefficient_bound {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {x : Fin n → ℤ} (hn : n ≤ 2 ^ m) (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ m)
    (hd : A.det ≠ 0) (hv : ∀ j, |Matrix.vecMul x A j| ≤ (2 : ℤ) ^ (m + 1))
    (j : Fin n) : |x j| ≤ (2 : ℤ) ^ (m + (m + 1 + 2 * m * n)) := by
  have he := abs_vecMul_bound hn hv (adjugate_bound A hn hA) j
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at he
  change |A.det * x j| ≤ _ at he
  rw [abs_mul] at he
  have hd' : 1 ≤ |A.det| := by
    have := abs_pos.mpr hd
    omega
  calc
    |x j| = 1 * |x j| := (one_mul _).symm
    _ ≤ |A.det| * |x j| := mul_le_mul_of_nonneg_right hd' (abs_nonneg _)
    _ ≤ _ := he

/-! ### Checking a decoded certificate -/

-- The proposed scale, coefficients and scaled right inverse. The verifier reads
-- missing entries as zero and ignores entries beyond the input dimension.
private abbrev Certificate := IntegerCode × List IntegerCode × List (List IntegerCode)

private def subZ (a b : IntegerCode) : IntegerCode := (a.1 + b.2, a.2 + b.1)

private def mulZ (a b : IntegerCode) : IntegerCode :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def sumZ (xs : List IntegerCode) : IntegerCode :=
  ((xs.map Prod.fst).sum, (xs.map Prod.snd).sum)

private theorem intOf_subZ (a b : IntegerCode) : intOf (subZ a b) = intOf a - intOf b := by
  simp [subZ, intOf]
  ring

private theorem intOf_mulZ (a b : IntegerCode) : intOf (mulZ a b) = intOf a * intOf b := by
  simp [mulZ, intOf]
  ring

private theorem intOf_sumZ (n : ℕ) (f : ℕ → IntegerCode) :
    intOf (sumZ ((List.range n).map f)) = ∑ j : Fin n, intOf (f j) := by
  rw [← List.map_coe_finRange_eq_range]
  simp only [sumZ, intOf, List.map_map, ← Fin.sum_univ_def, Function.comp_apply]
  push_cast
  rw [Finset.sum_sub_distrib]

private def eqZ (a b : IntegerCode) : Bool := decide (a.1 + b.2 = a.2 + b.1)

private def withinRadius (s : IntegerCode) (r : ℕ) : Bool := decide (s.1 ≤ r * r + s.2)

private def check (i : ClosestVectorInstance) (w : Certificate) : Bool :=
  let indices := List.range (dim i)
  let entry (j k : ℕ) := (i.1.getD j []).getD k (0, 0)
  let inverse (j k : ℕ) := (w.2.2.getD j []).getD k (0, 0)
  let point (j : ℕ) := sumZ (indices.map fun k => mulZ (w.2.1.getD k (0, 0)) (entry k j))
  (i.1.all fun row => decide (row.length = dim i)) && decide (i.2.1.length = dim i) &&
    decide (0 < i.2.2) && !eqZ w.1 (0, 0) &&
    (indices.all fun j => indices.all fun k =>
      eqZ (sumZ (indices.map fun l => mulZ (entry j l) (inverse l k)))
        (if j = k then w.1 else (0, 0))) &&
    withinRadius (sumZ (indices.map fun j =>
      let e := subZ (point j) (i.2.1.getD j (0, 0))
      mulZ e e)) i.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : ClosestVectorInstance × Certificate =>
    check z.1 z.2) := by
  dsimp only [check, dim, eqZ, withinRadius, sumZ, mulZ, subZ]
  fun_prop

private def readVector {n : ℕ} (xs : List IntegerCode) (j : Fin n) : ℤ :=
  intOf (xs.getD j (0, 0))

private def readMatrix {n : ℕ} (rows : List (List IntegerCode)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k => readVector (rows.getD j []) k

private theorem check_iff (i : ClosestVectorInstance) (w : Certificate) :
    check i w = true ↔
      (∀ row ∈ i.1, row.length = dim i) ∧ i.2.1.length = dim i ∧ 0 < i.2.2 ∧
      intOf w.1 ≠ 0 ∧ basisMatrix i * readMatrix w.2.2 = intOf w.1 • 1 ∧
      ∑ j, (Matrix.vecMul (readVector w.2.1) (basisMatrix i) j - target i j) ^ 2 ≤
        (i.2.2 : ℤ) ^ 2 := by
  have allIndices (p : ℕ → Bool) : (List.range (dim i)).all p = true ↔
      ∀ j : Fin (dim i), p j = true := by simp [List.all_eq_true, Fin.forall_iff]
  have eq (a b : IntegerCode) : eqZ a b = true ↔ intOf a = intOf b := by
    simp only [eqZ, decide_eq_true_eq, intOf]
    omega
  have le (s : IntegerCode) (r : ℕ) : withinRadius s r = true ↔ intOf s ≤ (r : ℤ) ^ 2 := by
    rw [withinRadius, decide_eq_true_eq, intOf, sub_le_iff_le_add, pow_two]
    exact_mod_cast Iff.rfl
  have zero : intOf (0, 0) = 0 := rfl
  simp only [check, Bool.and_eq_true, and_assoc, allIndices, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eq, le, intOf_sumZ, intOf_mulZ, intOf_subZ,
    apply_ite intOf, zero, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.ext_iff, Matrix.vecMul, dotProduct,
    basisMatrix, readMatrix, readVector, target, Matrix.of_apply, pow_two]

private theorem sound (i : ClosestVectorInstance) (w : Certificate) (h : check i w = true) :
    WellFormed i ∧ ClosestVectorFeasible i := by
  obtain ⟨hr, hb, hk, hd, hinv, hx⟩ := (check_iff i w).mp h
  exact ⟨⟨hr, det_ne_zero_of_scaled_right_inverse hinv hd, hb, hk⟩, readVector w.2.1, hx⟩

private def vectorCode {n : ℕ} (v : Fin n → ℤ) := List.ofFn fun j => code (v j)

private def certificate (i : ClosestVectorInstance) (x : Fin (dim i) → ℤ) : Certificate :=
  let A := basisMatrix i
  (code A.det, vectorCode x, List.ofFn fun j => vectorCode (A.adjugate j))

private theorem complete {i : ClosestVectorInstance} (hw : WellFormed i) {x : Fin (dim i) → ℤ}
    (hx : ∑ j, (Matrix.vecMul x (basisMatrix i) j - target i j) ^ 2 ≤ (i.2.2 : ℤ) ^ 2) :
    check i (certificate i x) = true := by
  have hv (v : Fin (dim i) → ℤ) : readVector (vectorCode v) = v := by
    funext j
    simp [readVector, vectorCode, List.getD_eq_getElem?_getD]
  have ha : readMatrix (List.ofFn fun j => vectorCode ((basisMatrix i).adjugate j)) =
      (basisMatrix i).adjugate := by
    ext j k
    simp [readMatrix, List.getD_eq_getElem?_getD, hv]
  rw [check_iff]
  simp only [certificate, intOf_code, ha, hv]
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2, hw.2.1, Matrix.mul_adjugate _, hx⟩

/-! ### Encoding length of the witness constructed for a yes-instance -/

private theorem encoded_abs_bound {z : ℤ} {e : ℕ} (h : |z| ≤ (2 : ℤ) ^ e) :
    (bitEncode (code z)).length ≤ 3 * (e + 1) + 1 := by
  have hpow : |z| < (2 : ℤ) ^ (e + 1) := by
    rw [pow_succ]
    have : (0 : ℤ) < 2 ^ e := by positivity
    omega
  have hsize (a : ℤ) (ha : |a| < (2 : ℤ) ^ (e + 1)) : a.toNat.size ≤ e + 1 := by
    rw [Nat.size_le]
    have ht : (0 : ℤ) < 2 ^ (e + 1) := by positivity
    rw [abs_lt] at ha
    exact_mod_cast (show (a.toNat : ℤ) < 2 ^ (e + 1) by omega)
  have h₁ := hsize z hpow
  have h₂ := hsize (-z) (by rwa [abs_neg])
  simp only [BinaryNatEncoding.bitEncode_pair_nat_length, code]
  omega

private noncomputable def certificateBound : Polynomial ℕ :=
  let m := Polynomial.X + 1
  let e := m + (m + 1 + 2 * m * m)
  let l := 3 * (e + 1) + 1
  let t := m * (2 * l + 1)
  2 * l + 1 + (2 * t + 1 + m * (2 * t + 1))

private theorem certificate_length {i : ClosestVectorInstance} (hw : WellFormed i)
    {x : Fin (dim i) → ℤ}
    (hx : ∑ j, (Matrix.vecMul x (basisMatrix i) j - target i j) ^ 2 ≤ (i.2.2 : ℤ) ^ 2) :
    (bitEncode (certificate i x)).length ≤ certificateBound.eval (bitEncode i).length := by
  let m := (bitEncode i).length + 1
  let e := m + (m + 1 + 2 * m * m)
  let l := 3 * (e + 1) + 1
  let t := m * (2 * l + 1)
  let A := basisMatrix i
  have hm := PolyRaw.length_encode_fst_le i
  have hb := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hk := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hn : dim i ≤ m := (PolyRaw.length_le_encode_list i.1).trans (hm.trans (Nat.le_succ _))
  have hpow : dim i ≤ 2 ^ m := hn.trans Nat.lt_two_pow_self.le
  have hentry (v : List IntegerCode) (hv : (bitEncode v).length ≤ (bitEncode i).length)
      (j : ℕ) : |intOf (v.getD j (0, 0))| ≤ (2 : ℤ) ^ m := by
    have h := PolyRaw.length_encode_getD_le v j (0, 0)
    have hzero : (bitEncode ((0, 0) : IntegerCode)).length = 1 := rfl
    rw [BinaryNatEncoding.bitEncode_pair_nat_length, hzero] at h
    apply le_of_lt
    apply abs_intOf_lt <;> rw [← Nat.size_le] <;> dsimp [m] <;> omega
  have hA (j k : Fin (dim i)) : |A j k| ≤ (2 : ℤ) ^ m := by
    refine hentry (i.1.getD j []) ?_ k
    rw [List.getD_eq_getElem _ _ (show j.val < i.1.length from j.isLt)]
    exact (PolyRaw.length_encode_mem_le (List.getElem_mem _)).trans hm
  have hK : (i.2.2 : ℤ) ≤ (2 : ℤ) ^ m := by
    rw [BinaryNatEncoding.length_bitEncode] at hk
    exact_mod_cast (Nat.size_le.mp (hk.trans (Nat.le_succ _))).le
  have hv := lattice_point_bound i x m (fun j => hentry _ hb j) hK hx
  have hc := coefficient_bound hpow hA hw.2.1 hv
  have he : m + (m + 1 + 2 * m * dim i) ≤ e := by
    have := Nat.mul_le_mul_left (2 * m) hn
    dsimp [e]
    omega
  have hd : (2 : ℤ) ^ (2 * m * dim i) ≤ 2 ^ e := pow_le_pow_right₀ (by decide) (by omega)
  have hl := encoded_abs_bound ((det_bound A hpow hA).trans hd)
  have hvec (v : Fin (dim i) → ℤ) (h : ∀ j, |v j| ≤ (2 : ℤ) ^ e) :
      (bitEncode (vectorCode v)).length ≤ t := by
    refine (PolyRaw.length_encode_list_le _ l ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact List.forall_mem_ofFn_iff.mpr fun j => encoded_abs_bound (h j)
    · simpa [vectorCode] using hn
  have hxlen := hvec x fun j => (hc j).trans (pow_le_pow_right₀ (by decide) he)
  have halen : (bitEncode (List.ofFn fun j => vectorCode (A.adjugate j))).length ≤
      m * (2 * t + 1) := by
    refine (PolyRaw.length_encode_list_le _ t ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact List.forall_mem_ofFn_iff.mpr fun j => hvec _ fun k =>
        (adjugate_bound A hpow hA j k).trans hd
    · simpa using hn
  have h := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hxlen) 1) halen)
  simpa [certificate, certificateBound, PolyRaw.length_encode_prod, A, m, e, l, t] using h

/-- **CLOSEST VECTOR PROBLEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem closestVector_mem_NP :
    closestVectorDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have d := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cv := polyCanonical_list c
  have dv := polyDecodable_list d
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ClosestVectorFeasible i)
    (polyCanonical_prod (polyCanonical_list cv) (polyCanonical_prod cv polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list dv) (polyDecodable_prod dv polyDecodable_nat))
    (polyCanonical_prod c (polyCanonical_prod cv (polyCanonical_list cv)))
    (polyDecodable_prod d (polyDecodable_prod dv (polyDecodable_list dv)))
    ?_ polyCheck sound certificateBound ?_
  · intro p
    cases h : bitDecode (α := ClosestVectorInstance) p <;> simp [closestVectorDec, h]
  · rintro i ⟨hw, x, hx⟩
    exact ⟨certificate i x, complete hw hx, certificate_length hw hx⟩

end MetaMathlibExt.Complexity.NPComplete.ClosestVector
