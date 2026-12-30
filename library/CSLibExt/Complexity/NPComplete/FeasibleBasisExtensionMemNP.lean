/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeasibleBasisExtensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Ring

/-!
# FEASIBLE BASIS EXTENSION belongs to NP

The certificate pairs each selected column index with a row of an integer matrix `N`.
For a nonzero integer `d` the verifier checks `N B = d I` and `(N a) d ≥ 0`, using only
signed dot products and comparisons. The determinant and adjugate supply short witnesses;
the verifier does not compute them. All loops range over explicit lists, not binary dimensions.

The proof of polynomial-time summation uses the first output field of the PARTITION reduction,
as in `CSLibExt.Complexity.NPComplete.UnboundedKnapsackMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop PolyRaw
open Cslib.Complexity.PolyTimeKit DecodedInputTests
open Decoded (listSize pairSize list_bound pair_bound)

private abbrev Inst := FeasibleBasisExtensionInstance
private abbrev Z := ℕ × ℕ
private abbrev Row := List Z
private abbrev Entry := ℕ × Row
private abbrev Cert := Z × List Entry

/-! ### Signed arithmetic on pairs -/

private def times (x y : Z) : Z :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private theorem val_times (x y : Z) : intVal (times x y) = intVal x * intVal y := by
  simp only [times, intVal, Nat.cast_add, Nat.cast_mul]
  ring

private def dot (u v : Row) : Z :=
  let ps := (u.zip v).map fun p => times p.1 p.2
  ((ps.map Prod.fst).sum, (ps.map Prod.snd).sum)

private theorem val_dot {m : ℕ} {u v : Row} (hu : u.length = m) (hv : v.length = m) :
    intVal (dot u v) = ∑ k : Fin m, intVal (u.getD k (0, 0)) * intVal (v.getD k (0, 0)) := by
  let f (k : Fin m) := times (u.getD k (0, 0)) (v.getD k (0, 0))
  have he : ((u.zip v).map fun p => times p.1 p.2) = List.ofFn f := by
    apply List.ext_getElem
    · simp [hu, hv]
    · intro k _ hk
      have h : k < m := by simpa using hk
      rw [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      simp only [f, List.getD_eq_getElem u _ (hu.symm ▸ h), List.getD_eq_getElem v _ (hv.symm ▸ h)]
  simp only [dot, he, List.map_ofFn, intVal, List.sum_ofFn, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => val_times _ _

private theorem polyTimes : PolyRaw (fun p : Z × Z => times p.1 p.2) :=
  pair (natAdd (natMul (comp fst fst) (comp snd fst)) (natMul (comp fst snd) (comp snd snd)))
    (natAdd (natMul (comp fst fst) (comp snd snd)) (natMul (comp fst snd) (comp snd fst)))

private theorem polySum : PolyRaw (fun l : List ℕ => l.sum) := by
  refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
    fun l => ?_⟩
  simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]

private theorem polyDot : PolyRaw (fun p : Row × Row => dot p.1 p.2) := by
  have hp : PolyRaw (fun p : Row × Row => (p.1.zip p.2).map fun t => times t.1 t.2) :=
    listMap (f := fun _ t => times t.1 t.2) zip (comp snd polyTimes)
  exact pair (comp (listMap (f := fun _ t => t.1) hp (comp snd fst)) polySum)
    (comp (listMap (f := fun _ t => t.2) hp (comp snd snd)) polySum)

private theorem polyEqual : PolyRaw (fun p : Z × Z => decide (intVal p.1 = intVal p.2)) := by
  have h : PolyRaw (fun p : Z × Z => decide (p.1.1 + p.2.2 = p.2.1 + p.1.2)) :=
    comp (pair (natAdd (comp fst fst) (comp snd snd)) (natAdd (comp snd fst) (comp fst snd))) natEq
  refine h.congr fun p => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, intVal, intVal,
    sub_eq_sub_iff_add_eq_add]
  norm_cast

private theorem polyNonneg : PolyRaw (fun z : Z => decide (0 ≤ intVal z)) := by
  refine (PolyRaw.ite natLt (const false) (const true)).congr fun z => ?_
  rw [Bool.eq_iff_iff]
  simp [intVal, sub_nonneg]

/-! ### Operations on the lists in the instance and the certificate -/

private def column (a : List Row) (j : ℕ) : Row := a.map fun r => r.getD j (0, 0)

private theorem polyColumn : PolyRaw (fun p : List Row × ℕ => column p.1 p.2) := by
  unfold column
  fun_prop

private def shape (i : Inst) : Bool :=
  decide (i.2.2.1.length = i.1) && i.2.2.1.all (fun r => decide (r.length = i.2.1)) &&
    decide (i.1 < i.2.1) && decide (i.2.2.2.1.length = i.1) && decide i.2.2.2.2.Nodup &&
    i.2.2.2.2.all (fun j => decide (j < i.2.1)) && decide (i.2.2.2.2.length < i.1)

private theorem shape_iff (i : Inst) : shape i = true ↔ WellFormed i := by
  simp only [shape, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private def covers (s js : List ℕ) : Bool :=
  s.all fun j => !(js.all fun k => !decide (k = j))

-- Since the selected columns are distinct, equality of their labels picks out the diagonal
-- of `N B`. Thus each row can be checked without maintaining a position counter.
private def rowTest (i : Inst) (c : Cert) (e : Entry) : Bool :=
  decide (e.1 < i.2.1) && decide (e.2.length = i.1) &&
    decide (0 ≤ intVal (times (dot e.2 i.2.2.2.1) c.1)) &&
    c.2.all fun t => decide (intVal (dot e.2 (column i.2.2.1 t.1)) =
      intVal (if decide (e.1 = t.1) then c.1 else (0, 0)))

private def selection (p : Inst × Cert) : Bool :=
  let js := p.2.2.map Prod.fst
  shape p.1 && decide (p.2.2.length = p.1.1) && decide js.Nodup && covers p.1.2.2.2.2 js

private def check (p : Inst × Cert) : Bool :=
  selection p && !decide (intVal p.2.1 = intVal (0, 0)) && p.2.2.all (rowTest p.1 p.2)

private theorem polyRowTest : PolyRaw fun p : (Inst × Cert) × Entry =>
    rowTest p.1.1 p.1.2 p.2 := by
  have hi : PolyRaw (fun p : (Inst × Cert) × Entry => p.1.1) := comp fst fst
  have hc : PolyRaw (fun p : (Inst × Cert) × Entry => p.1.2) := comp fst snd
  have hj : PolyRaw (fun p : (Inst × Cert) × Entry => p.2.1) := snd_fst
  have hr : PolyRaw (fun p : (Inst × Cert) × Entry => p.2.2) := snd_snd
  have ha := comp hi (comp snd_snd fst)
  have hb := comp hi (comp snd_snd snd_fst)
  have hd := comp hc fst
  have hcol := comp (pair (comp (fst (β := Entry)) ha) snd_fst) polyColumn
  have ht := PolyRaw.ite (comp (pair (comp (fst (β := Entry)) hj) snd_fst) natEq)
    (comp fst hd) (const (0, 0))
  have hprod := comp (pair (comp (pair (comp fst hr) hcol) polyDot) ht) polyEqual
  have hp := all_comp (p := fun p t => decide (intVal (dot p.2.2 (column p.1.1.2.2.1 t.1)) =
    intVal (if decide (p.2.1 = t.1) then p.1.2.1 else (0, 0)))) (comp hc snd) hprod
  have hsign := comp (comp (pair (comp (pair hr hb) polyDot) hd) polyTimes) polyNonneg
  have hl := comp (pair (comp hr PolyRaw.length) (comp hi fst)) natEq
  have hn := comp (pair hj (comp hi snd_fst)) natLt
  exact boolOp Bool.and (boolOp Bool.and (boolOp Bool.and hn hl) hsign) hp

private theorem polySelection : PolyRaw selection := by
  have nd (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, List.dedup_eq_self]
  unfold selection shape covers
  simp only [nd]
  fun_prop

private theorem polyCheck : PolyRaw check := by
  have hz : PolyRaw (fun p : Inst × Cert => decide (intVal p.2.1 = intVal (0, 0))) :=
    comp (pair snd_fst (const (0, 0))) polyEqual
  have hr := all_comp (p := fun (p : Inst × Cert) => rowTest p.1 p.2) snd_snd polyRowTest
  exact and_comp (and_comp polySelection (not_comp hz)) hr

/-! ### Correctness of the scaled inverse test -/

private theorem check_iff (i : Inst) (d : Z) (l : List Entry) :
    check (i, d, l) = true ↔ WellFormed i ∧ l.length = i.1 ∧ (l.map Prod.fst).Nodup ∧
      (∀ j ∈ i.2.2.2.2, j ∈ l.map Prod.fst) ∧ intVal d ≠ 0 ∧
      ∀ e ∈ l, rowTest i (d, l) e = true := by
  have hz : intVal (0, 0) = 0 := by simp [intVal]
  have hc (s js : List ℕ) : covers s js = true ↔ ∀ j ∈ s, j ∈ js := by
    simp [covers, List.all_eq_false]
  simp only [check, selection, Bool.and_eq_true, shape_iff, decide_eq_true_eq, hc, hz,
    Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, and_assoc, ne_eq]

private def rowsMat {m : ℕ} (f : Fin m → Entry) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun k r => intVal ((f k).2.getD r (0, 0))

private theorem rowTest_iff {i : Inst} (hi : WellFormed i) {d : Z} {f : Fin i.1 → Entry}
    {σ : Fin i.1 → Fin i.2.1} (hinj : Function.Injective σ)
    (hs : ∀ j, (f j).1 = (σ j).val) (hl : ∀ j, (f j).2.length = i.1) :
    (∀ k, rowTest i (d, List.ofFn f) (f k) = true) ↔
      (∀ k, 0 ≤ (rowsMat f).mulVec (vecA i) k * intVal d) ∧
      rowsMat f * (matA i).submatrix id σ = intVal d • (1 : Matrix (Fin i.1) (Fin i.1) ℚ) := by
  have hcol (j : Fin i.1) : (column i.2.2.1 (σ j).val).length = i.1 := by
    rw [column, List.length_map, hi.1]
  have he (k j : Fin i.1) : intVal (dot (f k).2 (column i.2.2.1 (f j).1)) =
      (rowsMat f * (matA i).submatrix id σ) k j := by
    rw [hs, val_dot (hl k) (hcol j), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := List.getD_map i.2.2.1 [] (n := r.val) (fun a => a.getD (σ j) (0, 0))
    change (column i.2.2.1 (σ j).val).getD r (0, 0) = _ at h
    rw [h]
    rfl
  have ht (k j : Fin i.1) : intVal (if decide ((f k).1 = (f j).1) then d else (0, 0)) =
      (intVal d • (1 : Matrix (Fin i.1) (Fin i.1) ℚ)) k j := by
    simp only [hs, decide_eq_true_eq, Fin.val_inj, hinj.eq_iff, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split <;> simp [intVal]
  have hv (k : Fin i.1) : intVal (dot (f k).2 i.2.2.2.1) = (rowsMat f).mulVec (vecA i) k :=
    val_dot (hl k) hi.2.2.2.1
  have hb (k : Fin i.1) : (f k).1 < i.2.1 := hs k ▸ (σ k).isLt
  simp only [decide_eq_true_eq] at ht
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq, hb, hl, true_and, val_times, hv,
    List.all_eq_true, List.forall_mem_ofFn_iff, he, ht, forall_and, ← Matrix.ext_iff]

private theorem scaled {m : ℕ} {B N : Matrix (Fin m) (Fin m) ℚ} {d : ℚ}
    (hd : d ≠ 0) (h : N * B = d • (1 : Matrix (Fin m) (Fin m) ℚ)) (a : Fin m → ℚ) :
    B.det ≠ 0 ∧ ((∀ k, 0 ≤ N.mulVec a k * d) ↔ ∀ k, 0 ≤ B⁻¹.mulVec a k) := by
  have hinv : (d⁻¹ • N) * B = 1 := by rw [Matrix.smul_mul, h, inv_smul_smul₀ hd]
  refine ⟨(Matrix.isUnit_det_of_left_inverse hinv).ne_zero, ?_⟩
  rw [Matrix.inv_eq_left_inv hinv, Matrix.smul_mulVec]
  exact forall_congr' fun k => by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_nonneg_iff, mul_nonneg_iff]

private theorem sound {i : Inst} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ FeasibleBasisExtensionFeasible i := by
  obtain ⟨d, l⟩ := c
  obtain ⟨hi, hlen, hn, hc, hd, hr⟩ := (check_iff i d l).mp h
  let f : Fin i.1 → Entry := fun k => l.get (k.cast hlen.symm)
  have he : l = List.ofFn f := (List.ofFn_get l).symm.trans (List.ofFn_congr hlen l.get)
  rw [he, List.map_ofFn, List.nodup_ofFn] at hn
  rw [he, List.map_ofFn] at hc
  rw [he] at hr
  have ht (k : Fin i.1) := hr (f k) (List.mem_ofFn.mpr ⟨k, rfl⟩)
  have hb (k : Fin i.1) : (f k).1 < i.2.1 ∧ (f k).2.length = i.1 := by
    have hk := ht k
    simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1.1
  let σ : Fin i.1 → Fin i.2.1 := fun k => ⟨(f k).1, (hb k).1⟩
  have hinj : Function.Injective σ := fun _ _ h => hn (congrArg Fin.val h)
  obtain ⟨hv, hm⟩ := (rowTest_iff (f := f) hi hinj (fun _ => rfl) (fun k => (hb k).2)).mp ht
  obtain ⟨hdet, hfeas⟩ := scaled hd hm (vecA i)
  exact ⟨hi, σ, hinj, fun j hj => List.mem_ofFn.mp (hc j hj), hdet, hfeas.mp hv⟩

private def signed (z : ℤ) : Z := (z.toNat, (-z).toNat)

private theorem val_signed (z : ℤ) : intVal (signed z) = (z : ℚ) := by
  unfold intVal signed
  exact_mod_cast Int.toNat_sub_toNat_neg z

private def basis (i : Inst) (σ : Fin i.1 → Fin i.2.1) : Matrix (Fin i.1) (Fin i.1) ℤ :=
  Matrix.of fun r j =>
    let z := (i.2.2.1.getD r []).getD (σ j) (0, 0)
    (z.1 : ℤ) - z.2

private def witness (i : Inst) (σ : Fin i.1 → Fin i.2.1) : Cert :=
  let B := basis i σ
  (signed B.det, List.ofFn fun k => ((σ k).val, List.ofFn fun r => signed (B.adjugate k r)))

private theorem complete {i : Inst} (hi : WellFormed i) {σ : Fin i.1 → Fin i.2.1}
    (hinj : Function.Injective σ) (hc : ∀ j ∈ i.2.2.2.2, ∃ k, (σ k).val = j)
    (hdet : ((matA i).submatrix id σ).det ≠ 0)
    (hv : ∀ k, 0 ≤ Matrix.mulVec ((matA i).submatrix id σ)⁻¹ (vecA i) k) :
    check (i, witness i σ) = true := by
  let B := basis i σ
  let d := signed B.det
  let f (k : Fin i.1) : Entry := ((σ k).val, List.ofFn fun r => signed (B.adjugate k r))
  have hB : (Int.castRingHom ℚ).mapMatrix B = (matA i).submatrix id σ := by
    ext r j
    change ((B r j : ℤ) : ℚ) = _
    simp [B, basis, matA, intVal]
  have hd : intVal d = ((matA i).submatrix id σ).det := by
    rw [← hB, ← RingHom.map_det]
    exact val_signed _
  have hN : rowsMat f = ((matA i).submatrix id σ).adjugate := by
    rw [← hB, ← RingHom.map_adjugate]
    ext k r
    change intVal ((List.ofFn fun t => signed (B.adjugate k t)).getD r (0, 0)) =
      (B.adjugate k r : ℚ)
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, val_signed]
  change check (i, d, List.ofFn f) = true
  rw [check_iff, List.map_ofFn, List.nodup_ofFn]
  refine ⟨hi, List.length_ofFn, fun _ _ h => hinj (Fin.ext h),
    fun j hj => List.mem_ofFn.mpr (hc j hj), hd.symm ▸ hdet, ?_⟩
  have ht : ∀ k, rowTest i (d, List.ofFn f) (f k) = true := by
    rw [rowTest_iff (f := f) hi hinj (fun _ => rfl) (fun _ => List.length_ofFn), hN, hd]
    have hm := Matrix.adjugate_mul ((matA i).submatrix id σ)
    exact ⟨(scaled hdet hm (vecA i)).2.mpr hv, hm⟩
  intro e he
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
  exact ht k

/-! ### Bit bounds for the determinant and the entries of the adjugate -/

private theorem basis_bounds {i : Inst} (hi : WellFormed i) (σ : Fin i.1 → Fin i.2.1)
    {n : ℕ} (hn : (bitEncode i).length ≤ n) :
    i.1 ≤ n ∧ i.2.1.size ≤ n ∧ ∀ r j, |basis i σ r j| ≤ (2 : ℤ) ^ n := by
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hn
  have hA : (bitEncode i.2.2.1).length ≤ n := by omega
  refine ⟨hi.1.symm.le.trans ((length_le_length_bitEncode _).trans hA), by omega, fun r j => ?_⟩
  have hr : i.2.2.1.getD r [] ∈ i.2.2.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hi.1]; exact r.isLt)]
    exact List.getElem_mem _
  let z := (i.2.2.1.getD r []).getD (σ j) (0, 0)
  have hz : z ∈ i.2.2.1.getD r [] := by
    unfold z
    rw [List.getD_eq_getElem (i.2.2.1.getD r []) _ (by rw [hi.2.1 _ hr]; exact (σ j).isLt)]
    exact List.getElem_mem _
  have hrow := length_bitEncode_le_of_mem hr
  have h := length_bitEncode_le_of_mem hz
  rw [BinaryNatEncoding.bitEncode_pair_nat_length] at h
  have hp : (z.1 : ℤ) < 2 ^ n := by exact_mod_cast Nat.size_le.mp (show z.1.size ≤ n by omega)
  have hq : (z.2 : ℤ) < 2 ^ n := by exact_mod_cast Nat.size_le.mp (show z.2.size ≤ n by omega)
  change |(z.1 : ℤ) - z.2| ≤ _
  rw [abs_le]
  omega

private theorem det_length {m n : ℕ} (hm : m ≤ n) {A : Matrix (Fin m) (Fin m) ℤ}
    (hA : ∀ r j, |A r j| ≤ (2 : ℤ) ^ n) :
    (bitEncode (signed A.det)).length ≤ 3 * ((n + n) * n + 1) + 1 := by
  have hb : |A.det| ≤ (m.factorial : ℤ) * ((2 : ℤ) ^ n) ^ m := by
    simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hA
  rw [Int.abs_eq_natAbs] at hb
  have hd : A.det.natAbs ≤ m.factorial * (2 ^ n) ^ m := by exact_mod_cast hb
  have hf := (Nat.factorial_le_pow m).trans
    (Nat.pow_le_pow_left (hm.trans Nat.lt_two_pow_self.le) m)
  have hs : A.det.natAbs.size ≤ (n + n) * n + 1 := by
    rw [Nat.size_le]
    calc A.det.natAbs
      _ ≤ (2 ^ n) ^ m * (2 ^ n) ^ m := hd.trans (Nat.mul_le_mul_right _ hf)
      _ = 2 ^ ((n + n) * m) := by rw [pow_mul, pow_add, mul_pow]
      _ < 2 ^ ((n + n) * n + 1) := Nat.pow_lt_pow_right (by decide)
          (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hm))
  have hp := (Nat.size_le_size (show A.det.toNat ≤ A.det.natAbs by omega)).trans hs
  have hq := (Nat.size_le_size (show (-A.det).toNat ≤ A.det.natAbs by omega)).trans hs
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only [signed]
  omega

private def budget {R : Type} [Semiring R] (x : R) :=
  let z := 3 * ((x + x) * x + 1) + 1
  pairSize z (listSize x (pairSize x (listSize x z)))

private theorem short {i : Inst} (hi : WellFormed i) (σ : Fin i.1 → Fin i.2.1)
    {n : ℕ} (hn : (bitEncode i).length ≤ n) :
    (bitEncode (witness i σ)).length ≤ budget n := by
  let B := basis i σ
  obtain ⟨hm, hs, hB⟩ := basis_bounds hi σ hn
  let z := 3 * ((n + n) * n + 1) + 1
  have hd : (bitEncode (signed B.det)).length ≤ z := det_length hm hB
  have ha (k r : Fin i.1) : (bitEncode (signed (B.adjugate k r))).length ≤ z := by
    rw [Matrix.adjugate_apply]
    apply det_length hm
    intro a b
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs
    · rw [abs_one]; exact one_le_pow₀ (by decide)
    · rw [abs_zero]; exact pow_nonneg (by decide) _
    · exact hB a b
  unfold witness budget
  refine pair_bound hd (list_bound (by simpa using hm) (List.forall_mem_ofFn_iff.mpr ?_))
  intro k
  refine pair_bound ?_ (list_bound (by simpa using hm) (List.forall_mem_ofFn_iff.mpr (ha k)))
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le_size (σ k).isLt.le).trans hs

/-- **FEASIBLE BASIS EXTENSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feasibleBasisExtension_mem_NP :
    feasibleBasisExtensionDec ∈ Cslib.Complexity.NP := by
  -- Bound the canonical encoding even when the input is noncanonical.
  obtain ⟨_, hp, he⟩ := Decodable.canon (α := Inst)
  obtain ⟨q, hq⟩ := hp.length_bound
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ FeasibleBasisExtensionFeasible i)
    (check := fun i c => check (i, c) = true)
    (fun _ h => h.comp (Decodable.isSome (α := Inst)))
    (fun _ h => h.comp (Decodable.isSome (α := Cert))) (budget q)
    (fun x => ?_) ?_ (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [feasibleBasisExtensionDec, hx]
  · refine ⟨_, polyDecodeThen polyCheck.isPolyTime false, ?_⟩
    intro s p h
    rw [h, Option.elim_some]
  · obtain ⟨hi, σ, hinj, hc, hdet, hv⟩ := hg
    have hn := hq x
    rw [he x i hx] at hn
    exact ⟨witness i σ, complete hi hinj hc hdet hv,
      by simpa [budget, pairSize, listSize] using short hi σ hn⟩

end MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension
