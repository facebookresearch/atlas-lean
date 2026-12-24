/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeasibleBasisExtensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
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
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (length_encode_list_le)

private abbrev Inst := FeasibleBasisExtensionInstance
private abbrev Z := ℕ × ℕ
private abbrev Row := List Z
private abbrev Entry := ℕ × Row
private abbrev Cert := Z × List Entry
private abbrev Bits := List Bool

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

private theorem polyAll {α β : Type} [encA : BitstringEncoding α] [encB : BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw fun a => (l a).all (p a) := by
  have h := PolyRaw.foldl (boolOp Bool.and (fst (α := Bool) (β := Bool)) snd) 1
    (by intro c bs; simp [encode_bool])
  have he (bs : List Bool) (b : Bool) : bs.foldl Bool.and b = (b && bs.all id) := by
    induction bs generalizing b with
    | nil => simp
    | cons a bs ih => simp [ih, Bool.and_assoc]
  refine (comp (pair (const true) (listMap (f := p) hl hp)) h).congr fun a => ?_
  change ((l a).map (p a)).foldl Bool.and true = _
  simp [he]

private theorem polyDistinct : PolyRaw (fun l : List ℕ => decide l.Nodup) := by
  refine ⟨_, polyBit (BanksWinner.polyNodupNat polyId), fun l => ?_⟩
  simp [bitDecode_bitEncode, encode_bool]

private def column (a : List Row) (j : ℕ) : Row := a.map fun r => r.getD j (0, 0)

private theorem polyColumn : PolyRaw (fun p : List Row × ℕ => column p.1 p.2) := by
  -- Read the selected frame of each row. On short rows supply the encoding of integer zero.
  have h : PolyRaw (fun p : (List Row × ℕ) × Row => p.2.getD p.1.2 (0, 0)) := by
    have hj := polyFirstFrame.comp polyAfterFrame
    refine ⟨_, polyIte (polyFrameLt hj polyAfterFrame) (polyFrameAt hj polyAfterFrame)
      (polyConst (bitEncode ((0, 0) : Z))), fun ⟨⟨a, j⟩, r⟩ => ?_⟩
    have hr : undelimitBlocks (bitEncode r) = some (r.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    simp only [encode_pair, firstFrame_delimit, afterFrame_delimit, Function.comp_apply,
      frameLt, frameAt, hr, encode_nat, decode_encodeNat, List.length_map, decide_eq_true_eq]
    split
    next hj' => rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
      List.getD_eq_getElem _ _ hj']
    next hj' => rw [List.getD_eq_default _ _ (le_of_not_gt hj')]; rfl
  exact listMap (f := fun (p : List Row × ℕ) (r : Row) => r.getD p.2 (0, 0)) fst h

private def shape (i : Inst) : Bool :=
  decide (i.2.2.1.length = i.1) && i.2.2.1.all (fun r => decide (r.length = i.2.1)) &&
    decide (i.1 < i.2.1) && decide (i.2.2.2.1.length = i.1) && decide i.2.2.2.2.Nodup &&
    i.2.2.2.2.all (fun j => decide (j < i.2.1)) && decide (i.2.2.2.2.length < i.1)

private theorem shape_iff (i : Inst) : shape i = true ↔ WellFormed i := by
  simp only [shape, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

private theorem polyShape : PolyRaw shape := by
  have hm : PolyRaw (fun i : Inst => i.1) := fst
  have hn : PolyRaw (fun i : Inst => i.2.1) := snd_fst
  have ha : PolyRaw (fun i : Inst => i.2.2.1) := comp snd_snd fst
  have ht : PolyRaw (fun i : Inst => i.2.2.2) := comp snd_snd snd
  have hb := comp ht fst
  have hs := comp ht snd
  have hr := polyAll (p := fun i r => decide (r.length = i.2.1)) ha
    (comp (pair (comp snd PolyRaw.length) (comp fst hn)) natEq)
  have hc := polyAll (p := fun i j => decide (j < i.2.1)) hs (comp (pair snd (comp fst hn)) natLt)
  have hrows := boolOp Bool.and (comp (pair (comp ha PolyRaw.length) hm) natEq) hr
  have hdims := boolOp Bool.and hrows (comp (pair hm hn) natLt)
  have hvec := boolOp Bool.and hdims (comp (pair (comp hb PolyRaw.length) hm) natEq)
  have hcols := boolOp Bool.and (boolOp Bool.and hvec (comp hs polyDistinct)) hc
  exact boolOp Bool.and hcols (comp (pair (comp hs PolyRaw.length) hm) natLt)

private def covers (s js : List ℕ) : Bool :=
  s.all fun j => !(js.all fun k => !decide (k = j))

private theorem polyCovers : PolyRaw (fun p : List ℕ × List ℕ => covers p.1 p.2) := by
  have hn : PolyRaw (fun b : Bool => !b) :=
    (PolyRaw.ite (PolyRaw.id (α := Bool)) (const false) (const true)).congr (by decide +revert)
  have he : PolyRaw fun p : ((List ℕ × List ℕ) × ℕ) × ℕ => !decide (p.2 = p.1.2) :=
    comp (comp (pair snd (comp fst snd)) natEq) hn
  have ha := polyAll (l := fun p : (List ℕ × List ℕ) × ℕ => p.1.2)
    (p := fun p k => !decide (k = p.2)) (comp fst snd) he
  exact polyAll (p := fun (p : List ℕ × List ℕ) j => !(p.2.all fun k => !decide (k = j)))
    fst (comp ha hn)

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
  have hp := polyAll (p := fun p t => decide (intVal (dot p.2.2 (column p.1.1.2.2.1 t.1)) =
    intVal (if decide (p.2.1 = t.1) then p.1.2.1 else (0, 0)))) (comp hc snd) hprod
  have hsign := comp (comp (pair (comp (pair hr hb) polyDot) hd) polyTimes) polyNonneg
  have hl := comp (pair (comp hr PolyRaw.length) (comp hi fst)) natEq
  have hn := comp (pair hj (comp hi snd_fst)) natLt
  exact boolOp Bool.and (boolOp Bool.and (boolOp Bool.and hn hl) hsign) hp

private theorem polySelection : PolyRaw selection := by
  have hi : PolyRaw (fun p : Inst × Cert => p.1) := fst
  have hl : PolyRaw (fun p : Inst × Cert => p.2.2) := snd_snd
  have hj := listMap (f := fun _ e => e.1) hl (comp snd fst)
  have hw := boolOp Bool.and (comp hi polyShape) (comp (pair (comp hl PolyRaw.length)
    (comp hi fst)) natEq)
  have hc := comp (pair (comp hi (comp snd_snd snd_snd)) hj) polyCovers
  exact boolOp Bool.and (boolOp Bool.and hw (comp hj polyDistinct)) hc

private theorem polyCheck : PolyRaw check := by
  have hd : PolyRaw (fun p : Inst × Cert => p.2.1) := snd_fst
  have hz := comp (pair hd (const ((0, 0) : Z))) polyEqual
  have hne := boolOp (fun b _ => !b) hz (const false)
  have hr := polyAll (p := fun (p : Inst × Cert) => rowTest p.1 p.2) snd_snd polyRowTest
  exact boolOp Bool.and (boolOp Bool.and polySelection hne) hr

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := Inst × Cert) (delimit p.1 ++ p.2)).elim false check

private theorem canonInst : PolyCanonical Inst := by
  have hr := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  exact polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list hr) (polyCanonical_prod hr
      (polyCanonical_list polyCanonical_nat))))

private theorem polyVerify : IsPolyTime verify := by
  have hz := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hc : PolyCanonical Cert := polyCanonical_prod hz (polyCanonical_list
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hz)))
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hr := polyDecodable_list hd
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hr)
      (polyDecodable_prod hr (polyDecodable_list polyDecodable_nat))))
  have hw : PolyDecodable Cert := polyDecodable_prod hd (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat hr))
  have hv := decodeElim (polyCanonical_prod canonInst hc) (polyDecodable_prod hi hw) polyCheck false
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp hv)
    fun ⟨x, w⟩ => ?_
  simp only [encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem verify_eq (x w : Bits) : verify (x, w) =
    match bitDecode (α := Inst) x, bitDecode (α := Cert) w with
    | some i, some c => check (i, c)
    | _, _ => false := by
  simp only [verify, KAnonymity.bitDecode_pair]
  cases bitDecode (α := Inst) x <;> cases bitDecode (α := Cert) w <;> rfl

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

private theorem length_member {α : Type} [enc : BitstringEncoding α] {a : α} {l : List α}
    (ha : a ∈ l) : (bitEncode a).length ≤ (bitEncode l).length := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp ha
  rw [encode_append, encode_cons, List.length_append, List.length_append, length_delimit]
  omega

private theorem input_bounds {i : Inst} (hi : WellFormed i) (σ : Fin i.1 → Fin i.2.1)
    {n : ℕ} (hn : (bitEncode i).length ≤ n) :
    i.1 ≤ n ∧ i.2.1.size ≤ n ∧ ∀ r j, |basis i σ r j| ≤ (2 : ℤ) ^ n := by
  rw [encode_prod i, encode_prod i.2, encode_prod i.2.2] at hn
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode] at hn
  have hA : (bitEncode i.2.2.1).length ≤ n := by omega
  refine ⟨hi.1.symm.le.trans ((length_le_encode_list _).trans hA), by omega, fun r j => ?_⟩
  have hr : i.2.2.1.getD r [] ∈ i.2.2.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hi.1]; exact r.isLt)]
    exact List.getElem_mem _
  let z := (i.2.2.1.getD r []).getD (σ j) (0, 0)
  have hz : z ∈ i.2.2.1.getD r [] := by
    unfold z
    rw [List.getD_eq_getElem (i.2.2.1.getD r []) _ (by rw [hi.2.1 _ hr]; exact (σ j).isLt)]
    exact List.getElem_mem _
  have h := (length_member hz).trans ((length_member hr).trans hA)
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

private noncomputable def budget : Polynomial ℕ :=
  let x := Polynomial.X (R := ℕ)
  let z := Polynomial.C 3 * ((x + x) * x + 1) + 1
  let row := Polynomial.C 2 * x + 1 + x * (Polynomial.C 2 * z + 1)
  Polynomial.C 2 * z + 1 + x * (Polynomial.C 2 * row + 1)

private theorem short {i : Inst} (hi : WellFormed i) (σ : Fin i.1 → Fin i.2.1)
    {n : ℕ} (hn : (bitEncode i).length ≤ n) :
    (bitEncode (witness i σ)).length ≤ budget.eval n := by
  let B := basis i σ
  obtain ⟨hm, hs, hB⟩ := input_bounds hi σ hn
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
  let f (k : Fin i.1) : Entry := ((σ k).val, List.ofFn fun r => signed (B.adjugate k r))
  have he (k : Fin i.1) : (bitEncode (f k)).length ≤ 2 * n + 1 + n * (2 * z + 1) := by
    unfold f
    rw [encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    apply Nat.add_le_add
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _
        ((Nat.size_le_size (σ k).isLt.le).trans hs)) _
    · refine (length_encode_list_le _ z (List.forall_mem_ofFn_iff.mpr (ha k))).trans ?_
      rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ hm
  have hl := length_encode_list_le (List.ofFn f) _ (List.forall_mem_ofFn_iff.mpr he)
  rw [List.length_ofFn] at hl
  change (bitEncode (signed B.det, List.ofFn f)).length ≤ _
  rw [encode_pair, List.length_append, length_delimit]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
    (hl.trans (Nat.mul_le_mul_right _ hm))

/-- **FEASIBLE BASIS EXTENSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem feasibleBasisExtension_mem_NP :
    feasibleBasisExtensionDec ∈ Cslib.Complexity.NP := by
  classical
  -- Canonicalization also bounds the canonical size for noncanonical, decodable inputs.
  obtain ⟨normalize, hp, he⟩ := canonInst
  obtain ⟨q, hq⟩ := hp.length_bound
  refine ⟨budget.comp q, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [feasibleBasisExtensionDec, hx, verify_eq]
  | some i =>
    simp only [feasibleBasisExtensionDec, hx, decide_eq_true_eq, Polynomial.eval_comp]
    constructor
    · rintro ⟨hi, σ, hinj, hc, hdet, hv⟩
      have hn := hq x
      rw [he x i hx] at hn
      refine ⟨bitEncode (witness i σ), short hi σ hn, ?_⟩
      rw [verify_eq, hx, bitDecode_bitEncode]
      exact complete hi hinj hc hdet hv
    · rintro ⟨w, -, hw⟩
      rw [verify_eq, hx] at hw
      cases h : bitDecode (α := Cert) w with
      | none => simp [h] at hw
      | some c => exact sound (c := c) (by simpa only [h] using hw)

end MetaMathlibExt.Complexity.NPComplete.FeasibleBasisExtension
