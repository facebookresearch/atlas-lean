/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Weighted completion in a three-machine unit flow shop with chains

Guess a deadline for each job and use the late-job problem with no late jobs allowed.
Nonnegative weights make this exact: any schedule meeting the deadlines costs at most their
weighted sum, and actual completion times are admissible deadlines. Ranking the occupied
slots bounds the deadlines even when some jobs have zero weight.

The certificate supplies the individual products as well. We check them against pairs of
weights and deadlines, and read their sum from the target of the PARTITION reduction.
The remaining certificate is checked by the late-job verifier, including its own length bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion

open F3UnitChainsLateJobs (ChainsWellFormed IsSchedule f3UnitChainsLateJobsDec
  f3UnitChainsLateJobs_mem_NP)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Bits := List Bool
private abbrev Input := F3UnitChainsWeightedCompletionInstance
private abbrev Rows := List (ℕ × ℕ)
private abbrev Table := List ℕ × List ℕ × Rows

private def charge (r : ℕ × ℕ) := r.1 * r.2

-- Use the order isomorphism rather than the number of operations before a slot:
-- simultaneous operations must share a single rank.
private theorem shorten {n : ℕ} {e : Rows} {S : Fin n → Fin 3 → ℕ} (hs : IsSchedule n e S) :
    ∃ T, IsSchedule n e T ∧ ∀ j, T j 2 ≤ S j 2 ∧ T j 2 < 3 * n := by
  let slots := Finset.univ.image (fun a : Fin n × Fin 3 => S a.1 a.2)
  let slot (j : Fin n) (m : Fin 3) : slots :=
    ⟨S j m, Finset.mem_image.mpr ⟨(j, m), Finset.mem_univ _, rfl⟩⟩
  let iso := slots.orderIsoOfFin rfl
  let T (j m) := (iso.symm (slot j m)).val
  have step {j k m l} (h : S j m < S k l) : T j m < T k l :=
    iso.symm.strictMono (show slot j m < slot k l from h)
  have lower (i : ℕ) (hi : i < slots.card) : i ≤ (iso ⟨i, hi⟩).val := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact (ih (by omega)).trans_lt (iso.strictMono (show (⟨i, by omega⟩ : Fin slots.card) <
        ⟨i + 1, hi⟩ from Nat.lt_succ_self i))
  refine ⟨T, ⟨fun j => ⟨step (hs.1 j).1, step (hs.1 j).2⟩,
    fun m j k h => (hs.2.1 m j k h).imp (fun h => step h) (fun h => step h),
    fun j k h => step (hs.2.2 j k h)⟩, fun j => ⟨?_, ?_⟩⟩
  · have h := lower _ (iso.symm (slot j 2)).isLt
    rw [Fin.eta, iso.apply_symm_apply] at h
    exact h
  · apply (iso.symm (slot j 2)).isLt.trans_le
    simpa [Fintype.card_prod, Nat.mul_comm] using
      (Finset.card_image_le (s := Finset.univ) (f := fun a : Fin n × Fin 3 => S a.1 a.2))

private def query (x z : Bits) : Bits :=
  delimit (firstFrame z) ++ (delimit (firstFrame (afterFrame x)) ++ bitEncode (0 : ℕ))

private theorem query_iff {x z : Bits} {w d c : List ℕ} {e r : Rows} {k : ℕ}
    (hx : bitDecode x = some (w, e, k)) (hz : bitDecode z = some (d, c, r))
    (hl : d.length = w.length) :
    f3UnitChainsLateJobsDec (query x z) = true ↔ ChainsWellFormed w.length e ∧
      ∃ S, IsSchedule w.length e S ∧ ∀ j, S j 2 + 1 ≤ d.getD j.val 0 := by
  classical
  have hd := (decode_pair_fields hz).1
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  have hq : bitDecode (α := Input) (query x z) = some (d, e, 0) := by
    simp [query, bitDecode_prod_eq, hd, he, -BinaryNatEncoding.bitEncode_nat]
  have aux (n : ℕ) (hn : d.length = n) :
      F3UnitChainsLateJobs.F3UnitChainsLateJobsFeasible (d, e, 0) ↔
        ∃ S, IsSchedule n e S ∧ ∀ j, S j 2 + 1 ≤ d.getD j.val 0 := by
    subst n
    simp [F3UnitChainsLateJobs.F3UnitChainsLateJobsFeasible, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
  rw [f3UnitChainsLateJobsDec, hq]
  dsimp only
  rw [decide_eq_true_eq, aux _ hl]
  simp only [F3UnitChainsLateJobs.WellFormed, hl]

private def Valid (w d c : List ℕ) (r : Rows) (k : ℕ) : Prop :=
  w = r.map Prod.fst ∧ d = r.map Prod.snd ∧ c = r.map charge ∧ c.sum ≤ k

private theorem sound {x z : Bits} {w d c : List ℕ} {e r : Rows} {k : ℕ}
    (hx : bitDecode x = some (w, e, k)) (hz : bitDecode z = some (d, c, r))
    (hv : Valid w d c r k) (hq : f3UnitChainsLateJobsDec (query x z) = true) :
    WellFormed (w, e, k) ∧ F3UnitChainsWeightedCompletionFeasible (w, e, k) := by
  obtain ⟨hw, hd, hc, hk⟩ := hv
  obtain ⟨he, S, hs, ht⟩ := (query_iff hx hz (by simp [hd, hw])).mp hq
  have costs : c = List.ofFn (fun j : Fin w.length => w.get j * d.getD j.val 0) := by
    rw [hw, hd, hc]
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hi'' : i < (r.map Prod.snd).length := by simpa using hi
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi'', List.get_eq_getElem,
      List.getElem_map, charge]
  rw [costs, List.sum_ofFn] at hk
  exact ⟨he, S, hs, (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ht j)).trans hk⟩

private theorem rows_length (r : Rows) :
    (bitEncode r).length = 2 * (bitEncode (r.map Prod.fst)).length +
      (bitEncode (r.map Prod.snd)).length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change (delimit (bitEncode a) ++ bitEncode r).length =
      2 * (delimit (bitEncode a.1) ++ bitEncode (r.map Prod.fst)).length +
      (delimit (bitEncode a.2) ++ bitEncode (r.map Prod.snd)).length
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega

private theorem table_length {x : Bits} {w d c : List ℕ} {e r : Rows} {k : ℕ}
    (hx : bitDecode x = some (w, e, k)) (hv : Valid w d c r k)
    (hb : ∀ a ∈ d, a ≤ 3 * w.length) :
    (bitEncode (d, c, r)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨hw, hd, hc, hk⟩ := hv
  have hn := decoded_fst_list_length_le hx
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have h₃ := decoded_list_nat_encode_length_le (decode_pair_fields hx).1
  have h₄ := length_normalizeNat_le (afterFrame (afterFrame x))
  have he : decodeNat (afterFrame (afterFrame x)) = k :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  rw [normalizeNat_eq_encode_decode, he, BinaryNatEncoding.length_encodeNat] at h₄
  have hD := bounded_nat_list_encode_length_le d (3 * x.length + 1)
    (by rw [hd, List.length_map]; rw [hw, List.length_map] at hn; omega)
    (fun a ha => by have := hb a ha; omega)
  have hC := list_nat_encode_length_le c (x.length + 1) fun a ha =>
    (Nat.size_le_size ((List.le_sum_of_mem ha).trans hk)).trans (by omega)
  have hl : c.length = w.length := by simp [hw, hc]
  rw [hl] at hC
  change (delimit (bitEncode d) ++ (delimit (bitEncode c) ++ bitEncode r)).length ≤ _
  rw [List.length_append, List.length_append, length_delimit, length_delimit, rows_length,
    ← hw, ← hd]
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) hn]

private theorem complete {x : Bits} {w : List ℕ} {e : Rows} {k : ℕ}
    (hx : bitDecode x = some (w, e, k)) (hw : WellFormed (w, e, k))
    (hf : F3UnitChainsWeightedCompletionFeasible (w, e, k)) :
    ∃ d c r, Valid w d c r k ∧ f3UnitChainsLateJobsDec (query x (bitEncode (d, c, r))) = true ∧
      (bitEncode (d, c, r)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨S, hs, hk⟩ := hf
  obtain ⟨T, ht, hb⟩ := shorten hs
  let r := List.ofFn fun j : Fin w.length => (w.get j, T j 2 + 1)
  let d := r.map Prod.snd
  let c := r.map charge
  have hv : Valid w d c r k := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp [r, Function.comp_def]
    · rw [show c = List.ofFn (fun j => w.get j * (T j 2 + 1)) from List.map_ofFn,
        List.sum_ofFn]
      exact (Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (hb j).1)).trans hk
  refine ⟨d, c, r, hv, (query_iff hx (bitDecode_bitEncode (d, c, r)) (by simp [d, r])).mpr
    ⟨hw, T, ht, ?_⟩, table_length hx hv ?_⟩
  · intro j
    rw [List.getD_eq_getElem _ _ (by simp [d, r]), List.getElem_map, List.getElem_ofFn]
  · intro a ha
    rw [show d = List.ofFn (fun j => T j 2 + 1) from List.map_ofFn] at ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (hb j).2

/-! ### Checking the three columns -/

private def column (f : Bits → Bits) (ys rs : Bits) : Bool :=
  all2 (fun _ y r => decide (decodeNat y = decodeNat (f r))) [] ys rs

private theorem column_iff {ys rs : Bits} {y : List ℕ} {r : Rows}
    (hy : bitDecode ys = some y) (hr : bitDecode rs = some r)
    {f : Bits → Bits} {g : ℕ × ℕ → ℕ}
    (h : ∀ b a, bitDecode b = some a → decodeNat (f b) = g a) :
    column f ys rs = true ↔ y = r.map g := by
  unfold column
  rw [all2_decode hy hr (Q := fun t a => decide (t = g a)) (by
    intro s b t a hs hb
    rw [h b a hb, (Option.some.inj hs : decodeNat s = t)])]
  conv_rhs => rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

private def product (r : Bits) : Bits :=
  encodeNat (decodeNat (firstFrame r) * decodeNat (afterFrame r))

private def check (x z : Bits) : Bool :=
  let c := firstFrame (afterFrame z)
  let r := afterFrame (afterFrame z)
  (bitDecode (α := Input) x).isSome && (bitDecode (α := Table) z).isSome &&
    column firstFrame (firstFrame x) r && column afterFrame (firstFrame z) r &&
    column product c r && !decide (decodeNat (afterFrame (afterFrame x)) <
      decodeNat (firstFrame (Partition.reduceToSubsetSum c)))

private theorem check_iff {x z : Bits} {w d c : List ℕ} {e r : Rows} {k : ℕ}
    (hx : bitDecode x = some (w, e, k)) (hz : bitDecode z = some (d, c, r)) :
    check x z = true ↔ Valid w d c r k := by
  obtain ⟨hw, he⟩ := decode_pair_fields hx
  obtain ⟨hd, hcr⟩ := decode_pair_fields hz
  obtain ⟨hc, hr⟩ := decode_pair_fields hcr
  have hk : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj (decode_pair_fields he).2
  have fst (b : Bits) (a : ℕ × ℕ) (h : bitDecode b = some a) : decodeNat (firstFrame b) = a.1 :=
    Option.some.inj (decode_pair_fields h).1
  have snd (b : Bits) (a : ℕ × ℕ) (h : bitDecode b = some a) : decodeNat (afterFrame b) = a.2 :=
    Option.some.inj (decode_pair_fields h).2
  have mul (b : Bits) (a : ℕ × ℕ) (h : bitDecode b = some a) :
      decodeNat (product b) = charge a := by
    rw [product, decode_encodeNat, fst b a h, snd b a h, charge]
  simp only [check, hx, hz, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    column_iff hw hr fst, column_iff hd hr snd, column_iff hc hr mul, hk,
    Partition.reduceToSubsetSum, hc, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit,
    decode_encodeNat, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Valid, and_assoc]

private theorem polyColumn {f ys rs : Bits → Bits} (hf : IsPolyTime f)
    (hy : IsPolyTime ys) (hr : IsPolyTime rs) : IsPolyTime fun s => column f (ys s) (rs s) :=
  polyAll2 (P := fun _ y r => decide (decodeNat y = decodeNat (f r)))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) ((polyAfterFrame.comp polyAfterFrame).comp hf))
    (polyConst []) hy hr

private theorem polyCheck {X Z : Bits → Bits} (hx : IsPolyTime X) (hz : IsPolyTime Z) :
    IsPolyTime fun s => check (X s) (Z s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have ns := polyDecodable_list polyDecodable_nat
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input : PolyDecodable Input :=
    polyDecodable_prod ns (polyDecodable_prod rows polyDecodable_nat)
  have table : PolyDecodable Table := polyDecodable_prod ns (polyDecodable_prod ns rows)
  have c := (hz.comp A).comp F
  have r := (hz.comp A).comp A
  have h := combine Bool.and (input _ hx) (table _ hz)
  have h₁ := combine Bool.and h (polyColumn F (hx.comp F) r)
  have h₂ := combine Bool.and h₁ (polyColumn A (hz.comp F) r)
  have h₃ := combine Bool.and h₂ (polyColumn (polyEncodeMul F A) c r)
  have total := (c.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp F
  exact combine Bool.and h₃ (polyNotB (polyNatLt ((hx.comp A).comp A) total))

/-! ### Combining the certificates -/

private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let z := firstFrame q.2
  let u := afterFrame q.2
  let y := query q.1 z
  check q.1 z && decide (u.length ≤ p.eval y.length) && V (y, u)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have z := w.comp polyFirstFrame
  have u := w.comp polyAfterFrame
  have y := polyPack (z.comp polyFirstFrame)
    (polyPack ((x.comp polyAfterFrame).comp polyFirstFrame) (polyConst (bitEncode (0 : ℕ))))
  have bound := (StreamScan.polyPair (y.comp (polySize p)) u).comp polyLengthLe
  refine polyFromRaw (combine Bool.and (combine Bool.and (polyCheck x z) bound)
    ((StreamScan.polyPair y u).comp hv)) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, List.length_replicate, verify]
  rfl

private noncomputable def allowance : Polynomial ℕ := Polynomial.C 300 * (Polynomial.X + 1) ^ 2

private theorem witness_length {x z u : Bits} {p : Polynomial ℕ}
    (hz : z.length ≤ 100 * (x.length + 1) ^ 2) (hu : u.length ≤ p.eval (query x z).length) :
    (delimit z ++ u).length ≤ (allowance + p.comp allowance).eval x.length := by
  rw [List.length_append, Polynomial.eval_add, Polynomial.eval_comp]
  have h₁ := length_frames (afterFrame x)
  have h₂ := length_afterFrame_le x
  have h₃ := length_frames z
  have h₄ : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  refine Nat.add_le_add ?_ (hu.trans (TM2Composition.eval_mono p ?_))
  · simp [length_delimit, allowance]
    omega
  · simp [query, length_delimit, allowance]
    omega

/-- **FLOW SHOP `F3|p_ij=1;chains|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem f3UnitChainsWeightedCompletion_mem_NP :
    f3UnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hv, hV⟩ := f3UnitChainsLateJobs_mem_NP
  refine ⟨allowance + p.comp allowance, verify p V, polyVerify p hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [f3UnitChainsWeightedCompletionDec, hx, verify, check]
  | some i =>
    obtain ⟨w, e, k⟩ := i
    simp only [f3UnitChainsWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨d, c, r, ht, hq, hz⟩ := complete hx hw hf
      obtain ⟨u, hu, ha⟩ := (hV _).mp hq
      refine ⟨delimit (bitEncode (d, c, r)) ++ u, witness_length hz hu, ?_⟩
      simp only [verify, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨(check_iff hx (bitDecode_bitEncode _)).mpr ht, hu⟩, ha⟩
    · rintro ⟨b, -, ha⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨ht, hu⟩, hv'⟩ := ha
      have hq := (hV _).mpr ⟨afterFrame b, hu, hv'⟩
      cases hz : bitDecode (α := Table) (firstFrame b) with
      | none => simp [check, hz] at ht
      | some t => exact sound hx hz ((check_iff hx hz).mp ht) hq

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion
