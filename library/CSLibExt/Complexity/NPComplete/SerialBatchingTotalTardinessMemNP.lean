/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin

/-!
# SERIAL-BATCHING TOTAL TARDINESS belongs to NP

Use the setup start itself as the batch index. Distinct occupied batches have strictly
increasing starts because the setup time is positive. A row per job records its input data,
its start, and the vector of processing times masked to its batch. Checking the vector against
every row lets us compute completion times by binary summation. A separate list of tardiness
allowances avoids subtraction: the completion must not exceed the due date plus the allowance,
and the allowances must sum to at most the bound. The actual tardinesses give such allowances
for every feasible schedule.

The first frame of the PARTITION reduction gives a polynomial-time sum even for noncanonical
binary payloads. The certificate has cubic bit length: each of the quadratically many numbers
is bounded by an input number or by the sum of the bound and a due date.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := (ℕ × ℕ) × ℕ × List ℕ
private abbrev Certificate := List Row × List ℕ

private def finish (s : ℕ) (r : Row) := r.2.1 + s + r.2.2.sum

private def compatible (r : Row) (c : ℕ) (q : Row) (p : ℕ) : Prop :=
  p = (if q.2.1 = r.2.1 then q.1.1 else 0) ∧ (r.2.1 < q.2.1 → c ≤ q.2.1)

private def fits (s : ℕ) (rows : List Row) (r : Row) (t : ℕ) : Prop :=
  finish s r ≤ t + r.1.2 ∧ List.Forall₂ (compatible r (finish s r)) rows r.2.2

private def Valid (i : SerialBatchingTotalTardinessInstance) (w : Certificate) : Prop :=
  WellFormed i ∧ List.Forall₂ (fun a r => a = r.1) i.2.1 w.1 ∧
    List.Forall₂ (fits i.1 w.1) w.1 w.2 ∧ w.2.sum ≤ i.2.2

/-- A list of length `n` lists the values of a function on `Fin n` in order. -/
theorem asTable {α : Type} {n : ℕ} {xs : List α} (h : xs.length = n) :
    ∃ f : Fin n → α, xs = List.ofFn f := by
  subst n
  exact ⟨xs.get, (List.ofFn_get xs).symm⟩

/-- Two lists tabulated over `Fin n` are related by `List.Forall₂ P` exactly when their
entries satisfy `P` at each index. -/
theorem table_iff {α β : Type} {n : ℕ} {f : Fin n → α} {g : Fin n → β}
    {P : α → β → Prop} : List.Forall₂ P (List.ofFn f) (List.ofFn g) ↔ ∀ j, P (f j) (g j) := by
  rw [List.forall₂_iff_get]
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn, true_and]
  exact ⟨fun h j => h _ j.isLt j.isLt, fun h j hj _ => h ⟨j, hj⟩⟩

private theorem jobs_iff {i : SerialBatchingTotalTardinessInstance} {r : Fin (numJobs i) → Row} :
    List.Forall₂ (fun a q => a = q.1) i.2.1 (List.ofFn r) ↔ ∀ j, i.2.1.get j = (r j).1 := by
  simpa only [List.ofFn_get] using (table_iff (f := i.2.1.get) (g := r)
    (P := fun a q => a = q.1))

private theorem sound {i : SerialBatchingTotalTardinessInstance} {w : Certificate}
    (h : Valid i w) : WellFormed i ∧ SerialBatchingTotalTardinessFeasible i := by
  obtain ⟨rows, ts⟩ := w
  obtain ⟨hw, hj, hf, ht⟩ := h
  obtain ⟨r, rfl⟩ := asTable (n := numJobs i) (xs := rows) hj.length_eq.symm
  obtain ⟨t, rfl⟩ := asTable (n := numJobs i) (xs := ts)
    (hf.length_eq.symm.trans List.length_ofFn)
  have jobs := jobs_iff.mp hj
  have fit := table_iff.mp hf
  let b := fun j => (r j).2.1
  have info (j : Fin (numJobs i)) : finish i.1 (r j) = completion i b id j ∧
      ∀ k, b j < b k → finish i.1 (r j) ≤ b k := by
    have hc := (fit j).2
    obtain ⟨p, hp⟩ := asTable (hc.length_eq.symm.trans List.length_ofFn)
    rw [hp] at hc
    have hh := table_iff.mp hc
    refine ⟨?_, fun k => (hh k).2⟩
    rw [finish, hp, List.sum_ofFn, completion, batchCompletion, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [proc, jobs]
    exact (hh k).1
  refine ⟨hw, b, id, ?_, ?_⟩
  · intro j k hjk
    change completion i b id j ≤ b k
    rw [← (info j).1]
    exact (info j).2 k hjk
  · change (List.ofFn t).sum ≤ i.2.2 at ht
    rw [List.sum_ofFn] at ht
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) ht
    rw [Nat.sub_le_iff_le_add, ← (info j).1, due, jobs]
    exact (fit j).1

private def row (i : SerialBatchingTotalTardinessInstance) (b : Fin (numJobs i) → ℕ)
    (S : ℕ → ℕ) (j : Fin (numJobs i)) : Row :=
  (i.2.1.get j, S (b j), List.ofFn fun k => if b k = b j then proc i k else 0)

private def certificate (i : SerialBatchingTotalTardinessInstance) (b : Fin (numJobs i) → ℕ)
    (S : ℕ → ℕ) : Certificate :=
  (List.ofFn (row i b S), List.ofFn fun j => completion i b S j - due i j)

private theorem complete {i : SerialBatchingTotalTardinessInstance} {b : Fin (numJobs i) → ℕ}
    {S : ℕ → ℕ} (hw : WellFormed i) (hs : IsBatchSchedule i b S)
    (ht : ∑ j, (completion i b S j - due i j) ≤ i.2.2) : Valid i (certificate i b S) := by
  have strict (j k) (h : b j < b k) : S (b j) < S (b k) := by
    have := hs j k h
    unfold WellFormed at hw
    unfold batchCompletion at this
    omega
  refine ⟨hw, jobs_iff.mpr (fun j => rfl), table_iff.mpr ?_,
    by simpa only [certificate, List.sum_ofFn] using ht⟩
  intro j
  have hc : finish i.1 (row i b S j) = completion i b S j := by
    simp [finish, row, List.sum_ofFn, completion, batchCompletion, Finset.sum_filter]
  rw [fits, hc]
  refine ⟨Nat.sub_le_iff_le_add.mp le_rfl, table_iff.mpr ?_⟩
  intro k
  change (if b k = b j then proc i k else 0) =
    (if S (b k) = S (b j) then proc i k else 0) ∧
    (S (b j) < S (b k) → completion i b S j ≤ S (b k))
  rcases lt_trichotomy (b j) (b k) with h | h | h
  · exact ⟨by simp [h.ne', (strict j k h).ne'], fun _ => hs j k h⟩
  · simp [h]
  · simp [h.ne, (strict k j h).ne, (strict k j h).not_gt]

/-! ### Bit-string verifier -/

/-- The bit strings used by the raw frame checks. -/
abbrev Bits := List Bool

-- The target in the PARTITION reduction is exactly the sum of the input list.
private def total (x : Bits) := firstFrame (Partition.reduceToSubsetSum x)

private theorem total_eq {x : Bits} {ns : List ℕ} (hx : bitDecode x = some ns) :
    decodeNat (total x) = ns.sum := by
  simp [total, Partition.reduceToSubsetSum, hx, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private theorem total_two {x : Bits} {ns : List ℕ} (hx : bitDecode x = some ns) (a b : Bits) :
    decodeNat (total (delimit a ++ (delimit b ++ x))) = decodeNat a + decodeNat b + ns.sum := by
  have h : bitDecode (delimit a ++ (delimit b ++ x)) = some (decodeNat a :: decodeNat b :: ns) := by
    rw [decode_list_delimit, decode_list_delimit, hx]
    rfl
  simp [total_eq h, Nat.add_assoc]

private def sameJob (_ : Bits) (a r : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (firstFrame r))) &&
  decide (decodeNat (afterFrame a) = decodeNat (afterFrame (firstFrame r)))

-- Context: start and completion of the batch currently being checked.
private def compareRow (c q p : Bits) : Bool :=
  let start := firstFrame (afterFrame q)
  let masked := if decide (decodeNat start = decodeNat (firstFrame c)) then
      firstFrame (firstFrame q) else []
  decide (decodeNat p = decodeNat masked) &&
    (!decide (decodeNat (firstFrame c) < decodeNat start) ||
      !decide (decodeNat start < decodeNat (afterFrame c)))

-- Context: setup and the entire table. The allowance is the second stream.
private def checkRow (c r t : Bits) : Bool :=
  let start := firstFrame (afterFrame r)
  let endTime := total (delimit start ++ (delimit (firstFrame c) ++ afterFrame (afterFrame r)))
  let latest := total (delimit t ++ (delimit (afterFrame (firstFrame r)) ++ []))
  !decide (decodeNat latest < decodeNat endTime) &&
    all2 compareRow (delimit start ++ endTime) (afterFrame c) (afterFrame (afterFrame r))

private def check (x w : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
  all2 sameJob [] (firstFrame (afterFrame x)) (firstFrame w) &&
  all2 checkRow (delimit (firstFrame x) ++ firstFrame w) (firstFrame w) (afterFrame w) &&
  !decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (total (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := SerialBatchingTotalTardinessInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

/-- If both lists decode and `P c` on any two decodable payloads tests `Q` on their values,
the lockstep frame check accepts exactly when `List.Forall₂ Q` holds of the decoded lists. -/
theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (h : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → (P c a b = true ↔ Q u v)) :
    all2 P c x y = true ↔ List.Forall₂ Q as bs := by
  classical
  rw [all2_decode (Q := fun u v => decide (Q u v)) hx hy (fun a b u v ha hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h a b u v ha hb])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip]

private theorem compareRow_iff {a z q p : Bits} {r u : Row} {n c : ℕ}
    (ha : decodeNat a = r.2.1) (hz : decodeNat z = c) (hq : bitDecode q = some u)
    (hp : bitDecode p = some n) :
    compareRow (delimit a ++ z) q p = true ↔ compatible r c u n := by
  obtain ⟨hjob, hrest⟩ := decode_pair_fields hq
  have hproc : decodeNat (firstFrame (firstFrame q)) = u.1.1 :=
    Option.some.inj (decode_pair_fields hjob).1
  have hstart : decodeNat (firstFrame (afterFrame q)) = u.2.1 :=
    Option.some.inj (decode_pair_fields hrest).1
  have hn : decodeNat p = n := Option.some.inj hp
  by_cases he : u.2.1 = r.2.1 <;>
    simp [compareRow, compatible, ha, hz, hproc, hstart, hn, he, show decodeNat [] = 0 from rfl,
      imp_iff_not_or]

private theorem checkRow_iff {s rows r t : Bits} {rs : List Row} {u : Row} {n : ℕ}
    (hs : bitDecode rows = some rs) (hr : bitDecode r = some u) (ht : bitDecode t = some n) :
    checkRow (delimit s ++ rows) r t = true ↔ fits (decodeNat s) rs u n := by
  obtain ⟨hjob, hrest⟩ := decode_pair_fields hr
  obtain ⟨hstart, hmask⟩ := decode_pair_fields hrest
  have ha : decodeNat (firstFrame (afterFrame r)) = u.2.1 := Option.some.inj hstart
  have hd : decodeNat (afterFrame (firstFrame r)) = u.1.2 := Option.some.inj
    (decode_pair_fields hjob).2
  have hn : decodeNat t = n := Option.some.inj ht
  have hz : decodeNat (total (delimit (firstFrame (afterFrame r)) ++
      (delimit s ++ afterFrame (afterFrame r)))) = finish (decodeNat s) u := by
    rw [total_two hmask, ha, finish]
  have hnil : bitDecode (α := List ℕ) [] = some [] := rfl
  simp only [checkRow, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, fits]
  rw [all2_iff (Q := compatible u (finish (decodeNat s) u)) hs hmask
    (fun _ _ _ _ hq hp => compareRow_iff ha hz hq hp), total_two hnil, hz, hd, hn]
  simp

private theorem check_iff {x w : Bits} {i : SerialBatchingTotalTardinessInstance} {v : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) : check x w = true ↔ Valid i v := by
  obtain ⟨hs, hi⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hi
  obtain ⟨hr, ht⟩ := decode_pair_fields hw
  have hsetup : decodeNat (firstFrame x) = i.1 := Option.some.inj hs
  have hk' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  simp only [check, Bool.and_eq_true, Valid, WellFormed]
  rw [all2_iff (Q := fun a r => a = r.1) hj hr ?_,
    all2_iff (Q := fits (decodeNat (firstFrame x)) v.1) hr ht
      (fun _ _ _ _ hu hn => checkRow_iff hr hu hn), total_eq ht, hsetup, hk']
  · simp [and_assoc, show decodeNat [] = 0 from rfl]
  · intro a r u q ha hq
    obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
    obtain ⟨h₃, h₄⟩ := decode_pair_fields (decode_pair_fields hq).1
    simp only [sameJob, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
    rw [Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄]

/-! ### Polynomial running time -/

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem polyCompareRow : IsPolyTime fun x => compareRow (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have hs := polyFirstFrame.comp polyFirstFrame
  have hc := polyFirstFrame.comp polyAfterFrame
  have hq := polyAfterFrame.comp polyFirstFrame
  have hk := (hq.comp polyAfterFrame).comp polyFirstFrame
  have hp := polyAfterFrame.comp polyAfterFrame
  have hmask := polyIte (polyNatEq hk hs) ((hq.comp polyFirstFrame).comp polyFirstFrame)
    (polyConst [])
  exact combine Bool.and (polyNatEq hp hmask)
    (combine Bool.or (polyNotB (polyNatLt hs hk)) (polyNotB (polyNatLt hk hc)))

private theorem polyCheckRow : IsPolyTime fun x => checkRow (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have hr := polyAfterFrame.comp polyFirstFrame
  have hstart := (hr.comp polyAfterFrame).comp polyFirstFrame
  have hmask := (hr.comp polyAfterFrame).comp polyAfterFrame
  have hend := (polyPack hstart (polyPack (polyFirstFrame.comp polyFirstFrame) hmask)).comp
    polyTotal
  have ht := polyAfterFrame.comp polyAfterFrame
  have hd := (hr.comp polyFirstFrame).comp polyAfterFrame
  have hlimit := (polyPack ht (polyPack hd (polyConst []))).comp polyTotal
  exact combine Bool.and (polyNotB (polyNatLt hlimit hend))
    (polyAll2 polyCompareRow (polyPack hstart hend) (polyFirstFrame.comp polyAfterFrame) hmask)

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj : IsPolyTime fun x => sameJob (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame x)) :=
    combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
      (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))
  have hs := hx.comp polyFirstFrame
  have hr := hw.comp polyFirstFrame
  have ht := hw.comp polyAfterFrame
  have hrest := hx.comp polyAfterFrame
  have hvalid := combine Bool.and (polyNatLt (polyConst []) hs)
    (polyAll2 hj (polyConst []) (hrest.comp polyFirstFrame) hr)
  exact combine Bool.and (combine Bool.and hvalid (polyAll2 polyCheckRow (polyPack hs hr) hr ht))
    (polyNotB (polyNatLt (hrest.comp polyAfterFrame) (ht.comp polyTotal)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hj := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hn := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable SerialBatchingTotalTardinessInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hj)
      polyDecodable_nat)
  have hr : PolyDecodable Row := polyDecodable_prod hj (polyDecodable_prod polyDecodable_nat hn)
  have hv : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hr) hn
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hv _ hw)) (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ### Bound on the witness length -/

private theorem table_length {α : Type} [BitstringEncoding α] {n m : ℕ} (f : Fin n → α)
    (h : ∀ j, (bitEncode (f j)).length ≤ m) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * m + 1) := by
  change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * m + 1) ?_).trans (by simp)
  simp only [List.mem_map, List.mem_ofFn]
  rintro _ ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rw [length_delimit]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h j)) _

private theorem binary_bound {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  have he : decodeNat x = n := Option.some.inj h
  rw [← he, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le x

private theorem input_bounds {x : Bits} {i : SerialBatchingTotalTardinessInstance}
    (hx : bitDecode x = some i) : i.2.2.size ≤ x.length + 1 ∧
      ∀ j, (proc i j).size ≤ x.length + 1 ∧ (due i j).size ≤ x.length + 1 := by
  obtain ⟨hj, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  refine ⟨(binary_bound hk).trans (by omega), ?_⟩
  let charge (a : ℕ × ℕ) := max a.1.size a.2.size - 1
  have hcharge : ∀ y a, bitDecode y = some a → charge a ≤ y.length := by
    intro y a ha
    obtain ⟨hp, hd⟩ := decode_pair_fields ha
    have := length_frames y
    have := binary_bound hp
    have := binary_bound hd
    unfold charge
    omega
  intro j
  have hs := sum_le_of_decode charge hcharge hj
  have hu : charge (i.2.1.get j) ≤ (i.2.1.map charge).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ j))
  have hj' := hu.trans hs
  unfold charge at hj'
  unfold proc due
  omega

private theorem short {x : Bits} {i : SerialBatchingTotalTardinessInstance}
    (hx : bitDecode x = some i)
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (ht : ∑ j, (completion i b S j - due i j) ≤ i.2.2) :
    (bitEncode (certificate i b S)).length ≤ 74 * (x.length + 1) ^ 3 := by
  let m := x.length + 1
  obtain ⟨hK, hj⟩ := input_bounds hx
  have hn : numJobs i ≤ m := Nat.le_succ_of_le (decoded_middle_list_length_le hx)
  have htj (j) : completion i b S j - due i j ≤ i.2.2 :=
    le_trans (Finset.single_le_sum (f := fun k => completion i b S k - due i k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) ht
  have hstart (j) : (S (b j)).size ≤ m + 1 := by
    have hd : due i j < 2 ^ m := Nat.size_le.mp (hj j).2
    have hk : i.2.2 < 2 ^ m := Nat.size_le.mp hK
    have hc := htj j
    unfold completion batchCompletion at hc
    rw [Nat.size_le, pow_succ]
    omega
  have hrow (j) : (bitEncode (row i b S j)).length ≤ 17 * m ^ 2 := by
    let ps := fun k => if b k = b j then proc i k else 0
    have hps : (bitEncode (List.ofFn ps)).length ≤ numJobs i * (2 * m + 1) := by
      apply table_length
      intro k
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (show ps k ≤ proc i k by unfold ps; split <;> simp)).trans (hj k).1
    change (delimit (delimit (bitEncode (proc i j)) ++ bitEncode (due i j)) ++
      (delimit (bitEncode (S (b j))) ++ bitEncode (List.ofFn ps))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have hp : (proc i j).size ≤ m := (hj j).1
    have hd : (due i j).size ≤ m := (hj j).2
    have hpos : 1 ≤ m := Nat.succ_pos _
    nlinarith [hstart j, Nat.mul_le_mul_right (2 * m + 1) hn]
  have hr := (table_length _ hrow).trans (Nat.mul_le_mul_right _ hn)
  have ha := table_length (m := m) (fun j => completion i b S j - due i j) fun j => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (htj j)).trans hK
  change (delimit (bitEncode (List.ofFn (row i b S))) ++
    bitEncode (List.ofFn fun j => completion i b S j - due i j)).length ≤ 74 * m ^ 3
  rw [List.length_append, length_delimit]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 1)
    (ha.trans (Nat.mul_le_mul_right _ hn))).trans ?_
  unfold m
  nlinarith

/-- **SERIAL-BATCHING TOTAL TARDINESS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem serialBatchingTotalTardiness_mem_NP :
    serialBatchingTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 74 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SerialBatchingTotalTardinessInstance) x with
  | none => simp [serialBatchingTotalTardinessDec, hx, verify]
  | some i =>
    simp only [serialBatchingTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, b, S, hs, ht⟩
      refine ⟨bitEncode (certificate i b S), by simpa using short hx ht, ?_⟩
      have hv := (check_iff hx (bitDecode_bitEncode _)).mpr (complete hw hs ht)
      simp [verify, hx, hv]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some v =>
        apply sound (w := v)
        exact (check_iff hx hw).mp (Bool.and_eq_true_iff.mp hv).2

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness
