/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# NP membership for the two-machine unit open shop with delays and release dates

Each job's certificate row records the total completion time before and after charging that
job, the two starts and the earliest permitted start of its second operation. The verifier
compares adjacent rows by zipping two copies offset by one. It allows gaps in the totals,
but charges at least one per job, so the incoming totals also serve as distinct job identifiers
when checking machine conflicts. This works even for identical jobs and an empty job list.

All five entries are at most the binary bound. The verifier canonicalizes the decoded
input and certificate before checking the rows, without iterating up to the numeric bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open UnitFlowShopTransportationDelaysReleaseTimes
  (UnitFlowShopTransportationDelaysReleaseTimesInstance Job releaseDate delay WellFormed)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open DecodedInputTests

private abbrev Instance := UnitFlowShopTransportationDelaysReleaseTimesInstance

-- ((incoming total, outgoing total), (machine 0 start, machine 1 start), end of transfer)
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

private def charge (r : Row) := max r.2.1.1 r.2.1.2 + 1

private def jobOK (j : ℕ × ℕ) (r : Row) : Bool :=
  decide (j.1 ≤ min r.2.1.1 r.2.1.2) &&
  decide (min r.2.1.1 r.2.1.2 + j.2 + 1 = r.2.2) &&
  decide (r.2.2 ≤ max r.2.1.1 r.2.1.2) &&
  decide (r.1.1 + max r.2.1.1 r.2.1.2 + 1 = r.1.2)

private def apart (r s : Row) : Bool :=
  decide (r.1.1 = s.1.1) ||
    (!decide (r.2.1.1 = s.2.1.1) && !decide (r.2.1.2 = s.2.1.2))

private def boundary (K : ℕ) : Row := ((K, 0), (0, 0), 0)

private def linked (p : Row) (K : ℕ) (rs : List Row) : Bool :=
  ((p :: rs).zip (rs ++ [boundary K])).all fun q => decide (q.1.1.2 ≤ q.2.1.1)

private def check (i : Instance) (rs : List Row) : Bool :=
  decide (i.1.length = rs.length) && ((i.1.zip rs).all fun q => jobOK q.1 q.2) &&
    rs.all (fun r => rs.all (apart r)) && linked (boundary i.2) i.2 rs

/-! ### Accumulating completion times -/

private theorem linked_cons (p r : Row) (K : ℕ) (rs : List Row) :
    linked p K (r :: rs) = true ↔ p.1.2 ≤ r.1.1 ∧ linked r K rs = true := by
  simp [linked]

-- Every outgoing total covers the charge. The next incoming total is at least that
-- large, so incoming totals distinguish jobs without a separate index field.
private theorem totals {n K : ℕ} (p : Row) (R : Fin n → Row)
    (hc : ∀ j, (R j).1.1 + charge (R j) = (R j).1.2)
    (hl : linked p K (List.ofFn R) = true) :
    p.1.2 + ∑ j, charge (R j) ≤ K ∧
    (∀ j, p.1.2 ≤ (R j).1.1 ∧ (R j).1.2 ≤ K) ∧
    Function.Injective (fun j => (R j).1.1) := by
  induction n generalizing p with
  | zero =>
    simp [linked, boundary] at hl
    exact ⟨by simpa, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [List.ofFn_succ, linked_cons] at hl
    obtain ⟨hs, hb, hi⟩ := ih (R 0) (fun j => R j.succ) (fun j => hc j.succ) hl.2
    have h0 := hc 0
    have hp : 0 < charge (R 0) := Nat.succ_pos _
    have hle := hl.1
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      omega
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨hle, by omega⟩
      | succ j => have := hb j; exact ⟨by omega, this.2⟩
    · intro j k h
      dsimp only at h
      cases j using Fin.cases <;> cases k using Fin.cases
      · rfl
      · rename_i k; have := hb k; omega
      · rename_i j; have := hb j; omega
      · exact congrArg Fin.succ (hi h)

private theorem makeRows {n K : ℕ} (p : Row) (a b t : Fin n → ℕ)
    (h : p.1.2 + ∑ j, (max (a j) (b j) + 1) ≤ K) :
    ∃ R : Fin n → Row, linked p K (List.ofFn R) = true ∧
      ∀ j, (R j).2 = ((a j, b j), min (a j) (b j) + t j + 1) ∧
        (R j).1.1 + charge (R j) = (R j).1.2 := by
  induction n generalizing p with
  | zero => exact ⟨Fin.elim0, by simpa [linked, boundary] using h, fun j => Fin.elim0 j⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← add_assoc] at h
    let r : Row := ((p.1.2, p.1.2 + (max (a 0) (b 0) + 1)), (a 0, b 0),
      min (a 0) (b 0) + t 0 + 1)
    obtain ⟨R, hl, hr⟩ := ih r (fun j => a j.succ) (fun j => b j.succ) (fun j => t j.succ) h
    refine ⟨Fin.cons r R, ?_, ?_⟩
    · simpa [List.ofFn_succ, linked_cons, r] using hl
    · intro j
      cases j using Fin.cases with
      | zero => simp [charge, r]
      | succ j => simpa using hr j

private theorem check_spec (i : Instance) (R : Job i → Row) :
    check i (List.ofFn R) = true ↔
      (∀ j, jobOK (i.1.get j) (R j) = true) ∧ (∀ j k, apart (R j) (R k) = true) ∧
      linked (boundary i.2) i.2 (List.ofFn R) = true := by
  have hz : i.1.zip (List.ofFn R) = List.ofFn fun j => (i.1.get j, R j) := by
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp [List.getElem_zip]
  simp only [check, hz, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_ofFn_iff, and_assoc]

private theorem sound {i : Instance} {rs : List Row} (h : check i rs = true) :
    UnitOpenShopTransportationDelaysReleaseTimesFeasible i := by
  have hn : i.1.length = rs.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  let R : Job i → Row := fun j => rs.get (Fin.cast hn j)
  have hr : List.ofFn R = rs := (List.ofFn_congr hn.symm rs.get).symm.trans (List.ofFn_get rs)
  rw [← hr, check_spec] at h
  obtain ⟨hj, ha, hl⟩ := h
  simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨hs, -, hi⟩ := totals _ R (fun j => by
    rw [charge, ← add_assoc]; exact (hj j).2) hl
  have hd (j : Job i) : (R j).2.1.1 + 1 + delay i j ≤ (R j).2.1.2 ∨
      (R j).2.1.2 + 1 + delay i j ≤ (R j).2.1.1 := by
    unfold delay
    have := hj j
    omega
  let σ : Fin 2 → Job i → ℕ := fun m j => if m = 0 then (R j).2.1.1 else (R j).2.1.2
  refine ⟨σ, ⟨⟨?_, ?_, ?_⟩, hd⟩, ?_, ?_⟩
  · intro m j k he
    apply hi
    have := ha j k
    simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    unfold σ at he
    split at he <;> tauto
  · intro j m m' he
    have := hd j
    fin_cases m <;> fin_cases m' <;> simp [σ] at he ⊢ <;> omega
  · intro j k hp; exact False.elim (List.not_mem_nil hp)
  · intro m j
    have := (hj j).1.1.1
    unfold releaseDate σ
    split <;> omega
  · simpa [boundary, charge, σ] using hs

private theorem complete {i : Instance}
    (h : UnitOpenShopTransportationDelaysReleaseTimesFeasible i) :
    ∃ R : Job i → Row, check i (List.ofFn R) = true := by
  obtain ⟨σ, ⟨⟨hm, -⟩, hd⟩, hr, hs⟩ := h
  obtain ⟨R, hl, he⟩ := makeRows (K := i.2) (boundary i.2) (σ 0) (σ 1) (delay i)
    (by simpa [boundary])
  refine ⟨R, (check_spec i R).mpr ⟨?_, ?_, hl⟩⟩
  · intro j
    have h0 := hr 0 j
    have h1 := hr 1 j
    have ht := hd j
    have hc := (he j).2
    simp only [jobOK, (he j).1, Bool.and_eq_true, decide_eq_true_eq, delay]
    simp only [charge, (he j).1] at hc
    unfold releaseDate at h0 h1
    unfold delay at ht
    refine ⟨⟨⟨le_min h0 h1, trivial⟩, ?_⟩, by rwa [add_assoc]⟩
    omega
  · intro j k
    by_cases h : j = k
    · simp [apart, h]
    · simp [apart, (he j).1, (he k).1, (hm 0).ne h, (hm 1).ne h]

/-! ### Checking the rows -/

attribute [local fun_prop] BinaryNatGcd.le2

-- The two zips compare jobs with rows, and outgoing totals with incoming totals.
private theorem polyCheck : PolyRaw (fun z : Instance × List Row => check z.1 z.2) := by
  have hj : PolyRaw (fun z : Instance × List Row => z.1.1.zip z.2) :=
    (PolyRaw.pair PolyRaw.fst.fst_comp PolyRaw.snd).comp PolyRaw.zip
  have hl : PolyRaw (fun z : Instance × List Row =>
      (boundary z.1.2 :: z.2).zip (z.2 ++ [boundary z.1.2])) := by
    have hb : PolyRaw (fun z : Instance × List Row => boundary z.1.2) := by
      unfold boundary
      fun_prop
    exact ((hb.cons PolyRaw.snd).pair (PolyRaw.snd.append hb.singleton)).comp PolyRaw.zip
  unfold check linked jobOK apart
  simp only [min_def, max_def]
  fun_prop

private abbrev Bits := List Bool

-- This is also the executable check on a pair of bit strings used by the examples.
private def raw (s : Bits) : Bool :=
  (bitDecode (α := Instance × List Row) s).elim false fun z => check z.1 z.2

-- Specialize the verifier of `mem_NP_of_checks` for the executable examples.
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := List Row) q.2).isSome &&
    raw (delimit q.1 ++ q.2)

private theorem raw_eq {x w : Bits} {i : Instance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    raw (delimit x ++ w) = check i rs := by
  have hp : bitDecode (delimit x ++ w) = some (i, rs) := by
    rw [bitDecode, instProd]
    simp [hx, hw]
  simp [raw, hp]

/-! ### Certificate size -/

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {R : Job i → Row} (h : check i (List.ofFn R) = true) :
    (bitEncode (List.ofFn R)).length ≤ 44 * (x.length + 1) ^ 2 := by
  obtain ⟨hj, -, hl⟩ := (check_spec i R).mp h
  simp only [jobOK, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨-, hb, -⟩ := totals _ R (fun j => by
    rw [charge, ← add_assoc]; exact (hj j).2) hl
  have hK : i.2.size ≤ x.length + 1 := by
    have hk : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
    have hn := length_normalizeNat_le (afterFrame x)
    rw [normalizeNat_eq_encode_decode, hk, BinaryNatEncoding.length_encodeNat] at hn
    exact hn.trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
  have hrow (j : Job i) : (bitEncode (R j)).length ≤ 21 * (x.length + 1) := by
    have ht := (hb j).2
    have hc := hj j
    have bound (m : ℕ) (hm : m ≤ i.2) : m.size ≤ x.length + 1 := (Nat.size_le_size hm).trans hK
    have h₁ := bound (R j).1.1 (by omega)
    have h₂ := bound (R j).1.2 ht
    have h₃ := bound (R j).2.1.1 (by omega)
    have h₄ := bound (R j).2.1.2 (by omega)
    have h₅ := bound (R j).2.2 (by omega)
    simp only [Cslib.Complexity.PolyTimeKit.length_bitEncode_prod,
      BinaryNatEncoding.length_bitEncode]
    omega
  refine (Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le
    (List.forall_mem_ofFn_iff.mpr hrow)).trans ?_
  rw [List.length_ofFn]
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  nlinarith

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopTransportationDelaysReleaseTimes_mem_NP :
    unitOpenShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have jobs : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list pair) polyDecodable_nat
  have rows : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair polyDecodable_nat))
  have hp : Checks (fun z : Instance × List Row => check z.1 z.2 = true) :=
    ⟨raw, Cslib.Complexity.PolyTimeKit.polyDecodeThen polyCheck.isPolyTime false,
      fun h => by simp [raw, h]⟩
  refine mem_NP_of_checks (good := UnitOpenShopTransportationDelaysReleaseTimesFeasible)
    (check := fun i rs => check i rs = true) jobs rows (Polynomial.C 44 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) hp (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [unitOpenShopTransportationDelaysReleaseTimesDec, hx, WellFormed]
  · obtain ⟨R, hr⟩ := complete h
    exact ⟨List.ofFn R, hr, by simpa using short hx hr⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
