/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Fixed-interval scheduling on eligible machines: membership in NP

A certificate lists one binary number per job. A number below the machine count `m` assigns
that machine; any other number rejects the job. Choosing `m` for rejections bounds every
entry by `m` without ever enumerating the machines. We index the jobs before comparing pairs
so that even two identical jobs must use different machines if both are accepted.

`PolyRaw` lets us analyze the list operations on decoded data. Its `decodeElim` theorem
handles the passage to arbitrary strings, including noncanonical encodings and parse failures.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- **Check a fixed-interval schedule.** The list must contain one entry per job in order.
An entry below the machine count assigns that machine; any other entry rejects the job.
The instance must be well formed, each assignment eligible, no two distinct overlapping jobs
assigned the same machine, and the assigned jobs' total weight at least the required bound. -/
@[expose] public def checkSchedule (i : FixedIntervalSchedulingEligibleMachinesInstance)
    (c : List ℕ) : Bool :=
  let rows := (c.zip i.2.1).zipIdx
  let machine (r : (ℕ × Job) × ℕ) := r.1.1
  let job (r : (ℕ × Job) × ℕ) := r.1.2
  let assigned (r) := decide (machine r < i.1)
  decide (c.length = i.2.1.length) &&
    i.2.1.all (fun j => decide (j.1 < j.2.1) && j.2.2.2.all fun k => decide (k < i.1)) &&
    rows.all (fun a => !assigned a || (job a).2.2.2.any fun k => decide (k = machine a)) &&
    rows.all (fun a => rows.all fun b =>
      decide (a.2 = b.2) || !(assigned a && (decide (machine a = machine b) &&
        (decide ((job a).1 < (job b).2.1) && decide ((job b).1 < (job a).2.1))))) &&
    decide (i.2.2 ≤ (rows.map fun a => if assigned a then (job a).2.2.1 else 0).sum)

private abbrev Input := FixedIntervalSchedulingEligibleMachinesInstance

/-! ### From list positions to jobs -/

private theorem check_iff (i : Input) (u : Fin i.2.1.length → ℕ) :
    checkSchedule i (List.ofFn u) = true ↔
      WellFormed i ∧
      (∀ j, u j < i.1 → u j ∈ (i.2.1.get j).2.2.2) ∧
      (∀ j k, j ≠ k → u j < i.1 → u j = u k → ¬ Conflict (i.2.1.get j) (i.2.1.get k)) ∧
      i.2.2 ≤ ∑ j, if u j < i.1 then (i.2.1.get j).2.2.1 else 0 := by
  have rows : ((List.ofFn u).zip i.2.1).zipIdx =
      List.ofFn (fun j => ((u j, i.2.1.get j), j.val)) := by
    apply List.ext_getElem (by simp)
    intro j h h'
    simp [List.get_eq_getElem]
  simp only [checkSchedule, rows, List.length_ofFn, decide_true, Bool.true_and,
    List.all_eq_true, List.forall_mem_ofFn_iff, List.any_eq_true, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, exists_eq_right, Fin.val_inj, or_iff_not_imp_left, not_not, not_and,
    and_assoc, WellFormed, Conflict]

private theorem sound (i : Input) (c : List ℕ) (h : checkSchedule i c = true) :
    WellFormed i ∧ FixedIntervalSchedulingEligibleMachinesFeasible i := by
  have hc : c.length = i.2.1.length := by
    simp only [checkSchedule, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1
  let u := fun j : Fin i.2.1.length => c.get (j.cast hc.symm)
  have he : c = List.ofFn u := (List.ofFn_get c).symm.trans (List.ofFn_congr hc c.get)
  rw [he] at h
  obtain ⟨hw, eligible, separate, weight⟩ := (check_iff i u).mp h
  let σ (j) : Option (Fin i.1) := if hj : u j < i.1 then some ⟨u j, hj⟩ else none
  have assigned (j) (k : Fin i.1) (hk : σ j = some k) : u j = k.val := by
    unfold σ at hk
    split at hk
    · exact congrArg Fin.val (Option.some.inj hk)
    · contradiction
  refine ⟨hw, σ, fun j k hk => ?_, fun j l hjl k hj hl => ?_, ?_⟩
  · rw [← assigned j k hk]
    exact eligible j ((assigned j k hk).trans_lt k.isLt)
  · exact separate j l hjl ((assigned j k hj).trans_lt k.isLt)
      ((assigned j k hj).trans (assigned l k hl).symm)
  · have hs (j) : (σ j).isSome = true ↔ u j < i.1 := by
      by_cases hj : u j < i.1 <;> simp [σ, hj]
    simpa only [Finset.sum_filter, hs] using weight

private theorem complete (i : Input) (hw : WellFormed i)
    (hf : FixedIntervalSchedulingEligibleMachinesFeasible i) :
    ∃ c : List ℕ, c.length = i.2.1.length ∧ (∀ k ∈ c, k ≤ i.1) ∧ checkSchedule i c = true := by
  obtain ⟨σ, eligible, separate, weight⟩ := hf
  let choiceCode (k : Option (Fin i.1)) := k.elim i.1 Fin.val
  refine ⟨List.ofFn (choiceCode ∘ σ), List.length_ofFn, ?_, (check_iff i _).mpr ?_⟩
  · simp only [List.forall_mem_ofFn_iff, Function.comp_apply]
    intro j
    cases σ j with
    | none => exact le_rfl
    | some k => exact k.isLt.le
  have hs (j) : (σ j).isSome = true ↔ choiceCode (σ j) < i.1 := by
    cases σ j with
    | none => simp [choiceCode]
    | some k => simp [choiceCode, k.isLt]
  simp only [Function.comp_apply]
  refine ⟨hw, fun j hj => ?_, fun j l hjl hj he => ?_, ?_⟩
  · cases h : σ j with
    | none => simp [h, choiceCode] at hj
    | some k => exact eligible j k h
  · cases h : σ j with
    | none => simp [h, choiceCode] at hj
    | some k =>
      refine separate j l hjl k h ?_
      cases hl : σ l with
      | none => simp [h, hl, choiceCode, k.isLt.ne] at he
      | some t => exact congrArg some (Fin.ext (by simpa [h, hl, choiceCode] using he.symm))
  · simpa only [Finset.sum_filter, hs] using weight

private theorem certificate_bound {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    {c : List ℕ} (hl : c.length = i.2.1.length) (hc : ∀ k ∈ c, k ≤ i.1) :
    (bitEncode c).length ≤ x.length * (2 * x.length + 1) := by
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hm : i.1.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have hb := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [show decodeNat p = i.1 from Option.some.inj hp] at hb
    simp only [List.length_append, length_delimit]
    omega
  exact (list_nat_encode_length_le c x.length fun k hk =>
    (Nat.size_le_size (hc k hk)).trans hm).trans (Nat.mul_le_mul_right _ (hl.trans_le hn))

/-! ### Polynomial time on encoded lists -/

open PolyRaw

-- Map the test with its shared context, then check the resulting Boolean frames.
private theorem rawAll {α β : Type} [eα : BitstringEncoding α] [eβ : BitstringEncoding β]
    {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) : PolyRaw (fun a => (l a).all (f a)) := by
  have reduce : PolyRaw (fun bs : List Bool => bs.all id) := by
    refine ⟨_, polyBit (polyAllF (P := fun _ b => b.headD false) (polyHead polyAfterFrame)
      (Complexity.KeyTheorems.PHCollapse.polyConst []) polyId), fun bs => ?_⟩
    apply congrArg (fun b => [b])
    apply allF_decode (bitDecode_bitEncode bs)
    intro p b hb
    rw [bool_eq_of_decode hb]
    rfl
  exact ((listMap (f := f) hl hf).comp reduce).congr fun a => List.all_map

-- The accumulator gains at most the width of the next summand plus one carry bit.
private theorem rawSum : PolyRaw (fun l : List ℕ => l.sum) := by
  have bound (c : ℕ) (l : List ℕ) :
      (l.foldl (· + ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp [encode_nil]
    | cons a l ih =>
      have ha : (c + a).size ≤ c.size + a.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have hc := Nat.size_le.mp (Nat.le_add_right c.size a.size)
        have hd := Nat.size_le.mp (Nat.le_add_left a.size c.size)
        omega
      rw [List.foldl_cons, encode_cons, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      exact (ih (c + a)).trans (by omega)
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have fold := PolyRaw.foldl add Polynomial.X (fun c l => by
    rw [Polynomial.eval_X, encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
    exact (bound c l).trans (by omega))
  exact ((pair (const 0) PolyRaw.id).comp fold).congr fun _ => List.sum_eq_foldl.symm

private theorem rawCheck : PolyRaw (fun p : Input × List ℕ => checkSchedule p.1 p.2) := by
  have m : PolyRaw (fun p : Input × List ℕ => p.1.1) := fst.comp fst
  have jobs : PolyRaw (fun p : Input × List ℕ => p.1.2.1) := (fst.comp snd).comp fst
  have codes : PolyRaw (fun p : Input × List ℕ => p.2) := snd
  have rows := ((codes.pair jobs).comp zip).comp zipIdx
  have neg : PolyRaw Bool.not := ⟨_, polyBit (polyNotB (polyHead polyId)), fun _ => rfl⟩
  have le : PolyRaw (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := BinaryNatArith.natLe_raw
  unfold checkSchedule
  refine boolOp Bool.and (boolOp Bool.and (boolOp Bool.and (boolOp Bool.and
    (((codes.comp length).pair (jobs.comp length)).comp natEq) ?_) ?_) ?_) ?_
  · refine rawAll jobs (boolOp Bool.and ?_ (rawAll ?_ ?_))
    · exact ((snd.comp fst).pair ((snd.comp snd).comp fst)).comp natLt
    · exact ((snd.comp snd).comp snd).comp snd
    · exact (snd.pair (fst.comp (fst.comp m))).comp natLt
  · simp only [List.any_eq_not_all_not]
    refine rawAll rows (boolOp (fun a b => !a || !b) ?_ (rawAll ?_ ?_))
    · exact (((snd.comp fst).comp fst).pair (fst.comp m)).comp natLt
    · exact ((((snd.comp fst).comp snd).comp snd).comp snd).comp snd
    · exact ((snd.pair (fst.comp ((snd.comp fst).comp fst))).comp natEq).comp neg
  · refine rawAll rows (rawAll (fst.comp rows) ?_)
    let Row := (ℕ × Job) × ℕ
    let Context := (Input × List ℕ) × Row
    have left : PolyRaw (fun p : Context × Row => p.1.2) := fst.comp snd
    have right : PolyRaw (fun p : Context × Row => p.2) := snd
    have ka := (left.comp fst).comp fst
    have kb := (right.comp fst).comp fst
    have ja := (left.comp fst).comp snd
    have jb := (right.comp fst).comp snd
    exact boolOp (fun x y => x || !y) (((left.comp snd).pair (right.comp snd)).comp natEq)
      (boolOp Bool.and ((ka.pair (fst.comp (fst.comp m))).comp natLt)
        (boolOp Bool.and ((ka.pair kb).comp natEq)
          (boolOp Bool.and (((ja.comp fst).pair ((jb.comp snd).comp fst)).comp natLt)
            (((jb.comp fst).pair ((ja.comp snd).comp fst)).comp natLt))))
  · refine comp (pair ((fst.comp snd).comp snd) (comp (listMap rows ?_) rawSum)) le
    exact PolyRaw.ite ((((snd.comp fst).comp fst).pair (fst.comp m)).comp natLt)
      (((((snd.comp fst).comp snd).comp snd).comp snd).comp fst) (const 0)

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input × List ℕ) (delimit p.1 ++ p.2)).elim false
    fun q => checkSchedule q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have pack : PolyRaw (fun p : List Bool × List Bool => delimit p.1 ++ p.2) :=
    (fst.comp (of_bits StreamScan.polyDelimit)).append snd
  have canon : PolyCanonical Job := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list polyCanonical_nat)))
  have parse : PolyDecodable Job := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat)))
  exact pack.isPolyTime.comp (decodeElim
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list canon) polyCanonical_nat))
      (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list parse) polyDecodable_nat))
      (polyDecodable_list polyDecodable_nat)) rawCheck false)

/-- **FIXED-INTERVAL SCHEDULING ON ELIGIBLE MACHINES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem fixedIntervalSchedulingEligibleMachines_mem_NP :
    fixedIntervalSchedulingEligibleMachinesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  have hv (w : List Bool) : verify (x, w) = true ↔
      ∃ i : Input, bitDecode x = some i ∧
      ∃ c : List ℕ, bitDecode w = some c ∧ checkSchedule i c = true := by
    unfold verify
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    cases hx : bitDecode (α := Input) x <;> cases hw : bitDecode (α := List ℕ) w <;> simp [hx, hw]
  cases hx : bitDecode (α := Input) x with
  | none => simp [fixedIntervalSchedulingEligibleMachinesDec, hx, hv]
  | some i =>
    simp only [fixedIntervalSchedulingEligibleMachinesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hl, hc, ok⟩ := complete i hw hf
      exact ⟨bitEncode c, by simpa using certificate_bound hx hl hc,
        (hv _).mpr ⟨i, hx, c, bitDecode_bitEncode c, ok⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, hj, c, -, ok⟩ := (hv w).mp h
      have : i = j := Option.some.inj (hx.symm.trans hj)
      exact this.symm ▸ sound j c ok

end MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines
