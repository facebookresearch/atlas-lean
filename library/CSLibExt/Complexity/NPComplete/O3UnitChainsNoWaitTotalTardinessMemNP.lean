/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for three-machine no-wait open shop with chains and total tardiness

The certificate supplies a table of job times and suffix sums, and a list of binary
indices. Checking closure under successor up to each input list's length lets the verifier
check all pairs of positions, including distinct occurrences of equal arcs. Strict increase
of the start time on arcs rules out cycles. A feasible job finishes by its due date plus the
budget, so the binary certificate is short without first removing idle time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open O3UnitChainsNoWaitLateJobs (IsNoWaitSchedule)

private abbrev Bits := List Bool
private abbrev Test := Bits → Bits → Bits → Bits → Bool
private abbrev pack (x y : Bits) := delimit x ++ y

@[local simp] private theorem val_enc (n : ℕ) : decodeNat (encodeNat n) = n :=
  Option.some.inj (bitDecode_bitEncode n)

-- Use a two-item SUBSET-SUM query with both items selected, on normalized inputs.
private theorem polySumTest {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun x =>
      decide (decodeNat (a x) + decodeNat (b x) = decodeNat (c x)) := by
  have norm {f : Bits → Bits} (h : IsPolyTime f) :
      IsPolyTime fun x => encodeNat (decodeNat (f x)) := by
    simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
      h.comp NormalizeMachine.isPolyTime_normalizeNat
  have he : IsPolyTime fun x => encodeSS [decodeNat (a x), decodeNat (b x)] (decodeNat (c x)) := by
    simpa only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Function.comp_def] using polyPack (norm hc) (polyPack (norm ha) ((norm hb).comp polyDelimit))
  convert (polyPair he (polyConst [true, true])).comp isPolyTime_ssCheck using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [SSVerify.ssCheck_encode, SSVerify.pick]

/-! ### Checking pairs of positions in a decoded list -/

-- Contexts of the nested scans contain the indices in scope, the input list, the
-- certificate's list of indices, and the auxiliary data of the test.
private def across (p : Test) (z j : Bits) : Bool :=
  let s := firstFrame z
  let i := firstFrame (afterFrame z)
  let r := afterFrame (afterFrame z)
  !frameLt j (firstFrame r) || p (afterFrame (afterFrame r))
    (normalizeNat i) (normalizeNat s) (normalizeNat j)

private def successor (p : Test) (z s : Bits) : Bool :=
  decide (decodeNat (firstFrame z) + 1 = decodeNat s) &&
    allF (across p) (pack s z) (firstFrame (afterFrame (afterFrame z)))

private def visit (p : Test) (r i : Bits) : Bool :=
  !frameLt i (firstFrame r) || anyF (successor p) (pack i r) (firstFrame (afterFrame r))

-- Require 0 in l. For each i in l below the length of b, find i + 1 in l and
-- run p c i (i + 1) j for every in-range j in l. This need not trust the order of l.
private def pairs (p : Test) (c b l : Bits) : Bool :=
  anyF (fun _ i => decide (decodeNat i = 0)) [] l &&
    allF (visit p) (pack b (pack l c)) l

private theorem polyPairs (p : Test)
    (hp : ∀ {c i s j : Bits → Bits}, IsPolyTime c → IsPolyTime i → IsPolyTime s →
      IsPolyTime j → IsPolyTime fun x => p (c x) (i x) (s x) (j x))
    {c b l : Bits → Bits} (hc : IsPolyTime c) (hb : IsPolyTime b) (hl : IsPolyTime l) :
    IsPolyTime fun x => pairs p (c x) (b x) (l x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := NormalizeMachine.isPolyTime_normalizeNat
  have r := (f.comp a).comp a
  have h₁ : IsPolyTime fun x => across p (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNotB (polyFrameLt a (r.comp f)))
      (hp ((r.comp a).comp a) (((f.comp a).comp f).comp n) ((f.comp f).comp n) (a.comp n))
  have h₂ : IsPolyTime fun x => successor p (firstFrame x) (afterFrame x) :=
    combine Bool.and (polySumTest (f.comp f) (polyConst (encodeNat 1)) a)
      (polyAllF (P := across p) h₁ (polyPack a f) (r.comp f))
  have h₃ : IsPolyTime fun x => visit p (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNotB (polyFrameLt a (f.comp f)))
      (polyAnyF (P := successor p) h₂ (polyPack a f) ((f.comp a).comp f))
  exact combine Bool.and (polyAnyF (P := fun _ i => decide (decodeNat i = 0))
    (polyNatEq a (polyConst [])) (polyConst []) hl)
    (polyAllF (P := visit p) h₃ (polyPack hb (polyPack hl hc)) hl)

private def EachPair (p : Test) (c : Bits) (n : ℕ) : Prop :=
  ∀ i j : Fin n, p c (encodeNat i.val) (encodeNat (i.val + 1)) (encodeNat j.val) = true

private theorem pairs_iff {α : Type} [BitstringEncoding α] {b : Bits} {xs : List α}
    (hb : bitDecode b = some xs) (p : Test) (c l : Bits) (bs : List Bits)
    (hl : undelimitBlocks l = some bs) :
    pairs p c b l = true ↔
      (∃ i ∈ bs, decodeNat i = 0) ∧ ∀ i ∈ bs, decodeNat i < xs.length →
        ∃ s ∈ bs, decodeNat i + 1 = decodeNat s ∧ ∀ j ∈ bs, decodeNat j < xs.length →
          p c (encodeNat (decodeNat i)) (encodeNat (decodeNat s))
            (encodeNat (decodeNat j)) = true := by
  simp only [pairs, anyF, allF, hl, visit, successor, across, pack,
    firstFrame_delimit, afterFrame_delimit, frameLt_decode hb, normalizeNat_eq_encode_decode,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true, ← imp_iff_not_or]

private theorem pairs_sound {α : Type} [BitstringEncoding α] {b : Bits} {xs : List α}
    (hb : bitDecode b = some xs) {p : Test} {c l : Bits} (h : pairs p c b l = true) :
    EachPair p c xs.length := by
  cases hl : undelimitBlocks l with
  | none => simp [pairs, anyF, hl] at h
  | some bs =>
    obtain ⟨hz, hs⟩ := (pairs_iff hb p c l bs hl).mp h
    have cover (k : ℕ) (hk : k ≤ xs.length) : ∃ i ∈ bs, decodeNat i = k := by
      induction k with
      | zero => exact hz
      | succ k ih =>
        obtain ⟨i, hi, he⟩ := ih (by omega)
        obtain ⟨s, hmem, heq, -⟩ := hs i hi (by omega)
        exact ⟨s, hmem, by omega⟩
    intro i j
    obtain ⟨u, hu, eu⟩ := cover i i.isLt.le
    obtain ⟨v, hv, ev⟩ := cover j j.isLt.le
    obtain ⟨s, -, es, hp⟩ := hs u hu (by omega)
    simpa only [← es, eu, ev] using hp v hv (by omega)

private theorem pairs_complete {α : Type} [BitstringEncoding α] {b : Bits} {xs : List α}
    (hb : bitDecode b = some xs) {p : Test} {c : Bits} (h : EachPair p c xs.length)
    {m : ℕ} (hm : xs.length ≤ m) : pairs p c b (bitEncode (List.range (m + 1))) = true := by
  apply (pairs_iff hb p c _ ((List.range (m + 1)).map encodeNat)
    (undelimitBlocks_flatten_delimit _)).mpr
  refine ⟨⟨encodeNat 0, List.mem_map.mpr ⟨0, by simp, rfl⟩, val_enc _⟩, ?_⟩
  intro i _ hi
  refine ⟨encodeNat (decodeNat i + 1), List.mem_map.mpr
    ⟨_, List.mem_range.mpr (by omega), rfl⟩, (val_enc _).symm, ?_⟩
  intro j _ hj
  rw [val_enc]
  exact h ⟨_, hi⟩ ⟨_, hj⟩

/-! ### The verifier on bit strings -/

-- Each row has the job start, three machine times, completion, a tardiness allowance,
-- the due date plus that allowance, and the sum of allowances from this row onwards.
-- Missing fields read as zero; soundness only needs the numbers the checks actually see.
private def col (w i : Bits) (k : ℕ) := frameAt (encodeNat k) (frameAt i w)

private def three (f : Fin 3 → Bool) := f 0 && f 1 && f 2

private theorem three_iff (f : Fin 3 → Bool) : three f = true ↔ ∀ i, f i = true := by
  simp [three, Fin.forall_fin_succ, and_assoc]

private theorem polyThree {f : Bits → Fin 3 → Bool}
    (h : ∀ k, IsPolyTime fun x => f x k) : IsPolyTime fun x => three (f x) :=
  combine Bool.and (combine Bool.and (h 0) (h 1)) (h 2)

private def jobTest (c i s j : Bits) : Bool :=
  let w := afterFrame c
  let r := col w i
  let t := fun k : Fin 3 => r (k.val + 1)
  decide (decodeNat (r 0) + 3 = decodeNat (r 4)) &&
    (decide (decodeNat (frameAt i (firstFrame c)) + decodeNat (r 5) = decodeNat (r 6)) &&
    (!decide (decodeNat (r 6) < decodeNat (r 4)) &&
    (decide (decodeNat (r 5) + decodeNat (col w s 7) = decodeNat (r 7)) &&
    three fun k =>
      !decide (decodeNat (t k) < decodeNat (r 0)) &&
      (decide (decodeNat (t k) < decodeNat (r 4)) &&
      ((decide (decodeNat i = decodeNat j) ||
        !decide (decodeNat (t k) = decodeNat (col w j (k.val + 1)))) &&
      three fun l => decide (k = l) || !decide (decodeNat (t k) = decodeNat (t l)))))))

private def arcTest (c i _s j : Bits) : Bool :=
  let a := frameAt i (firstFrame c)
  let b := frameAt j (firstFrame c)
  let d := firstFrame (afterFrame c)
  let w := afterFrame (afterFrame c)
  frameLt (firstFrame a) d && (frameLt (afterFrame a) d &&
    (!decide (decodeNat (col w (normalizeNat (afterFrame a)) 0) <
      decodeNat (col w (normalizeNat (firstFrame a)) 4)) &&
    (decide (decodeNat i = decodeNat j) ||
      (!decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
       !decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))))))

private def verify (q : Bits × Bits) : Bool :=
  let d := firstFrame q.1
  let a := firstFrame (afterFrame q.1)
  let l := firstFrame q.2
  let w := afterFrame q.2
  (bitDecode (α := F3UnitChainsLateJobsInstance) q.1).isSome &&
    (!decide (decodeNat (afterFrame (afterFrame q.1)) < decodeNat (col w (encodeNat 0) 7)) &&
    (pairs jobTest (pack d w) d l && pairs arcTest (pack a (pack d w)) a l))

private theorem polyCol {w i : Bits → Bits} (hw : IsPolyTime w) (hi : IsPolyTime i) (k : ℕ) :
    IsPolyTime fun x => col (w x) (i x) k :=
  polyFrameAt (polyConst _) (polyFrameAt hi hw)

private theorem polyJobTest {c i s j : Bits → Bits} (hc : IsPolyTime c) (hi : IsPolyTime i)
    (hs : IsPolyTime s) (hj : IsPolyTime j) :
    IsPolyTime fun x => jobTest (c x) (i x) (s x) (j x) := by
  have hw := hc.comp polyAfterFrame
  have r := polyCol hw hi
  have hd := polyFrameAt hi (hc.comp polyFirstFrame)
  exact combine Bool.and (polySumTest (r 0) (polyConst (encodeNat 3)) (r 4))
    (combine Bool.and (polySumTest hd (r 5) (r 6))
    (combine Bool.and (polyNotB (polyNatLt (r 6) (r 4)))
    (combine Bool.and (polySumTest (r 5) (polyCol hw hs 7) (r 7))
    (polyThree fun k =>
      let t := r (k.val + 1)
      combine Bool.and (polyNotB (polyNatLt t (r 0)))
      (combine Bool.and (polyNatLt t (r 4))
      (combine Bool.and (combine Bool.or (polyNatEq hi hj)
        (polyNotB (polyNatEq t (polyCol hw hj (k.val + 1)))))
      (polyThree fun l => combine Bool.or (polyHead (polyConst [decide (k = l)]))
        (polyNotB (polyNatEq t (r (l.val + 1)))))))))))

private theorem polyArcTest {c i s j : Bits → Bits} (hc : IsPolyTime c) (hi : IsPolyTime i)
    (hj : IsPolyTime j) :
    IsPolyTime fun x => arcTest (c x) (i x) (s x) (j x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := NormalizeMachine.isPolyTime_normalizeNat
  have u := polyFrameAt hi (hc.comp f)
  have v := polyFrameAt hj (hc.comp f)
  have d := (hc.comp a).comp f
  have w := (hc.comp a).comp a
  exact combine Bool.and (polyFrameLt (u.comp f) d) (combine Bool.and (polyFrameLt (u.comp a) d)
    (combine Bool.and (polyNotB (polyNatLt (polyCol w ((u.comp a).comp n) 0)
      (polyCol w ((u.comp f).comp n) 4))) (combine Bool.or (polyNatEq hi hj)
      (combine Bool.and (polyNotB (polyNatEq (u.comp f) (v.comp f)))
        (polyNotB (polyNatEq (u.comp a) (v.comp a)))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have y := polyAfterFrame.comp hu
  have d := x.comp polyFirstFrame
  have a := (x.comp polyAfterFrame).comp polyFirstFrame
  have l := y.comp polyFirstFrame
  have w := y.comp polyAfterFrame
  have inst : PolyDecodable F3UnitChainsLateJobsInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have h := combine Bool.and (inst _ x) (combine Bool.and
    (polyNotB (polyNatLt ((x.comp polyAfterFrame).comp polyAfterFrame)
      (polyCol w (polyConst (encodeNat 0)) 7))) (combine Bool.and
    (polyPairs jobTest polyJobTest (polyPack d w) d l)
    (polyPairs arcTest (fun hc hi _ hj => polyArcTest hc hi hj) (polyPack a (polyPack d w)) a l)))
  refine polyFromRaw h fun ⟨u, v⟩ => ?_
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, pack]

/-! ### Reading the checks on decoded inputs -/

private def cell (w : Bits) (i k : ℕ) := decodeNat (col w (encodeNat i) k)

private def Jobs (d : List ℕ) (w : Bits) : Prop :=
  ∀ i j : Fin d.length,
    cell w i 0 + 3 = cell w i 4 ∧ d.get i + cell w i 5 = cell w i 6 ∧
    cell w i 4 ≤ cell w i 6 ∧ cell w i 5 + cell w (i.val + 1) 7 = cell w i 7 ∧
    ∀ k : Fin 3, cell w i 0 ≤ cell w i (k.val + 1) ∧ cell w i (k.val + 1) < cell w i 4 ∧
      (i = j ∨ cell w i (k.val + 1) ≠ cell w j (k.val + 1)) ∧
      ∀ l : Fin 3, k = l ∨ cell w i (k.val + 1) ≠ cell w i (l.val + 1)

private def Arcs (n : ℕ) (a : List (ℕ × ℕ)) (w : Bits) : Prop :=
  ∀ i j : Fin a.length, (a.get i).1 < n ∧ (a.get i).2 < n ∧
    cell w (a.get i).1 4 ≤ cell w (a.get i).2 0 ∧
    (i = j ∨ ((a.get i).1 ≠ (a.get j).1 ∧ (a.get i).2 ≠ (a.get j).2))

private theorem at_index {α : Type} [BitstringEncoding α] {b : Bits} {xs : List α}
    (h : bitDecode b = some xs) (i : Fin xs.length) :
    bitDecode (frameAt (encodeNat i.val) b) = some (xs.get i) := by
  simpa using frameAt_decode h (j := encodeNat i.val) (by simp)

private theorem jobs_iff {b : Bits} {d : List ℕ} (hd : bitDecode b = some d) (w : Bits) :
    EachPair jobTest (pack b w) d.length ↔ Jobs d w := by
  have he (i : Fin d.length) : decodeNat (frameAt (encodeNat i.val) b) = d.get i :=
    Option.some.inj (at_index hd i)
  simp only [EachPair, Jobs, jobTest, pack, firstFrame_delimit, afterFrame_delimit, he,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, three_iff, val_enc, not_lt, Fin.ext_iff, ne_eq, cell]

private theorem arcs_iff {b u : Bits} {d : List ℕ} {a : List (ℕ × ℕ)}
    (hd : bitDecode b = some d) (ha : bitDecode u = some a) (w : Bits) :
    EachPair arcTest (pack u (pack b w)) a.length ↔ Arcs d.length a w := by
  have h₁ (i : Fin a.length) :
      decodeNat (firstFrame (frameAt (encodeNat i.val) u)) = (a.get i).1 :=
    Option.some.inj (decode_pair_fields (at_index ha i)).1
  have h₂ (i : Fin a.length) :
      decodeNat (afterFrame (frameAt (encodeNat i.val) u)) = (a.get i).2 :=
    Option.some.inj (decode_pair_fields (at_index ha i)).2
  simp only [EachPair, Arcs, arcTest, pack, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hd, normalizeNat_eq_encode_decode, h₁, h₂, val_enc, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt, Fin.ext_iff, ne_eq, cell]

-- The suffix identity is also the induction step for the soundness bound.
private def suffix {n : ℕ} (f : Fin n → ℕ) (m : ℕ) :=
  ∑ j, if m ≤ j.val then f j else 0

private theorem suffix_step {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    suffix f i = f i + suffix f (i.val + 1) := by
  have he : f i = ∑ j, if j = i then f j else 0 := by simp
  unfold suffix
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

private theorem suffix_end {n : ℕ} (f : Fin n → ℕ) : suffix f n = 0 := by
  simp [suffix, Nat.not_le.mpr (Fin.isLt _)]

private theorem sound {d : List ℕ} {a : List (ℕ × ℕ)} {K : ℕ} {w : Bits}
    (hb : cell w 0 7 ≤ K) (hj : Jobs d w) (ha : Arcs d.length a w) :
    WellFormed (d, a, K) ∧ O3UnitChainsNoWaitTotalTardinessFeasible (d, a, K) := by
  have edge (e : ℕ × ℕ) (h : e ∈ a) : e.1 < d.length ∧ e.2 < d.length ∧
      cell w e.1 4 ≤ cell w e.2 0 := by
    obtain ⟨i, rfl⟩ := List.get_of_mem h
    exact ⟨(ha i i).1, (ha i i).2.1, (ha i i).2.2.1⟩
  have uniq (i j : Fin a.length) (h : (a.get i).1 = (a.get j).1 ∨ (a.get i).2 = (a.get j).2) :
      i = j := (ha i j).2.2.2.resolve_right (fun t => h.elim t.1 t.2)
  constructor
  · refine ⟨List.nodup_iff_injective_get.mpr (fun i j h => uniq i j (.inl (congrArg Prod.fst h))),
      fun e h => ⟨(edge e h).1, (edge e h).2.1⟩, ?_, ?_, ?_⟩
    · intro e he t ht h
      obtain ⟨i, rfl⟩ := List.get_of_mem he
      obtain ⟨j, rfl⟩ := List.get_of_mem ht
      exact congrArg a.get (uniq i j (.inl h))
    · intro e he t ht h
      obtain ⟨i, rfl⟩ := List.get_of_mem he
      obtain ⟨j, rfl⟩ := List.get_of_mem ht
      exact congrArg a.get (uniq i j (.inr h))
    · have inc {i j : ℕ} (h : Relation.TransGen (fun x y => (x, y) ∈ a) i j) :
          cell w i 0 < cell w j 0 := by
        induction h using Relation.TransGen.trans_induction_on with
        | single h =>
          obtain ⟨hi, -, he⟩ := edge _ h
          have hc := (hj ⟨_, hi⟩ ⟨_, hi⟩).1
          dsimp at he hc
          omega
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact fun i h => (lt_irrefl _) (inc h)
  · refine ⟨fun i => cell w i 0, fun k i => cell w i (k.val + 1), ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun k i j h => ((hj i j).2.2.2.2 k).2.2.1.resolve_right (fun hn => hn h)
    · exact fun i k l h => (((hj i i).2.2.2.2 k).2.2.2 l).resolve_right (fun hn => hn h)
    · intro i j h k l
      exact (((hj i i).2.2.2.2 k).2.1).trans_le
        ((edge (i.val, j.val) h).2.2.trans ((hj j j).2.2.2.2 l).1)
    · intro k i
      exact ⟨((hj i i).2.2.2.2 k).1, (hj i i).1.symm ▸ ((hj i i).2.2.2.2 k).2.1⟩
    · let f := fun i : Fin d.length => cell w i 0 + 3 - d.get i
      have hsum (m : ℕ) (hm : m ≤ d.length) : suffix f m ≤ cell w m 7 := by
        induction hm using Nat.decreasingInduction with
        | self => rw [suffix_end]; exact Nat.zero_le _
        | of_succ m hm ih =>
          let i : Fin d.length := ⟨m, hm⟩
          rw [suffix_step f i]
          obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hj i i
          dsimp [f, i] at *
          omega
      simpa [suffix, f] using (hsum 0 (Nat.zero_le _)).trans hb

/-! ### Constructing the certificate -/

private def delay (d : List ℕ) (S : Fin d.length → ℕ) (i : Fin d.length) :=
  S i + 3 - d.get i

private def row (d : List ℕ) (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (i : Fin d.length) : List ℕ :=
  [S i, σ 0 i, σ 1 i, σ 2 i, S i + 3, delay d S i, d.get i + delay d S i, suffix (delay d S) i]

private def table (d : List ℕ) (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ) :=
  bitEncode (List.ofFn (row d S σ))

private theorem frame_get {α : Type} [BitstringEncoding α] (xs : List α) (n : ℕ) :
    frameAt (encodeNat n) (bitEncode xs) = (xs.map bitEncode).getD n [] := by
  change frameAt (encodeNat n) ((xs.map bitEncode).map delimit).flatten = _
  simp only [frameAt, undelimitBlocks_flatten_delimit, val_enc]

private theorem read_row {d : List ℕ} (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (i : Fin d.length) (k : ℕ) : cell (table d S σ) i k = (row d S σ i).getD k 0 := by
  unfold cell col table
  rw [frame_get, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_ofFn,
    frame_get]
  change decodeNat (((row d S σ i).map bitEncode).getD k (bitEncode (0 : ℕ))) = _
  rw [List.getD_map, BinaryNatEncoding.bitEncode_nat, val_enc]

private theorem read_op {d : List ℕ} (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (i : Fin d.length) (k : Fin 3) : cell (table d S σ) i (k.val + 1) = σ k i := by
  rw [read_row S σ i]
  fin_cases k <;> rfl

private theorem read_suffix {d : List ℕ} (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (m : ℕ) (hm : m ≤ d.length) : cell (table d S σ) m 7 = suffix (delay d S) m := by
  rcases hm.eq_or_lt with rfl | h
  · rw [suffix_end]
    unfold cell col table
    rw [frame_get, List.getD_eq_default _ _ (by simp)]
    rfl
  · rw [read_row S σ ⟨m, h⟩]
    rfl

private theorem jobs_of_schedule {d : List ℕ} {a : List (ℕ × ℕ)}
    {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hs : IsNoWaitSchedule 3 d.length a S σ) : Jobs d (table d S σ) := by
  intro i j
  rw [read_suffix S σ (i.val + 1) i.isLt, read_suffix S σ i i.isLt.le,
    read_row S σ i 0, read_row S σ i 4, read_row S σ i 5, read_row S σ i 6]
  refine ⟨rfl, rfl, ?_, (suffix_step (delay d S) i).symm, ?_⟩
  · change S i + 3 ≤ d.get i + (S i + 3 - d.get i)
    omega
  · intro k
    rw [read_op S σ i k, read_op S σ j k]
    refine ⟨(hs.2 k i).1, (hs.2 k i).2, or_iff_not_imp_left.mpr fun h => (hs.1.1 k).ne h, ?_⟩
    intro l
    rw [read_op S σ i l]
    exact or_iff_not_imp_left.mpr fun h => (hs.1.2.1 i).ne h

-- Three distinct operation times in the window fill it, including both endpoints.
private theorem hits {n : ℕ} {a : List (ℕ × ℕ)} {S : Fin n → ℕ} {σ : Fin 3 → Fin n → ℕ}
    (hs : IsNoWaitSchedule 3 n a S σ) (i : Fin n) (t : ℕ) (h : S i ≤ t) (h' : t < S i + 3) :
    ∃ k, σ k i = t := by
  have h₀ := hs.2 0 i
  have h₁ := hs.2 1 i
  have h₂ := hs.2 2 i
  have h₀₁ : σ 0 i ≠ σ 1 i := (hs.1.2.1 i).ne (by decide)
  have h₀₂ : σ 0 i ≠ σ 2 i := (hs.1.2.1 i).ne (by decide)
  have h₁₂ : σ 1 i ≠ σ 2 i := (hs.1.2.1 i).ne (by decide)
  by_cases e : σ 0 i = t
  · exact ⟨0, e⟩
  by_cases e' : σ 1 i = t
  · exact ⟨1, e'⟩
  exact ⟨2, by omega⟩

private theorem arcs_of_schedule {d : List ℕ} {a : List (ℕ × ℕ)}
    {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hw : F3UnitChainsLateJobs.ChainsWellFormed d.length a)
    (hs : IsNoWaitSchedule 3 d.length a S σ) : Arcs d.length a (table d S σ) := by
  intro i j
  obtain ⟨hu, hv⟩ := hw.2.1 _ (a.get_mem i)
  refine ⟨hu, hv, ?_, or_iff_not_imp_left.mpr fun hij => ?_⟩
  · let u : Fin d.length := ⟨_, hu⟩
    let v : Fin d.length := ⟨_, hv⟩
    obtain ⟨k, hk⟩ := hits hs u (S u + 2) (by omega) (by omega)
    obtain ⟨l, hl⟩ := hits hs v (S v) le_rfl (by omega)
    have hp := hs.1.2.2 u v (a.get_mem i) k l
    rw [read_row S σ u 4, read_row S σ v 0]
    change S u + 3 ≤ S v
    omega
  · have hne := (List.nodup_iff_injective_get.mp hw.1).ne hij
    exact ⟨fun h => hne (hw.2.2.1 _ (a.get_mem i) _ (a.get_mem j) h),
      fun h => hne (hw.2.2.2.1 _ (a.get_mem i) _ (a.get_mem j) h)⟩

/-! ### Size on the actual input, including noncanonical numerals -/

private theorem val_bound {u : Bits} {v : ℕ} (h : bitDecode u = some v) :
    v < 2 ^ (u.length + 1) := by
  have e : decodeNat u = v := Option.some.inj h
  apply Nat.size_le.mp
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, e] using
    length_normalizeNat_le u

private theorem row_bound {x : Bits} {d : List ℕ} {a : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (d, a, K)) {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hs : IsNoWaitSchedule 3 d.length a S σ) (ht : ∑ i, delay d S i ≤ K) (i : Fin d.length) :
    (bitEncode (row d S σ i)).length ≤ 8 * (2 * (x.length + 2) + 1) := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  have hk := val_bound (decode_pair_fields hr).2
  have hk' : K < 2 ^ (x.length + 1) := hk.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.succ_le_succ ((length_afterFrame_le _).trans (length_afterFrame_le _))))
  have hd' : d.get i < 2 ^ (x.length + 1) := by
    have hg := sum_le_of_decode (fun v : ℕ => v.size - 1)
      (fun b v h => Nat.sub_le_iff_le_add.mpr (Nat.size_le.mpr (val_bound h))) hd
    rw [← List.ofFn_get d, List.map_ofFn, List.sum_ofFn] at hg
    have hi := (Finset.single_le_sum (f := fun j => (d.get j).size - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hg
    have := length_frames x
    exact Nat.size_le.mp (by omega)
  have ht' := (Finset.single_le_sum (f := delay d S) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans ht
  have hsum : suffix (delay d S) i ≤ K := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) ht
    split <;> simp
  have h₀ := (hs.2 0 i).2
  have h₁ := (hs.2 1 i).2
  have h₂ := (hs.2 2 i).2
  apply list_nat_encode_length_le (row d S σ i) (x.length + 2)
  intro v hv
  apply Nat.size_le.mpr
  rw [pow_succ]
  have he : delay d S i = S i + 3 - d.get i := rfl
  simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

private def certificate (m : ℕ) (w : Bits) := pack (bitEncode (List.range (m + 1))) w

private theorem certificate_bound {x : Bits} {d : List ℕ} {a : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (d, a, K)) {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hs : IsNoWaitSchedule 3 d.length a S σ) (ht : ∑ i, delay d S i ≤ K) :
    (certificate x.length (table d S σ)).length ≤ 50 * (x.length + 1) ^ 2 := by
  have hl := bounded_nat_list_encode_length_le (List.range (x.length + 1)) (x.length + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have hw : (table d S σ).length ≤ x.length * (2 * (8 * (2 * (x.length + 2) + 1)) + 1) := by
    change (((List.ofFn (row d S σ)).map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    refine le_trans (b := ∑ _i : Fin d.length, (2 * (8 * (2 * (x.length + 2) + 1)) + 1))
      (Finset.sum_le_sum fun i _ => ?_) ?_
    · simp only [Function.comp_apply, length_delimit]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (row_bound hx hs ht i)) _
    · simpa using Nat.mul_le_mul_right (2 * (8 * (2 * (x.length + 2) + 1)) + 1)
        (decoded_fst_list_length_le hx)
  rw [certificate, pack, List.length_append, length_delimit]
  nlinarith

/-- **NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|ΣT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsNoWaitTotalTardiness_mem_NP :
    o3UnitChainsNoWaitTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none => simp [o3UnitChainsNoWaitTotalTardinessDec, hx, verify]
  | some inst =>
    obtain ⟨d, a, K⟩ := inst
    obtain ⟨hd, hr⟩ := decode_pair_fields hx
    obtain ⟨ha, hk⟩ := decode_pair_fields hr
    have he : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
    simp only [o3UnitChainsNoWaitTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, σ, hs, ht⟩
      let w := table d S σ
      refine ⟨certificate x.length w, ?_, ?_⟩
      · simpa using certificate_bound hx hs ht
      · simp only [verify, certificate, pack, firstFrame_delimit, afterFrame_delimit, hx,
          Option.isSome_some, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, not_lt, he]
        refine ⟨?_, pairs_complete hd ((jobs_iff hd w).mpr (jobs_of_schedule hs))
          (decoded_fst_list_length_le hx), pairs_complete ha
          ((arcs_iff hd ha w).mpr (arcs_of_schedule hw hs)) (decoded_middle_list_length_le hx)⟩
        change cell (table d S σ) 0 7 ≤ K
        rw [read_suffix S σ 0 (Nat.zero_le _)]
        simpa [suffix, delay] using ht
    · rintro ⟨y, -, hy⟩
      simp only [verify, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt, he] at hy
      obtain ⟨-, hb, hj, hu⟩ := hy
      exact sound hb ((jobs_iff hd _).mp (pairs_sound hd hj))
        ((arcs_iff hd ha _).mp (pairs_sound ha hu))

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness
